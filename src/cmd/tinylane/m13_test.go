package main

import (
	"bytes"
	"encoding/base64"
	"encoding/json"
	"fmt"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func TestM13BypassBTBlockDoTDoQAndStoreDNS(t *testing.T) {
	c := &Config{
		Enabled:     true,
		Mode:        "rule",
		MainGroup:   "主线路",
		GlobalGroup: "主线路",
		LogLevel:    "warn",
		TProxyPort:  7893,
		DNSPort:     1053,
		FwMark:      0x7a,
		RouteTable:  100,
		BypassBT:    true,
		BlockDoT:    true,
		Nodes: []Node{
			{Name: "hk1", Outbound: M{"type": "vless", "server": "hk.example.com", "server_port": 443, "uuid": "00000000-0000-0000-0000-000000000000"}},
		},
		Groups: []Group{
			{Name: "主线路", Type: "select", Members: []string{"hk1"}},
		},
	}
	c.LAN.Iface = "br-lan"
	c.LAN.CIDR = []string{"192.168.1.0/24"}
	c.ClashAPI.Listen = "127.0.0.1:9090"
	c.ClashAPI.Secret = "secret"
	c.DNS.CN = []string{"quic://dns.alidns.com"}
	c.DNS.Foreign = []string{"h3://dns.google/dns-query"}
	c.RuleSets.Dir = t.TempDir()
	c.applyDefaults()
	c.computeEff()
	if err := c.validate(); err != nil {
		t.Fatalf("valid M13 config rejected: %v", err)
	}
	data, err := genSB(c)
	if err != nil {
		t.Fatalf("genSB(DoQ+DoH3+BT+store_dns) failed sing-box 1.14.11 check: %v\n%s", err, string(data))
	}
	s := string(data)
	for _, want := range []string{`"type": "quic"`, `"type": "h3"`, `"tag": "dns-boot"`, `"domain_resolver": "dns-boot"`, `"protocol": "bittorrent"`, `"store_dns": true`} {
		if !strings.Contains(s, want) {
			t.Fatalf("expected %s in sing-box config:\n%s", want, s)
		}
	}
	nft := buildNft(c)
	for _, want := range []string{`th dport { 53, 853 } counter drop`, `th dport 853 counter drop`} {
		if !strings.Contains(nft, want) {
			t.Fatalf("expected %s in nft config:\n%s", want, nft)
		}
	}
}

func TestM13ScheduleOvernightAndBlackMACs(t *testing.T) {
	sc := DevSchedule{MAC: "aa:bb:cc:dd:ee:01", Enabled: true, Start: "22:30", End: "07:00", Days: "weekday"}
	// 周一 23:00 → 命中
	monLate := time.Date(2026, 12, 28, 23, 0, 0, 0, cst) // Monday
	if !inScheduleWindow(sc, monLate) {
		t.Fatal("expected Monday 23:00 in weekday overnight window")
	}
	// 周二 06:30（周一的跨午夜后半段）→ 命中
	tueEarly := time.Date(2026, 12, 29, 6, 30, 0, 0, cst) // Tuesday
	if !inScheduleWindow(sc, tueEarly) {
		t.Fatal("expected Tuesday 06:30 in weekday overnight window")
	}
	// 周六 06:30（周五的跨午夜后半段）→ 命中
	satEarly := time.Date(2026, 12, 26, 6, 30, 0, 0, cst) // Saturday
	if !inScheduleWindow(sc, satEarly) {
		t.Fatal("expected Saturday 06:30 (from Friday night) in weekday overnight window")
	}
	// 周六 23:00 → 不命中 weekday
	satLate := time.Date(2026, 12, 26, 23, 0, 0, 0, cst)
	if inScheduleWindow(sc, satLate) {
		t.Fatal("expected Saturday 23:00 NOT in weekday window")
	}
	// 临时暂停 + 永久拉黑合并
	c := &Config{}
	c.Blacklist.MACs = []string{"AA:BB:CC:DD:EE:99"}
	c.Schedules = []DevSchedule{
		sc,
		{MAC: "aa:bb:cc:dd:ee:02", PauseUntil: monLate.Add(30 * time.Minute).Unix()},
	}
	got := effectiveBlackMACs(c, monLate)
	if len(got) != 3 || got[0] != "aa:bb:cc:dd:ee:01" || got[1] != "aa:bb:cc:dd:ee:02" || got[2] != "aa:bb:cc:dd:ee:99" {
		t.Fatalf("effectiveBlackMACs unexpected: %v", got)
	}
}

func TestM13WOLPacketAndBroadcast(t *testing.T) {
	pkt, err := buildWOLPacket("aa:bb:cc:11:22:33")
	if err != nil || len(pkt) != 102 {
		t.Fatalf("WOL packet invalid: len=%d err=%v", len(pkt), err)
	}
	if !bytes.Equal(pkt[:6], []byte{0xff, 0xff, 0xff, 0xff, 0xff, 0xff}) {
		t.Fatal("WOL sync stream invalid")
	}
	wantMAC := []byte{0xaa, 0xbb, 0xcc, 0x11, 0x22, 0x33}
	for i := 0; i < 16; i++ {
		if !bytes.Equal(pkt[6+i*6:6+(i+1)*6], wantMAC) {
			t.Fatalf("WOL repeat #%d mismatch", i)
		}
	}
	if _, err := buildWOLPacket("not-a-mac"); err == nil {
		t.Fatal("expected invalid MAC error")
	}
	c := &Config{}
	c.LAN.Iface = "nonexistent-test-if"
	c.LAN.CIDR = []string{"192.168.50.0/24"}
	if bc := lanBroadcastIP(c); bc != "192.168.50.255" {
		t.Fatalf("lanBroadcastIP=%q, want 192.168.50.255", bc)
	}
}

func TestM13SnapshotsSaveListDiffAndRestore(t *testing.T) {
	dir := t.TempDir()
	cfgPath := filepath.Join(dir, "tinylane.json")
	base := []byte(`{"nodes":[{"name":"a"}],"groups":[{"name":"G"}],"rules":[],"dns":{"cn":["223.5.5.5"]}}`)
	os.WriteFile(cfgPath, base, 0o600)
	d := &Daemon{cfgPath: cfgPath}
	// 保存 12 份不同快照 → 最多保留 10 份；重复内容不重复写
	d.saveSnapshot(base, "初始")
	d.saveSnapshot(base, "重复应跳过")
	if ls := d.listSnapshots(); len(ls) != 1 {
		t.Fatalf("expected 1 deduped snapshot, got %d", len(ls))
	}
	for i := 0; i < 12; i++ {
		raw := []byte(fmt.Sprintf(`{"nodes":[{"name":"a"},{"name":"n%d"}],"groups":[{"name":"G"}],"rules":[{"name":"r%d"}],"dns":{"cn":["119.29.29.29"]}}`, i, i))
		d.saveSnapshot(raw, fmt.Sprintf("变更 %d", i))
	}
	ls := d.listSnapshots()
	if len(ls) != maxConfigSnaps {
		t.Fatalf("expected %d capped snapshots, got %d", maxConfigSnaps, len(ls))
	}
	diffs, _ := ls[0]["diff"].([]string)
	if len(diffs) == 0 {
		t.Fatalf("expected non-empty diff vs base config, got %+v", ls[0])
	}
	// 路径穿越 ID 必须被拒绝
	if err := d.restoreSnapshot("../tinylane"); err == nil {
		t.Fatal("expected path traversal snapshot ID rejected")
	}
}

func TestM13SubShareExportAndAuth(t *testing.T) {
	hy, _ := linkToNode("hy2://pw@h.example.com:20000-30000/?sni=h.example.com&hop_interval=30s#HY-Hop")
	wg, _ := parseWireGuardConf("[Interface]\nPrivateKey=cHJpdmF0ZWtleTAxMjM0NTY3ODkwMTIzNDU2Nzg5MDE=\nAddress=172.16.0.2/32\n[Peer]\nPublicKey=cHVibGlja2V5MDEyMzQ1Njc4OTAxMjM0NTY3ODkwMTI=\nEndpoint=162.159.192.1:2408\n", "WG-One")
	c := &Config{
		MainGroup: "主线路",
		Nodes:     []Node{hy, wg},
		Groups: []Group{
			{Name: "主线路", Type: "select", Members: []string{"HY-Hop"}},
		},
		SubShare: SubShareConf{Enabled: true, Token: "abcdef0123456789abcdef01", Group: ""},
	}
	c.computeEff()
	d := &Daemon{}
	d.cfg.Store(c)
	p := newPanel(d)

	// 错误 Token 必须返回 404
	wBad := httptest.NewRecorder()
	p.serveSubShare(wBad, httptest.NewRequest("GET", "/sub/wrongtoken", nil))
	if wBad.Code != http.StatusNotFound {
		t.Fatalf("expected 404 for bad token, got %d", wBad.Code)
	}

	// Base64 导出
	w1 := httptest.NewRecorder()
	p.serveSubShare(w1, httptest.NewRequest("GET", "/sub/abcdef0123456789abcdef01?format=base64", nil))
	if w1.Code != 200 {
		t.Fatalf("base64 sub failed: %d", w1.Code)
	}
	dec, err := base64.StdEncoding.DecodeString(strings.TrimSpace(w1.Body.String()))
	if err != nil || !strings.Contains(string(dec), "hysteria2://") || !strings.Contains(string(dec), "wireguard://") {
		t.Fatalf("base64 export unexpected: err=%v body=%q", err, string(dec))
	}

	// Clash YAML 导出
	w2 := httptest.NewRecorder()
	p.serveSubShare(w2, httptest.NewRequest("GET", "/sub/abcdef0123456789abcdef01?format=clash", nil))
	if w2.Code != 200 || !strings.Contains(w2.Body.String(), "proxies:") || !strings.Contains(w2.Body.String(), "type: wireguard") || !strings.Contains(w2.Body.String(), "20000-30000") {
		t.Fatalf("clash export unexpected: %s", w2.Body.String())
	}

	// sing-box JSON 导出（WireGuard 进 endpoints）
	w3 := httptest.NewRecorder()
	p.serveSubShare(w3, httptest.NewRequest("GET", "/sub/abcdef0123456789abcdef01?format=singbox", nil))
	var sb map[string]any
	if w3.Code != 200 || json.Unmarshal(w3.Body.Bytes(), &sb) != nil || sb["endpoints"] == nil || sb["outbounds"] == nil {
		t.Fatalf("singbox export unexpected: %s", w3.Body.String())
	}

	// 按组过滤导出
	c.SubShare.Group = "主线路"
	ns := subShareNodes(c)
	if len(ns) != 1 || ns[0].Name != "HY-Hop" {
		t.Fatalf("group-filtered subShareNodes unexpected: %+v", ns)
	}
}

func TestM13DiagReportSanitizer(t *testing.T) {
	in := "sub=https://sub.secret.io/api/v1?token=supersecret123 node=vless://11111111-2222-3333-4444-555555555555@198.51.100.88:443#x password=my-pass-99 lan=192.168.1.1 dns=223.5.5.5 pub=203.0.113.42"
	out := sanitizeDiagText(in)
	for _, leak := range []string{"supersecret123", "11111111-2222-3333-4444-555555555555", "198.51.100.88", "my-pass-99", "203.0.113.42"} {
		if strings.Contains(out, leak) {
			t.Fatalf("sensitive string %q leaked in sanitized output: %s", leak, out)
		}
	}
	for _, keep := range []string{"192.168.1.1", "223.5.5.5", "https://sub.secret.io/***"} {
		if !strings.Contains(out, keep) {
			t.Fatalf("expected safe field %q preserved in sanitized output: %s", keep, out)
		}
	}
}
