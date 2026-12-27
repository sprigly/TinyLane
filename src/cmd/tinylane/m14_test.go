package main

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"path"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"testing"
	"time"
)

func m14BaseConfig(dir string) *Config {
	c := &Config{
		Enabled:            true,
		Mode:               "rule",
		MainGroup:          "proxy",
		GlobalGroup:        "proxy",
		LogLevel:           "warn",
		TProxyPort:         7893,
		DNSPort:            1053,
		FwMark:             0x7a,
		RouteTable:         100,
		BypassTailscale:    true,
		Hy2DefaultUpMbps:   50,
		Hy2DefaultDownMbps: 300,
		CNBypassInclude:    []string{"8.134.0.0/16", "8.140.0.0/16"},
		Nodes: []Node{
			{Name: "hy-blank", Outbound: M{"type": "hysteria2", "server": "1.2.3.4", "server_port": 443, "password": "pw", "tls": M{"enabled": true, "server_name": "a.example.com"}}},
			{Name: "hy-custom", Outbound: M{"type": "hysteria2", "server": "1.2.3.5", "server_port": 443, "password": "pw", "up_mbps": 100, "down_mbps": 500, "tls": M{"enabled": true, "server_name": "b.example.com"}}},
			{Name: "snell-v4", Outbound: M{"type": "snell", "server": "1.2.3.6", "server_port": 6160, "psk": "secret-psk-v4", "version": 4, "obfs_mode": "http", "obfs_host": "cdn.example.com"}},
			{Name: "snell-v6", Outbound: M{"type": "snell", "server": "1.2.3.7", "server_port": 6161, "psk": "secret-psk-v6", "version": 6, "mode": "default", "reuse": true}},
		},
		Groups: []Group{
			{Name: "proxy", Type: "select", Members: []string{"hy-blank", "hy-custom", "snell-v4", "snell-v6"}},
			{Name: "fast", Type: "urltest", Members: []string{"hy-blank", "hy-custom"}, URL: "https://cp.cloudflare.com/generate_204", Interval: "3m", Tolerance: 40},
		},
		Devices: []Device{
			{Name: "Xia", IP: "192.168.1.221", MAC: "AA:BB:CC:DD:EE:01", Mode: "global", Group: "fast"},
			{Name: "TV", IP: "192.168.1.222", MAC: "AA:BB:CC:DD:EE:02", Mode: "direct"},
			{Name: "Legacy", IP: "192.168.1.223", Mode: "intl", Group: "fast"},
		},
	}
	c.LAN.Iface = "br-lan"
	c.LAN.CIDR = []string{"192.168.1.0/24"}
	c.ClashAPI.Listen = "127.0.0.1:9090"
	c.ClashAPI.Secret = "secret"
	c.DNS.CN = []string{"223.5.5.5"}
	c.DNS.Foreign = []string{"https://1.1.1.1/dns-query"}
	c.DNS.Detour = "proxy"
	c.RuleSets.Dir = dir
	c.DirectTimeoutS = 15
	c.applyDefaults()
	c.computeEff()
	return c
}

func TestM14GenFeaturesAndSingBoxCheck(t *testing.T) {
	dir := t.TempDir()
	// Provide minimal dummy .srs files referenced by buildSingBox so parseCheckSB passes cleanly.
	for _, fn := range []string{"geosite-cn.srs", "geoip-cn.srs"} {
		os.WriteFile(filepath.Join(dir, fn), []byte{}, 0o644)
	}
	c := m14BaseConfig(dir)
	if err := c.validate(); err != nil {
		t.Fatalf("validate failed: %v", err)
	}
	if !c.dnsStrictNoLeak() || !c.blockIPv6Leak() {
		t.Fatalf("strict_no_leak and block_ipv6_leak must default to true")
	}

	raw, err := genSB(c)
	if err != nil {
		t.Fatalf("genSB failed: %v", err)
	}
	if err := parseCheckSB(raw); err != nil {
		t.Fatalf("parseCheckSB (strict_no_leak=true, snell v4/v6, urltest, mac) failed: %v\n%s", err, string(raw))
	}

	var doc map[string]any
	if err := json.Unmarshal(raw, &doc); err != nil {
		t.Fatalf("unmarshal generated sb: %v", err)
	}
	obs, _ := doc["outbounds"].([]any)
	byTag := map[string]map[string]any{}
	for _, it := range obs {
		if m, ok := it.(map[string]any); ok {
			if tag, _ := m["tag"].(string); tag != "" {
				byTag[tag] = m
			}
		}
	}
	// 1. Hy2 default bandwidth fallback (fills missing, preserves explicit)
	if int(byTag["hy-blank"]["up_mbps"].(float64)) != 50 || int(byTag["hy-blank"]["down_mbps"].(float64)) != 300 {
		t.Fatalf("hy-blank fallback mismatch: %+v", byTag["hy-blank"])
	}
	if int(byTag["hy-custom"]["up_mbps"].(float64)) != 100 || int(byTag["hy-custom"]["down_mbps"].(float64)) != 500 {
		t.Fatalf("hy-custom explicit values overwritten: %+v", byTag["hy-custom"])
	}
	// 2. urltest group
	if byTag["fast"]["type"] != "urltest" || byTag["fast"]["interval"] != "3m" || int(byTag["fast"]["tolerance"].(float64)) != 40 {
		t.Fatalf("urltest outbound mismatch: %+v", byTag["fast"])
	}
	// 3. Snell v4 & v6 present
	if byTag["snell-v4"]["type"] != "snell" || byTag["snell-v6"]["type"] != "snell" {
		t.Fatalf("snell outbounds missing")
	}

	s := string(raw)
	// 4. MAC-pinned device routing + find_neighbor + IP fallback
	if !strings.Contains(s, `"find_neighbor": true`) {
		t.Fatalf("expected route.find_neighbor=true when MAC devices exist")
	}
	if !strings.Contains(s, `"source_mac_address"`) || !strings.Contains(s, `"aa:bb:cc:dd:ee:01"`) || !strings.Contains(s, `"aa:bb:cc:dd:ee:02"`) {
		t.Fatalf("missing source_mac_address rules for MAC-bound devices")
	}
	if !strings.Contains(s, `"192.168.1.223"`) {
		t.Fatalf("missing IP fallback for device without MAC")
	}
	// 5. cn_bypass_include & bypass_tailscale
	if !strings.Contains(s, `"8.134.0.0/16"`) || !strings.Contains(s, `"100.64.0.0/10"`) || !strings.Contains(s, `"ts.net"`) {
		t.Fatalf("missing cn_bypass_include or bypass_tailscale rules")
	}
	// 6. Strict no-DNS-leak default omits evaluate dns-cn
	if strings.Contains(s, `"action": "evaluate"`) {
		t.Fatalf("strict_no_leak=true must not emit evaluate dns-cn rule")
	}

	// 7. Disabling strict_no_leak emits evaluate + match_response and passes parseCheckSB
	off := false
	c.DNS.StrictNoLeak = &off
	raw2, err := genSB(c)
	if err != nil {
		t.Fatalf("genSB (strict_no_leak=false) failed: %v", err)
	}
	if !strings.Contains(string(raw2), `"action": "evaluate"`) || !strings.Contains(string(raw2), `"match_response": true`) {
		t.Fatalf("strict_no_leak=false should emit evaluate + match_response")
	}
	if err := parseCheckSB(raw2); err != nil {
		t.Fatalf("parseCheckSB (strict_no_leak=false) failed: %v", err)
	}

	// 8. nftables checks: forward_v6, direct_mac, nobypass_mac, cn4 include, tailscale UDP ports
	nft := buildNft(c)
	for _, want := range []string{
		"chain forward_v6",
		"ether saddr @guest_mac return",
		"ether saddr @direct_mac return",
		"ip6 daddr 2000::/3 counter reject with icmpv6 type admin-prohibited",
		"set nobypass_mac",
		"aa:bb:cc:dd:ee:01",
		"set direct_mac",
		"aa:bb:cc:dd:ee:02",
		"8.134.0.0/16",
		"41641",
		"9993",
	} {
		if !strings.Contains(nft, want) {
			t.Fatalf("buildNft missing %q:\n%s", want, nft)
		}
	}
	// Disabling block_ipv6_leak or switching to direct mode removes forward_v6
	c.BlockIPv6Leak = &off
	if strings.Contains(buildNft(c), "chain forward_v6") {
		t.Fatalf("block_ipv6_leak=false should omit chain forward_v6")
	}
	on := true
	c.BlockIPv6Leak = &on
	c.Mode = "direct"
	if strings.Contains(buildNft(c), "chain forward_v6") {
		t.Fatalf("direct mode should omit chain forward_v6")
	}

	// 9. diagnoseRuleEx: Tailscale, cn_bypass_include, cn_bypass_exclude > cn_bypass_include, MAC-only match
	c.Mode = "rule"
	c.CNBypassExclude = []string{"8.134.241.0/24"}
	if _, out, _ := diagnoseRuleEx(c, "node.ts.net", nil, "", "", false); out != "direct" {
		t.Fatalf("bypass_tailscale ts.net should route direct, got %s", out)
	}
	if _, out, _ := diagnoseRuleEx(c, "ecs.example.com", []string{"8.134.10.5"}, "", "", false); out != "direct" {
		t.Fatalf("cn_bypass_include 8.134.10.5 should route direct, got %s", out)
	}
	if _, out, _ := diagnoseRuleEx(c, "excl.example.com", []string{"8.134.241.5"}, "", "", false); out != "proxy" {
		t.Fatalf("cn_bypass_exclude sub-prefix must win over cn_bypass_include (consistent with nft), got %s", out)
	}
	if _, out, _ := diagnoseRuleEx(c, "example.com", nil, "", "aa:bb:cc:dd:ee:01", false); out != "fast" {
		t.Fatalf("MAC-pinned global device should route fast even with empty IP, got %s", out)
	}
}

func TestM14SnellImportAndRoundtrip(t *testing.T) {
	yml := `proxies:
  - {name: "SN4", type: snell, server: s4.example.com, port: 6160, psk: psk4, version: 4, obfs-opts: {mode: http, host: cdn.example.com}}
  - {name: "SN5", type: snell, server: s5.example.com, port: 6161, psk: psk5, version: 5}
  - {name: "SN6", type: snell, server: s6.example.com, port: 6162, psk: psk6, version: 6, userkey: uk6, mode: unshaped, reuse: true}
`
	nodes, warns, format, err := parseSubscription([]byte(yml))
	if err != nil || format != "Clash YAML" || len(nodes) != 3 {
		t.Fatalf("parseSubscription snell clash failed: len=%d format=%s warns=%v err=%v", len(nodes), format, warns, err)
	}
	if num(nodes[0].Outbound, "version") != 4 || str(nodes[0].Outbound, "obfs_mode") != "http" || str(nodes[0].Outbound, "obfs_host") != "cdn.example.com" {
		t.Fatalf("snell v4 mismatch: %+v", nodes[0].Outbound)
	}
	if num(nodes[1].Outbound, "version") != 4 {
		t.Fatalf("snell v5 should normalize to version 4, got %+v", nodes[1].Outbound)
	}
	if num(nodes[2].Outbound, "version") != 6 || str(nodes[2].Outbound, "userkey") != "uk6" || str(nodes[2].Outbound, "mode") != "unshaped" || !boolean(nodes[2].Outbound, "reuse") {
		t.Fatalf("snell v6 mismatch: %+v", nodes[2].Outbound)
	}

	// Share-link roundtrip for v4 & v6
	for _, n := range []Node{nodes[0], nodes[2]} {
		link, err := nodeToShareLink(n)
		if err != nil || !strings.HasPrefix(link, "snell://") {
			t.Fatalf("nodeToShareLink(%s) failed: %s %v", n.Name, link, err)
		}
		back, _, _, err := parseSubscription([]byte(link))
		if err != nil || len(back) != 1 {
			t.Fatalf("roundtrip parseSubscription(%s) failed: %v", link, err)
		}
		if str(back[0].Outbound, "psk") != str(n.Outbound, "psk") || num(back[0].Outbound, "version") != num(n.Outbound, "version") {
			t.Fatalf("roundtrip mismatch: want %+v got %+v", n.Outbound, back[0].Outbound)
		}
	}
	// Clash YAML SubShare export must preserve Snell v4 & v6
	clashOut := string(exportNodesClashYAML([]Node{nodes[0], nodes[2]}))
	if !strings.Contains(clashOut, "type: snell") || !strings.Contains(clashOut, "psk: psk4") || !strings.Contains(clashOut, "psk: psk6") || !strings.Contains(clashOut, "mode: unshaped") {
		t.Fatalf("exportNodesClashYAML missing snell fields:\n%s", clashOut)
	}
	// Sanitized diagnostics must redact snell:// links and psk/enc_key secrets
	redacted := sanitizeDiagText("err snell://my-psk@1.2.3.4:6160#s1 psk=abc123 enc_key=secretpass")
	if strings.Contains(redacted, "my-psk") || strings.Contains(redacted, "abc123") || strings.Contains(redacted, "secretpass") {
		t.Fatalf("sanitizeDiagText leaked snell/psk/enc_key: %s", redacted)
	}
}

func TestM14RuleHitsAndDevProxyAndHist7(t *testing.T) {
	dir := t.TempDir()
	sock := filepath.Join(dir, rdnsSock)
	tb := newRdnsTable(64)
	l, err := net.Listen("unix", sock)
	if err != nil {
		t.Fatalf("listen unix: %v", err)
	}
	defer l.Close()
	go tb.serve(l)

	// Record rule hits (including >3 domain truncation format from sing-box DomainItem)
	tb.noteRuleHit("domain_suffix=[a.com b.com c.com...] => route(proxy)")
	tb.noteRuleHit("domain_suffix=[a.com b.com c.com...] => route(proxy)")
	tb.noteRuleHit("ip_cidr=[8.134.0.0/16 8.140.0.0/16] => route(direct)")
	rs := CustomRuleSet{Name: "Meta", URL: "https://example.com/meta.srs", Outbound: "proxy", HasDomain: true}
	rsAd := CustomRuleSet{Name: "AdBlock", URL: "https://example.com/ad.srs", Outbound: "block", HasDomain: true}
	tb.noteRuleHit("rule_set=" + customRSTag(rs) + " => route(proxy)")

	hits := rdnsRuleHits(sock)
	if len(hits) != 3 {
		t.Fatalf("rdnsRuleHits unexpected: %+v", hits)
	}
	cfg := &Config{
		Rules: []Rule{
			{Name: "MultiDom", DomainSuffix: []string{"a.com", "b.com", "c.com", "d.com"}, Outbound: "proxy"},
			{Name: "AliCN", IPCIDR: []string{"8.134.0.0/16", "8.140.0.0/16"}, Outbound: "direct"},
		},
		CustomRuleSets: []CustomRuleSet{rs, rsAd},
	}
	res := computeRuleHits(cfg, hits, 7)
	rc := res["rules"].([]int64)
	rsc := res["rulesets"].(map[string]int64)
	if rc[0] != 2 || rc[1] != 1 {
		t.Fatalf("custom rule hits mismatch: %v", rc)
	}
	if rsc["Meta"] != 1 || rsc["AdBlock"] != 7 {
		t.Fatalf("ruleset hits mismatch: %+v", rsc)
	}

	// Per-device proxy stats via !DEV_PROXY
	tb.addClosedDevProxy("192.168.1.50", 1024, 4096)
	dp := rdnsDevProxy(sock)
	if dp["192.168.1.50"] != [2]int64{1024, 4096} {
		t.Fatalf("rdnsDevProxy mismatch: %+v", dp)
	}

	// Acct 7-day history + proxy clamping
	today := time.Now().In(cst)
	todayStr := today.Format("2006-01-02")
	yestStr := today.AddDate(0, 0, -1).Format("2006-01-02")
	mac := "aa:bb:cc:11:22:33"
	a := &Acct{
		day: acctDay{
			Day:   todayStr,
			Tot:   map[string][2]int64{mac: {1000, 5000}},
			Proxy: map[string][2]int64{mac: {1200, 2000}}, // intentionally > up total to verify clamp
			Hist: []acctHistDay{
				{Day: yestStr, Tot: map[string][2]int64{mac: {500, 1500}}, Proxy: map[string][2]int64{mac: {100, 400}}},
			},
		},
		rate: map[string][2]int64{"192.168.1.50": {10, 20}},
	}
	tot, px, rt, h7 := a.lookupEx(mac, "192.168.1.50")
	if tot != [2]int64{1000, 5000} || px != [2]int64{1000, 2000} || rt != [2]int64{10, 20} {
		t.Fatalf("lookupEx mismatch: tot=%v px=%v rt=%v", tot, px, rt)
	}
	if len(h7) != 7 || h7[6].Total != 6000 || h7[6].Proxy != 3000 || h7[5].Total != 2000 || h7[5].Proxy != 500 {
		t.Fatalf("hist7 mismatch: %+v", h7)
	}
}

func TestM14WebDAVCryptoAndClient(t *testing.T) {
	plain := []byte(`{"enabled":true,"mode":"rule","nodes":[{"name":"hk1"}]}`)
	if _, err := encryptBackup(plain, "123"); err == nil {
		t.Fatalf("short passphrase should fail")
	}
	blob, err := encryptBackup(plain, "my-secret-pass")
	if err != nil {
		t.Fatalf("encryptBackup failed: %v", err)
	}
	if bytes.Contains(blob, []byte("hk1")) {
		t.Fatalf("encrypted blob leaked plaintext")
	}
	dec, err := decryptBackup(blob, "my-secret-pass")
	if err != nil || !bytes.Equal(dec, plain) {
		t.Fatalf("decryptBackup roundtrip failed: err=%v dec=%q", err, string(dec))
	}
	if _, err := decryptBackup(blob, "wrong-pass"); err == nil {
		t.Fatalf("wrong passphrase must fail decryption")
	}
	if _, err := decryptBackup([]byte("not-a-backup"), "my-secret-pass"); err == nil {
		t.Fatalf("invalid magic must fail decryption")
	}

	// Mock WebDAV server (also verifies nested MKCOL parent/child creation)
	var mu sync.Mutex
	var mkcolPaths []string
	store := map[string][]byte{}
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		u, p, ok := r.BasicAuth()
		if !ok || u != "alice" || p != "app-pass" {
			w.WriteHeader(http.StatusUnauthorized)
			return
		}
		mu.Lock()
		defer mu.Unlock()
		switch r.Method {
		case "MKCOL":
			mkcolPaths = append(mkcolPaths, r.URL.Path)
			w.WriteHeader(http.StatusCreated)
		case "PUT":
			b, _ := io.ReadAll(r.Body)
			store[path.Base(r.URL.Path)] = b
			w.WriteHeader(http.StatusCreated)
		case "GET":
			b, exists := store[path.Base(r.URL.Path)]
			if !exists {
				w.WriteHeader(http.StatusNotFound)
				return
			}
			w.WriteHeader(http.StatusOK)
			w.Write(b)
		case "DELETE":
			delete(store, path.Base(r.URL.Path))
			w.WriteHeader(http.StatusNoContent)
		case "PROPFIND":
			var names []string
			for k := range store {
				names = append(names, k)
			}
			sort.Strings(names)
			var xml strings.Builder
			xml.WriteString(`<?xml version="1.0" encoding="utf-8"?><d:multistatus xmlns:d="DAV:">`)
			xml.WriteString(`<d:response><d:href>/dav/tinylane-backup/</d:href></d:response>`)
			for _, nm := range names {
				fmt.Fprintf(&xml, `<d:response><d:href>/dav/tinylane-backup/%s</d:href><d:propstat><d:prop><d:getcontentlength>%d</d:getcontentlength><d:getlastmodified>Fri, 26 Dec 2026 04:15:00 GMT</d:getlastmodified></d:prop></d:propstat></d:response>`, nm, len(store[nm]))
			}
			xml.WriteString(`</d:multistatus>`)
			w.WriteHeader(http.StatusMultiStatus)
			w.Write([]byte(xml.String()))
		default:
			w.WriteHeader(http.StatusMethodNotAllowed)
		}
	}))
	defer srv.Close()

	cfg := WebDAVConf{URL: srv.URL + "/dav", Username: "alice", Password: "app-pass", Dir: "backups/tinylane", Keep: 2}
	// Pre-seed two older backups so upload triggers auto-prune to Keep=2
	store["tinylane-20260101-000001.tlbak"] = []byte("old1")
	store["tinylane-20260102-000001.tlbak"] = []byte("old2")

	ctx := context.Background()
	it, err := webdavUpload(ctx, cfg, "backup-key-99", plain)
	if err != nil {
		t.Fatalf("webdavUpload failed: %v", err)
	}
	if len(mkcolPaths) < 2 || mkcolPaths[0] != "/dav/backups/" || mkcolPaths[1] != "/dav/backups/tinylane/" {
		t.Fatalf("nested MKCOL order unexpected: %v", mkcolPaths)
	}
	items, err := webdavList(ctx, cfg)
	if err != nil {
		t.Fatalf("webdavList failed: %v", err)
	}
	if len(items) != 2 || items[0].Name != it.Name {
		t.Fatalf("expected 2 backups after prune with newest first, got: %+v", items)
	}
	dl, err := webdavDownload(ctx, cfg, it.Name)
	if err != nil {
		t.Fatalf("webdavDownload failed: %v", err)
	}
	gotPlain, err := decryptBackup(dl, "backup-key-99")
	if err != nil || !bytes.Equal(gotPlain, plain) {
		t.Fatalf("downloaded backup decrypt failed: err=%v got=%q", err, string(gotPlain))
	}
}
