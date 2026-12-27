package main

// M13 进阶家庭网关与运维能力（零常驻内存增量）：
//   1. 按设备临时暂停上网 / 每日定时断网（家长控制与专注模式，复用 nft black_mac）
//   2. 局域网设备一键唤醒（Wake-on-LAN / UDP Magic Packet）
//   3. 配置时光机（自动快照最多 10 份 + 差异摘要 + 一键校验回滚）
//   4. 路由器聚合订阅下发（/sub/<token>?format=base64|clash|singbox，严格走 LAN 监听）
//   5. 上游 DNS 实时测速对比（UDP / DoH / DoT / DoQ / DoH3）
//   6. 一键生成本地自动脱敏诊断报告（绝不自动上传）

import (
	"bytes"
	"context"
	"crypto/sha256"
	"crypto/subtle"
	"crypto/tls"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/netip"
	"net/url"
	"os"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"

	"gopkg.in/yaml.v3"
)

// ---------------- 1. 按设备定时断网 / 专注模式 ----------------

func parseHHMM(s string) (int, bool) {
	hStr, mStr, ok := strings.Cut(strings.TrimSpace(s), ":")
	if !ok || len(hStr) == 0 || len(hStr) > 2 || len(mStr) != 2 {
		return 0, false
	}
	h, e1 := strconv.Atoi(hStr)
	m, e2 := strconv.Atoi(mStr)
	if e1 != nil || e2 != nil || h < 0 || h > 23 || m < 0 || m > 59 {
		return 0, false
	}
	return h*60 + m, true
}

func validHHMM(s string) bool {
	_, ok := parseHHMM(s)
	return ok
}

func matchScheduleDay(days string, wd time.Weekday) bool {
	d := strings.ToLower(strings.TrimSpace(days))
	switch d {
	case "", "all":
		return true
	case "weekday":
		return wd >= time.Monday && wd <= time.Friday
	case "weekend":
		return wd == time.Saturday || wd == time.Sunday
	}
	w := int(wd)
	for _, tok := range strings.Split(d, ",") {
		n, err := strconv.Atoi(strings.TrimSpace(tok))
		if err != nil {
			continue
		}
		if n == 7 {
			n = 0
		}
		if n == w {
			return true
		}
	}
	return false
}

// inScheduleWindow：判断当前时间是否命中该设备的定时断网窗口（完整支持跨午夜，如 22:30–07:00）。
func inScheduleWindow(sc DevSchedule, now time.Time) bool {
	if !sc.Enabled {
		return false
	}
	st, ok1 := parseHHMM(sc.Start)
	ed, ok2 := parseHHMM(sc.End)
	if !ok1 || !ok2 || st == ed {
		return false
	}
	cur := now.Hour()*60 + now.Minute()
	if st < ed {
		return cur >= st && cur < ed && matchScheduleDay(sc.Days, now.Weekday())
	}
	// 跨午夜：22:30–07:00；前半夜看今天星期，后半夜看昨天星期
	if cur >= st {
		return matchScheduleDay(sc.Days, now.Weekday())
	}
	if cur < ed {
		return matchScheduleDay(sc.Days, now.AddDate(0, 0, -1).Weekday())
	}
	return false
}

func scheduleStatus(sc DevSchedule, now time.Time) (active bool, reason string, pauseLeftMin int) {
	if sc.PauseUntil > now.Unix() {
		rem := int((sc.PauseUntil - now.Unix() + 59) / 60)
		if rem < 1 {
			rem = 1
		}
		return true, "paused", rem
	}
	if inScheduleWindow(sc, now) {
		return true, "scheduled", 0
	}
	return false, "", 0
}

// effectiveBlackMACs：合并永久拉黑 MAC 与当前生效的暂停/定时断网 MAC，供 nft black_mac 集合使用。
func effectiveBlackMACs(c *Config, now time.Time) []string {
	if c == nil {
		return nil
	}
	seen := map[string]bool{}
	var out []string
	add := func(m string) {
		m = strings.ToLower(strings.TrimSpace(m))
		if isMAC(m) && !seen[m] {
			seen[m] = true
			out = append(out, m)
		}
	}
	for _, m := range c.Blacklist.MACs {
		add(m)
	}
	for _, sc := range c.Schedules {
		if active, _, _ := scheduleStatus(sc, now); active {
			add(sc.MAC)
		}
	}
	sort.Strings(out)
	return out
}

// scheduleLoop：每 30 秒检查一次定时断网 / 临时暂停状态变化，仅在 nft 规则实际变化时热刷 nftables（不重启内核）。
func (d *Daemon) scheduleLoop() {
	tk := time.NewTicker(30 * time.Second)
	defer tk.Stop()
	for {
		select {
		case <-d.ctx.Done():
			return
		case <-tk.C:
			c := d.conf()
			if c == nil || len(c.Schedules) == 0 || !c.Enabled || d.fallback.Load() {
				continue
			}
			d.mu.Lock()
			c = d.conf()
			if c != nil && len(c.Schedules) > 0 && c.Enabled && !d.fallback.Load() {
				nftText := []byte(buildNft(c))
				oldNft, _ := os.ReadFile(d.nftPath())
				if !bytes.Equal(nftText, oldNft) {
					if err := writeFileAtomic(d.nftPath(), nftText, 0o600); err == nil {
						if err := d.runScript("up"); err != nil {
							writeFileAtomic(d.nftPath(), oldNft, 0o600)
							d.runScript("up")
							d.events.add("error", "定时断网刷新防火墙失败："+err.Error())
						} else {
							d.events.add("device", "设备专注/定时断网策略状态已切换")
						}
					}
				}
			}
			d.mu.Unlock()
		}
	}
}

// ---------------- 2. 局域网设备一键唤醒（Wake-on-LAN） ----------------

func buildWOLPacket(mac string) ([]byte, error) {
	hw, err := net.ParseMAC(strings.TrimSpace(mac))
	if err != nil || len(hw) != 6 {
		return nil, fmt.Errorf("MAC 地址无效：%q", mac)
	}
	pkt := make([]byte, 102)
	for i := 0; i < 6; i++ {
		pkt[i] = 0xff
	}
	for i := 0; i < 16; i++ {
		copy(pkt[6+i*6:], hw)
	}
	return pkt, nil
}

func lanBroadcastIP(c *Config) string {
	if c != nil {
		if ifc, err := net.InterfaceByName(c.LAN.Iface); err == nil {
			addrs, _ := ifc.Addrs()
			for _, a := range addrs {
				if ipn, ok := a.(*net.IPNet); ok {
					if v4 := ipn.IP.To4(); v4 != nil && len(ipn.Mask) == 4 {
						bc := make(net.IP, 4)
						for i := 0; i < 4; i++ {
							bc[i] = v4[i] | ^ipn.Mask[i]
						}
						return bc.String()
					}
				}
			}
		}
		for _, raw := range c.LAN.CIDR {
			if p, err := parsePrefix(raw); err == nil && p.Addr().Is4() {
				b := p.Masked().Addr().As4()
				hostBits := 32 - p.Bits()
				var u uint32 = uint32(b[0])<<24 | uint32(b[1])<<16 | uint32(b[2])<<8 | uint32(b[3])
				if hostBits > 0 && hostBits < 32 {
					u |= (uint32(1) << hostBits) - 1
				}
				return net.IPv4(byte(u>>24), byte(u>>16), byte(u>>8), byte(u)).String()
			}
		}
	}
	return "255.255.255.255"
}

func sendWOL(c *Config, mac string) error {
	pkt, err := buildWOLPacket(mac)
	if err != nil {
		return err
	}
	targets := uniq([]string{lanBroadcastIP(c), "255.255.255.255"})
	var lastErr error
	sent := 0
	for _, ip := range targets {
		conn, err := net.DialTimeout("udp4", net.JoinHostPort(ip, "9"), 2*time.Second)
		if err != nil {
			lastErr = err
			continue
		}
		_, err = conn.Write(pkt)
		conn.Close()
		if err != nil {
			lastErr = err
			continue
		}
		sent++
	}
	if sent == 0 && lastErr != nil {
		return fmt.Errorf("发送唤醒包失败：%v", lastErr)
	}
	return nil
}

// ---------------- 3. 配置时光机（自动快照 + 差异摘要 + 回滚） ----------------

const maxConfigSnaps = 10

type cfgSnapMeta struct {
	ID       string `json:"id"`
	TS       int64  `json:"ts"`
	Desc     string `json:"desc"`
	Hash     string `json:"hash"`
	Nodes    int    `json:"nodes"`
	Groups   int    `json:"groups"`
	Rules    int    `json:"rules"`
	RuleSets int    `json:"rule_sets"`
}

var (
	snapMu    sync.Mutex
	reSnapID  = regexp.MustCompile(`^[0-9A-Za-z_-]{4,48}$`)
)

func snapDir(cfgPath string) string {
	return filepath.Join(filepath.Dir(cfgPath), "snapshots")
}

func summarizeRawConfig(raw []byte) (nodes, groups, rules, rsets int, hash string) {
	sum := sha256.Sum256(raw)
	hash = hex.EncodeToString(sum[:6])
	var c struct {
		Nodes          []any `json:"nodes"`
		Groups         []any `json:"groups"`
		Rules          []any `json:"rules"`
		CustomRuleSets []any `json:"rule_sets"`
	}
	if json.Unmarshal(raw, &c) == nil {
		return len(c.Nodes), len(c.Groups), len(c.Rules), len(c.CustomRuleSets), hash
	}
	return 0, 0, 0, 0, hash
}

func (d *Daemon) saveSnapshot(raw []byte, desc string) {
	if d == nil || d.cfgPath == "" || len(raw) < 10 {
		return
	}
	snapMu.Lock()
	defer snapMu.Unlock()
	dir := snapDir(d.cfgPath)
	if err := os.MkdirAll(dir, 0o700); err != nil {
		return
	}
	idxPath := filepath.Join(dir, "index.json")
	var list []cfgSnapMeta
	if b, err := os.ReadFile(idxPath); err == nil {
		json.Unmarshal(b, &list)
	}
	nodes, groups, rules, rsets, h := summarizeRawConfig(raw)
	if len(list) > 0 && list[0].Hash == h {
		return // 内容完全相同不重复留档
	}
	now := time.Now()
	id := fmt.Sprintf("s%d-%s", now.Unix(), h[:6])
	if desc == "" {
		desc = "配置变更前自动备份"
	}
	if err := writeFileAtomic(filepath.Join(dir, id+".json"), raw, 0o600); err != nil {
		return
	}
	meta := cfgSnapMeta{ID: id, TS: now.Unix(), Desc: desc, Hash: h, Nodes: nodes, Groups: groups, Rules: rules, RuleSets: rsets}
	list = append([]cfgSnapMeta{meta}, list...)
	if len(list) > maxConfigSnaps {
		for _, old := range list[maxConfigSnaps:] {
			os.Remove(filepath.Join(dir, old.ID+".json"))
		}
		list = list[:maxConfigSnaps]
	}
	writeFileAtomic(idxPath, marshal(list), 0o600)
}

func diffSnapSummary(snapRaw, curRaw []byte) []string {
	var a, b map[string]any
	if json.Unmarshal(snapRaw, &a) != nil || json.Unmarshal(curRaw, &b) != nil {
		return nil
	}
	var out []string
	cnt := func(m map[string]any, k string) int {
		if xs, ok := m[k].([]any); ok {
			return len(xs)
		}
		return 0
	}
	eq := func(k string) bool {
		ba, _ := json.Marshal(a[k])
		bb, _ := json.Marshal(b[k])
		return bytes.Equal(ba, bb)
	}
	for _, spec := range [][2]string{{"nodes", "节点"}, {"groups", "策略组"}, {"rules", "规则"}, {"rule_sets", "规则集"}, {"subscriptions", "订阅"}} {
		if !eq(spec[0]) {
			d := cnt(a, spec[0]) - cnt(b, spec[0])
			if d > 0 {
				out = append(out, fmt.Sprintf("%s +%d", spec[1], d))
			} else if d < 0 {
				out = append(out, fmt.Sprintf("%s %d", spec[1], d))
			} else {
				out = append(out, spec[1]+"有改动")
			}
		}
	}
	if !eq("dns") {
		out = append(out, "DNS 设置")
	}
	for _, k := range []string{"kernel_cn_bypass", "cn_bypass_exclude", "cn_bypass_include", "bypass_tailscale", "block_ipv6_leak", "hy2_default_up_mbps", "hy2_default_down_mbps", "lan_proxy", "block_quic", "bypass_bt", "block_dot", "sqm"} {
		if !eq(k) {
			out = append(out, "网络优化")
			break
		}
	}
	if len(out) == 0 && !bytes.Equal(snapRaw, curRaw) {
		out = append(out, "其他配置项")
	}
	return out
}

func (d *Daemon) listSnapshots() []map[string]any {
	snapMu.Lock()
	defer snapMu.Unlock()
	dir := snapDir(d.cfgPath)
	b, err := os.ReadFile(filepath.Join(dir, "index.json"))
	if err != nil {
		return []map[string]any{}
	}
	var list []cfgSnapMeta
	if json.Unmarshal(b, &list) != nil {
		return []map[string]any{}
	}
	curRaw, _ := os.ReadFile(d.cfgPath)
	out := make([]map[string]any, 0, len(list))
	for _, s := range list {
		sb, err := os.ReadFile(filepath.Join(dir, s.ID+".json"))
		if err != nil {
			continue
		}
		diff := diffSnapSummary(sb, curRaw)
		if diff == nil {
			diff = []string{}
		}
		out = append(out, map[string]any{
			"id": s.ID, "ts": s.TS, "desc": s.Desc,
			"nodes": s.Nodes, "groups": s.Groups, "rules": s.Rules, "rule_sets": s.RuleSets,
			"diff": diff, "same": len(diff) == 0,
		})
	}
	return out
}

func (d *Daemon) restoreSnapshot(id string) error {
	if !reSnapID.MatchString(id) {
		return fmt.Errorf("快照 ID 无效")
	}
	snapMu.Lock()
	raw, err := os.ReadFile(filepath.Join(snapDir(d.cfgPath), id+".json"))
	snapMu.Unlock()
	if err != nil {
		return fmt.Errorf("未找到该历史快照")
	}
	var target map[string]any
	if err := json.Unmarshal(raw, &target); err != nil {
		return fmt.Errorf("快照文件损坏：%v", err)
	}
	return d.applyEdit(applyOpts{desc: "已从历史快照恢复配置（" + id + "）"}, func(m map[string]any) error {
		for k := range m {
			delete(m, k)
		}
		for k, v := range target {
			m[k] = v
		}
		return nil
	})
}

// ---------------- 4. 路由器聚合订阅下发（Base64 / Clash YAML / sing-box JSON） ----------------

func subShareNodes(c *Config) []Node {
	if c == nil {
		return nil
	}
	if c.SubShare.Group == "" {
		return append([]Node{}, c.Nodes...)
	}
	byName := nodeMap(c)
	seen := map[string]bool{}
	var out []Node
	var collect func(tag string, depth int)
	collect = func(tag string, depth int) {
		if depth > 4 || seen[tag] {
			return
		}
		if nd, ok := byName[tag]; ok {
			seen[tag] = true
			out = append(out, nd)
			return
		}
		for _, g := range c.Groups {
			if g.Name == tag {
				seen[tag] = true
				mems := c.eff[g.Name]
				if len(mems) == 0 {
					mems = g.Members
				}
				for _, m := range mems {
					collect(m, depth+1)
				}
				return
			}
		}
	}
	collect(c.SubShare.Group, 0)
	return out
}

func exportNodesBase64(nodes []Node) string {
	var links []string
	for _, n := range nodes {
		if l, err := nodeToShareLink(n); err == nil && l != "" {
			links = append(links, l)
		}
	}
	return base64.StdEncoding.EncodeToString([]byte(strings.Join(links, "\n")))
}

func sbNodeToClashProxy(n Node) map[string]any {
	ob := n.Outbound
	if ob == nil {
		return nil
	}
	typ := strings.ToLower(str(ob, "type"))
	if typ == "wireguard" {
		peers, _ := ob["peers"].([]any)
		if len(peers) == 0 {
			return nil
		}
		peer, _ := peers[0].(map[string]any)
		if peer == nil {
			return nil
		}
		m := map[string]any{
			"name":        n.Name,
			"type":        "wireguard",
			"server":      str(peer, "address"),
			"port":        num(peer, "port"),
			"private-key": str(ob, "private_key"),
			"public-key":  str(peer, "public_key"),
			"udp":         true,
		}
		for _, a := range strList(ob["address"]) {
			ip := strings.SplitN(a, "/", 2)[0]
			if strings.Contains(ip, ":") {
				m["ipv6"] = ip
			} else if ip != "" {
				m["ip"] = ip
			}
		}
		if psk := str(peer, "pre_shared_key"); psk != "" {
			m["pre-shared-key"] = psk
		}
		if res := parseWGReserved(peer["reserved"]); len(res) == 3 {
			m["reserved"] = res
		}
		if mtu := num(ob, "mtu"); mtu > 0 {
			m["mtu"] = mtu
		}
		if dt := n.Detour(); dt != "" {
			m["dialer-proxy"] = dt
		}
		return m
	}
	srv, port := str(ob, "server"), num(ob, "server_port")
	if srv == "" || port <= 0 {
		return nil
	}
	m := map[string]any{"name": n.Name, "server": srv, "port": port, "udp": true}
	addTLS := func() {
		tm, _ := ob["tls"].(map[string]any)
		if tm == nil || !boolean(tm, "enabled") {
			return
		}
		m["tls"] = true
		if sni := str(tm, "server_name"); sni != "" {
			m["servername"] = sni
			m["sni"] = sni
		}
		if boolean(tm, "insecure") {
			m["skip-cert-verify"] = true
		}
		if alpn := strList(tm["alpn"]); len(alpn) > 0 {
			m["alpn"] = alpn
		}
		if um, _ := tm["utls"].(map[string]any); um != nil && boolean(um, "enabled") {
			if fp := str(um, "fingerprint"); fp != "" {
				m["client-fingerprint"] = fp
			}
		}
		if rm, _ := tm["reality"].(map[string]any); rm != nil && boolean(rm, "enabled") {
			m["reality-opts"] = map[string]any{
				"public-key": str(rm, "public_key"),
				"short-id":   str(rm, "short_id"),
			}
		}
	}
	addTransport := func() {
		tr, _ := ob["transport"].(map[string]any)
		if tr == nil {
			return
		}
		tt := str(tr, "type")
		switch tt {
		case "ws":
			m["network"] = "ws"
			wo := map[string]any{"path": firstNonEmpty(str(tr, "path"), "/")}
			if hdr, _ := tr["headers"].(map[string]any); len(hdr) > 0 {
				wo["headers"] = hdr
			}
			m["ws-opts"] = wo
		case "grpc":
			m["network"] = "grpc"
			m["grpc-opts"] = map[string]any{"grpc-service-name": str(tr, "service_name")}
		case "http", "httpupgrade":
			m["network"] = tt
			ho := map[string]any{}
			if pa := str(tr, "path"); pa != "" {
				ho["path"] = pa
			}
			if hs := strList(tr["host"]); len(hs) > 0 {
				ho["host"] = hs[0]
			}
			if tt == "httpupgrade" {
				m["http-upgrade-opts"] = ho
			} else {
				m["h2-opts"] = ho
			}
		}
	}
	switch typ {
	case "hysteria2":
		m["type"] = "hysteria2"
		m["password"] = str(ob, "password")
		addTLS()
		delete(m, "tls")
		delete(m, "servername")
		if om, _ := ob["obfs"].(map[string]any); om != nil && str(om, "type") != "" {
			m["obfs"] = str(om, "type")
			m["obfs-password"] = str(om, "password")
		}
		if sp := strList(ob["server_ports"]); len(sp) > 0 {
			var mp []string
			for _, x := range sp {
				if a, b, ok := strings.Cut(x, ":"); ok && a == b {
					mp = append(mp, a)
				} else {
					mp = append(mp, strings.ReplaceAll(x, ":", "-"))
				}
			}
			m["ports"] = strings.Join(mp, ",")
		}
		if hi := str(ob, "hop_interval"); hi != "" {
			m["hop-interval"] = hi
		}
	case "vless":
		m["type"] = "vless"
		m["uuid"] = str(ob, "uuid")
		if f := str(ob, "flow"); f != "" {
			m["flow"] = f
		}
		addTLS()
		addTransport()
	case "vmess":
		m["type"] = "vmess"
		m["uuid"] = str(ob, "uuid")
		m["alterId"] = num(ob, "alter_id")
		m["cipher"] = firstNonEmpty(str(ob, "security"), "auto")
		addTLS()
		addTransport()
	case "trojan":
		m["type"] = "trojan"
		m["password"] = str(ob, "password")
		addTLS()
		delete(m, "tls")
		addTransport()
	case "shadowsocks":
		m["type"] = "ss"
		m["cipher"] = str(ob, "method")
		m["password"] = str(ob, "password")
	case "tuic":
		m["type"] = "tuic"
		m["uuid"] = str(ob, "uuid")
		m["password"] = str(ob, "password")
		if cc := str(ob, "congestion_control"); cc != "" {
			m["congestion-controller"] = cc
		}
		if um := str(ob, "udp_relay_mode"); um != "" {
			m["udp-relay-mode"] = um
		}
		addTLS()
		delete(m, "tls")
	case "anytls":
		m["type"] = "anytls"
		m["password"] = str(ob, "password")
		addTLS()
		delete(m, "tls")
	case "snell":
		m["type"] = "snell"
		m["psk"] = str(ob, "psk")
		ver := num(ob, "version")
		if ver == 0 {
			ver = 4
		}
		m["version"] = ver
		if uk := str(ob, "userkey"); uk != "" {
			m["userkey"] = uk
		}
		if boolean(ob, "reuse") {
			m["reuse"] = true
		}
		if ver == 4 {
			if om := str(ob, "obfs_mode"); om != "" && om != "none" {
				oo := map[string]any{"mode": om}
				if oh := str(ob, "obfs_host"); oh != "" {
					oo["host"] = oh
				}
				m["obfs-opts"] = oo
			}
		} else if md := str(ob, "mode"); md != "" {
			m["mode"] = md
		}
	case "socks":
		m["type"] = "socks5"
		if u := str(ob, "username"); u != "" {
			m["username"] = u
		}
		if pw := str(ob, "password"); pw != "" {
			m["password"] = pw
		}
	case "http":
		m["type"] = "http"
		if u := str(ob, "username"); u != "" {
			m["username"] = u
		}
		if pw := str(ob, "password"); pw != "" {
			m["password"] = pw
		}
		addTLS()
	default:
		return nil
	}
	if dt := n.Detour(); dt != "" {
		m["dialer-proxy"] = dt
	}
	return m
}

func exportNodesClashYAML(nodes []Node) []byte {
	var proxies []map[string]any
	var names []string
	for _, n := range nodes {
		if p := sbNodeToClashProxy(n); p != nil {
			proxies = append(proxies, p)
			names = append(names, n.Name)
		}
	}
	if len(names) == 0 {
		names = []string{"DIRECT"}
	}
	doc := map[string]any{
		"proxies": proxies,
		"proxy-groups": []map[string]any{
			{"name": "TinyLane", "type": "select", "proxies": names},
		},
		"rules": []string{"MATCH,TinyLane"},
	}
	out, _ := yaml.Marshal(doc)
	return out
}

func exportNodesSingBoxJSON(nodes []Node) []byte {
	var outbounds, endpoints []any
	var tags []string
	for _, n := range nodes {
		if n.Outbound == nil {
			continue
		}
		ob := M{}
		for k, v := range n.Outbound {
			ob[k] = v
		}
		ob["tag"] = n.Name
		tags = append(tags, n.Name)
		if n.Type() == "wireguard" {
			if n.Detour() != "" {
				delete(ob, "listen_port")
			}
			endpoints = append(endpoints, ob)
		} else {
			outbounds = append(outbounds, ob)
		}
	}
	if len(tags) > 0 {
		outbounds = append([]any{M{"type": "selector", "tag": "TinyLane", "outbounds": tags, "default": tags[0]}}, outbounds...)
	}
	outbounds = append(outbounds, M{"type": "direct", "tag": "direct"})
	doc := M{"outbounds": outbounds}
	if len(endpoints) > 0 {
		doc["endpoints"] = endpoints
	}
	return marshal(doc)
}

func (p *Panel) serveSubShare(w http.ResponseWriter, r *http.Request) {
	secHeaders(w)
	c := p.d.conf()
	if c == nil || !c.SubShare.Enabled || len(c.SubShare.Token) < 16 {
		http.NotFound(w, r)
		return
	}
	tok := strings.TrimPrefix(r.URL.Path, "/sub/")
	if i := strings.IndexByte(tok, '/'); i >= 0 {
		tok = tok[:i]
	}
	if len(tok) != len(c.SubShare.Token) || subtle.ConstantTimeCompare([]byte(tok), []byte(c.SubShare.Token)) != 1 {
		http.NotFound(w, r)
		return
	}
	nodes := subShareNodes(c)
	format := strings.ToLower(strings.TrimSpace(r.URL.Query().Get("format")))
	if format == "" {
		ua := strings.ToLower(r.Header.Get("User-Agent"))
		switch {
		case strings.Contains(ua, "clash") || strings.Contains(ua, "mihomo") || strings.Contains(ua, "stash"):
			format = "clash"
		case strings.Contains(ua, "sing-box") || strings.Contains(ua, "sfa") || strings.Contains(ua, "sfi"):
			format = "singbox"
		default:
			format = "base64"
		}
	}
	w.Header().Set("Profile-Title", "base64:"+base64.StdEncoding.EncodeToString([]byte("TinyLane")))
	w.Header().Set("Profile-Update-Interval", "24")
	switch format {
	case "clash", "yaml":
		w.Header().Set("Content-Type", "text/yaml; charset=utf-8")
		w.Header().Set("Content-Disposition", `inline; filename="tinylane.yaml"`)
		w.Write(exportNodesClashYAML(nodes))
	case "singbox", "sing-box", "json":
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		w.Header().Set("Content-Disposition", `inline; filename="tinylane-singbox.json"`)
		w.Write(exportNodesSingBoxJSON(nodes))
	default:
		w.Header().Set("Content-Type", "text/plain; charset=utf-8")
		w.Header().Set("Content-Disposition", `inline; filename="tinylane.txt"`)
		w.Write([]byte(exportNodesBase64(nodes)))
	}
}

func subShareView(c *Config, panelHost string) map[string]any {
	if c == nil {
		return map[string]any{"enabled": false}
	}
	base := ""
	if c.SubShare.Enabled && len(c.SubShare.Token) >= 16 {
		h := panelHost
		if h == "" {
			h = lanProxyListenIP(c) + ":9999"
		}
		base = "http://" + h + "/sub/" + c.SubShare.Token
	}
	return map[string]any{
		"enabled":   c.SubShare.Enabled,
		"group":     c.SubShare.Group,
		"has_token": len(c.SubShare.Token) >= 16,
		"base_url":  base,
		"count":     len(subShareNodes(c)),
	}
}

// ---------------- 5. 上游 DNS 实时测速对比（UDP / DoH / DoT / DoQ / DoH3） ----------------

type dnsProbeItem struct {
	Addr  string `json:"addr"`
	Label string `json:"label"`
	Kind  string `json:"kind"` // cn | foreign
	OK    bool   `json:"ok"`
	MS    int64  `json:"ms,omitempty"`
	Err   string `json:"err,omitempty"`
}

// minimalDNSQuery 构造标准查询 www.baidu.com A 记录的最小 DNS 报文（31 字节）。
func minimalDNSQuery() []byte {
	return []byte{
		0x12, 0x34, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
		3, 'w', 'w', 'w', 5, 'b', 'a', 'i', 'd', 'u', 3, 'c', 'o', 'm', 0,
		0x00, 0x01, 0x00, 0x01,
	}
}

func probeSingleDNS(ctx context.Context, addr, label, kind, proxyAddr, directDNS string) dnsProbeItem {
	it := dnsProbeItem{Addr: addr, Label: label, Kind: kind}
	raw := addr
	if !strings.Contains(raw, "://") {
		raw = "udp://" + raw
	}
	u, err := url.Parse(raw)
	if err != nil {
		it.Err = "格式无效"
		return it
	}
	host := u.Hostname()
	port := u.Port()
	t0 := time.Now()
	switch u.Scheme {
	case "udp":
		if port == "" {
			port = "53"
		}
		d := &net.Dialer{Timeout: 2500 * time.Millisecond}
		conn, err := d.DialContext(ctx, "udp4", net.JoinHostPort(host, port))
		if err != nil {
			it.Err = hcShortErr(err)
			return it
		}
		defer conn.Close()
		conn.SetDeadline(time.Now().Add(2500 * time.Millisecond))
		if _, err := conn.Write(minimalDNSQuery()); err != nil {
			it.Err = hcShortErr(err)
			return it
		}
		buf := make([]byte, 512)
		n, err := conn.Read(buf)
		if err != nil || n < 12 {
			it.Err = hcShortErr(err)
			return it
		}
		it.OK, it.MS = true, time.Since(t0).Milliseconds()
	case "tls", "quic":
		if port == "" {
			port = "853"
		}
		target := net.JoinHostPort(host, port)
		// quic:// 在无外部 quic 拨号依赖时实测同主机 853/443 TLS 建连延迟（国内/海外真实链路 RTT）
		if u.Scheme == "quic" {
			target = net.JoinHostPort(host, "443")
		}
		var conn net.Conn
		if kind == "foreign" && proxyAddr != "" {
			hc := &http.Client{Timeout: 3500 * time.Millisecond, Transport: &http.Transport{Proxy: func(*http.Request) (*url.URL, error) { return url.Parse("http://" + proxyAddr) }, DisableKeepAlives: true}}
			req, _ := http.NewRequestWithContext(ctx, "HEAD", "https://"+host+"/", nil)
			resp, err := hc.Do(req)
			if err != nil {
				it.Err = hcShortErr(err)
				return it
			}
			resp.Body.Close()
			it.OK, it.MS = true, time.Since(t0).Milliseconds()
			return it
		}
		d := &net.Dialer{Timeout: 2500 * time.Millisecond}
		if directDNS != "" && net.ParseIP(host) == nil {
			d.Resolver = &net.Resolver{PreferGo: true, Dial: func(ctx context.Context, _, _ string) (net.Conn, error) {
				return (&net.Dialer{Timeout: 2 * time.Second}).DialContext(ctx, "udp", directDNS+":53")
			}}
		}
		conn, err = tls.DialWithDialer(d, "tcp", target, &tls.Config{ServerName: host, MinVersion: tls.VersionTLS12})
		if err != nil {
			it.Err = hcShortErr(err)
			return it
		}
		conn.Close()
		it.OK, it.MS = true, time.Since(t0).Milliseconds()
	case "https", "h3":
		testURL := "https://" + u.Host + u.Path
		if u.Path == "" {
			testURL += "/dns-query"
		}
		testURL += "?dns=" + base64.RawURLEncoding.EncodeToString(minimalDNSQuery())
		var hc *http.Client
		if kind == "foreign" && proxyAddr != "" {
			px, _ := url.Parse("http://" + proxyAddr)
			hc = &http.Client{Timeout: 3500 * time.Millisecond, Transport: &http.Transport{Proxy: http.ProxyURL(px), DisableKeepAlives: true}}
		} else {
			hc = httpClientDirect(firstNonEmpty(directDNS, "223.5.5.5"))
			hc.Timeout = 3500 * time.Millisecond
		}
		req, _ := http.NewRequestWithContext(ctx, "GET", testURL, nil)
		req.Header.Set("Accept", "application/dns-message")
		resp, err := hc.Do(req)
		if err != nil {
			it.Err = hcShortErr(err)
			return it
		}
		io.Copy(io.Discard, io.LimitReader(resp.Body, 4096))
		resp.Body.Close()
		if resp.StatusCode >= 400 && resp.StatusCode != 405 {
			it.Err = fmt.Sprintf("HTTP %d", resp.StatusCode)
			return it
		}
		it.OK, it.MS = true, time.Since(t0).Milliseconds()
	default:
		it.Err = "不支持的协议"
	}
	return it
}

func (d *Daemon) probeDNSUpstreams() map[string]any {
	c := d.conf()
	ctx, cancel := context.WithTimeout(d.baseCtx(), 4500*time.Millisecond)
	defer cancel()
	proxyAddr := ""
	if c.MixedListen != "" {
		proxyAddr = c.MixedListen
	} else if c.LANProxy.Enabled {
		proxyAddr = fmt.Sprintf("%s:%d", lanProxyListenIP(c), c.LANProxy.Port)
	}
	directDNS := "223.5.5.5"
	if len(c.DNS.Fallback) > 0 && net.ParseIP(c.DNS.Fallback[0]) != nil {
		directDNS = c.DNS.Fallback[0]
	}
	specs := []struct{ addr, label, kind string }{
		{"223.5.5.5", "阿里 UDP", "cn"},
		{"119.29.29.29", "腾讯 UDP", "cn"},
		{"https://dns.alidns.com/dns-query", "阿里 DoH", "cn"},
		{"quic://dns.alidns.com", "阿里 DoQ (QUIC)", "cn"},
		{"https://1.1.1.1/dns-query", "Cloudflare DoH", "foreign"},
		{"https://dns.google/dns-query", "Google DoH", "foreign"},
		{"h3://dns.google/dns-query", "Google DoH3", "foreign"},
		{"tls://1.1.1.1", "Cloudflare DoT", "foreign"},
	}
	res := make([]dnsProbeItem, len(specs))
	var wg sync.WaitGroup
	for i, sp := range specs {
		wg.Add(1)
		go func(i int, addr, label, kind string) {
			defer wg.Done()
			res[i] = probeSingleDNS(ctx, addr, label, kind, proxyAddr, directDNS)
		}(i, sp.addr, sp.label, sp.kind)
	}
	wg.Wait()
	var cn, fg []dnsProbeItem
	for _, x := range res {
		if x.Kind == "cn" {
			cn = append(cn, x)
		} else {
			fg = append(fg, x)
		}
	}
	sortDNS := func(xs []dnsProbeItem) {
		sort.SliceStable(xs, func(i, j int) bool {
			if xs[i].OK != xs[j].OK {
				return xs[i].OK
			}
			return xs[i].MS < xs[j].MS
		})
	}
	sortDNS(cn)
	sortDNS(fg)
	return map[string]any{"cn": cn, "foreign": fg}
}

// ---------------- 6. 一键生成本地自动脱敏诊断报告 ----------------

var (
	reDiagLink   = regexp.MustCompile(`(?i)\b(?:vless|vmess|trojan|hy2|hysteria2|ss|shadowsocks|tuic|anytls|snell|wireguard|wg|socks5?|https?)://[^\s"'<>]+`)
	reDiagUUID   = regexp.MustCompile(`(?i)\b[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}\b`)
	reDiagSecret = regexp.MustCompile(`(?i)(token|secret|password|passwd|psk|userkey|enc_key|key|auth|bearer)([=:\s]+)[^\s,;'"&]+`)
	reDiagIPv4   = regexp.MustCompile(`\b(\d{1,3})\.(\d{1,3})\.(\d{1,3})\.(\d{1,3})\b`)
)

func isSafePublicIP(s string) bool {
	switch s {
	case "1.1.1.1", "1.0.0.1", "8.8.8.8", "8.8.4.4", "223.5.5.5", "223.6.6.6", "119.29.29.29", "43.168.0.0":
		return true
	}
	a, err := netip.ParseAddr(s)
	if err != nil || !a.Is4() {
		return true
	}
	return a.IsPrivate() || a.IsLoopback() || a.IsLinkLocalUnicast() || a.IsUnspecified() || a.IsMulticast()
}

func sanitizeDiagText(s string) string {
	s = reDiagLink.ReplaceAllStringFunc(s, func(m string) string {
		u, err := url.Parse(m)
		if err != nil {
			return "[URL-REDACTED]"
		}
		sc := strings.ToLower(u.Scheme)
		if sc != "http" && sc != "https" {
			return "[" + strings.ToUpper(sc) + "-LINK-REDACTED]"
		}
		// HTTP/HTTPS 仅保留协议 + 主机名，路径与查询参数全部打码
		return sc + "://" + u.Hostname() + "/***"
	})
	s = reDiagUUID.ReplaceAllString(s, "[UUID-REDACTED]")
	s = reDiagSecret.ReplaceAllString(s, "$1$2[REDACTED]")
	s = reDiagIPv4.ReplaceAllStringFunc(s, func(m string) string {
		if isSafePublicIP(m) {
			return m
		}
		return "[PUBLIC-IP]"
	})
	return s
}

func buildDiagReport(d *Daemon) string {
	c := d.conf()
	var b strings.Builder
	w := func(f string, a ...any) { fmt.Fprintf(&b, f, a...) }
	now := time.Now().In(cst)
	w("# TinyLane 脱敏诊断报告\n\n")
	w("- 生成时间：%s\n", now.Format("2006-01-02 15:04:05 CST"))
	w("- TinyLane 版本：`v%s`（%s/%s）\n", tlVersion, runtime.GOOS, runtime.GOARCH)
	w("- 运行状态：enabled=%v · mode=%s · core_up=%v · fallback=%v · restarts=%d\n",
		c.Enabled, c.Mode, d.coreUp.Load(), d.fallback.Load(), d.coreRestarts.Load())
	w("- 内存概况：可用 %d MB · 内核 RSS %d MB · 守护进程 RSS %d MB · 软上限 %d MB\n",
		memAvailableMB(), procRSS(d.corePid())/(1<<20), procRSS(os.Getpid())/(1<<20), coreMemLimitMB(c))
	w("- 网关特性：核内直连=%v（%d 段，排除 %d 段，追加 %d 段）· IPv6防泄露=%v · DoT防护=%v · 异地组网避让=%v · 屏蔽QUIC=%v · BT防偷跑=%v · 局域网代理=%v(:%d) · 聚合订阅=%v · WebDAV=%v(自动=%v)\n",
		c.KernelCNBypass == nil || *c.KernelCNBypass, len(loadCN4(c.RuleSets.Dir)), len(c.CNBypassExclude), len(c.CNBypassInclude),
		c.blockIPv6Leak(), c.BlockDoT, c.BypassTailscale, c.BlockQUIC, c.BypassBT, c.LANProxy.Enabled, c.LANProxy.Port, c.SubShare.Enabled, c.WebDAV.URL != "", c.WebDAV.AutoDaily)
	w("- DNS 配置：国内=%v · 国外=%v · 严格防泄露=%v · 乐观缓存=%v · 持久化=%v · 缓存上限=%d · Hosts=%d 条\n",
		c.DNS.CN, c.DNS.Foreign, c.dnsStrictNoLeak(), c.dnsOptimistic(), c.dnsStore(), c.DNS.CacheCapacity, len(c.DNS.Hosts))

	// 节点协议统计（不暴露服务器地址与密钥）
	byType := map[string]int{}
	chainCnt := 0
	for _, n := range c.Nodes {
		byType[n.Type()]++
		if n.Detour() != "" {
			chainCnt++
		}
	}
	w("- 节点统计：共 %d 个（链式落地 %d 个）· 协议分布 %v\n", len(c.Nodes), chainCnt, byType)
	w("- 策略组与规则：%d 个组 · %d 条自定义规则 · %d 个远程规则集 · %d 个设备定时策略\n",
		len(c.Groups), len(c.Rules), len(c.CustomRuleSets), len(c.Schedules))

	if len(c.Subs) > 0 {
		w("\n## 订阅状态（链接已脱敏）\n")
		for _, s := range c.Subs {
			w("- %s：节点=%d · 计划=%s · 拉取=%s · 更新=%s",
				s.Name, s.Count, s.Auto, firstNonEmpty(s.FetchMode, "auto"), firstNonEmpty(s.Updated, "从未"))
			if s.LastErr != "" {
				w(" · 错误=%s", sanitizeDiagText(s.LastErr))
			}
			w("\n")
		}
	}

	if len(c.CustomRuleSets) > 0 {
		w("\n## 远程规则集状态\n")
		for _, r := range c.CustomRuleSets {
			w("- %s（%s → %s）：启用=%v · 条数=%d · 更新=%s",
				r.Name, r.Format, r.Outbound, !r.Disabled, r.Count, firstNonEmpty(r.Updated, "未下载"))
			if r.LastErr != "" {
				w(" · 错误=%s", sanitizeDiagText(r.LastErr))
			}
			w("\n")
		}
	}

	if d.events != nil {
		evs := d.events.recent(30)
		if len(evs) > 0 {
			w("\n## 最近事件（已自动脱敏）\n```\n")
			for _, e := range evs {
				w("[%s] (%s) %s\n", time.Unix(e.T, 0).In(cst).Format("01-02 15:04:05"), e.Kind, sanitizeDiagText(e.Msg))
			}
			w("```\n")
		}
	}
	return b.String()
}

// ---------------- 7. M13 API 路由 ----------------

func (p *Panel) routesM13() map[string]handler {
	d := p.d
	return map[string]handler{
		"POST /device/wol": func(r *http.Request, in map[string]json.RawMessage) (any, error) {
			mac := strings.ToLower(strings.TrimSpace(gets(in, "mac")))
			if !isMAC(mac) {
				return nil, fmt.Errorf("需要有效的设备 MAC 地址")
			}
			if err := sendWOL(d.conf(), mac); err != nil {
				return nil, err
			}
			nm := d.conf().DeviceNames[mac]
			if nm == "" {
				nm = mac
			}
			d.events.add("device", fmt.Sprintf("已向 %s 发送网络唤醒魔术包 (WOL)", nm))
			return map[string]any{"ok": true, "mac": mac}, nil
		},
		"POST /device/schedule": func(r *http.Request, in map[string]json.RawMessage) (any, error) {
			mac := strings.ToLower(strings.TrimSpace(gets(in, "mac")))
			if !isMAC(mac) {
				return nil, fmt.Errorf("需要有效的设备 MAC 地址")
			}
			pauseMin := geti(in, "pause_min") // -2 = 不改动 pause；0 = 恢复立即放行；>0 = 暂停 N 分钟
			hasPause := in["pause_min"] != nil
			enabled := getb(in, "enabled")
			start := strings.TrimSpace(gets(in, "start"))
			end := strings.TrimSpace(gets(in, "end"))
			days := strings.TrimSpace(gets(in, "days"))
			if days == "" {
				days = "all"
			}
			if enabled && (!validHHMM(start) || !validHHMM(end) || start == end) {
				return nil, fmt.Errorf("请填写有效的起止时间（HH:MM，且起止不能相同）")
			}
			if (hasPause && pauseMin > 0 || enabled) && strings.EqualFold(arpMAC(clientIP(r)), mac) {
				return nil, fmt.Errorf("不能暂停或定时断网你正在使用的这台设备")
			}
			var pauseUntil int64
			if hasPause && pauseMin > 0 {
				if pauseMin > 1440 {
					pauseMin = 1440
				}
				pauseUntil = time.Now().Add(time.Duration(pauseMin) * time.Minute).Unix()
			}
			nm := strings.TrimSpace(gets(in, "name"))
			if nm == "" {
				nm = d.conf().DeviceNames[mac]
			}
			if nm == "" {
				nm = mac
			}
			desc := fmt.Sprintf("设备 %s 定时/专注策略已更新", nm)
			if hasPause && pauseMin > 0 {
				desc = fmt.Sprintf("设备 %s 已暂停上网 %d 分钟", nm, pauseMin)
			} else if hasPause && pauseMin == 0 && !enabled {
				desc = fmt.Sprintf("设备 %s 已恢复上网并清除定时", nm)
			}
			return nil, d.applyEdit(applyOpts{desc: desc}, func(m map[string]any) error {
				var list []DevSchedule
				if b, err := json.Marshal(m["schedules"]); err == nil {
					json.Unmarshal(b, &list)
				}
				var cur DevSchedule
				var out []DevSchedule
				for _, x := range list {
					if strings.EqualFold(x.MAC, mac) {
						cur = x
					} else {
						out = append(out, x)
					}
				}
				cur.MAC = mac
				cur.Name = nm
				if hasPause {
					cur.PauseUntil = pauseUntil
				}
				if in["enabled"] != nil {
					cur.Enabled = enabled
					cur.Start = start
					cur.End = end
					cur.Days = days
				}
				if cur.Enabled || cur.PauseUntil > time.Now().Unix() {
					out = append(out, cur)
				}
				if len(out) == 0 {
					delete(m, "schedules")
				} else {
					m["schedules"] = out
				}
				return nil
			})
		},
		"GET /snapshots": func(r *http.Request, _ map[string]json.RawMessage) (any, error) {
			return map[string]any{"items": d.listSnapshots()}, nil
		},
		"POST /snapshots/restore": func(r *http.Request, in map[string]json.RawMessage) (any, error) {
			id := strings.TrimSpace(gets(in, "id"))
			if err := d.restoreSnapshot(id); err != nil {
				return nil, err
			}
			return map[string]any{"ok": true, "id": id}, nil
		},
		"POST /subshare/save": func(r *http.Request, in map[string]json.RawMessage) (any, error) {
			en := getb(in, "enabled")
			grp := strings.TrimSpace(gets(in, "group"))
			resetTok := getb(in, "reset_token")
			old := d.conf()
			tok := ""
			if old != nil {
				tok = old.SubShare.Token
			}
			if (en && len(tok) < 16) || resetTok {
				tok = randomSecret()
			}
			if grp != "" && old != nil {
				found := false
				for _, g := range old.Groups {
					if g.Name == grp {
						found = true
						break
					}
				}
				if !found {
					return nil, fmt.Errorf("所选策略组 %q 不存在", grp)
				}
			}
			err := d.applyEdit(applyOpts{metaOnly: true, desc: map[bool]string{true: "聚合订阅下发已更新", false: "聚合订阅下发已关闭"}[en]}, func(m map[string]any) error {
				m["sub_share"] = SubShareConf{Enabled: en, Token: tok, Group: grp}
				return nil
			})
			if err != nil {
				return nil, err
			}
			return subShareView(d.conf(), r.Host), nil
		},
		"POST /dns/probe": func(r *http.Request, _ map[string]json.RawMessage) (any, error) {
			return d.probeDNSUpstreams(), nil
		},
		"GET /diagnostics": func(r *http.Request, _ map[string]json.RawMessage) (any, error) {
			now := time.Now().In(cst)
			return map[string]any{
				"report":       buildDiagReport(d),
				"generated_at": now.Format("2006-01-02 15:04:05"),
				"filename":     "tinylane-diag-" + now.Format("20060102-1504") + ".txt",
			}, nil
		},
	}
}
