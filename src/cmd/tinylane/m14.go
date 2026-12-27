package main

// M14 社区高赞进阶能力（零外部依赖 · 低内存）：
//   1. WebDAV 云端加密配置备份与一键恢复（AES-256-GCM + gzip + 坚果云 / Alist / Nextcloud / 群晖兼容 + 每日 04:15 自动备份）
//   2. 自定义规则与规则集每日命中计数匹配（复用 sing-box trafficcontrol + DNS 广告拦截计数）

import (
	"bytes"
	"compress/gzip"
	"context"
	"crypto/aes"
	"crypto/cipher"
	"crypto/rand"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net/http"
	"net/url"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"time"
)

// ---------------- 1. AES-256-GCM + gzip 备份加解密 ----------------

var webdavMagic = []byte("TLBK1\x00")

const (
	webdavSaltLen  = 16
	webdavNonceLen = 12
	webdavKDFRound = 80000
	webdavMaxFile  = 4 << 20 // 4 MB 上限，防恶意大文件撑爆小内存路由
)

func deriveBackupKey(pass string, salt []byte) []byte {
	h := sha256.New()
	h.Write(salt)
	h.Write([]byte(pass))
	sum := h.Sum(nil)
	for i := 0; i < webdavKDFRound; i++ {
		h.Reset()
		h.Write(sum)
		h.Write(salt)
		sum = h.Sum(sum[:0])
	}
	return sum
}

func encryptBackup(plain []byte, passphrase string) ([]byte, error) {
	passphrase = strings.TrimSpace(passphrase)
	if len(passphrase) < 4 {
		return nil, errors.New("加密口令至少需要 4 个字符")
	}
	var gz bytes.Buffer
	zw, _ := gzip.NewWriterLevel(&gz, gzip.DefaultCompression)
	if _, err := zw.Write(plain); err != nil {
		return nil, err
	}
	if err := zw.Close(); err != nil {
		return nil, err
	}
	salt := make([]byte, webdavSaltLen)
	nonce := make([]byte, webdavNonceLen)
	if _, err := rand.Read(salt); err != nil {
		return nil, err
	}
	if _, err := rand.Read(nonce); err != nil {
		return nil, err
	}
	key := deriveBackupKey(passphrase, salt)
	blk, err := aes.NewCipher(key)
	if err != nil {
		return nil, err
	}
	gcm, err := cipher.NewGCM(blk)
	if err != nil {
		return nil, err
	}
	ct := gcm.Seal(nil, nonce, gz.Bytes(), webdavMagic)
	out := make([]byte, 0, len(webdavMagic)+webdavSaltLen+webdavNonceLen+len(ct))
	out = append(out, webdavMagic...)
	out = append(out, salt...)
	out = append(out, nonce...)
	out = append(out, ct...)
	return out, nil
}

func decryptBackup(blob []byte, passphrase string) ([]byte, error) {
	passphrase = strings.TrimSpace(passphrase)
	if passphrase == "" {
		return nil, errors.New("请输入解密口令")
	}
	hdr := len(webdavMagic) + webdavSaltLen + webdavNonceLen
	if len(blob) <= hdr || !bytes.Equal(blob[:len(webdavMagic)], webdavMagic) {
		return nil, errors.New("备份文件格式无效（不是 TinyLane 加密备份）")
	}
	salt := blob[len(webdavMagic) : len(webdavMagic)+webdavSaltLen]
	nonce := blob[len(webdavMagic)+webdavSaltLen : hdr]
	ct := blob[hdr:]
	key := deriveBackupKey(passphrase, salt)
	blk, err := aes.NewCipher(key)
	if err != nil {
		return nil, err
	}
	gcm, err := cipher.NewGCM(blk)
	if err != nil {
		return nil, err
	}
	gzData, err := gcm.Open(nil, nonce, ct, webdavMagic)
	if err != nil {
		return nil, errors.New("解密失败：口令错误或备份文件已损坏")
	}
	zr, err := gzip.NewReader(bytes.NewReader(gzData))
	if err != nil {
		return nil, errors.New("备份解压失败")
	}
	defer zr.Close()
	plain, err := io.ReadAll(io.LimitReader(zr, webdavMaxFile))
	if err != nil {
		return nil, errors.New("备份解压失败")
	}
	return plain, nil
}

// ---------------- 2. WebDAV 客户端（纯标准库 net/http） ----------------

type webdavItem struct {
	Name     string `json:"name"`
	Size     int64  `json:"size"`
	Modified string `json:"modified,omitempty"`
}

func webdavDirName(dir string) string {
	dir = strings.Trim(strings.TrimSpace(dir), "/")
	if dir == "" {
		return "tinylane-backup"
	}
	return dir
}

func webdavBuildURL(baseURL, dir, file string) (string, error) {
	u, err := url.Parse(strings.TrimSpace(baseURL))
	if err != nil || (u.Scheme != "http" && u.Scheme != "https") || u.Host == "" {
		return "", errors.New("WebDAV 地址须以 http:// 或 https:// 开头")
	}
	segs := []string{}
	for _, s := range strings.Split(strings.Trim(u.Path, "/"), "/") {
		if s != "" {
			segs = append(segs, s)
		}
	}
	for _, s := range strings.Split(strings.Trim(dir, "/"), "/") {
		if s != "" && s != "." && s != ".." {
			segs = append(segs, s)
		}
	}
	if file != "" {
		if strings.ContainsAny(file, "/\\") || file == "." || file == ".." {
			return "", errors.New("备份文件名无效")
		}
		segs = append(segs, file)
	}
	u.Path = "/" + strings.Join(segs, "/")
	if file == "" && !strings.HasSuffix(u.Path, "/") {
		u.Path += "/"
	}
	return u.String(), nil
}

func webdavHTTPClient(timeout time.Duration) *http.Client {
	return &http.Client{
		Timeout:   timeout,
		Transport: &http.Transport{Proxy: nil, ResponseHeaderTimeout: timeout, IdleConnTimeout: 5 * time.Second},
	}
}

func webdavReq(ctx context.Context, cfg WebDAVConf, method, target string, body []byte, hdr map[string]string) (int, []byte, error) {
	var r io.Reader
	if body != nil {
		r = bytes.NewReader(body)
	}
	req, err := http.NewRequestWithContext(ctx, method, target, r)
	if err != nil {
		return 0, nil, err
	}
	req.Header.Set("User-Agent", "TinyLane/"+tlVersion)
	if cfg.Username != "" || cfg.Password != "" {
		req.SetBasicAuth(cfg.Username, cfg.Password)
	}
	for k, v := range hdr {
		req.Header.Set(k, v)
	}
	resp, err := webdavHTTPClient(25 * time.Second).Do(req)
	if err != nil {
		return 0, nil, err
	}
	defer resp.Body.Close()
	b, _ := io.ReadAll(io.LimitReader(resp.Body, webdavMaxFile))
	return resp.StatusCode, b, nil
}

func webdavEnsureDir(ctx context.Context, cfg WebDAVConf) error {
	dir := webdavDirName(cfg.Dir)
	var cur []string
	for _, s := range strings.Split(dir, "/") {
		if s == "" || s == "." || s == ".." {
			continue
		}
		cur = append(cur, s)
		dirURL, err := webdavBuildURL(cfg.URL, strings.Join(cur, "/"), "")
		if err != nil {
			return err
		}
		code, _, err := webdavReq(ctx, cfg, "MKCOL", dirURL, nil, nil)
		if err != nil {
			return fmt.Errorf("连接 WebDAV 失败：%v", err)
		}
		// 201 创建成功，405/301/200/409(部分实现目录已存在时返回) 均视为可用，再由后续 PROPFIND/PUT 最终确认
		if code == 401 || code == 403 {
			return fmt.Errorf("WebDAV 认证失败（HTTP %d），请检查账号与应用密码", code)
		}
		if code >= 500 {
			return fmt.Errorf("WebDAV 服务器异常（HTTP %d）", code)
		}
	}
	return nil
}

var (
	reDavResp = regexp.MustCompile(`(?is)<(?:[a-z0-9_-]+:)?response\b[^>]*>(.*?)</(?:[a-z0-9_-]+:)?response>`)
	reDavHref = regexp.MustCompile(`(?is)<(?:[a-z0-9_-]+:)?href\b[^>]*>(.*?)</(?:[a-z0-9_-]+:)?href>`)
	reDavLen  = regexp.MustCompile(`(?is)<(?:[a-z0-9_-]+:)?getcontentlength\b[^>]*>\s*(\d+)\s*</(?:[a-z0-9_-]+:)?getcontentlength>`)
	reDavMod  = regexp.MustCompile(`(?is)<(?:[a-z0-9_-]+:)?getlastmodified\b[^>]*>(.*?)</(?:[a-z0-9_-]+:)?getlastmodified>`)
)

func parseWebDAVListXML(body []byte) []webdavItem {
	matches := reDavResp.FindAllSubmatch(body, -1)
	seen := map[string]bool{}
	var out []webdavItem
	for _, m := range matches {
		seg := string(m[1])
		hm := reDavHref.FindStringSubmatch(seg)
		if hm == nil {
			continue
		}
		href := strings.TrimSpace(hm[1])
		if strings.HasSuffix(href, "/") {
			continue
		}
		if u, err := url.Parse(href); err == nil && u.Path != "" {
			href = u.Path
		}
		name := path.Base(href)
		if un, err := url.PathUnescape(name); err == nil {
			name = un
		}
		if !strings.HasSuffix(name, ".tlbak") || seen[name] || strings.ContainsAny(name, "/\\") {
			continue
		}
		seen[name] = true
		it := webdavItem{Name: name}
		if lm := reDavLen.FindStringSubmatch(seg); lm != nil {
			it.Size, _ = strconv.ParseInt(lm[1], 10, 64)
		}
		if mm := reDavMod.FindStringSubmatch(seg); mm != nil {
			it.Modified = strings.TrimSpace(mm[1])
		}
		out = append(out, it)
	}
	sort.Slice(out, func(i, j int) bool { return out[i].Name > out[j].Name })
	return out
}

func webdavList(ctx context.Context, cfg WebDAVConf) ([]webdavItem, error) {
	dirURL, err := webdavBuildURL(cfg.URL, webdavDirName(cfg.Dir), "")
	if err != nil {
		return nil, err
	}
	propBody := []byte(`<?xml version="1.0" encoding="utf-8"?><d:propfind xmlns:d="DAV:"><d:prop><d:getcontentlength/><d:getlastmodified/></d:prop></d:propfind>`)
	code, body, err := webdavReq(ctx, cfg, "PROPFIND", dirURL, propBody, map[string]string{
		"Depth":        "1",
		"Content-Type": "application/xml; charset=utf-8",
	})
	if err != nil {
		return nil, fmt.Errorf("连接 WebDAV 失败：%v", err)
	}
	if code == 401 || code == 403 {
		return nil, fmt.Errorf("WebDAV 认证失败（HTTP %d）", code)
	}
	if code == 404 {
		return []webdavItem{}, nil
	}
	if code != 200 && code != 207 {
		return nil, fmt.Errorf("WebDAV 列出目录失败（HTTP %d）", code)
	}
	return parseWebDAVListXML(body), nil
}

func webdavUpload(ctx context.Context, cfg WebDAVConf, passphrase string, rawCfg []byte) (webdavItem, error) {
	if err := webdavEnsureDir(ctx, cfg); err != nil {
		return webdavItem{}, err
	}
	blob, err := encryptBackup(rawCfg, passphrase)
	if err != nil {
		return webdavItem{}, err
	}
	name := "tinylane-" + time.Now().In(cst).Format("20060102-150405") + ".tlbak"
	fileURL, err := webdavBuildURL(cfg.URL, webdavDirName(cfg.Dir), name)
	if err != nil {
		return webdavItem{}, err
	}
	code, _, err := webdavReq(ctx, cfg, "PUT", fileURL, blob, map[string]string{"Content-Type": "application/octet-stream"})
	if err != nil {
		return webdavItem{}, fmt.Errorf("上传 WebDAV 失败：%v", err)
	}
	if code == 401 || code == 403 {
		return webdavItem{}, fmt.Errorf("WebDAV 认证失败（HTTP %d）", code)
	}
	if code < 200 || code >= 300 {
		return webdavItem{}, fmt.Errorf("WebDAV 上传返回 HTTP %d", code)
	}
	// 自动清理超出保留份数的旧备份（默认保留 10 份）
	keep := cfg.Keep
	if keep <= 0 {
		keep = 10
	}
	if items, err := webdavList(ctx, cfg); err == nil && len(items) > keep {
		for _, old := range items[keep:] {
			if delURL, err := webdavBuildURL(cfg.URL, webdavDirName(cfg.Dir), old.Name); err == nil {
				_, _, _ = webdavReq(ctx, cfg, "DELETE", delURL, nil, nil)
			}
		}
	}
	return webdavItem{Name: name, Size: int64(len(blob)), Modified: time.Now().In(cst).Format("2006-01-02 15:04")}, nil
}

func webdavDownload(ctx context.Context, cfg WebDAVConf, name string) ([]byte, error) {
	if !strings.HasSuffix(name, ".tlbak") {
		return nil, errors.New("只能恢复 .tlbak 备份文件")
	}
	fileURL, err := webdavBuildURL(cfg.URL, webdavDirName(cfg.Dir), name)
	if err != nil {
		return nil, err
	}
	code, body, err := webdavReq(ctx, cfg, "GET", fileURL, nil, nil)
	if err != nil {
		return nil, fmt.Errorf("下载 WebDAV 备份失败：%v", err)
	}
	if code == 401 || code == 403 {
		return nil, fmt.Errorf("WebDAV 认证失败（HTTP %d）", code)
	}
	if code != 200 {
		return nil, fmt.Errorf("下载备份失败（HTTP %d）", code)
	}
	return body, nil
}

func webdavView(w WebDAVConf) map[string]any {
	keep := w.Keep
	if keep <= 0 {
		keep = 10
	}
	return map[string]any{
		"url":          w.URL,
		"username":     w.Username,
		"has_password": w.Password != "",
		"has_enc_key":  w.EncKey != "",
		"dir":          webdavDirName(w.Dir),
		"auto_daily":   w.AutoDaily,
		"keep":         keep,
		"last_at":      w.LastAt,
		"last_err":     w.LastErr,
	}
}

// webdavLoop：开启每日自动加密备份时，每天 04:15–04:45 CST 自动执行一次（同天不重复）。
func (d *Daemon) webdavLoop() {
	tk := time.NewTicker(15 * time.Minute)
	defer tk.Stop()
	lastDay := ""
	for {
		select {
		case <-d.ctx.Done():
			return
		case <-tk.C:
			c := d.conf()
			if c == nil || !c.WebDAV.AutoDaily || strings.TrimSpace(c.WebDAV.URL) == "" || strings.TrimSpace(c.WebDAV.EncKey) == "" {
				continue
			}
			now := time.Now().In(cst)
			day := now.Format("2006-01-02")
			if lastDay == day || now.Hour() != 4 || now.Minute() < 15 {
				continue
			}
			if c.WebDAV.LastAt > 0 && time.Unix(c.WebDAV.LastAt, 0).In(cst).Format("2006-01-02") == day {
				lastDay = day
				continue
			}
			raw, err := os.ReadFile(d.cfgPath)
			if err != nil {
				continue
			}
			ctx, cancel := context.WithTimeout(d.ctx, 40*time.Second)
			it, upErr := webdavUpload(ctx, c.WebDAV, c.WebDAV.EncKey, raw)
			cancel()
			lastDay = day
			nowU := time.Now().Unix()
			errMsg := ""
			if upErr != nil {
				errMsg = updShortErr(upErr)
				d.events.add("error", "WebDAV 每日自动备份失败："+errMsg)
			} else {
				d.events.add("config", "WebDAV 每日自动加密备份已完成："+it.Name)
			}
			_ = d.applyEdit(applyOpts{metaOnly: true}, func(m map[string]any) error {
				wm, _ := m["webdav"].(map[string]any)
				if wm == nil {
					wm = map[string]any{}
				}
				if upErr == nil {
					wm["last_at"] = nowU
					delete(wm, "last_err")
				} else {
					wm["last_err"] = errMsg
				}
				m["webdav"] = wm
				return nil
			})
		}
	}
}

// ---------------- 3. 规则与规则集每日命中计数匹配 ----------------

func ruleTokens(r Rule) []string {
	var toks []string
	add := func(k string, vals []string, cap3 bool) {
		if len(vals) == 1 {
			toks = append(toks, k+"="+vals[0])
		} else if cap3 && len(vals) > 3 {
			toks = append(toks, k+"=["+strings.Join(vals[:3], " ")+"...]")
		} else if len(vals) > 1 {
			toks = append(toks, k+"=["+strings.Join(vals, " ")+"]")
		}
	}
	add("domain", r.Domain, true)
	add("domain_suffix", r.DomainSuffix, true)
	add("domain_keyword", r.DomainKeyword, true)
	add("domain_regex", r.DomainRegex, true)
	add("ip_cidr", r.IPCIDR, true)
	add("source_ip_cidr", r.SourceIP, true)
	if len(r.Port) > 0 {
		ps := intsToStr(r.Port)
		add("port", ps, false)
	}
	if r.Network != "" {
		toks = append(toks, "network="+r.Network)
	}
	return toks
}

func matchRuleKey(r Rule, key string) bool {
	toks := ruleTokens(r)
	if len(toks) == 0 {
		return false
	}
	for _, t := range toks {
		if !strings.Contains(key, t) {
			return false
		}
	}
	return true
}

func computeRuleHits(c *Config, rawHits map[string]int64, dnsBlockTotal int64) map[string]any {
	rCounts := make([]int64, len(c.Rules))
	rsCounts := map[string]int64{}
	var blockRS []string
	for _, rs := range c.CustomRuleSets {
		if rs.Disabled {
			continue
		}
		tag := customRSTag(rs)
		var sum int64
		for k, v := range rawHits {
			if strings.Contains(k, tag) {
				sum += v
			}
		}
		if rs.Outbound == "block" && rs.HasDomain {
			blockRS = append(blockRS, rs.Name)
		}
		if sum > 0 {
			rsCounts[rs.Name] = sum
		}
	}
	// 当仅启用单一 DNS 广告拦截规则集时，将 DNS 层拦截次数并入该规则集的命中统计；多个时也按总 DNS 拦截提供参考
	if dnsBlockTotal > 0 && len(blockRS) == 1 {
		rsCounts[blockRS[0]] += dnsBlockTotal
	}
	for i, r := range c.Rules {
		if r.Disabled {
			continue
		}
		var sum int64
		for k, v := range rawHits {
			if matchRuleKey(r, k) {
				sum += v
			}
		}
		rCounts[i] = sum
	}
	return map[string]any{
		"rules":    rCounts,
		"rulesets": rsCounts,
	}
}

// ---------------- 4. M14 面板路由 ----------------

func (p *Panel) routesM14() map[string]handler {
	d := p.d
	return map[string]handler{
		"POST /webdav/save": func(r *http.Request, in map[string]json.RawMessage) (any, error) {
			old := d.conf()
			var cur WebDAVConf
			if old != nil {
				cur = old.WebDAV
			}
			u := strings.TrimSpace(gets(in, "url"))
			if u != "" {
				if _, err := webdavBuildURL(u, webdavDirName(gets(in, "dir")), ""); err != nil {
					return nil, err
				}
			}
			cur.URL = u
			cur.Username = strings.TrimSpace(gets(in, "username"))
			if getb(in, "clear_password") {
				cur.Password = ""
			} else if pw := gets(in, "password"); pw != "" && pw != maskSecret {
				cur.Password = pw
			}
			if getb(in, "clear_enc_key") {
				cur.EncKey = ""
			} else if ek := strings.TrimSpace(gets(in, "enc_key")); ek != "" && ek != maskSecret {
				if len(ek) < 4 {
					return nil, errors.New("备份加密口令至少 4 个字符")
				}
				cur.EncKey = ek
			}
			if dir := strings.TrimSpace(gets(in, "dir")); dir != "" {
				cur.Dir = webdavDirName(dir)
			} else if cur.Dir == "" {
				cur.Dir = "tinylane-backup"
			}
			if _, ok := in["keep"]; ok {
				k := geti(in, "keep")
				if k < 1 || k > 50 {
					return nil, errors.New("保留份数须在 1–50 之间")
				}
				cur.Keep = k
			} else if cur.Keep <= 0 {
				cur.Keep = 10
			}
			cur.AutoDaily = getb(in, "auto_daily")
			if cur.AutoDaily && (cur.URL == "" || cur.EncKey == "") {
				return nil, errors.New("开启每日自动备份需先填写 WebDAV 地址与加密口令")
			}
			if err := d.applyEdit(applyOpts{metaOnly: true, desc: "WebDAV 备份设置已保存"}, func(m map[string]any) error {
				m["webdav"] = cur
				return nil
			}); err != nil {
				return nil, err
			}
			return webdavView(d.conf().WebDAV), nil
		},
		"POST /webdav/test": func(r *http.Request, in map[string]json.RawMessage) (any, error) {
			cfg := d.conf().WebDAV
			if u := strings.TrimSpace(gets(in, "url")); u != "" {
				cfg.URL = u
			}
			if un := strings.TrimSpace(gets(in, "username")); un != "" || in["username"] != nil {
				cfg.Username = un
			}
			if pw := gets(in, "password"); pw != "" && pw != maskSecret {
				cfg.Password = pw
			}
			if dir := strings.TrimSpace(gets(in, "dir")); dir != "" {
				cfg.Dir = webdavDirName(dir)
			}
			if cfg.URL == "" {
				return nil, errors.New("请先填写 WebDAV 地址")
			}
			ctx, cancel := context.WithTimeout(r.Context(), 25*time.Second)
			defer cancel()
			if err := webdavEnsureDir(ctx, cfg); err != nil {
				return nil, err
			}
			items, err := webdavList(ctx, cfg)
			if err != nil {
				return nil, err
			}
			return map[string]any{"ok": true, "count": len(items), "items": items}, nil
		},
		"GET /webdav/list": func(r *http.Request, _ map[string]json.RawMessage) (any, error) {
			cfg := d.conf().WebDAV
			if cfg.URL == "" {
				return map[string]any{"items": []webdavItem{}}, nil
			}
			ctx, cancel := context.WithTimeout(r.Context(), 25*time.Second)
			defer cancel()
			items, err := webdavList(ctx, cfg)
			if err != nil {
				return nil, err
			}
			return map[string]any{"items": items}, nil
		},
		"POST /webdav/backup": func(r *http.Request, in map[string]json.RawMessage) (any, error) {
			cfg := d.conf().WebDAV
			if cfg.URL == "" {
				return nil, errors.New("请先保存 WebDAV 地址与凭据")
			}
			pass := strings.TrimSpace(gets(in, "passphrase"))
			if pass == "" {
				pass = cfg.EncKey
			}
			if len(pass) < 4 {
				return nil, errors.New("请填写至少 4 位加密口令")
			}
			raw, err := os.ReadFile(d.cfgPath)
			if err != nil {
				return nil, err
			}
			ctx, cancel := context.WithTimeout(r.Context(), 35*time.Second)
			defer cancel()
			it, err := webdavUpload(ctx, cfg, pass, raw)
			if err != nil {
				return nil, err
			}
			nowU := time.Now().Unix()
			_ = d.applyEdit(applyOpts{metaOnly: true, desc: "已加密备份至 WebDAV：" + it.Name}, func(m map[string]any) error {
				wm, _ := m["webdav"].(map[string]any)
				if wm == nil {
					wm = map[string]any{}
				}
				wm["last_at"] = nowU
				delete(wm, "last_err")
				m["webdav"] = wm
				return nil
			})
			return map[string]any{"item": it, "webdav": webdavView(d.conf().WebDAV)}, nil
		},
		"POST /webdav/restore": func(r *http.Request, in map[string]json.RawMessage) (any, error) {
			cfg := d.conf().WebDAV
			if cfg.URL == "" {
				return nil, errors.New("尚未配置 WebDAV")
			}
			name := strings.TrimSpace(gets(in, "name"))
			pass := strings.TrimSpace(gets(in, "passphrase"))
			if pass == "" {
				pass = cfg.EncKey
			}
			ctx, cancel := context.WithTimeout(r.Context(), 35*time.Second)
			defer cancel()
			blob, err := webdavDownload(ctx, cfg, name)
			if err != nil {
				return nil, err
			}
			plain, err := decryptBackup(blob, pass)
			if err != nil {
				return nil, err
			}
			// 校验解密后的配置合法且保护远程运维链路不被误删
			tmp := filepath.Join(d.runDir, "webdav-restore.json")
			if err := writeFileAtomic(tmp, plain, 0o600); err != nil {
				return nil, err
			}
			defer os.Remove(tmp)
			cand, err := loadConfig(tmp)
			if err != nil {
				return nil, fmt.Errorf("云端备份配置校验失败：%v", err)
			}
			if err := protectInvariants(d.conf(), cand); err != nil {
				return nil, err
			}
			if _, err := genSB(cand); err != nil {
				return nil, err
			}
			var restored map[string]any
			if err := json.Unmarshal(plain, &restored); err != nil {
				return nil, err
			}
			if err := d.applyEdit(applyOpts{desc: "从 WebDAV 恢复配置：" + name}, func(m map[string]any) error {
				// 保留当前本地 clash_api.secret、panel.password_hash 与当前 WebDAV 配置（若备份里为空）
				origCA := m["clash_api"]
				origPanel := m["panel"]
				origWD := m["webdav"]
				for k := range m {
					delete(m, k)
				}
				for k, v := range restored {
					m[k] = v
				}
				if origCA != nil {
					m["clash_api"] = origCA
				}
				if origPanel != nil {
					m["panel"] = origPanel
				}
				if origWD != nil {
					rwm, _ := m["webdav"].(map[string]any)
					if rwm == nil || strings.TrimSpace(str(rwm, "url")) == "" {
						m["webdav"] = origWD
					}
				}
				return nil
			}); err != nil {
				return nil, err
			}
			return map[string]any{"ok": true, "name": name}, nil
		},
		"POST /webdav/delete": func(r *http.Request, in map[string]json.RawMessage) (any, error) {
			cfg := d.conf().WebDAV
			if cfg.URL == "" {
				return nil, errors.New("尚未配置 WebDAV")
			}
			name := strings.TrimSpace(gets(in, "name"))
			if !strings.HasSuffix(name, ".tlbak") {
				return nil, errors.New("只能删除 .tlbak 备份文件")
			}
			delURL, err := webdavBuildURL(cfg.URL, webdavDirName(cfg.Dir), name)
			if err != nil {
				return nil, err
			}
			ctx, cancel := context.WithTimeout(r.Context(), 20*time.Second)
			defer cancel()
			code, _, err := webdavReq(ctx, cfg, "DELETE", delURL, nil, nil)
			if err != nil {
				return nil, err
			}
			if code < 200 || code >= 300 {
				return nil, fmt.Errorf("删除失败（HTTP %d）", code)
			}
			return map[string]any{"ok": true}, nil
		},
	}
}
