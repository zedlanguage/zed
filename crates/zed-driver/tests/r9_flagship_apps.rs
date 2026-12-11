//! End-to-end verification & adversarial hardening of `zed/apps/flagship/` (`R9-02c/flagship-apps`):
//! hygiene/CanonFmt/ZedDoc, 4-way CLI parity, <1 MB stripped AOT ELFs, and pure-Rust oracles.

#![forbid(unsafe_code)]

use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap, HashSet};
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    AotOutputMode, BuildConfig, CliOracleReport, DiagFormat, DocSiteConfig,
    MAX_STANDALONE_AOT_BYTES, OptLevel, OracleConfig, PackageConfig, SyntaxMode,
    build_workspace_aot, compile_workspace_file, extract_doc_workspace, format_doc_issue,
    inspect_elf64, link_workspace_to_source, load_workspace_from_file, render_diagnostics,
    verify_cli_differential_with_mode, verify_doc_workspace,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{
    CANON_LINE_WIDTH, check_modules_structurally_equal_with_mode,
    format_source_canonical_with_mode, parse_module_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const FLAGSHIP_APPS: [&str; 3] = ["browser_layout", "table_query", "graph_engine"];

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_r9_flag_{tag}_{}_{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn app_dir(app: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/apps/flagship")
        .join(app)
}

fn dot_pkg_cfg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn load_linked_source(app: &str) -> Result<String, Box<dyn Error>> {
    let ws = load_workspace_from_file(&app_dir(app).join("main.zed"), &dot_pkg_cfg())?;
    assert!(
        !ws.has_errors(),
        "[{app}] {}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    Ok(link_workspace_to_source(&ws))
}

fn build_and_audit_elf(app: &str, out_dir: &Path) -> Result<(PathBuf, u64), Box<dyn Error>> {
    let exe = out_dir.join(app);
    let mut bcfg = BuildConfig::new(exe.clone());
    (bcfg.strip, bcfg.emit_dwarf, bcfg.opt_level) = (true, false, OptLevel::Speed);
    (bcfg.port_caps.stdout, bcfg.port_caps.stderr) = (true, true);
    bcfg.output_mode = AotOutputMode::PrintResult;
    let built = build_workspace_aot(&app_dir(app).join("main.zed"), dot_pkg_cfg(), &bcfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    assert!(built.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let info = inspect_elf64(&elf_bytes)?;
    let syms = info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str));
    assert!(
        !syms
            .into_iter()
            .any(|s| COMPILER_SYMBOL_DENYLIST.iter().any(|d| s.contains(d))),
        "[{app}] compiler sym leaked"
    );
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    Ok((exe, built.binary.size_bytes))
}

fn run_ok(exe: &Path, args: &[&str], label: &str) -> Result<String, Box<dyn Error>> {
    let out = Command::new(exe).args(args).output()?;
    let stderr = String::from_utf8(out.stderr)?;
    assert!(
        out.status.code() == Some(0) && stderr.is_empty(),
        "[{label}] stderr={stderr}"
    );
    Ok(String::from_utf8(out.stdout)?)
}

fn run_err(exe: &Path, args: &[&str], want_sub: &str) -> TestRes {
    let out = Command::new(exe).args(args).output()?;
    let (stdout, stderr) = (
        String::from_utf8(out.stdout)?,
        String::from_utf8(out.stderr)?,
    );
    assert!(
        out.status.code() == Some(1) && stdout.is_empty() && stderr.contains(want_sub),
        "want `{want_sub}`, out={stdout}, err={stderr}"
    );
    Ok(())
}

fn run_ok_packed(exe: &Path, packed: &str, label: &str) -> Result<String, Box<dyn Error>> {
    let args: Vec<&str> = packed.split('|').collect();
    run_ok(exe, &args, label)
}

fn check_ok_eq(exe: &Path, cases: &[(&str, &str, &str)]) -> TestRes {
    for &(packed, want, lbl) in cases {
        assert_eq!(run_ok_packed(exe, packed, lbl)?, want, "[{lbl}]");
    }
    Ok(())
}

fn run_err_packed(exe: &Path, cases: &[(&str, &str)]) -> TestRes {
    for &(packed, want) in cases {
        let args: Vec<&str> = if packed.is_empty() {
            Vec::new()
        } else {
            packed.split('|').collect()
        };
        run_err(exe, &args, want)?;
    }
    Ok(())
}

fn check_4way(
    tag: &str,
    src: &str,
    args: &[&str],
    want_exit: i32,
) -> Result<CliOracleReport, Box<dyn Error>> {
    let rep = verify_cli_differential_with_mode(
        tag,
        src,
        args,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        rep.exit_code == want_exit
            && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES
            && rep.max_check_executions <= 1
            && (if want_exit == 0 {
                rep.aot_stderr.is_empty()
            } else {
                rep.aot_stdout.is_empty()
            }),
        "[{tag}] exit={} err={:?}",
        rep.exit_code,
        rep.aot_stderr
    );
    Ok(rep)
}

// Independent pure-Rust reference oracles
struct BoxSpec {
    tag: &'static str,
    id: &'static str,
    text: &'static str,
    st: [i64; 7],
    kids: Vec<BoxSpec>,
}

fn el(tag: &'static str, id: &'static str, st: [i64; 7], kids: Vec<BoxSpec>) -> BoxSpec {
    BoxSpec {
        tag,
        id,
        text: "",
        st,
        kids,
    }
}

fn txt(text: &'static str) -> BoxSpec {
    BoxSpec {
        tag: "#text",
        id: "",
        text,
        st: [-1, -1, 0, 0, 0, 0, 0],
        kids: Vec::new(),
    }
}

fn rust_layout_oracle(roots: &[BoxSpec], vp_w: i64) -> (Vec<String>, usize, usize) {
    let (mut tags, mut ids, mut txts) = (vec!["#root"], vec!["-"], vec![""]);
    let (mut sts, mut kids) = (vec![[-1, -1, 0, 0, 0, 0, 0]], vec![Vec::<usize>::new()]);
    let mut stk: Vec<(usize, &BoxSpec)> = roots.iter().rev().map(|s| (0, s)).collect();
    while let Some((par, s)) = stk.pop() {
        let idx = tags.len();
        tags.push(s.tag);
        ids.push(if s.id.is_empty() { "-" } else { s.id });
        txts.push(s.text);
        sts.push(s.st);
        kids.push(Vec::new());
        kids[par].push(idx);
        stk.extend(s.kids.iter().rev().map(|c| (idx, c)));
    }
    let (n, mut order, mut hd) = (tags.len(), vec![0usize], 0);
    while hd < order.len() {
        let u = order[hd];
        hd += 1;
        order.extend(kids[u].iter().copied().filter(|&c| sts[c][4] != 2));
    }
    let (mut xs, mut ys, mut ws, mut hs) =
        (vec![0i64; n], vec![0i64; n], vec![0i64; n], vec![0i64; n]);
    for &u in order.iter().rev() {
        let st = sts[u];
        if tags[u] == "#text" {
            let l = txts[u].chars().count() as i64;
            (ws[u], hs[u]) = (l * 8, if l > 0 { 20 } else { 0 });
            continue;
        }
        let (ins, row, gap) = (
            st[2] * 2,
            st[4] == 1 && st[5] == 0,
            if st[4] == 1 { st[6] } else { 0 },
        );
        let (mut sw, mut mw, mut sh, mut mh, mut vis) = (0, 0, 0, 0, 0);
        for &c in kids[u].iter().filter(|&&c| sts[c][4] != 2) {
            let (cw, ch) = (ws[c] + sts[c][3] * 2, hs[c] + sts[c][3] * 2);
            (sw, mw, sh, mh, vis) = (sw + cw, mw.max(cw), sh + ch, mh.max(ch), vis + 1);
        }
        let gaps = if vis > 1 { (vis - 1) * gap } else { 0 };
        let aw = if tags[u] == "#root" {
            vp_w.max(mw)
        } else if row {
            sw + gaps + ins
        } else {
            mw + ins
        };
        let ah = if row { mh + ins } else { sh + gaps + ins };
        (ws[u], hs[u]) = (
            if st[0] >= 0 { st[0] } else { aw },
            if st[1] >= 0 { st[1] } else { ah },
        );
    }
    for &u in &order {
        let st = sts[u];
        let (ox, oy, row, gap) = (
            xs[u] + st[2],
            ys[u] + st[2],
            st[4] == 1 && st[5] == 0,
            if st[4] == 1 { st[6] } else { 0 },
        );
        let (mut cx, mut cy) = (ox, oy);
        for &c in kids[u].iter().filter(|&&c| sts[c][4] != 2) {
            let m = sts[c][3];
            if row {
                (xs[c], ys[c], cx) = (cx + m, oy + m, cx + ws[c] + m * 2 + gap);
            } else {
                (xs[c], ys[c], cy) = (ox + m, cy + m, cy + hs[c] + m * 2 + gap);
            }
        }
    }
    let lines = (0..n)
        .map(|i| {
            let d = match sts[i][4] {
                1 => "flex",
                2 => "none",
                _ => "block",
            };
            format!(
                "BOX node={i} tag={} id={} x={} y={} w={} h={} display={d}",
                tags[i], ids[i], xs[i], ys[i], ws[i], hs[i]
            )
        })
        .collect();
    (lines, n, order.len())
}

fn rust_neumaier_sum(vals: &[f64]) -> f64 {
    let (mut sum, mut comp) = (0.0_f64, 0.0_f64);
    for &x in vals {
        let t = sum + x;
        comp += if sum.abs() >= x.abs() {
            (sum - t) + x
        } else {
            (x - t) + sum
        };
        sum = t;
    }
    sum + comp
}

fn rust_group_by_oracle(rows: &[(&str, f64)]) -> BTreeMap<String, (usize, f64, f64, f64, f64)> {
    let mut groups: BTreeMap<String, Vec<f64>> = BTreeMap::new();
    for &(k, v) in rows {
        groups.entry(k.to_owned()).or_default().push(v);
    }
    groups
        .into_iter()
        .map(|(k, vs)| {
            let sum = rust_neumaier_sum(&vs);
            let min = vs.iter().copied().fold(f64::INFINITY, f64::min);
            let max = vs.iter().copied().fold(f64::NEG_INFINITY, f64::max);
            (k, (vs.len(), sum, min, max, sum / (vs.len() as f64)))
        })
        .collect()
}

fn rust_dijkstra_oracle(n: usize, edges: &[(usize, usize, f64)], src: usize) -> Vec<Option<f64>> {
    let mut adj = vec![Vec::new(); n];
    for &(u, v, w) in edges {
        adj[u].push((v, w));
    }
    let (mut dist, mut par, mut heap) = (vec![None; n], vec![None; n], BinaryHeap::new());
    dist[src] = Some(0.0);
    heap.push((Reverse(0.0_f64.to_bits()), Reverse(src)));
    while let Some((Reverse(db), Reverse(u))) = heap.pop() {
        let d = f64::from_bits(db);
        if dist[u].is_some_and(|best| d > best) {
            continue;
        }
        for &(v, w) in &adj[u] {
            let nd = d + w;
            if dist[v].is_none_or(|old| nd < old || (nd == old && par[v].is_some_and(|p| u < p))) {
                (dist[v], par[v]) = (Some(nd), Some(u));
                heap.push((Reverse(nd.to_bits()), Reverse(v)));
            }
        }
    }
    dist
}

fn rust_tarjan_scc_oracle(n: usize, edges: &[(usize, usize, f64)]) -> Vec<Vec<usize>> {
    let mut adj = vec![Vec::new(); n];
    for &(u, v, _) in edges {
        adj[u].push(v);
    }
    let (mut disc, mut low, mut on) = (vec![usize::MAX; n], vec![0; n], vec![false; n]);
    let (mut stk, mut comps, mut timer) = (Vec::new(), Vec::new(), 0usize);
    for s in 0..n {
        if disc[s] != usize::MAX {
            continue;
        }
        let mut dfs = vec![(s, 0usize)];
        (disc[s], low[s], timer, on[s]) = (timer, timer, timer + 1, true);
        stk.push(s);
        while let Some((u, ei)) = dfs.pop() {
            if ei < adj[u].len() {
                dfs.push((u, ei + 1));
                let v = adj[u][ei];
                if disc[v] == usize::MAX {
                    (disc[v], low[v], timer, on[v]) = (timer, timer, timer + 1, true);
                    stk.push(v);
                    dfs.push((v, 0));
                } else if on[v] && disc[v] < low[u] {
                    low[u] = disc[v];
                }
            } else {
                if let Some(&(p, _)) = dfs.last() {
                    low[p] = low[p].min(low[u]);
                }
                if low[u] == disc[u] {
                    let mut c = Vec::new();
                    while let Some(w) = stk.pop() {
                        on[w] = false;
                        c.push(w);
                        if w == u {
                            break;
                        }
                    }
                    comps.push(c);
                }
            }
        }
    }
    comps
}

fn rust_pagerank_oracle(n: usize, edges: &[(usize, usize, f64)]) -> (Vec<i64>, usize, bool) {
    let mut adj = vec![Vec::new(); n];
    for &(u, v, _) in edges {
        adj[u].push(v);
    }
    let (damping, tol, max_iter, inv_n) = (0.85_f64, 1.0e-9_f64, 100usize, 1.0 / (n as f64));
    let (mut ranks, mut iters, mut conv) = (vec![inv_n; n], 0, false);
    while iters < max_iter && !conv {
        let (mut nxt, mut dang) = (vec![0.0_f64; n], Vec::new());
        for u in 0..n {
            if adj[u].is_empty() {
                dang.push(ranks[u]);
            } else {
                let share = damping * ranks[u] / (adj[u].len() as f64);
                for &v in &adj[u] {
                    nxt[v] += share;
                }
            }
        }
        let add = (1.0 - damping) * inv_n + damping * rust_neumaier_sum(&dang) * inv_n;
        let diffs: Vec<f64> = (0..n)
            .map(|v| {
                nxt[v] += add;
                (nxt[v] - ranks[v]).abs()
            })
            .collect();
        (ranks, iters, conv) = (nxt, iters + 1, rust_neumaier_sum(&diffs) < tol);
    }
    (
        ranks
            .iter()
            .map(|&r| (r * 1_000_000.0 + 0.5) as i64)
            .collect(),
        iters,
        conv,
    )
}

fn rust_kruskal_oracle(
    n: usize,
    edges: &[(usize, usize, f64)],
) -> (Vec<(usize, usize, f64)>, f64, usize) {
    let mut idx: Vec<usize> = (0..edges.len()).collect();
    idx.sort_by(|&a, &b| {
        let ((ua, va, wa), (ub, vb, wb)) = (edges[a], edges[b]);
        wa.total_cmp(&wb)
            .then_with(|| ua.min(va).cmp(&ub.min(vb)))
            .then_with(|| ua.max(va).cmp(&ub.max(vb)))
            .then_with(|| a.cmp(&b))
    });
    let (mut par, mut picked, mut ws, mut comps) =
        ((0..n).collect::<Vec<_>>(), Vec::new(), Vec::new(), n);
    for eid in idx {
        let (u, v, w) = edges[eid];
        let (mut ru, mut rv) = (u, v);
        while par[ru] != ru {
            (par[ru], ru) = (par[par[ru]], par[par[ru]]);
        }
        while par[rv] != rv {
            (par[rv], rv) = (par[par[rv]], par[par[rv]]);
        }
        if ru != rv {
            par[rv] = ru;
            picked.push((u, v, w));
            ws.push(w);
            comps -= 1;
            if comps == 1 {
                break;
            }
        }
    }
    (picked, rust_neumaier_sum(&ws), comps)
}

// Tests 1–3: Hygiene, 4-way CLI parity, standalone AOT ELF + Rust oracles
#[test]
fn r9_flagship_all_modules_hygiene_canon_fmt_doc_and_check() -> TestRes {
    let mut total_zed_files = 0usize;
    for app in FLAGSHIP_APPS {
        let dir = app_dir(app);
        let manifest = fs::read_to_string(dir.join("zed.manifest"))?;
        assert!(manifest.contains("MainArgs") && manifest.contains("stdio"));
        let mut files: Vec<PathBuf> = fs::read_dir(&dir)?
            .filter_map(Result::ok)
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|e| e == "zed"))
            .collect();
        files.sort();
        assert!(files.len() >= 6, "[{app}] expected >= 6 .zed files");
        for (i, path) in files.iter().enumerate() {
            total_zed_files += 1;
            let src = fs::read_to_string(path)?;
            assert!(src.lines().count() <= 500, "{} > 500 LOC", path.display());
            assert!(
                src.lines().all(|l| l.chars().count() <= CANON_LINE_WIDTH),
                "{} > 110 cols",
                path.display()
            );
            let (fid, mut i1, mut i2) = (FileId(i as u32), Interner::new(), Interner::new());
            let p1 = parse_module_with_mode(fid, &src, &mut i1, SyntaxMode::DotAssign);
            let f1 = format_source_canonical_with_mode(fid, &src, SyntaxMode::DotAssign)?;
            let f2 = format_source_canonical_with_mode(fid, &f1.formatted, SyntaxMode::DotAssign)?;
            let p2 = parse_module_with_mode(fid, &f1.formatted, &mut i2, SyntaxMode::DotAssign);
            assert!(p1.errors.is_empty() && p2.errors.is_empty());
            assert_eq!(f1.formatted, f2.formatted, "{}: not idemp", path.display());
            assert_eq!(f1.formatted, src, "{}: DotAssign drift", path.display());
            check_modules_structurally_equal_with_mode(
                &p1.arena,
                &i1,
                &p1.top_decls,
                &p2.arena,
                &i2,
                &p2.top_decls,
                SyntaxMode::DotAssign,
            )?;
        }
        let cw = compile_workspace_file(&dir.join("main.zed"), dot_pkg_cfg())?;
        assert!(!cw.has_errors() && cw.diagnostics.warning_count() == 0);
        assert!(cw.require_compiled()?.metrics().max_check_executions <= 1);
        let dcfg = DocSiteConfig {
            syntax_mode: SyntaxMode::DotAssign,
            document_private: true,
            strict_links: true,
        };
        let doc_rep =
            verify_doc_workspace(&extract_doc_workspace(&dir, dcfg)?, SyntaxMode::DotAssign)?;
        assert!(
            doc_rep.errors.is_empty(),
            "[{app}] {}",
            doc_rep
                .errors
                .iter()
                .map(format_doc_issue)
                .collect::<Vec<_>>()
                .join("\n")
        );
    }
    assert_eq!(total_zed_files, 19);
    Ok(())
}

#[test]
fn r9_flagship_four_way_cli_differential_parity() -> TestRes {
    let lay_src = load_linked_source("browser_layout")?;
    let lay_h = r#"<section id="app" class="row"><div id="a" class="card">hi</div><div id="b" class="card" style="width: 90px;">ok</div></section>"#;
    let lay_c = ".row { display: flex; flex-direction: row; gap: 10px; padding: 4px; } .card { width: 60px; height: 30px; margin: 2px; }";
    let r_lay = check_4way(
        "flagship_browser_full",
        &lay_src,
        &["browser_layout", lay_h, lay_c, "640"],
        0,
    )?;
    let rf_a = [
        "browser_layout",
        "--reflow",
        lay_h,
        lay_c,
        "a",
        "width: 75px;",
        "640",
    ];
    let r_rf = check_4way("flagship_browser_reflow", &lay_src, &rf_a, 0)?;
    assert!(String::from_utf8(r_rf.aot_stdout)?.contains("parity=ok"));
    let _ = check_4way(
        "flagship_browser_err",
        &lay_src,
        &["browser_layout", lay_h, lay_c, "0"],
        1,
    )?;

    let tq_src = load_linked_source("table_query")?;
    let csv_in = "dept,amount,note\neng,10,\"a,b\"\neng,25,\"q\"\"x\"\nsales,15,ok\n";
    let tq_a = [
        "table_query",
        "csv",
        csv_in,
        "--filter",
        "amount >= 10",
        "--group",
        "dept:amount",
        "--order",
        "sum:desc",
        "--out",
        "csv",
    ];
    let r_tq = check_4way("flagship_table_csv", &tq_src, &tq_a, 0)?;
    let _ = check_4way(
        "flagship_table_err",
        &tq_src,
        &["table_query", "csv", "a,b\n1,2,3\n"],
        1,
    )?;

    let ge_src = load_linked_source("graph_engine")?;
    let ge_a = [
        "graph_engine",
        "all",
        "edges",
        "directed",
        "V=4\n0 1 2\n1 2 3\n0 2 10\n2 3 1\n",
        "0",
        "3",
    ];
    let r_ge = check_4way("flagship_graph_all", &ge_src, &ge_a, 0)?;
    let _ = check_4way(
        "flagship_graph_neg",
        &ge_src,
        &[
            "graph_engine",
            "dijkstra",
            "edges",
            "directed",
            "0 1 -5\n",
            "0",
            "1",
        ],
        1,
    )?;
    println!(
        "FLAGSHIP_4WAY_OK:browser={}B:table={}B:graph={}B",
        r_lay.aot_size_bytes, r_tq.aot_size_bytes, r_ge.aot_size_bytes
    );
    Ok(())
}

#[test]
fn r9_flagship_standalone_aot_elf_subprocesses_and_rust_oracles() -> TestRes {
    let tmp = TempDirGuard::new("aot_subprocs")?;
    let (browser_exe, b_sz) = build_and_audit_elf("browser_layout", &tmp.0)?;
    let (table_exe, t_sz) = build_and_audit_elf("table_query", &tmp.0)?;
    let (graph_exe, g_sz) = build_and_audit_elf("graph_engine", &tmp.0)?;
    assert!(
        b_sz < 950_000 && t_sz < 980_000 && g_sz < 975_000,
        "ELF headroom regression: browser={b_sz}B table={t_sz}B graph={g_sz}B"
    );
    println!("FLAGSHIP_ELF_OK:browser={b_sz}B:table={t_sz}B:graph={g_sz}B");
    verify_browser_layout_subprocess(&browser_exe)?;
    verify_table_query_subprocess(&table_exe)?;
    verify_graph_engine_subprocess(&graph_exe)
}

fn verify_browser_layout_subprocess(exe: &Path) -> TestRes {
    let html = concat!(
        "<!-- hdr --><section id=\"page\" class=\"col\"><div id=\"bar\" class=\"row\">",
        "<span id=\"logo\" class=\"chip\">Zed</span>",
        "<span id=\"nav\" class=\"chip\" style=\"width: 100px;\">Docs</span>",
        "<span id=\"hidden\" class=\"off\">skip</span>",
        "</div><p id=\"body\">hello<br/>world</p></section>"
    );
    let css = concat!(
        "/* theme */ * { margin: 0px; } .col { display: flex; flex-direction: column; padding: 6px; gap: 8px; } ",
        ".row { display: flex; flex-direction: row; padding: 4px; gap: 10px; } ",
        "span { width: 40px; height: 24px; } .chip { width: 60px; margin: 2px; padding: 3px; } ",
        "#logo { width: 72px; } .off { display: none; } #body { padding: 5px; }"
    );
    let out = run_ok(exe, &[html, css, "500"], "browser_full")?;
    let tree = [el(
        "section",
        "page",
        [-1, -1, 6, 0, 1, 1, 8],
        vec![
            el(
                "div",
                "bar",
                [-1, -1, 4, 0, 1, 0, 10],
                vec![
                    el("span", "logo", [72, 24, 3, 2, 0, 0, 0], vec![txt("Zed")]),
                    el("span", "nav", [100, 24, 3, 2, 0, 0, 0], vec![txt("Docs")]),
                    el("span", "hidden", [40, 24, 0, 0, 2, 0, 0], vec![txt("skip")]),
                ],
            ),
            el(
                "p",
                "body",
                [-1, -1, 5, 0, 0, 0, 0],
                vec![
                    txt("hello"),
                    el("br", "", [-1, -1, 0, 0, 0, 0, 0], vec![]),
                    txt("world"),
                ],
            ),
        ],
    )];
    let (lines, tot, vis) = rust_layout_oracle(&tree, 500);
    let want = format!(
        "SUMMARY nodes={tot} visible={vis} html_recovered=0 css_recovered=0 recomputed={vis} cutoffs=0\n{}\n",
        lines.join("\n")
    );
    assert_eq!(out, want, "browser_layout stdout != Rust layout oracle");

    let rf_cut = run_ok_packed(
        exe,
        &format!("--reflow-text|{html}|{css}|logo|App|500"),
        "rf_cut",
    )?;
    assert!(rf_cut.starts_with("REFLOW target=3 recomputed=1 cutoffs=1 parity=ok\n"));
    let rf_show = run_ok_packed(
        exe,
        &format!("--reflow|{html}|{css}|hidden|display: block; width: 50px;|500"),
        "rf_show",
    )?;
    assert!(rf_show.contains("parity=ok") && rf_show.contains("w=50 h=24 display=block"));
    assert!(run_ok_packed(exe, "<div id=\"m\"><span>unclosed</div></orphan>|.x { width: nope; baddecl; height: 25px; } #m { height: 30px; }|400", "mal")?.contains("html_recovered=2 css_recovered=2"));
    assert!(
        run_ok_packed(exe, "<div id=\"x\"|div { width: 10 px; }|400", "eof_px")?
            .contains("html_recovered=2 css_recovered=1")
    );

    run_err_packed(
        exe,
        &[
            ("", "usage:"),
            ("<div></div>||abc", "invalid viewport"),
            ("<div></div>||99999999999999999999", "invalid viewport"),
            (
                &format!("--reflow|{html}|{css}|no_such_id|width: 10px;|500"),
                "unknown target id",
            ),
        ],
    )?;
    // Adversarial: non-ASCII UTF-8 HTML/CSS, case-sensitive #id/.class, compound .a.b, reflow hidden/nested.
    let u_html = "<!-- café --><div id=\"MyBox\" class=\"héllo Card Active\">café🚀</div><span id=\"After\" class=\"Card\">日本語</span>";
    let u_css =
        "/* café */ #MyBox { width: 88px; } .Card.Active { height: 44px; } .Card { padding: 3px; }";
    let u_out = run_ok(exe, &[u_html, u_css, "400"], "browser_utf8_case")?;
    assert!(
        u_out.contains("html_recovered=0 css_recovered=0")
            && u_out.contains("tag=div id=MyBox x=0 y=0 w=88 h=44")
            && u_out.contains("tag=span id=After x=0 y=44 w=30 h=26"),
        "{u_out}"
    );
    let hid_h = "<div id=\"P\" style=\"display: none;\"><div id=\"C\" style=\"padding: 5px;\"><span id=\"G\">hi</span></div></div>";
    let rf1 = run_ok_packed(
        exe,
        &format!("--reflow|{hid_h}||G|width: 90px;|400"),
        "rf_hid",
    )?;
    assert!(
        rf1.contains("parity=ok") && rf1.contains("id=G x=0 y=0 w=0 h=0"),
        "{rf1}"
    );
    let rf2 = run_ok_packed(
        exe,
        &format!("--reflow|{hid_h}||P|display: block;|400"),
        "rf_show2",
    )?;
    assert!(
        rf2.contains("parity=ok") && rf2.contains("id=G x=5 y=5 w=16 h=20"),
        "{rf2}"
    );
    Ok(())
}

fn verify_table_query_subprocess(exe: &Path) -> TestRes {
    let csv = concat!(
        "dept,amount,note\neng,10000000000000000,\"big, plus\"\neng,1,\"quote \"\"a\"\"\"\n",
        "eng,-10000000000000000,cancel\neng,2,tail\nops,12.5,keep\nops,7.5,keep\ndrop,-999,filtered\n"
    );
    let grp = rust_group_by_oracle(&[
        ("eng", 1.0e16),
        ("eng", 1.0),
        ("eng", -1.0e16),
        ("eng", 2.0),
        ("ops", 12.5),
        ("ops", 7.5),
    ]);
    let ((ec, es, emn, emx, emean), (oc, os, omn, omx, omean)) = (grp["eng"], grp["ops"]);
    assert_eq!((ec, es, emean), (4, 3.0, 0.75));
    let jl = "{\"id\":2,\"name\":\"b,c\"}\n{\"id\":1,\"name\":\"a\",\"extra\":true}\n{\"id\":3,\"name\":null}\n";
    let i64_csv = "id,tag\n9007199254740993,\"a==b\"\n9007199254740992,ok\n-9223372036854775808,min\n9223372036854775807,max\n";
    let u_csv = "name,note\r\n\"café,🚀\",\"quote \"\"é\"\"\"\r\n日本語,ok\r\n";
    let u_jl = "{\"k\":\"café\",\"v\":\"日本語\\b\\f\\n\"}\r\n";
    let want_grp = format!(
        "dept,count,sum,min,max,mean\nops,{oc},{os},{omn},{omx},{omean}\neng,{ec},{es},{emn},{emx},{emean}\n"
    );
    let a_grp =
        format!("csv|{csv}|--filter|dept != drop|--group|dept:amount|--order|sum:desc|--out|csv");
    let a_js = format!(
        "csv|{csv}|--filter|dept == ops && amount >= 7.5|--select|note,amount|--order|amount:asc|--out|json"
    );
    let a_jl = format!("jsonl|{jl}|--order|id:asc|--out|csv");
    let a_i64 = format!(
        "csv|{i64_csv}|--filter|tag != \"a==b\" && id != 9007199254740993|--order|id:asc|--out|csv"
    );
    let a_ucsv = format!("csv|{u_csv}|--filter|note == \"quote \"é\"\"|--out|json");
    let a_ujl = format!("jsonl|{u_jl}|--filter|k == \"café\"|--out|json");
    check_ok_eq(
        exe,
        &[
            (&a_grp, &want_grp, "tq_neumaier"),
            (
                &a_js,
                "{\"note\":\"keep\",\"amount\":7.5}\n{\"note\":\"keep\",\"amount\":12.5}\n",
                "tq_json",
            ),
            (
                "tsv|team\tscore\nalpha\t42\nbeta\t7\n|--order|score:desc|--out|table",
                "+-------+-------+\n| team  | score |\n+-------+-------+\n| alpha |    42 |\n| beta  |     7 |\n+-------+-------+\n",
                "tq_tsv",
            ),
            (&a_jl, "id,name,extra\n1,a,true\n2,\"b,c\",\n3,,\n", "tq_jl"),
            (
                &a_i64,
                "id,tag\n-9223372036854775808,min\n9007199254740992,ok\n9223372036854775807,max\n",
                "tq_i64",
            ),
            (
                &a_ucsv,
                "{\"name\":\"café,🚀\",\"note\":\"quote \\\"é\\\"\"}\n",
                "tq_u_csv",
            ),
            (
                &a_ujl,
                "{\"k\":\"café\",\"v\":\"日本語\\b\\f\\n\"}\n",
                "tq_u_jl",
            ),
        ],
    )?;
    run_err_packed(
        exe,
        &[
            ("csv|a,b\n\"unclosed,2\n", "parse error"),
            ("csv|a,b\n1\n", "parse error"),
            ("csv|a,b\n1,x\"y\n", "unexpected quote"),
            ("jsonl|{\"a\":{\"nested\":1}}\n", "parse error"),
            ("jsonl|{\"a\":undefined}\n", "parse error"),
            ("jsonl|{\"a\":NaN}\n", "parse error"),
            ("jsonl|{\"a\":1.e5}\n", "parse error"),
            ("csv|k,v\na,hello\n|--group|k:v", "must be numeric"),
            ("csv|k,v\na,1e 2\n|--group|k:v", "must be numeric"),
            (
                "csv|k,v\na,1\n|--filter|v == 99999999999999999999",
                "expected integer literal",
            ),
            ("csv|k,v\na,1\n|--filter|v >= 1 && ", "query error"),
            ("csv|k,v\na,1\n|--select|k,k", "duplicate select"),
            ("csv|k,v\na,1\n|--order|v:asc:extra", "expected --order"),
            (
                "csv|k,v\na,1\n|--order|v:sideways",
                "invalid sort direction",
            ),
            ("csv|k,v\na,1\n|--bogus|1", "unknown option"),
        ],
    )
}

fn verify_graph_engine_subprocess(exe: &Path) -> TestRes {
    let cyc_raw = "V=7\n0 1 2\n1 2 2\n2 0 1\n1 3 5\n0 3 10\n3 4 1\n4 3 2\n4 5 1\n";
    let cyc_e = [
        (0, 1, 2.0),
        (1, 2, 2.0),
        (2, 0, 1.0),
        (1, 3, 5.0),
        (0, 3, 10.0),
        (3, 4, 1.0),
        (4, 3, 2.0),
        (4, 5, 1.0),
    ];
    let (r_dist, r_sccs, (r_pr, r_it, r_conv)) = (
        rust_dijkstra_oracle(7, &cyc_e, 0),
        rust_tarjan_scc_oracle(7, &cyc_e),
        rust_pagerank_oracle(7, &cyc_e),
    );
    assert!(r_conv);
    let cyc_out = run_ok(
        exe,
        &["all", "edges", "directed", cyc_raw, "0", "4"],
        "g_cyc",
    )?;
    let lines: Vec<&str> = cyc_out.lines().collect();
    assert_eq!(lines.len(), 6, "got:\n{cyc_out}");
    let want_d: String = (0..7)
        .map(|u| r_dist[u].map_or_else(|| format!("{u}:inf"), |d| format!("{u}:{d}")))
        .collect::<Vec<_>>()
        .join(",");
    assert_eq!(lines[0], format!("DIJKSTRA src=0 dists={want_d}"));
    assert_eq!(lines[1], "PATH dst=4 dist=8 path=0->1->3->4");
    let want_sccs: String = r_sccs
        .iter()
        .map(|c| {
            format!(
                "[{}]",
                c.iter().map(usize::to_string).collect::<Vec<_>>().join(",")
            )
        })
        .collect::<Vec<_>>()
        .join(";");
    assert_eq!(
        lines[2],
        format!("SCC count={} comps={want_sccs}", r_sccs.len())
    );
    let wit = lines[3]
        .strip_prefix("TOPO status=cycle witness=")
        .ok_or("missing cycle witness")?;
    let cyc_ns: Vec<usize> = wit.split("->").map(str::parse).collect::<Result<_, _>>()?;
    assert!(cyc_ns.len() >= 3 && cyc_ns.first() == cyc_ns.last());
    let eset: HashSet<(usize, usize)> = cyc_e.iter().map(|&(u, v, _)| (u, v)).collect();
    for pair in cyc_ns.windows(2) {
        assert!(
            eset.contains(&(pair[0], pair[1])),
            "invalid cycle edge {pair:?}"
        );
    }
    let want_pr: String = r_pr
        .iter()
        .enumerate()
        .map(|(u, s)| format!("{u}:{s}"))
        .collect::<Vec<_>>()
        .join(",");
    assert_eq!(
        lines[5],
        format!("PAGERANK iters={r_it} converged=true micro_scores={want_pr}")
    );
    assert!((r_pr.iter().sum::<i64>() - 1_000_000).abs() <= 7);

    let dag_out = run_ok_packed(
        exe,
        "all|adj|directed|V=5\n0: 2:3, 1:1\n1: 2:1.5, 3:4\n2: 3:2\n|0|4",
        "g_dag",
    )?;
    assert!(
        dag_out.contains("DIJKSTRA src=0 dists=0:0,1:1,2:2.5,3:4.5,4:inf\n")
            && dag_out.contains("PATH dst=4 dist=inf path=none\n")
            && dag_out.contains("TOPO status=ok order=0,1,2,3,4\n")
    );

    let msf_e = [
        (0, 1, 4.0),
        (0, 2, 1.0),
        (1, 2, 2.0),
        (1, 3, 5.0),
        (2, 3, 3.0),
        (4, 5, 7.0),
    ];
    let (picked, tw, comps) = rust_kruskal_oracle(6, &msf_e);
    let msf_out = run_ok_packed(
        exe,
        "mst|edges|undirected|V=6\n0 1 4\n0 2 1\n1 2 2\n1 3 5\n2 3 3\n4 5 7\n",
        "g_msf",
    )?;
    let elist: String = picked
        .iter()
        .map(|&(u, v, w)| format!("{u}-{v}:{w}"))
        .collect::<Vec<_>>()
        .join(",");
    assert_eq!(
        msf_out,
        format!(
            "MST edges={} components={comps} total_weight={tw} list={elist}\n",
            picked.len()
        )
    );

    run_err_packed(
        exe,
        &[
            (
                "dijkstra|edges|directed|0 1 -2\n|0|1",
                "negative edge weight",
            ),
            ("dijkstra|edges|directed|V=3\n0 1 1\n|9|1", "out of range"),
            (
                "dijkstra|edges|directed|V=3\n0 1 1\n|0|99",
                "destination vertex out of range",
            ),
            ("scc|edges|directed|V=3\nV=2\n0 1 1\n", "duplicate"),
            ("scc|edges|directed|0 bad_v 1\n", "parse error"),
            ("scc|edges|directed|0 é 1\n", "parse error"),
            (
                "scc|edges|directed|99999999999999999999 0 1\n",
                "parse error",
            ),
            ("scc|edges|directed|0 1 1e 2\n", "parse error"),
            (
                "scc|edges|bidirectional|0 1 1\n",
                "expected `directed` or `undirected`",
            ),
            ("bellman|edges|directed|0 1 1\n", "unknown algorithm"),
        ],
    )?;
    assert_eq!(
        run_ok(
            exe,
            &[
                "topo",
                "edges",
                "directed",
                "V=2\r\n0 0 1 # café\r\n0 1 1\r\n"
            ],
            "g_self"
        )?,
        "TOPO status=cycle witness=0->0\n"
    );
    Ok(())
}
