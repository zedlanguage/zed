//! Pinned hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for all 3 flagship apps in
//! `zed/apps/flagship/` (`R9-02c/flagship-apps`):
//! 1. Browser layout full parse + CSS cascade + box-model layout (`64 -> 512` HTML cards).
//! 2. Browser layout incremental single-leaf reflow (`64 -> 512` cards, `<= 2.0x`).
//! 3. Table query CSV parse + filter + `O(n log n)` merge sort + group-by (`128 -> 1,024`).
//! 4. Graph engine edge-list parse + CSR + Dijkstra + Tarjan SCC (`64 -> 512` verts).
//! 5. Negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`, `SublinearLimitExceeded`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompiledUnit, DiagFormat, PackageConfig, SyntaxMode, compile_workspace_file};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static STAGE_SEQ: AtomicU64 = AtomicU64::new(0);
const SUBLINEAR_CAP: f64 = 2.0;

struct StagedPkg(PathBuf);
impl StagedPkg {
    fn copy_app(app: &str, glue_src: &str) -> Result<Self, Box<dyn Error>> {
        let src = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../zed/apps/flagship")
            .join(app);
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_flagship_scale_{app}_{}_{}",
            std::process::id(),
            STAGE_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        for entry in fs::read_dir(&src)? {
            let p = entry?.path();
            if p.is_file()
                && let Some(name) = p.file_name()
            {
                fs::copy(&p, dir.join(name))?;
            }
        }
        fs::write(dir.join("scale_bench.zed"), glue_src)?;
        Ok(Self(dir))
    }
}
impl Drop for StagedPkg {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct CompiledBenchJit {
    unit: CompiledUnit,
    jit: JitModule,
    _staged: StagedPkg,
}
impl CompiledBenchJit {
    fn compile_app(app: &str, glue_src: &str) -> Result<Self, Box<dyn Error>> {
        let staged = StagedPkg::copy_app(app, glue_src)?;
        let cfg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let cw = compile_workspace_file(&staged.0.join("scale_bench.zed"), cfg)?;
        assert!(
            !cw.has_errors(),
            "[{app}] {}",
            cw.render_diagnostics(DiagFormat::Plain)
        );
        let unit = cw.compiled.ok_or("missing compiled unit")?;
        let elab = unit.elaborated().ok_or("missing elaborated unit")?;
        let jcfg = JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&elab.module, &elab.rc_plan, jcfg)?;
        Ok(Self {
            unit,
            jit,
            _staged: staged,
        })
    }
    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`").into())
    }
}

struct HeapFixture {
    ctx: RefCell<RtContext>,
    args: Vec<OwnedWord>,
    baseline_live: u64,
}
impl HeapFixture {
    fn new(ctx: RtContext, args: Vec<OwnedWord>) -> Self {
        let baseline_live = ctx.heap.live_objects();
        Self {
            ctx: RefCell::new(ctx),
            args,
            baseline_live,
        }
    }
}
impl Drop for HeapFixture {
    fn drop(&mut self) {
        let mut ctx = self.ctx.borrow_mut();
        for w in self.args.drain(..) {
            assert!(ctx.heap.release(w).is_ok(), "fixture release failed");
        }
        assert_eq!(ctx.heap.live_objects(), 0, "fixture leaked heap objects");
    }
}

fn invoke_expect_pos(jit: &JitModule, sym: SymId, fx_res: &Result<HeapFixture, String>) -> i64 {
    let Ok(fx) = fx_res else {
        assert!(fx_res.is_ok(), "setup failed: {:?}", fx_res.as_ref().err());
        return 0;
    };
    let mut ctx = fx.ctx.borrow_mut();
    let res = match fx.args.as_slice() {
        [a0] => jit.call_by_name_owned(sym, &mut ctx, &[a0]),
        [a0, a1, a2] => jit.call_by_name_owned(sym, &mut ctx, &[a0, a1, a2]),
        [a0, a1, a2, a3] => jit.call_by_name_owned(sym, &mut ctx, &[a0, a1, a2, a3]),
        _ => {
            let refs: Vec<&OwnedWord> = fx.args.iter().collect();
            jit.call_by_name_owned(sym, &mut ctx, &refs)
        }
    };
    assert!(res.is_ok(), "JIT call failed: {:?}", res.err());
    if let Ok(out) = res {
        let val = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_int())
            .unwrap_or(0);
        assert!(ctx.heap.release(out).is_ok(), "heap release failed");
        assert_eq!(
            ctx.heap.live_objects(),
            fx.baseline_live,
            "heap leak in PMU call"
        );
        assert!(val > 0, "non-positive result val={val}");
        black_box(val)
    } else {
        0
    }
}

fn assert_report(rep: &ScalingReport, bytes: BytesExpectation, max_w: f64, max_b: f64) -> TestRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_flagship_apps_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes)?;
    assert!(
        rep.work_ratio <= max_w,
        "{} work {:.2}x > {max_w:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_b, "{} bytes {br:.2}x > {max_b:.2}x", rep.name);
    }
    Ok(())
}

fn gen_html_cards(n: usize) -> String {
    let mut s = String::with_capacity(n * 88 + 32);
    s.push_str("<section id=\"root\" class=\"grid\">");
    for i in 0..n {
        let _ = write!(
            s,
            "<div id=\"c{i}\" class=\"card\"><span id=\"t{i}\" class=\"lbl\">item</span><p class=\"val\">ok</p></div>"
        );
    }
    s.push_str("</section>");
    s
}

const BROWSER_CSS: &str = concat!(
    ".grid { display: flex; flex-direction: column; gap: 4px; padding: 6px; } ",
    ".card { display: flex; flex-direction: row; width: 200px; height: 60px; padding: 4px; gap: 6px; } ",
    ".lbl { width: 64px; height: 24px; margin: 2px; } .val { width: 50px; height: 24px; margin: 2px; }"
);

fn gen_csv_rows(n: usize) -> String {
    let mut s = String::with_capacity(n * 32 + 24);
    s.push_str("dept,amount,note\n");
    for i in 0..n {
        let amt = (i.wrapping_mul(37).wrapping_add(13)) % 500;
        let _ = writeln!(s, "d{:02},{amt},\"row,{i}\"", i % 16);
    }
    s
}

fn gen_graph_edges(n: usize) -> String {
    let mut s = String::with_capacity(n * 40 + 16);
    let _ = writeln!(s, "V={n}");
    for u in 0..n {
        let base = (u / 8) * 8;
        let clen = (base + 8).min(n) - base;
        let _ = writeln!(s, "{u} {} {}", base + ((u - base + 1) % clen), 1 + (u % 7));
        if u + 3 < n {
            let _ = writeln!(s, "{u} {} {}", u + 3, 2 + (u % 5));
        }
        if u + 9 < n {
            let _ = writeln!(s, "{u} {} {}", u + 9, 3 + (u % 9));
        }
    }
    s
}

fn alloc_str(ctx: &mut RtContext, s: &str) -> Result<OwnedWord, String> {
    ctx.heap.alloc_rope_str_owned(s).map_err(|e| e.to_string())
}

fn build_browser_full_fixture(n: usize) -> Result<HeapFixture, String> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let h = alloc_str(&mut ctx, &gen_html_cards(n))?;
    let c = alloc_str(&mut ctx, BROWSER_CSS)?;
    Ok(HeapFixture::new(ctx, vec![h, c, OwnedWord::int(960)]))
}

fn build_browser_reflow_fixture(jit: &CompiledBenchJit, n: usize) -> Result<HeapFixture, String> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (h, c, vp) = (
        alloc_str(&mut ctx, &gen_html_cards(n))?,
        alloc_str(&mut ctx, BROWSER_CSS)?,
        OwnedWord::int(960),
    );
    let s_prep = jit.sym("bench_prep_state").map_err(|e| e.to_string())?;
    let s_find = jit.sym("bench_find_target").map_err(|e| e.to_string())?;
    let state = jit
        .jit
        .call_by_name_owned(s_prep, &mut ctx, &[&h, &c, &vp])
        .map_err(|e| e.to_string())?;
    let tid = alloc_str(&mut ctx, &format!("t{}", n / 2))?;
    let nid = jit
        .jit
        .call_by_name_owned(s_find, &mut ctx, &[&state, &tid])
        .map_err(|e| e.to_string())?;
    for w in [h, c, vp, tid] {
        ctx.heap.release(w).map_err(|e| e.to_string())?;
    }
    let su = alloc_str(&mut ctx, "width: 72px;")?;
    let tu = alloc_str(&mut ctx, "done")?;
    Ok(HeapFixture::new(ctx, vec![state, nid, su, tu]))
}

fn build_single_str_fixture(payload: &str) -> Result<HeapFixture, String> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let w = alloc_str(&mut ctx, payload)?;
    Ok(HeapFixture::new(ctx, vec![w]))
}

fn gen_mismatched_html(n: usize) -> String {
    let mut s = String::with_capacity(n * 12);
    for _ in 0..n {
        s.push_str("<div>");
    }
    for _ in 0..n {
        s.push_str("</span>");
    }
    s
}

fn build_browser_mismatch_fixture(n: usize) -> Result<HeapFixture, String> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let h = alloc_str(&mut ctx, &gen_mismatched_html(n))?;
    Ok(HeapFixture::new(ctx, vec![h]))
}

const BROWSER_GLUE: &str = r#"
import css_parse.{parse_css};
import html.{dom_find_by_id, parse_html};
import layout.{LayoutState, layout_full};
import reflow.{reflow_inline_style, reflow_text};

bench_browser_full(h: Utf8String, c: Utf8String, vp: int) -> int {
  st = layout_full(parse_html(h), parse_css(c), vp);
  st.dom.tags.len + st.recomputed
}
bench_browser_mismatch(h: Utf8String) -> int = parse_html(h).recovered_errors;
bench_prep_state(h: Utf8String, c: Utf8String, vp: int) -> LayoutState =
  layout_full(parse_html(h), parse_css(c), vp);
bench_find_target(st: LayoutState, tid: Utf8String) -> int =
  dom_find_by_id(st.dom, tid) else #notFound -> -1;
bench_browser_reflow(st: LayoutState, nid: int, su: Utf8String, tu: Utf8String) -> int {
  st1 = reflow_inline_style(st, nid, su);
  st2 = reflow_text(st1, nid, tu);
  if st1.early_cutoffs >= 1 && st2.early_cutoffs >= 2 && st1.recomputed <= 5 && st2.recomputed == 1 {
    st2.early_cutoffs * 100 + st1.recomputed
  } else { 0 }
}
main() -> int = 1;
"#;

const TABLE_GLUE: &str = r#"
import parse.{parse_delimited};
import query.{table_filter, table_group_by, table_order_by};

bench_table_pipeline(csv_src: Utf8String) -> int = match parse_delimited(csv_src, 44) {
  #parseError(_) -> 0,
  t0 -> match table_filter(t0, "amount >= 0") {
    #queryError(_) -> 0,
    t1 -> match table_order_by(t1, "amount", true) {
      #queryError(_) -> 0,
      t2 -> match table_group_by(t2, "dept", "amount") {
        #queryError(_) -> 0,
        t3 -> match table_order_by(t3, "sum", true) {
          #queryError(_) -> 0,
          t4 -> t2.n_rows + t4.n_rows,
        },
      },
    },
  },
};
main() -> int = 1;
"#;

const GRAPH_GLUE: &str = r#"
import csr.{parse_edge_list};
import dijkstra.{dijkstra_shortest_paths};
import scc_topo.{tarjan_scc};

bench_graph_pipeline(edge_src: Utf8String) -> int = match parse_edge_list(edge_src, true) {
  #graphError(_) -> 0,
  g -> match dijkstra_shortest_paths(g, 0) {
    #graphError(_) -> 0,
    d -> {
      scc = tarjan_scc(g);
      if d.dist.len == g.n_verts { g.n_verts + scc.comp_count } else { 0 }
    },
  },
};
main() -> int = 1;
"#;

#[test]
fn r9_flagship_apps_pmu_scaling_and_negative_controls() -> TestRes {
    let br_jit = CompiledBenchJit::compile_app("browser_layout", BROWSER_GLUE)?;
    let sym_br_full = br_jit.sym("bench_browser_full")?;
    let r_br_full = check_scaling(
        "r9_flagship_browser_full_64_to_512",
        64,
        3,
        build_browser_full_fixture,
        |fx| invoke_expect_pos(&br_jit.jit, sym_br_full, fx),
    )?;
    r_br_full.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_br_full,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    let sym_br_mm = br_jit.sym("bench_browser_mismatch")?;
    let r_br_mm = check_scaling(
        "r9_flagship_browser_mismatch_64_to_512",
        64,
        3,
        build_browser_mismatch_fixture,
        |fx| invoke_expect_pos(&br_jit.jit, sym_br_mm, fx),
    )?;
    r_br_mm.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_br_mm,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    let sym_br_reflow = br_jit.sym("bench_browser_reflow")?;
    let r_br_reflow = check_scaling(
        "r9_flagship_browser_reflow_64_to_512",
        64,
        3,
        |n| build_browser_reflow_fixture(&br_jit, n),
        |fx| invoke_expect_pos(&br_jit.jit, sym_br_reflow, fx),
    )?;
    r_br_reflow.assert_work(WorkExpectation::Sublinear {
        max_ratio: SUBLINEAR_CAP,
    })?;
    assert_report(
        &r_br_reflow,
        BytesExpectation::MustAllocate,
        SUBLINEAR_CAP,
        SUBLINEAR_CAP,
    )?;

    let tq_jit = CompiledBenchJit::compile_app("table_query", TABLE_GLUE)?;
    let sym_tq = tq_jit.sym("bench_table_pipeline")?;
    let r_tq = check_scaling(
        "r9_flagship_table_query_128_to_1024",
        128,
        3,
        |n| build_single_str_fixture(&gen_csv_rows(n)),
        |fx| invoke_expect_pos(&tq_jit.jit, sym_tq, fx),
    )?;
    r_tq.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_tq,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    let ge_jit = CompiledBenchJit::compile_app("graph_engine", GRAPH_GLUE)?;
    let sym_ge = ge_jit.sym("bench_graph_pipeline")?;
    let r_ge = check_scaling(
        "r9_flagship_graph_dijkstra_scc_64_to_512",
        64,
        3,
        |n| build_single_str_fixture(&gen_graph_edges(n)),
        |fx| invoke_expect_pos(&ge_jit.jit, sym_ge, fx),
    )?;
    r_ge.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_ge,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    let neg_quad = check_scaling(
        "r9_flagship_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..black_box(n) {
                for j in 0..black_box(n) {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    assert!(matches!(
        r_br_full.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        r_tq.assert_work(WorkExpectation::Sublinear {
            max_ratio: SUBLINEAR_CAP
        }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
