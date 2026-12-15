//! Pinned hardware-PMU `1x -> 8x` scaling verification suite for `R9-01a/lsp-scale`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//!
//! Pre-compiles all 16 self-hosted `R9-01a` pure-Zed modules (`lsp_core*` +
//! `lsp_handlers*` + `agent_api*` + `lsp_tests*`) via Cranelift JIT once outside
//! measured closures, pre-allocates `1x -> 8x` handles on `RtHeap` (`live_objects() == 0`
//! verified on every call and `Drop`, zero interior mutability, asserting `val > 0` on
//! every driver), and verifies:
//! 1. Unrelated-unit body edit (`128 -> 1,024` units): `CompileDag` early cutoff +
//!    single-atom hot patch scales sublinearly (`<= 2.0x` work and `<= 2.0x` bytes);
//! 2. Cold workspace open + fast dev link + semantic index + `--duplicates` (`128 -> 1,024`
//!    units): strictly linear (`MustAllocate`, `<= 9.0x` work and bytes);
//! 3. Hot-path `hover` + `definition` + `--by-hash` (`1,024 -> 8,192` symbols): sublinear
//!    (`<= 2.0x` work) with strict `ExpectZero` (`0 -> 0 B`);
//! 4. Negative controls proving `WorkLimitExceeded` (quadratic), `UnexpectedAllocation`
//!    (allocating under `ExpectZero`), and `SublinearLimitExceeded` (linear full scan
//!    under `WorkExpectation::Sublinear { max_ratio: 2.0 }`) all fail deterministically.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, DiagFormat, SyntaxMode, compile_source_with_mode};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const ALL_R9_01A_MODULES: &[&str] = &[
    "zed/tooling/lsp_core/dag.zed",
    "zed/tooling/lsp_core/unit_image.zed",
    "zed/tooling/lsp_core.zed",
    "zed/tooling/lsp_handlers/hover_inlay.zed",
    "zed/tooling/lsp_handlers/tokens_nav.zed",
    "zed/tooling/lsp_handlers/watch_probes.zed",
    "zed/tooling/lsp_handlers/semantic_query.zed",
    "zed/tooling/lsp_handlers.zed",
    "zed/tooling/agent_api/repair_rpc.zed",
    "zed/tooling/agent_api/mcp_stdio.zed",
    "zed/tooling/agent_api/semantic_diff.zed",
    "zed/tooling/agent_api/evals_harness.zed",
    "zed/tooling/agent_api.zed",
    "zed/tooling/lsp_tests/protocol_suite.zed",
    "zed/tooling/lsp_tests/agent_mcp_suite.zed",
    "zed/tooling/lsp_tests.zed",
];

struct CompiledScaleHarness {
    jit: JitModule,
    fn_build_dag: FuncId,
    fn_build_img: FuncId,
    fn_host_base: FuncId,
    fn_body_edit: FuncId,
    fn_cold_open: FuncId,
    fn_build_spans: FuncId,
    fn_build_defs: FuncId,
    fn_build_hidx: FuncId,
    fn_hot_queries: FuncId,
    fn_linear_scan_neg: FuncId,
}

struct OwnedTriple {
    ctx: RtContext,
    a: Option<OwnedWord>,
    b: Option<OwnedWord>,
    c: Option<OwnedWord>,
}

impl Drop for OwnedTriple {
    fn drop(&mut self) {
        if let Some(w) = self.c.take() {
            let _ = self.ctx.heap.release(w);
        }
        if let Some(w) = self.b.take() {
            let _ = self.ctx.heap.release(w);
        }
        if let Some(w) = self.a.take() {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(self.ctx.heap.live_objects(), 0, "OwnedTriple leaked RtHeap");
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn find_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == sym)
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing residual function `{name}`").into())
}

fn compile_harness() -> Result<CompiledScaleHarness, Box<dyn Error>> {
    let mut src = String::new();
    for &rel in ALL_R9_01A_MODULES {
        src.push_str(&fs::read_to_string(repo_root().join(rel))?);
        src.push('\n');
    }
    src.push_str(
        r#"

b_build_dag(n: int) -> LspDag = dag_build_workspace_linear(n);
b_build_img(n: int) -> UnitImage = unit_image_build_table(n);
b_host_base() -> HostBaseImage = host_base_default();
b_body_edit(dag: LspDag, img: UnitImage, host: HostBaseImage, uid: int) -> int =
    lspt_bench_unrelated_body_edit(dag, img, host, uid);
b_cold_open(n: int) -> int = lspt_bench_cold_open_and_index(n);
b_build_spans(n: int) -> SpanFactIndex = hov_build_synthetic_index(n);
b_build_defs(n: int) -> DefIndex = def_build_synthetic_index(n);
b_build_hidx(n: int) -> AlphaHashIndex = sq_build_synthetic_hash_index(n);
b_hot_queries(spans: SpanFactIndex, defs: DefIndex, hidx: AlphaHashIndex, seed: int) -> int =
    lspt_bench_hot_queries_zero_alloc(spans, defs, hidx, seed);
b_linear_scan_neg(spans: SpanFactIndex) -> int = lspt_bench_linear_full_scan_neg(spans);
main() -> int = 0;
"#,
    );
    let mut unit = compile_source_with_mode(
        "r9_lsp_scale_bench",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let fn_build_dag = find_func(&unit, "b_build_dag")?;
    let fn_build_img = find_func(&unit, "b_build_img")?;
    let fn_host_base = find_func(&unit, "b_host_base")?;
    let fn_body_edit = find_func(&unit, "b_body_edit")?;
    let fn_cold_open = find_func(&unit, "b_cold_open")?;
    let fn_build_spans = find_func(&unit, "b_build_spans")?;
    let fn_build_defs = find_func(&unit, "b_build_defs")?;
    let fn_build_hidx = find_func(&unit, "b_build_hidx")?;
    let fn_hot_queries = find_func(&unit, "b_hot_queries")?;
    let fn_linear_scan_neg = find_func(&unit, "b_linear_scan_neg")?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let residual_mod = res.residual_module.clone();
    let residual_rc = res.residual_rc_plan.clone();
    let jit = JitModule::compile(
        &residual_mod,
        &residual_rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut unit.interner),
        },
    )?;
    Ok(CompiledScaleHarness {
        jit,
        fn_build_dag,
        fn_build_img,
        fn_host_base,
        fn_body_edit,
        fn_cold_open,
        fn_build_spans,
        fn_build_defs,
        fn_build_hidx,
        fn_hot_queries,
        fn_linear_scan_neg,
    })
}

fn call_i64_checked(
    jit: &JitModule,
    func: FuncId,
    ctx: &mut RtContext,
    args: &[&OwnedWord],
) -> i64 {
    let live_before = ctx.heap.live_objects();
    let out = jit.call_func_owned(func, ctx, args).ok();
    let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
    if let Some(owned) = out {
        let _ = ctx.heap.release(owned);
    }
    assert!(val > 0, "scaling driver returned non-positive value {val}");
    assert_eq!(ctx.heap.live_objects(), live_before, "RtHeap leak detected");
    black_box(val)
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r9_lsp_scale_bench] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn bench_unrelated_body_edit(h: &CompiledScaleHarness) -> BenchRes {
    let build_one = |n: i64| -> Result<OwnedTriple, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let arg = OwnedWord::int(n);
        let dag = h.jit.call_func_owned(h.fn_build_dag, &mut ctx, &[&arg])?;
        let img = h.jit.call_func_owned(h.fn_build_img, &mut ctx, &[&arg])?;
        let host = h.jit.call_func_owned(h.fn_host_base, &mut ctx, &[])?;
        Ok(OwnedTriple {
            ctx,
            a: Some(dag),
            b: Some(img),
            c: Some(host),
        })
    };
    let mut small = build_one(128)?;
    let mut large = build_one(1024)?;
    let uid = OwnedWord::int(0);
    let rep = check_scaling(
        "r9_lsp_unrelated_body_edit_128_to_1024",
        128,
        8,
        |n| n > 128,
        |&is_large| {
            let p = if is_large { &mut large } else { &mut small };
            let (Some(dag), Some(img), Some(host)) = (p.a.as_ref(), p.b.as_ref(), p.c.as_ref())
            else {
                return black_box(0i64);
            };
            call_i64_checked(&h.jit, h.fn_body_edit, &mut p.ctx, &[dag, img, host, &uid])
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
    assert!(
        br <= 2.0,
        "unrelated body edit bytes {:.2}x > sublinear 2.0x",
        br
    );
    Ok(())
}

fn bench_cold_open_and_index(h: &CompiledScaleHarness) -> BenchRes {
    let rep = check_scaling_fresh(
        "r9_lsp_cold_open_and_index_128_to_1024",
        128,
        8,
        |n| (OwnedWord::int(n as i64), RtContext::default()),
        |(arg, mut ctx)| {
            let val = call_i64_checked(&h.jit, h.fn_cold_open, &mut ctx, &[&arg]);
            assert_eq!(ctx.heap.live_objects(), 0, "RtHeap leak in cold open bench");
            (ctx, val)
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.work_ratio < HARD_LIMIT_RATIO);
    assert!(
        !rep.above_preferred,
        "{} work {:.2}x > preferred {:.1}x",
        rep.name, rep.work_ratio, PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > preferred {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

fn bench_hot_queries_zero_alloc(h: &CompiledScaleHarness) -> BenchRes {
    let build_one = |n: i64| -> Result<OwnedTriple, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let arg = OwnedWord::int(n);
        let spans = h.jit.call_func_owned(h.fn_build_spans, &mut ctx, &[&arg])?;
        let defs = h.jit.call_func_owned(h.fn_build_defs, &mut ctx, &[&arg])?;
        let hidx = h.jit.call_func_owned(h.fn_build_hidx, &mut ctx, &[&arg])?;
        Ok(OwnedTriple {
            ctx,
            a: Some(spans),
            b: Some(defs),
            c: Some(hidx),
        })
    };
    let mut small = build_one(1024)?;
    let mut large = build_one(8192)?;
    let rep = check_scaling(
        "r9_lsp_hot_queries_zero_alloc_1024_to_8192",
        1024,
        8,
        |n| (n > 1024, OwnedWord::int(n as i64)),
        |(is_large, seed)| {
            let p = if *is_large { &mut large } else { &mut small };
            let (Some(sp), Some(df), Some(hx)) = (p.a.as_ref(), p.b.as_ref(), p.c.as_ref()) else {
                return black_box(0i64);
            };
            call_i64_checked(&h.jit, h.fn_hot_queries, &mut p.ctx, &[sp, df, hx, seed])
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn verify_negative_controls(h: &CompiledScaleHarness) -> BenchRes {
    // 1. Quadratic loop must fail `check_scaling` with `WorkLimitExceeded`.
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_r9_lsp_scale",
        64,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 31) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // 2. Heap-allocating workload must fail `ExpectZero` with `UnexpectedAllocation`.
    let neg_alloc = check_scaling(
        "neg_ctrl_alloc_under_expect_zero_r9_lsp_scale",
        64,
        8,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 3. Linear full-span scan must fail `Sublinear { max_ratio: 2.0 }` with `SublinearLimitExceeded`.
    let build_spans = |n: i64| -> Result<OwnedTriple, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let arg = OwnedWord::int(n);
        let spans = h.jit.call_func_owned(h.fn_build_spans, &mut ctx, &[&arg])?;
        Ok(OwnedTriple {
            ctx,
            a: Some(spans),
            b: None,
            c: None,
        })
    };
    let mut small = build_spans(128)?;
    let mut large = build_spans(1024)?;
    let neg_sub = check_scaling(
        "neg_ctrl_linear_full_scan_r9_lsp_scale",
        128,
        8,
        |n| n > 128,
        |&is_large| {
            let p = if is_large { &mut large } else { &mut small };
            let Some(sp) = p.a.as_ref() else {
                return black_box(0i64);
            };
            call_i64_checked(&h.jit, h.fn_linear_scan_neg, &mut p.ctx, &[sp])
        },
    )?;
    log_report(&neg_sub);
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

#[test]
fn r9_lsp_scale_all_benchmarks_and_negative_controls() -> BenchRes {
    let h = compile_harness()?;
    bench_unrelated_body_edit(&h)?;
    bench_cold_open_and_index(&h)?;
    bench_hot_queries_zero_alloc(&h)?;
    verify_negative_controls(&h)
}
