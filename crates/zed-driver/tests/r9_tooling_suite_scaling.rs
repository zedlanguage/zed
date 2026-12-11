//! Pinned hardware-PMU `1x -> 8x` scaling verification suite for `R9-01b/tooling-suite`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//!
//! Pre-compiles ALL 21 `R9-01b` modules for the unified sweep plus a closure-free lookup
//! harness (`verdict_cache.zed` + `merge_driver.zed`, `live_objects() == 0` in `Drop`):
//! 1. Linear `O(N)` (`<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`) unified sweep
//!    and live Rust canonical formatter (`format_source_verified`, `64 -> 512` items);
//! 2. `O(1)` (`<= 1.5x`, strict `ExpectZero` `0 -> 0 B`) clean-merge table lookup and
//!    `O(log N)` (`<= 2.0x` work, `MustAllocate <= 1.5x` bytes) production `VerdictCache`
//!    lookup + colliding-digest negative control (`> 2.0x`);
//! 3. Negative controls proving quadratic (`WorkLimitExceeded`), allocating under `ExpectZero`
//!    (`UnexpectedAllocation`), and linear pure-Zed full scan under `Sublinear` all fail.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::Path;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, compile_source_with_mode,
    format_source_verified_with_mode,
};
use zed_rt::{OwnedWord, RtContext};
use zed_syntax::SyntaxMode;
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const ALL_R9_01B_MODULES: &[&str] = &[
    "zed/tooling/repl/parse.zed",
    "zed/tooling/repl/session.zed",
    "zed/tooling/repl/session_commit.zed",
    "zed/tooling/repl.zed",
    "zed/tooling/doc_cover/doc_gen.zed",
    "zed/tooling/doc_cover/verdict_cache.zed",
    "zed/tooling/doc_cover/test_shrink.zed",
    "zed/tooling/doc_cover/cover_mutate.zed",
    "zed/tooling/doc_cover.zed",
    "zed/tooling/sketchbook/notebook.zed",
    "zed/tooling/sketchbook/dag_margin.zed",
    "zed/tooling/sketchbook/live_doc.zed",
    "zed/tooling/sketchbook/vscode_proto.zed",
    "zed/tooling/sketchbook.zed",
    "zed/tooling/live_debug/timeline.zed",
    "zed/tooling/live_debug/replay_edit.zed",
    "zed/tooling/live_debug/provenance.zed",
    "zed/tooling/live_debug/nan_origin.zed",
    "zed/tooling/live_debug.zed",
    "zed/tooling/tooling_tests/merge_driver.zed",
    "zed/tooling/tooling_tests/cross_compose.zed",
    "zed/tooling/tooling_tests.zed",
];

const LOOKUP_MODULES: &[&str] = &[
    "zed/tooling/doc_cover/verdict_cache.zed",
    "zed/tooling/tooling_tests/merge_driver.zed",
];

const LOOKUP_WRAPPERS: &str = r#"
ts_build_vc_prod(count: int, collide: bool) -> VerdictCache = verdict_cache_bench_build(count, collide);
ts_lookup_vc_prod(c: VerdictCache, count: int, collide: bool) -> int = verdict_cache_bench_lookup(c, count, collide);
ts_build_md_keys(cap: int, count: int) -> [int] = md_clean_table_build(cap, count)[0];
ts_build_md_vals(cap: int, count: int) -> [int] = md_clean_table_build(cap, count)[1];
local ts_md_o1_step(md_k: [int], md_v: [int], md_m: int, md_cnt: int, rem: int, acc: int) -> int =
    if rem <= 0 { acc }
    else {
        mi = ((rem * 53) mod md_cnt) else #divByZero -> 0;
        mv = md_clean_table_lookup_o1(md_k, md_v, md_m, mi + 1);
        ts_md_o1_step(md_k, md_v, md_m, md_cnt, rem - 1, acc + mv)
    };
ts_lookup_md_o1(md_k: [int], md_v: [int], md_m: int, md_cnt: int) -> int =
    if md_cnt <= 0 { -1 } else { ts_md_o1_step(md_k, md_v, md_m, md_cnt, 128, 1) };
local ts_lin_step(xs: [int], i: int, n: int, acc: int) -> int =
    if i >= n { acc }
    else {
        v = xs[i] else #outOfBounds -> 0;
        ts_lin_step(xs, i + 1, n, (acc + abs(v) + 1) mod 1000000007)
    };
ts_lookup_lin_neg(xs: [int]) -> int = if xs.len <= 0 { -1 } else { ts_lin_step(xs, 0, xs.len, 1) };
main() -> int = 0;
"#;

struct CompiledHarness {
    jit_sweep: JitModule,
    fn_sweep: FuncId,
    jit_look: JitModule,
    fn_md_o1: FuncId,
    fn_vc_build: FuncId,
    fn_vc_look: FuncId,
    fn_lin_neg: FuncId,
    fn_md_keys: FuncId,
    fn_md_vals: FuncId,
}

struct OwnedLookupFx {
    ctx: RtContext,
    vc: Option<OwnedWord>,
    md_k: Option<OwnedWord>,
    md_v: Option<OwnedWord>,
    mask: i64,
    count: i64,
    live: u64,
}

impl Drop for OwnedLookupFx {
    fn drop(&mut self) {
        for w in [self.md_v.take(), self.md_k.take(), self.vc.take()]
            .into_iter()
            .flatten()
        {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(self.ctx.heap.live_objects(), 0, "OwnedLookupFx leaked");
    }
}

fn find_fn(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let elab = unit.elaborated().ok_or("missing elaborated module")?;
    let sym = unit.interner.get(name).ok_or("missing symbol")?;
    elab.module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == sym)
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing func `{name}`").into())
}

fn compile_unit_jit(
    label: &str,
    rels: &[&str],
    tail: &str,
) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut src = String::new();
    for &rel in rels {
        src.push_str(&fs::read_to_string(root.join(rel))?);
        src.push('\n');
    }
    src.push_str(tail);
    let mut unit =
        compile_source_with_mode(label, &src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated module")?;
    let (m, rc) = (elab.module.clone(), elab.rc_plan.clone());
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: AtomTable::from_interner(&mut unit.interner),
    };
    Ok((unit, JitModule::compile(&m, &rc, cfg)?))
}

fn compile_harness() -> Result<CompiledHarness, Box<dyn Error>> {
    let (us, jit_sweep) = compile_unit_jit(
        "r9_ts_sweep.zed",
        ALL_R9_01B_MODULES,
        "\nmain() -> int = 0;\n",
    )?;
    let (ul, jit_look) = compile_unit_jit("r9_ts_look.zed", LOOKUP_MODULES, LOOKUP_WRAPPERS)?;
    Ok(CompiledHarness {
        jit_sweep,
        fn_sweep: find_fn(&us, "ts_bench_unified_sweep_linear")?,
        jit_look,
        fn_md_o1: find_fn(&ul, "ts_lookup_md_o1")?,
        fn_vc_build: find_fn(&ul, "ts_build_vc_prod")?,
        fn_vc_look: find_fn(&ul, "ts_lookup_vc_prod")?,
        fn_lin_neg: find_fn(&ul, "ts_lookup_lin_neg")?,
        fn_md_keys: find_fn(&ul, "ts_build_md_keys")?,
        fn_md_vals: find_fn(&ul, "ts_build_md_vals")?,
    })
}

fn log_rep(r: &ScalingReport) {
    eprintln!(
        "[r9_tooling_suite_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        r.name,
        r.metric,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large,
    );
}

fn assert_linear(r: &ScalingReport, be: BytesExpectation) -> BenchRes {
    log_rep(r);
    r.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    r.assert_bytes(be)?;
    assert!(
        r.work_ratio < HARD_LIMIT_RATIO,
        "{} {:.2}x",
        r.name,
        r.work_ratio
    );
    if !cfg!(debug_assertions) {
        assert!(!r.above_preferred, "{} {:.2}x", r.name, r.work_ratio);
        if let Some(br) = r.bytes_ratio {
            assert!(br <= PREFERRED_RATIO, "{} bytes {br:.2}x", r.name);
        }
    }
    Ok(())
}

fn call_pos(
    jit: &JitModule,
    fid: FuncId,
    ctx: &mut RtContext,
    args: &[&OwnedWord],
    live: u64,
) -> i64 {
    let out = jit.call_func_owned(fid, ctx, args).ok();
    let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
    if let Some(w) = out {
        let _ = ctx.heap.release(w);
    }
    assert!(val > 0, "expected positive benchmark sum, got {val}");
    assert_eq!(ctx.heap.live_objects(), live);
    black_box(val)
}

fn make_fx(h: &CompiledHarness, count: usize, collide: bool) -> OwnedLookupFx {
    let cap = (count * 2).next_power_of_two() as i64;
    let (cap_w, cnt_w, col_w) = (
        OwnedWord::int(cap),
        OwnedWord::int(count as i64),
        OwnedWord::bool(collide),
    );
    let mut ctx = RtContext::default();
    let vc = h
        .jit_look
        .call_func_owned(h.fn_vc_build, &mut ctx, &[&cnt_w, &col_w])
        .ok();
    let md_k = h
        .jit_look
        .call_func_owned(h.fn_md_keys, &mut ctx, &[&cap_w, &cnt_w])
        .ok();
    let md_v = h
        .jit_look
        .call_func_owned(h.fn_md_vals, &mut ctx, &[&cap_w, &cnt_w])
        .ok();
    let live = ctx.heap.live_objects();
    assert!(vc.is_some() && md_k.is_some() && md_v.is_some() && live > 0);
    OwnedLookupFx {
        ctx,
        vc,
        md_k,
        md_v,
        mask: cap - 1,
        count: count as i64,
        live,
    }
}

fn call_md_o1(h: &CompiledHarness, fx: &mut OwnedLookupFx) -> i64 {
    let (Some(mk), Some(mv)) = (fx.md_k.as_ref(), fx.md_v.as_ref()) else {
        return black_box(-1);
    };
    let (mw, cw) = (OwnedWord::int(fx.mask), OwnedWord::int(fx.count));
    call_pos(
        &h.jit_look,
        h.fn_md_o1,
        &mut fx.ctx,
        &[mk, mv, &mw, &cw],
        fx.live,
    )
}

fn call_vc(h: &CompiledHarness, fx: &mut OwnedLookupFx, collide: bool) -> i64 {
    let Some(vc) = fx.vc.as_ref() else {
        return black_box(-1);
    };
    let (cw, col_w) = (OwnedWord::int(fx.count), OwnedWord::bool(collide));
    call_pos(
        &h.jit_look,
        h.fn_vc_look,
        &mut fx.ctx,
        &[vc, &cw, &col_w],
        fx.live,
    )
}

fn bench_linear_workloads(h: &CompiledHarness) -> BenchRes {
    let mut ctx = RtContext::default();
    let r_sweep = check_scaling(
        "r9_tooling_suite_unified_sweep_64_to_512",
        64,
        8,
        |n| n as i64,
        |&n| call_pos(&h.jit_sweep, h.fn_sweep, &mut ctx, &[&OwnedWord::int(n)], 0),
    )?;
    assert_linear(&r_sweep, BytesExpectation::MustAllocate)?;

    let r_fmt = check_scaling(
        "r9_tooling_suite_canon_fmt_64_to_512",
        64,
        8,
        |n| {
            let mut s = String::with_capacity(n * 42);
            for i in 0..n {
                s.push_str(&format!("f_{i}(x:int)->int = x+{};\n", (i % 97) + 1));
            }
            s
        },
        |src| {
            let out = format_source_verified_with_mode("bench_fmt.zed", src, SyntaxMode::DotAssign);
            assert!(out.is_ok(), "format_source_verified failed");
            black_box(out.map_or(0, |o| o.formatted.len()))
        },
    )?;
    assert_linear(&r_fmt, BytesExpectation::MustAllocate)
}

fn bench_verdict_prod_and_collide(
    h: &CompiledHarness,
    s: &mut OwnedLookupFx,
    l: &mut OwnedLookupFx,
) -> BenchRes {
    let r_vc = check_scaling(
        "r9_tooling_suite_prod_verdict_lookup_1024_to_8192",
        1024,
        8,
        |n| n == 1024,
        |&sm| call_vc(h, if sm { &mut *s } else { &mut *l }, false),
    )?;
    log_rep(&r_vc);
    r_vc.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    r_vc.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = r_vc.bytes_ratio.ok_or("missing bytes_ratio")?;
    assert!(br <= 1.5, "prod verdict lookup bytes {br:.2}x > 1.5x");

    let (mut cs, mut cl) = (make_fx(h, 64, true), make_fx(h, 512, true));
    let neg_col = check_scaling(
        "neg_ctrl_verdict_cache_collide_64_to_512",
        64,
        5,
        |n| n == 64,
        |&sm| call_vc(h, if sm { &mut cs } else { &mut cl }, true),
    )?;
    assert!(
        neg_col
            .assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })
            .is_err(),
        "colliding bucket must fail Sublinear(2.0x), got {:.2}x",
        neg_col.work_ratio
    );
    Ok(())
}

fn bench_o1_and_sublinear_neg(h: &CompiledHarness) -> BenchRes {
    let (mut fx_s, mut fx_l) = (make_fx(h, 1024, false), make_fx(h, 8192, false));
    let r_md = check_scaling(
        "r9_tooling_suite_o1_merge_lookup_1024_to_8192",
        1024,
        8,
        |n| n == 1024,
        |&sm| call_md_o1(h, if sm { &mut fx_s } else { &mut fx_l }),
    )?;
    log_rep(&r_md);
    r_md.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    r_md.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!((r_md.bytes_small, r_md.bytes_large), (0, 0));
    bench_verdict_prod_and_collide(h, &mut fx_s, &mut fx_l)?;

    let neg_sub = check_scaling(
        "neg_ctrl_linear_scan_under_sublinear_r9_tooling_suite",
        1024,
        8,
        |n| n == 1024,
        |&sm| {
            let fx = if sm { &mut fx_s } else { &mut fx_l };
            let Some(mk) = fx.md_k.as_ref() else {
                return black_box(-1);
            };
            call_pos(&h.jit_look, h.fn_lin_neg, &mut fx.ctx, &[mk], fx.live)
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    Ok(())
}

fn verify_negative_controls() -> BenchRes {
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_r9_tooling_suite",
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

    let neg_alloc = check_scaling(
        "neg_ctrl_alloc_under_expect_zero_r9_tooling_suite",
        64,
        8,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    eprintln!("[r9_tooling_suite_scaling] all 3 negative controls PASS");
    Ok(())
}

#[test]
fn r9_tooling_suite_pmu_scaling_and_negative_controls() -> BenchRes {
    let h = compile_harness()?;
    bench_linear_workloads(&h)?;
    bench_o1_and_sublinear_neg(&h)?;
    verify_negative_controls()
}
