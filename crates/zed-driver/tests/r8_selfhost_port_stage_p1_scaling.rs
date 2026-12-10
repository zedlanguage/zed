#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling suite for the `zed/selfhost/stage/` Part-1 port
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Covers:
//! 1. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) `analyze_bta`, `mix_module`,
//!    `shake_residual_module_default`, and `plan_reactivity`.
//! 2. Constant `O(1)` (`<= 1.5x`, `ExpectZero`) `bta_summary_is_static` and `rt_cache_lookup_hex`.
//! 3. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and
//!    `SublinearLimitExceeded` fail closed.

#[expect(dead_code, reason = "shared helper module")]
#[path = "r8_selfhost_port_stage_p1/helpers.rs"]
mod helpers;

use std::error::Error;

use helpers::{SplitStageOracle, StageOracle, bytes_val};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_driver::kernel_to_word;
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirType, encode_binary, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;

const LINEAR_GLUE: &str = r#"//! Linear `1x -> 8x` scaling probes for `bta`, `mix`, `tree_shake`, and `reactive`.
import stage.tests.probe_bta.{BtaFixture, bench_decode_bta, bench_run_bta};
import stage.tests.probe_core.{bench_decode_zir, bench_tree_shake};
import stage.tests.probe_mix.{MixFixture, bench_decode_mix, bench_run_mix};
import stage.tests.probe_reactive.{bench_decode_reactive, bench_run_reactive};
import zir.ir.{ZirModule};

/// Decodes BTA fixture outside measured closure.
dec_bta(bs: [int]) -> BtaFixture | #none = bench_decode_bta(bs);

/// Measures `analyze_bta` over a pre-decoded `BtaFixture`.
run_bta(fx: BtaFixture | #none) -> int = bench_run_bta(fx);

/// Decodes `mix` fixture outside measured closure.
dec_mix(bs: [int]) -> MixFixture | #none = bench_decode_mix(bs);

/// Measures `mix_module` over a pre-decoded `MixFixture`.
run_mix(fx: MixFixture | #none) -> int = bench_run_mix(fx);

/// Decodes `ZirModule` for tree-shake outside measured closure.
dec_shake(bs: [int]) -> ZirModule | #none = bench_decode_zir(bs);

/// Measures `shake_residual_module_default` on a pre-decoded `ZirModule`.
run_shake(m: ZirModule | #none) -> int = bench_tree_shake(m);

/// Decodes `ZirModule` for reactive planner outside measured closure.
dec_react(bs: [int]) -> ZirModule | #none = bench_decode_reactive(bs);

/// Measures `plan_reactivity` on a pre-decoded `ZirModule`.
run_react(m: ZirModule | #none) -> int = bench_run_reactive(m, 1);

/// Entry point.
main() -> int {
  1
}
"#;

const O1_BTA_GLUE: &str = r#"//! `O(1)` zero-allocation `BtaSummary` lookup harness (shared interner for setup + query).
import stage.bta.types.{BtaSummary};
import stage.tests.probe_bta.{bench_bta_lookup_o1, bench_make_bta_summary};

/// Pre-computes a settled `BtaSummary` outside the measured `O(1)` lookup closure.
mk_bta_sum(bs: [int]) -> BtaSummary | #none = bench_make_bta_summary(bs);

/// Strictly `O(1)` zero-allocation `bta_summary_is_static` probe.
q_bta_o1(sum: BtaSummary | #none, vid: int) -> int = bench_bta_lookup_o1(sum, vid);

/// Entry point.
main() -> int {
  1
}
"#;

const O1_RT_GLUE: &str = r#"//! `O(1)` zero-allocation `RtCompileCache` hit harness (shared interner for setup + query).
import stage.tests.probe_rt_compile.{
  RtCacheBenchFixture,
  bench_build_rt_cache,
  bench_rt_cache_lookup_o1,
};

/// Pre-populates an `RtCompileCache` of `n` entries outside the measured `O(1)` hit closure.
mk_rt_cache(bs: [int], n: int) -> RtCacheBenchFixture | #none = bench_build_rt_cache(bs, n);

/// Strictly `O(1)` zero-allocation `rt_cache_lookup_hex` hit probe.
q_rt_o1(fx: RtCacheBenchFixture | #none) -> int = bench_rt_cache_lookup_o1(fx);

/// Entry point.
main() -> int {
  1
}
"#;

/// Builds an N-step linear arithmetic RVSDG chain `x + 1 + 1 + ... + 1` encoded to binary ZIR.
fn build_chain_zir_wire(n: usize) -> Result<Vec<u8>, Box<dyn Error>> {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(
        it.intern("chain"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, mut cur) = b.emit_load_param(rid, 0, int_f.clone(), sp)?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    for _ in 0..n {
        let (_, nxt) = b.emit_prim(rid, PrimOp::Add, &[cur, c1], int_f.clone(), sp)?;
        cur = nxt;
    }
    b.set_region_results(rid, &[cur])?;
    b.set_entry(fid);
    let m = b.finish();
    validate_module(&m)?;
    Ok(encode_binary(&m, &it)?)
}

/// Builds a module with `n` live + `n` dead functions for tree-shake linear scaling.
fn build_funcs_zir_wire(n: usize) -> Result<Vec<u8>, Box<dyn Error>> {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    for i in 0..(n * 2) {
        let (fid, rid, _) = b.begin_function(
            it.intern(&format!("fn_{i}")),
            &[ParamSpec::new(int_f.clone())],
            i < n,
            sp,
        )?;
        let (_, p0) = b.emit_load_param(rid, 0, int_f.clone(), sp)?;
        let (_, c) = b.emit_const(rid, ConstVal::Int(Int::from(i as i64)), int_f.clone(), sp)?;
        let (_, s) = b.emit_prim(rid, PrimOp::Add, &[p0, c], int_f.clone(), sp)?;
        b.set_region_results(rid, &[s])?;
        if i == 0 {
            b.set_entry(fid);
        }
    }
    let m = b.finish();
    validate_module(&m)?;
    Ok(encode_binary(&m, &it)?)
}

fn alloc_bytes(rt: &mut RtContext, bytes: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    Ok(kernel_to_word(rt, &bytes_val(bytes))?)
}

fn measure(
    sh: &StageOracle,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
    args: [&[&OwnedWord]; 2],
) -> Result<ScalingReport, Box<dyn Error>> {
    let sym = sh.sym(fn_name)?;
    let pick = |n: usize| if n == small_n { args[0] } else { args[1] };
    let reps = if cfg!(debug_assertions) { 3 } else { 5 };
    let rep = check_scaling(label, small_n, reps, pick, |a| {
        let v = sh
            .call_sym_owned(sym, rt, a)
            .ok()
            .and_then(|out| {
                let iv = out.as_ref(&rt.heap).ok().and_then(|r| r.as_int());
                let _ = rt.heap.release(out);
                iv
            })
            .unwrap_or(-1);
        assert!(v > 0, "{fn_name} returned {v}");
        black_box(v)
    })?;
    eprintln!(
        "[r8_selfhost_port_stage_p1_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.work_ratio < HARD_CAP,
        "{label} work {:.2}x >= {HARD_CAP}x",
        rep.work_ratio
    );
    Ok(rep)
}

fn check_linear(
    sh: &StageOracle,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
    args: [&[&OwnedWord]; 2],
) -> BenchRes {
    let rep = measure(sh, rt, label, fn_name, small_n, args)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        !rep.above_preferred && rep.work_ratio <= PREFERRED,
        "{label} work {:.2}x > {PREFERRED}x",
        rep.work_ratio
    );
    if let Some(b) = rep.bytes_ratio {
        assert!(b <= PREFERRED, "{label} bytes {b:.2}x > {PREFERRED}x");
    }
    Ok(())
}

fn release_all(rt: &mut RtContext, words: Vec<OwnedWord>) -> BenchRes {
    for w in words {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn scaling_stage_p1_bta_mix_tree_shake_and_reactive_linear() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 16 } else { 32 };
    let sh = StageOracle::compile_staged(
        "scale_linear",
        LINEAR_GLUE,
        &[
            "dec_bta",
            "run_bta",
            "dec_mix",
            "run_mix",
            "dec_shake",
            "run_shake",
            "dec_react",
            "run_react",
        ],
    )?;
    let mut rt = RtContext::default();
    let ch_s = alloc_bytes(&mut rt, &build_chain_zir_wire(small_n)?)?;
    let ch_l = alloc_bytes(&mut rt, &build_chain_zir_wire(small_n * 8)?)?;
    let fn_s = alloc_bytes(&mut rt, &build_funcs_zir_wire(small_n)?)?;
    let fn_l = alloc_bytes(&mut rt, &build_funcs_zir_wire(small_n * 8)?)?;

    let bta_s = sh.call_owned(&mut rt, "dec_bta", &[&ch_s])?;
    let bta_l = sh.call_owned(&mut rt, "dec_bta", &[&ch_l])?;
    check_linear(
        &sh,
        &mut rt,
        &format!("stage_p1_bta_{small_n}_to_{}", small_n * 8),
        "run_bta",
        small_n,
        [&[&bta_s][..], &[&bta_l][..]],
    )?;

    let mix_s = sh.call_owned(&mut rt, "dec_mix", &[&ch_s])?;
    let mix_l = sh.call_owned(&mut rt, "dec_mix", &[&ch_l])?;
    check_linear(
        &sh,
        &mut rt,
        &format!("stage_p1_mix_{small_n}_to_{}", small_n * 8),
        "run_mix",
        small_n,
        [&[&mix_s][..], &[&mix_l][..]],
    )?;

    let shk_s = sh.call_owned(&mut rt, "dec_shake", &[&fn_s])?;
    let shk_l = sh.call_owned(&mut rt, "dec_shake", &[&fn_l])?;
    check_linear(
        &sh,
        &mut rt,
        &format!("stage_p1_tree_shake_{small_n}_to_{}", small_n * 8),
        "run_shake",
        small_n,
        [&[&shk_s][..], &[&shk_l][..]],
    )?;

    let rct_s = sh.call_owned(&mut rt, "dec_react", &[&ch_s])?;
    let rct_l = sh.call_owned(&mut rt, "dec_react", &[&ch_l])?;
    check_linear(
        &sh,
        &mut rt,
        &format!("stage_p1_reactive_{small_n}_to_{}", small_n * 8),
        "run_react",
        small_n,
        [&[&rct_s][..], &[&rct_l][..]],
    )?;

    release_all(
        &mut rt,
        vec![
            ch_s, ch_l, fn_s, fn_l, bta_s, bta_l, mix_s, mix_l, shk_s, shk_l, rct_s, rct_l,
        ],
    )
}

fn measure_o1(
    sh: &SplitStageOracle,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
    args: [&[&OwnedWord]; 2],
) -> Result<ScalingReport, Box<dyn Error>> {
    let sym = sh.sym(fn_name)?;
    let pick = |n: usize| if n == small_n { args[0] } else { args[1] };
    let reps = if cfg!(debug_assertions) { 3 } else { 5 };
    let rep = check_scaling(label, small_n, reps, pick, |a| {
        let mut acc = 0_i64;
        for _ in 0..32 {
            let v = sh
                .call_query_sym(sym, rt, a)
                .ok()
                .and_then(|out| {
                    let iv = out.as_ref(&rt.heap).ok().and_then(|r| r.as_int());
                    let _ = rt.heap.release(out);
                    iv
                })
                .unwrap_or(-1);
            assert!(v > 0, "{fn_name} returned {v}");
            acc = acc.wrapping_add(v);
        }
        black_box(acc)
    })?;
    eprintln!(
        "[r8_selfhost_port_stage_p1_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    Ok(rep)
}

#[test]
fn scaling_stage_p1_o1_fast_paths_expect_zero() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 8 } else { 16 };
    let bta_sh = StageOracle::compile_split_staged(
        "scale_o1_bta",
        O1_BTA_GLUE,
        &["mk_bta_sum"],
        &["q_bta_o1"],
    )?;
    let rt_sh = StageOracle::compile_split_staged(
        "scale_o1_rt",
        O1_RT_GLUE,
        &["mk_rt_cache"],
        &["q_rt_o1"],
    )?;
    let mut rt = RtContext::default();

    let ch_s = alloc_bytes(&mut rt, &build_chain_zir_wire(small_n * 2)?)?;
    let ch_l = alloc_bytes(&mut rt, &build_chain_zir_wire(small_n * 16)?)?;
    let sum_s = bta_sh.call_setup(&mut rt, "mk_bta_sum", &[&ch_s])?;
    let sum_l = bta_sh.call_setup(&mut rt, "mk_bta_sum", &[&ch_l])?;
    let vid_w = OwnedWord::int(0);
    let rep_bta = measure_o1(
        &bta_sh,
        &mut rt,
        &format!("stage_p1_bta_lookup_o1_{small_n}_to_{}", small_n * 8),
        "q_bta_o1",
        small_n,
        [&[&sum_s, &vid_w][..], &[&sum_l, &vid_w][..]],
    )?;
    rep_bta.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_bta.assert_bytes(BytesExpectation::ExpectZero)?;

    let tiny_w = alloc_bytes(&mut rt, &build_chain_zir_wire(2)?)?;
    let ns_w = OwnedWord::int(small_n as i64);
    let nl_w = OwnedWord::int((small_n * 8) as i64);
    let rc_s = rt_sh.call_setup(&mut rt, "mk_rt_cache", &[&tiny_w, &ns_w])?;
    let rc_l = rt_sh.call_setup(&mut rt, "mk_rt_cache", &[&tiny_w, &nl_w])?;
    let rep_rc = measure_o1(
        &rt_sh,
        &mut rt,
        &format!("stage_p1_rt_cache_hit_o1_{small_n}_to_{}", small_n * 8),
        "q_rt_o1",
        small_n,
        [&[&rc_s][..], &[&rc_l][..]],
    )?;
    rep_rc.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_rc.assert_bytes(BytesExpectation::ExpectZero)?;

    release_all(&mut rt, vec![ch_s, ch_l, sum_s, sum_l, tiny_w, rc_s, rc_l])
}

#[test]
fn scaling_stage_p1_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r8_stage_p1_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * 31 + j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let rep_alloc = check_scaling_fresh(
        "r8_stage_p1_neg_alloc",
        32,
        3,
        |n| n,
        |n| {
            let buf: Vec<u64> = (0..n).map(|i| i as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let rep_lin = check_scaling(
        "r8_stage_p1_neg_sublin",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 7).collect::<Vec<_>>(),
        |v| {
            let mut sum = 0_i64;
            for &x in v {
                sum = sum.wrapping_add(x);
            }
            black_box(sum)
        },
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
