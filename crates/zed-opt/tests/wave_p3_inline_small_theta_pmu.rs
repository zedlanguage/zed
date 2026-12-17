//! Core-0 Hardware-PMU `1x -> 8x` scaling & fail-closed negative-control suite
//! for Wave P3 2-pass bottom-up + cold-`Theta` `inline_small_helpers`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{InlineSmallConfig, inline_small_helpers};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirModule,
    ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const RUNS: usize = 5;
const O1_MAX_RATIO: f64 = 1.5;

fn sp() -> Span {
    Span::synthetic()
}

fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn fb() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn assert_linear(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[wave_p3_pmu] {label}: {:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{label}: work_ratio {:.2}x exceeded preferred {PREFERRED_RATIO:.1}x",
            rep.work_ratio
        )
        .into());
    }
    Ok(())
}

/// Builds a synthetic `n`-helper module where each caller invokes a 2-level
/// cold-`Theta` helper chain (`caller_i -> wrap_i -> theta_leaf_i`) in reverse
/// `FuncId` order to stress bottom-up call-DAG ordering + 2-pass `Theta` cloning.
fn build_scaled_theta_chain_module(n: usize) -> Result<ZirModule, Box<dyn Error>> {
    let mut it = Interner::new();
    let mut mb = ModuleBuilder::new();
    let pi = ParamSpec::new(fi());

    let mut callers = Vec::with_capacity(n);
    let mut wraps = Vec::with_capacity(n);
    let mut leaves = Vec::with_capacity(n);
    for i in 0..n {
        callers.push(mb.begin_function(
            it.intern(&format!("c_{i}")),
            std::slice::from_ref(&pi),
            i == 0,
            sp(),
        )?);
        wraps.push(mb.begin_function(
            it.intern(&format!("w_{i}")),
            std::slice::from_ref(&pi),
            false,
            sp(),
        )?);
        leaves.push(mb.begin_function(
            it.intern(&format!("l_{i}")),
            std::slice::from_ref(&pi),
            false,
            sp(),
        )?);
    }
    mb.set_entry(callers[0].0);

    for i in 0..n {
        let (lf, lr, lp) = &leaves[i];
        let (tb, tps) = mb.create_region(RegionKind::ThetaBody, std::slice::from_ref(&pi))?;
        let (_, c1) = mb.emit_const(tb, ConstVal::Int(Int::from(1)), fi(), sp())?;
        let (_, v1) = mb.emit_prim(tb, PrimOp::Add, &[tps[0], c1], fi(), sp())?;
        let (_, stop) = mb.emit_const(tb, ConstVal::Bool(false), fb(), sp())?;
        mb.set_region_results(tb, &[stop, v1])?;
        let (_, lo) = mb.emit_theta(*lr, tb, &[lp[0]], &[fi()], sp())?;
        mb.set_region_results(*lr, &[lo[0]])?;

        let (wf, wr, wp) = &wraps[i];
        let (_, wo) = mb.emit_apply(*wr, ApplyTarget::Direct(*lf), &[wp[0]], &[fi()], sp())?;
        mb.set_region_results(*wr, &[wo[0]])?;

        let (_, cr, cp) = &callers[i];
        let (_, co) = mb.emit_apply(*cr, ApplyTarget::Direct(*wf), &[cp[0]], &[fi()], sp())?;
        mb.set_region_results(*cr, &[co[0]])?;
    }
    Ok(mb.finish())
}

#[test]
fn pmu_wave_p3_inline_small_theta_2pass_linear_16_to_128() -> TestRes {
    let cfg = InlineSmallConfig::default();
    let rep = check_scaling_fresh(
        "wave_p3_inline_small_theta_2pass_16_to_128",
        16,
        RUNS,
        |n| build_scaled_theta_chain_module(n).ok(),
        |mut slot| {
            let Some(m) = slot.as_mut() else {
                return 0;
            };
            let st = inline_small_helpers(m, &cfg);
            black_box(st.inlined_calls)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear("wave_p3_inline_small_theta_2pass_16_to_128", &rep)
}

#[test]
fn pmu_wave_p3_empty_module_o1_expect_zero_and_negative_controls() -> TestRes {
    let cfg = InlineSmallConfig::default();
    let rep = check_scaling_fresh(
        "wave_p3_empty_module_o1",
        16,
        RUNS,
        |_n| ZirModule::new(),
        |mut m| {
            let mut acc = 0usize;
            for _ in 0..1024 {
                acc += inline_small_helpers(&mut m, &cfg).inlined_calls;
            }
            black_box(acc)
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= O1_MAX_RATIO,
        "O(1) ratio {:.2}x > {O1_MAX_RATIO}",
        rep.work_ratio
    );
    eprintln!(
        "[wave_p3_pmu] wave_p3_empty_module_o1: {:?} work={:.2}x ({}->{}) bytes={}->{}",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_small,
        rep.bytes_large
    );

    // Fail-closed negative control 1: O(n^2) work must trip WorkLimitExceeded.
    let quad_err = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |n| {
            let mut acc = 0u64;
            for i in 0..*n {
                for j in 0..*n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad_err:?}"
    );

    // Fail-closed negative control 2: unexpected heap allocation must trip UnexpectedAllocation.
    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        16,
        3,
        |n| n,
        |n| {
            let v = vec![1u64; *n];
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation"
    );
    Ok(())
}
