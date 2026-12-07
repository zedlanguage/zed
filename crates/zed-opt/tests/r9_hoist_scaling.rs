//! Hardware-PMU `1x -> 8x` scaling verification for `zed_opt::hoist`
//! (`R9-01c/reactive-engine`, `ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Verifies:
//! 1. `r9_hoist_linear_64_to_512`: `O(V + E)` `hoist_invariant_subgraphs` lifting
//!    `64 -> 512` pure invariant nodes out of a `Theta` loop (`<= 9.0x`, `MustAllocate`),
//! 2. Quadratic (`WorkLimitExceeded`), `ExpectZero` (`UnexpectedAllocation`), and
//!    `Sublinear` (`SublinearLimitExceeded`) negative controls.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::hoist::{HoistDirective, HoistKind, HoistPlan, hoist_invariant_subgraphs};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirError, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct HoistFixture {
    module: ZirModule,
    plan: HoistPlan,
}

fn try_build_hoist_fixture(inv_nodes: usize) -> Result<HoistFixture, ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("hoist_scale");
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let (_, body, fp) = b.begin_function(
        f_sym,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        Span::synthetic(),
    )?;
    let (_, v_zero) = b.emit_const(
        body,
        ConstVal::Int(Int::from(0)),
        fi.clone(),
        Span::synthetic(),
    )?;

    let (tbody, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    let (_, c1) = b.emit_const(
        tbody,
        ConstVal::Int(Int::from(1)),
        fi.clone(),
        Span::synthetic(),
    )?;
    let (_, c0) = b.emit_const(
        tbody,
        ConstVal::Int(Int::from(0)),
        fi.clone(),
        Span::synthetic(),
    )?;

    let mut plan = HoistPlan::default();
    let mut prev = tp[2];
    for _ in 0..inv_nodes {
        let (nid, v) = b.emit_prim(
            tbody,
            PrimOp::Add,
            &[prev, tp[2]],
            fi.clone(),
            Span::synthetic(),
        )?;
        plan.directives.push(HoistDirective {
            node: nid,
            kind: HoistKind::InitOnce,
        });
        prev = v;
    }

    let (_, v_acc) = b.emit_prim(
        tbody,
        PrimOp::Add,
        &[tp[1], prev],
        fi.clone(),
        Span::synthetic(),
    )?;
    let (_, v_i) = b.emit_prim(
        tbody,
        PrimOp::Sub,
        &[tp[0], c1],
        fi.clone(),
        Span::synthetic(),
    )?;
    let (_, v_cond) = b.emit_prim(tbody, PrimOp::Gt, &[v_i, c0], fb, Span::synthetic())?;
    b.set_region_results(tbody, &[v_cond, v_i, v_acc, tp[2]])?;

    let (_, t_outs) = b.emit_theta(
        body,
        tbody,
        &[fp[0], v_zero, fp[1]],
        &[fi.clone(), fi.clone(), fi],
        Span::synthetic(),
    )?;
    b.emit_return(body, &[t_outs[1]], Span::synthetic())?;
    b.set_region_results(body, &[t_outs[1]])?;
    Ok(HoistFixture {
        module: b.finish(),
        plan,
    })
}

fn log_and_assert_linear(rep: &ScalingReport, bytes: BytesExpectation) -> BenchRes {
    println!(
        "[r9_hoist_scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        rep.name,
        rep.metric,
        rep.small_n,
        rep.large_n,
        rep.work_small,
        rep.work_large,
        rep.work_ratio,
        rep.bytes_small,
        rep.bytes_large,
        rep.bytes_ratio,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(bytes)?;
    assert!(
        rep.work_ratio < HARD_LIMIT_RATIO && !rep.above_preferred,
        "{} work {:.2}x > preferred {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > 9.0x",
            rep.name,
            br
        );
    }
    Ok(())
}

#[test]
fn r9_hoist_linear_64_to_512() -> BenchRes {
    let mut build_ok = true;
    let rep = check_scaling(
        "r9_hoist_linear",
        64,
        5,
        |n| match try_build_hoist_fixture(n) {
            Ok(fx) => Some(fx),
            Err(_) => {
                build_ok = false;
                None
            }
        },
        |fx_opt| {
            if let Some(fx) = fx_opt {
                let res = hoist_invariant_subgraphs(&fx.module, &fx.plan);
                assert!(
                    res.is_ok(),
                    "hoist_invariant_subgraphs failed in benchmark: {res:?}"
                );
                black_box(res.map(|o| o.report.hoist_digest))
            } else {
                Err(zed_opt::hoist::HoistError::CapacityOverflow("fixture"))
            }
        },
    )?;
    assert!(build_ok, "hoist fixture build failed");
    log_and_assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn r9_hoist_scaling_negative_controls_fail_as_expected() -> BenchRes {
    let quad = check_scaling(
        "neg_quadratic_hoist",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * 3 + j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "neg_expect_zero_hoist",
        64,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u32> = (0..n as u32).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        alloc_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
