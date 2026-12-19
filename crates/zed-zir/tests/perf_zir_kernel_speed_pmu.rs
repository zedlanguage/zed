//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks and all 3 fail-closed negative
//! controls for `crates/zed-zir` IR Builder, Validator, and `value_repr` hot paths.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirError, ZirModule, ZirType, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn report_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[pmu-zir] {}: n={}..{} metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.small_n,
        rep.large_n,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    assert!(
        !rep.above_preferred,
        "{} exceeded {PREFERRED_RATIO:.1}x preferred ratio: work={:.2}x, bytes={:?}",
        rep.name, rep.work_ratio, rep.bytes_ratio
    );
    Ok(())
}

fn build_multi_region_module(n: usize) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let f_a = interner.intern("a");
    let f_b = interner.intern("b");
    let f_c = interner.intern("c");
    let rec_f = EdgeFact::typed(ZirType::Record(vec![
        (f_a, ZirType::Int),
        (f_b, ZirType::Bool),
        (f_c, ZirType::F64),
    ]));
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("wf_bench"),
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        true,
        sp,
    )?;
    let mut cur = ps[0];
    let flag = ps[1];
    let (_, one) = b.emit_const(root, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    for i in 0..n {
        let (_, c) = b.emit_const(root, ConstVal::Int(Int::from(i as i64)), int_f.clone(), sp)?;
        let (_, sum) = b.emit_prim(root, PrimOp::Add, &[cur, c], int_f.clone(), sp)?;
        if i % 8 == 0 {
            let (t_reg, t_ps) =
                b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
            let (_, t_out) = b.emit_prim(t_reg, PrimOp::Add, &[t_ps[0], one], rec_f.clone(), sp)?;
            b.set_region_results(t_reg, &[t_out])?;

            let (e_reg, e_ps) =
                b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
            let (_, e_out) = b.emit_prim(e_reg, PrimOp::Sub, &[e_ps[0], one], int_f.clone(), sp)?;
            b.set_region_results(e_reg, &[e_out])?;

            let (_, outs) = b.emit_gamma(
                root,
                flag,
                &[sum],
                &[t_reg, e_reg],
                std::slice::from_ref(&int_f),
                sp,
            )?;
            cur = outs[0];
        } else {
            cur = sum;
        }
    }
    b.set_region_results(root, &[cur])?;
    b.set_entry(fid);
    Ok(b.finish())
}

fn check_zir_build_and_validate() -> TestRes {
    let rep = check_scaling(
        "zir_build_and_validate_multi_region",
        256,
        5,
        |n| n,
        |&n| {
            let ok = build_multi_region_module(n).and_then(|m| {
                let nodes = m.nodes.len();
                validate_module(&m)?;
                Ok(nodes)
            });
            assert!(ok.is_ok(), "build+validate failed: {ok:?}");
            black_box(ok.unwrap_or(0))
        },
    )?;
    report_linear(&rep, BytesExpectation::MustAllocate)
}

fn check_zir_validate_only() -> TestRes {
    let rep = check_scaling(
        "zir_validate_module_only",
        512,
        5,
        |n| {
            let res = build_multi_region_module(n);
            assert!(res.is_ok(), "setup failed: {res:?}");
            res.unwrap_or_else(|_| ZirModule::new())
        },
        |module| {
            let res = validate_module(module);
            assert!(res.is_ok(), "validate_module failed: {res:?}");
            black_box(res.is_ok())
        },
    )?;
    report_linear(&rep, BytesExpectation::MustAllocate)
}

fn check_zir_value_repr_scalars() -> TestRes {
    let rep = check_scaling(
        "zir_value_repr_scalars_zero_alloc",
        1024,
        5,
        |n| {
            let dom = DomainSummary::from_interval(IntInterval::closed(
                Int::from(0),
                Int::from(1_000_000),
            ));
            let mut facts = Vec::with_capacity(n);
            for i in 0..n {
                let f = match i % 5 {
                    0 => EdgeFact::typed(ZirType::Int).with_domain(dom.clone()),
                    1 => EdgeFact::typed(ZirType::Bool),
                    2 => EdgeFact::typed(ZirType::F64),
                    3 => EdgeFact::typed(ZirType::Str),
                    _ => EdgeFact::typed(ZirType::Unknown),
                };
                facts.push(f);
            }
            facts
        },
        |facts| {
            let mut acc = 0usize;
            for f in facts {
                if f.needs_rc() {
                    acc += 1;
                }
            }
            black_box(acc)
        },
    )?;
    report_linear(&rep, BytesExpectation::ExpectZero)
}

fn check_three_negative_controls() -> TestRes {
    // 1. Fail-closed quadratic work negative control.
    let neg_quad = check_scaling(
        "zir_neg_quadratic_work",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "neg_quad must fail closed with WorkLimitExceeded, got {neg_quad:?}"
    );

    // 2. Fail-closed unexpected heap allocation negative control.
    let neg_alloc = check_scaling(
        "zir_neg_unexpected_alloc",
        256,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        neg_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "neg_alloc must fail closed on ExpectZero"
    );

    // 3. Fail-closed sublinear negative control using LCG to defeat constant folding.
    let neg_sub = check_scaling(
        "zir_neg_sub_lcg",
        2048,
        3,
        |n| n,
        |&n| {
            let mut state = 0x9E37_79B9_7F4A_7C15u64 ^ (n as u64);
            for _ in 0..n {
                state = state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
            }
            black_box(state)
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err(),
        "neg_sub (LCG linear loop) must fail closed on Sublinear(1.5)"
    );
    Ok(())
}

#[test]
fn perf_zir_builder_validator_and_repr_pmu_suite() -> TestRes {
    check_zir_build_and_validate()?;
    check_zir_validate_only()?;
    check_zir_value_repr_scalars()?;
    check_three_negative_controls()?;
    Ok(())
}
