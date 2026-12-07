//! Hardware-PMU `1x -> 8x` scaling verification for `zed_stage::reactive`
//! (`R9-01c/reactive-engine`, `ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Verifies:
//! 1. `r9_reactive_plan_linear_128_to_1024`: `O(V + E)` `plan_reactivity` over
//!    multi-stratum ZIR DAG (`128 -> 1,024` blocks, `<= 9.0x`, `MustAllocate`),
//! 2. `r9_reactive_plan_lookup_o1_expect_zero`: `O(1)` `<= 1.5x` `0 -> 0 B`
//!    `ExpectZero` lookup (`stratum_of`/`action_of`/`remark_of`) across `1,024 -> 8,192` nodes,
//! 3. Quadratic (`WorkLimitExceeded`), `ExpectZero` (`UnexpectedAllocation`), and
//!    `Sublinear` (`SublinearLimitExceeded`) negative controls.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_stage::reactive::{
    ChangeStratum, ReactivityPlan, ReactivityProfile, WaveRootSpec, plan_reactivity,
};
use zed_zir::{
    ApplyTarget, ConstVal, CostHint, EdgeFact, ModuleBuilder, NodeId, ParamSpec, PortOp, PrimOp,
    ZirError, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct PlanFixture {
    module: ZirModule,
    spec: WaveRootSpec,
    profile: ReactivityProfile,
}

fn try_build_plan_fixture(blocks: usize) -> Result<PlanFixture, ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("scale_reactive");
    let (_, body, params) = b.begin_function(
        f_sym,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        Span::synthetic(),
    )?;
    let mut spec = WaveRootSpec::default();
    spec.init_once_values.insert(params[0]);
    spec.wave_values.insert(params[1]);

    let (_, c1) = b.emit_const(
        body,
        ConstVal::Int(Int::from(3)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let mut cur_init = params[0];
    let mut cur_wave = params[1];
    let mut expensive_fact = EdgeFact::typed(ZirType::Int);
    expensive_fact.cost = CostHint::Constant(240);

    for i in 0..blocks {
        let (_, v_i) = b.emit_prim(
            body,
            PrimOp::Add,
            &[cur_init, c1],
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?;
        let (n_w, v_w) = b.emit_prim(
            body,
            PrimOp::Mul,
            &[cur_wave, v_i],
            if i % 8 == 0 {
                expensive_fact.clone()
            } else {
                EdgeFact::typed(ZirType::Int)
            },
            Span::synthetic(),
        )?;
        if i % 8 == 0 {
            spec.narrow_waist_nodes.insert(n_w);
        }
        cur_init = v_i;
        cur_wave = v_w;
    }
    b.emit_return(body, &[cur_wave], Span::synthetic())?;
    b.set_region_results(body, &[cur_wave])?;
    Ok(PlanFixture {
        module: b.finish(),
        spec,
        profile: ReactivityProfile::balanced(),
    })
}

fn log_and_assert_linear(rep: &ScalingReport, bytes: BytesExpectation) -> BenchRes {
    println!(
        "[r9_reactive_scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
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
fn r9_reactive_plan_linear_128_to_1024() -> BenchRes {
    let mut build_ok = true;
    let rep = check_scaling(
        "r9_reactive_plan_linear",
        128,
        5,
        |n| match try_build_plan_fixture(n) {
            Ok(fx) => Some(fx),
            Err(_) => {
                build_ok = false;
                None
            }
        },
        |fx_opt| {
            if let Some(fx) = fx_opt {
                let res = plan_reactivity(&fx.module, &fx.spec, &fx.profile);
                assert!(res.is_ok(), "plan_reactivity failed in benchmark: {res:?}");
                black_box(res.map(|p| p.plan_digest))
            } else {
                Err(zed_stage::reactive::ReactivePlanError::InvalidLoopDepth { value: 0 })
            }
        },
    )?;
    assert!(build_ok, "fixture build failed");
    log_and_assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn r9_reactive_plan_lookup_o1_expect_zero() -> BenchRes {
    let mut build_ok = true;
    let rep = check_scaling(
        "r9_reactive_plan_lookup_o1",
        512,
        5,
        |n| -> Option<(ReactivityPlan, Vec<NodeId>)> {
            let Ok(fx) = try_build_plan_fixture(n) else {
                build_ok = false;
                return None;
            };
            let Ok(plan) = plan_reactivity(&fx.module, &fx.spec, &fx.profile) else {
                build_ok = false;
                return None;
            };
            let len = plan.node_actions.len();
            let queries: Vec<NodeId> = (0..64).map(|i| NodeId(((i * 997) % len) as u32)).collect();
            Some((plan, queries))
        },
        |pair_opt| {
            let mut acc = 0usize;
            if let Some((plan, queries)) = pair_opt {
                for &nid in queries {
                    if let Some(s) = plan.stratum_of(nid) {
                        acc ^= usize::from(s.order_key().0);
                    }
                    if let Some(a) = plan.action_of(nid) {
                        acc = acc.wrapping_add(a.label().len());
                    }
                    if let Some(r) = plan.remark_of(nid) {
                        acc = acc.wrapping_add(r.node.0 as usize);
                    }
                }
            }
            black_box(acc)
        },
    )?;
    assert!(build_ok, "lookup fixture build failed");
    println!(
        "[r9_reactive_scaling] {}: {:?} work={:.2}x bytes={}->{}",
        rep.name, rep.metric, rep.work_ratio, rep.bytes_small, rep.bytes_large
    );
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn r9_reactive_scaling_negative_controls_fail_as_expected() -> BenchRes {
    let quad = check_scaling(
        "neg_quadratic_reactive",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "neg_expect_zero_reactive",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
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

fn try_build_diamond_fixture(layers: usize) -> Result<PlanFixture, ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (_, body, params) = b.begin_function(
        interner.intern("diamond_scale"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    let mut spec = WaveRootSpec::default();
    spec.wave_values.insert(params[0]);
    let mut cost_f = EdgeFact::typed(ZirType::Int);
    cost_f.cost = CostHint::Constant(10);
    let (mut va, mut vb) = (params[0], params[0]);
    for _ in 0..layers {
        let (_, na) = b.emit_prim(body, PrimOp::Add, &[va, vb], cost_f.clone(), sp)?;
        let (_, nb) = b.emit_prim(body, PrimOp::Sub, &[va, vb], cost_f.clone(), sp)?;
        (va, vb) = (na, nb);
    }
    b.set_region_results(body, &[va])?;
    Ok(PlanFixture {
        module: b.finish(),
        spec,
        profile: ReactivityProfile::balanced(),
    })
}

fn try_build_call_chain_fixture(depth: usize) -> Result<(PlanFixture, NodeId), ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let p_sym = interner.intern("stdout");
    let st_fact = EdgeFact::typed(ZirType::State(p_sym));
    let (mut prev_f, r0, p0) = b.begin_function(
        interner.intern("leaf_io"),
        &[ParamSpec::new(st_fact.clone())],
        false,
        sp,
    )?;
    let (_, c_pay) = b.emit_const(
        r0,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, o0) = b.emit_port_call(
        r0,
        p_sym,
        PortOp::Push,
        &[p0[0], c_pay],
        std::slice::from_ref(&st_fact),
        sp,
    )?;
    b.set_region_results(r0, &[o0[0]])?;
    let mut root_apply = NodeId(0);
    for i in 1..depth {
        let is_entry = i + 1 == depth;
        let name = interner.intern(&format!("f_{i}"));
        let (fid, reg, ps) =
            b.begin_function(name, &[ParamSpec::new(st_fact.clone())], is_entry, sp)?;
        let (nid, outs) = b.emit_apply(
            reg,
            ApplyTarget::Direct(prev_f),
            &[ps[0]],
            std::slice::from_ref(&st_fact),
            sp,
        )?;
        b.set_region_results(reg, &[outs[0]])?;
        prev_f = fid;
        root_apply = nid;
    }
    b.set_entry(prev_f);
    Ok((
        PlanFixture {
            module: b.finish(),
            spec: WaveRootSpec::default(),
            profile: ReactivityProfile::balanced(),
        },
        root_apply,
    ))
}

#[test]
fn r9_reactive_p1_5_diamond_and_p0_3_call_chain_linear_64_to_512() -> BenchRes {
    let d_rep = check_scaling(
        "r9_reactive_p1_5_diamond_chain_64_to_512",
        64,
        5,
        |n| try_build_diamond_fixture(n).ok(),
        |fx_opt| {
            let Some(fx) = fx_opt else { return 0u64 };
            let res = plan_reactivity(&fx.module, &fx.spec, &fx.profile);
            assert!(res.is_ok(), "diamond plan failed: {res:?}");
            let max_saved = res
                .map(|p| {
                    p.remarks
                        .iter()
                        .map(|r| r.est_cycles_saved)
                        .max()
                        .unwrap_or(0)
                })
                .unwrap_or(0);
            assert!(max_saved < 10_000_000, "diamond cost blew up: {max_saved}");
            black_box(max_saved)
        },
    )?;
    log_and_assert_linear(&d_rep, BytesExpectation::MustAllocate)?;

    let c_rep = check_scaling(
        "r9_reactive_p0_3_call_chain_64_to_512",
        64,
        5,
        |n| try_build_call_chain_fixture(n).ok(),
        |fx_opt| {
            let Some((fx, root_apply)) = fx_opt else {
                return 0usize;
            };
            let res = plan_reactivity(&fx.module, &fx.spec, &fx.profile);
            assert!(res.is_ok(), "call plan failed: {res:?}");
            let len = res
                .map(|p| {
                    assert_eq!(p.stratum_of(*root_apply), Some(ChangeStratum::HotTransient));
                    p.node_actions.len()
                })
                .unwrap_or(0);
            black_box(len)
        },
    )?;
    log_and_assert_linear(&c_rep, BytesExpectation::MustAllocate)
}
