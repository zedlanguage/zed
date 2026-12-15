//! Adversarial soundness & hardware-PMU scaling regression suite for
//! `zed-opt::{theta_licm, symbolic, vmap_batch_lift}` (`LICM-4`, `SYM-1`, `SYM-2`, `VBL-1`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::{CanonF32, Int, Rat};
use zed_opt::ad_opt::{RevolveAction, RevolvePlan};
use zed_opt::hoist_pure_theta_invariants;
use zed_opt::symbolic::{
    BinderAssumptions, BinderSpec, SymArena, SymCarrier, SymNode, SymRefusal, WorkBudget,
    from_zir_region, integral, to_zir_region,
};
use zed_opt::vmap_batch_lift::{
    batched_contract_lifted, batched_contract_reference, scan_vjp_checkpointed, scan_vjp_full_tape,
};
use zed_span::Span;
use zed_zir::ml_kernel::{BatchLiftPlan, LiftDecision};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeId, ParamSpec, PrimOp, RegionKind, ZirError, ZirModule,
    ZirType, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn param(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}

fn build_theta_cast_module(input_ty: ZirType, cast_op: PrimOp) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let in_f = EdgeFact::typed(input_ty);
    let out_ty = match cast_op {
        PrimOp::CastToF32 => ZirType::F32,
        _ => ZirType::F64,
    };
    let out_f = EdgeFact::typed(out_ty);

    let (fn_rid, fn_params) = mb.create_region(
        RegionKind::Function,
        &[param(int_f.clone()), param(in_f.clone())],
    )?;
    let (body_rid, bp) = mb.create_region(
        RegionKind::ThetaBody,
        &[
            param(int_f.clone()),
            param(in_f.clone()),
            param(out_f.clone()),
        ],
    )?;
    let (_, one) = mb.emit_const(body_rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, ten) = mb.emit_const(body_rid, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
    let (_, next_i) = mb.emit_prim(body_rid, PrimOp::Add, &[bp[0], one], int_f.clone(), sp)?;
    let (_, cond) = mb.emit_prim(body_rid, PrimOp::Lt, &[next_i, ten], bool_f, sp)?;
    let (_, casted) = mb.emit_prim(body_rid, cast_op, &[bp[1]], out_f.clone(), sp)?;
    let (_, next_acc) = mb.emit_prim(body_rid, PrimOp::Add, &[bp[2], casted], out_f.clone(), sp)?;
    mb.set_region_results(body_rid, &[cond, next_i, bp[1], next_acc])?;

    let (_, init_acc) = mb.emit_const(
        fn_rid,
        ConstVal::F64(zed_num::CanonF64::new(0.0)),
        out_f.clone(),
        sp,
    )?;
    let (_, t_outs) = mb.emit_theta(
        fn_rid,
        body_rid,
        &[fn_params[0], fn_params[1], init_acc],
        &[int_f, in_f, out_f],
        sp,
    )?;
    mb.set_region_results(fn_rid, &[t_outs[2]])?;
    mb.add_function(interner.intern("loop_cast"), fn_rid, true, sp)?;
    Ok(mb.finish())
}

#[test]
fn licm4_rejects_fallible_cast_to_f64_and_f32_on_non_numeric_inputs() -> Result<(), ZirError> {
    let mut interner = Interner::new();
    let err_atom = interner.intern("err");
    let cases = [
        (ZirType::Str, PrimOp::CastToF64),
        (ZirType::Str, PrimOp::CastToF32),
        (ZirType::Unknown, PrimOp::CastToF64),
        (ZirType::Unknown, PrimOp::CastToF32),
        (
            ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(err_atom))]),
            PrimOp::CastToF64,
        ),
        (
            ZirType::Union(vec![ZirType::F64, ZirType::Atom(Some(err_atom))]),
            PrimOp::CastToF32,
        ),
    ];
    for (ty, op) in cases {
        let mut module = build_theta_cast_module(ty.clone(), op)?;
        let rep = hoist_pure_theta_invariants(&mut module)?;
        assert_eq!(
            rep.nodes_hoisted, 0,
            "{op:?} on non-numeric {ty:?} must NOT be hoisted"
        );
    }
    Ok(())
}

#[test]
fn licm4_hoists_cast_to_f64_and_f32_on_total_numeric_scalars() -> Result<(), ZirError> {
    let numeric = [ZirType::Int, ZirType::F32, ZirType::F64, ZirType::Rat];
    for ty in numeric {
        for op in [PrimOp::CastToF64, PrimOp::CastToF32] {
            let mut module = build_theta_cast_module(ty.clone(), op)?;
            let rep = hoist_pure_theta_invariants(&mut module)?;
            assert_eq!(
                rep.nodes_hoisted, 1,
                "{op:?} on total numeric scalar {ty:?} must be hoisted"
            );
            validate_module(&module)?;
        }
    }
    Ok(())
}

fn build_shortcircuit_gamma_module(
    is_and: bool,
    rhs_may_fail: bool,
    impure_const_branch: bool,
) -> Result<(ZirModule, zed_zir::RegionId), ZirError> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let err_sym = interner.intern("err");
    let rhs_ty = if rhs_may_fail {
        ZirType::Union(vec![ZirType::Bool, ZirType::Atom(Some(err_sym))])
    } else {
        ZirType::Bool
    };
    let rhs_f = EdgeFact::typed(rhs_ty);

    let (fn_rid, fn_params) = mb.create_region(
        RegionKind::Function,
        &[param(bool_f.clone()), param(rhs_f.clone())],
    )?;
    let (const_rid, const_params) =
        mb.create_region(RegionKind::GammaBranch, &[param(rhs_f.clone())])?;
    if impure_const_branch {
        let _ = mb.emit_prim(
            const_rid,
            PrimOp::Not,
            &[const_params[0]],
            bool_f.clone(),
            sp,
        )?;
    }
    let (_, c_val) = mb.emit_const(const_rid, ConstVal::Bool(!is_and), bool_f.clone(), sp)?;
    mb.set_region_results(const_rid, &[c_val])?;

    let (rhs_rid, rhs_params) = mb.create_region(RegionKind::GammaBranch, &[param(rhs_f)])?;
    mb.set_region_results(rhs_rid, &[rhs_params[0]])?;

    let branches = if is_and {
        [const_rid, rhs_rid]
    } else {
        [rhs_rid, const_rid]
    };
    let (_, g_outs) = mb.emit_gamma(
        fn_rid,
        fn_params[0],
        &[fn_params[1]],
        &branches,
        &[bool_f],
        sp,
    )?;
    mb.set_region_results(fn_rid, &[g_outs[0]])?;
    mb.add_function(interner.intern("sc"), fn_rid, true, sp)?;
    Ok((mb.finish(), fn_rid))
}

#[test]
fn sym1_rejects_shortcircuit_gamma_when_rhs_may_fail_or_const_branch_impure()
-> Result<(), Box<dyn Error>> {
    for (is_and, rhs_may_fail, impure_const) in [
        (true, true, false),
        (false, true, false),
        (true, false, true),
    ] {
        let (m, rid) = build_shortcircuit_gamma_module(is_and, rhs_may_fail, impure_const)?;
        let mut arena = SymArena::new();
        assert!(matches!(
            from_zir_region(&m, rid, &mut arena),
            Err(SymRefusal::UnsupportedZirNode { .. })
        ));
    }
    // Positive control: pure short-circuit `&&` and `||` lift and lower cleanly.
    for is_and in [true, false] {
        let (m_pure, rid) = build_shortcircuit_gamma_module(is_and, false, false)?;
        let mut arena = SymArena::new();
        let bundle = from_zir_region(&m_pure, rid, &mut arena)?;
        let mut interner = Interner::new();
        let lowered = to_zir_region(
            &arena,
            bundle.expr,
            &bundle.assumptions,
            interner.intern("sc_pure"),
            Span::synthetic(),
        )?;
        validate_module(&lowered)?;
    }
    Ok(())
}

#[test]
fn sym2_integral_elem_f32_uses_single_rounding_not_double_rounding() -> Result<(), Box<dyn Error>> {
    // a = 1 + 2^-24 + 2^-54 separates single rounding to_f32_rne() from to_f64_rne() as f32.
    let c1 = 1.0_f32;
    let c2 = f32::from_bits(0x3380_0000);
    let c3 = f32::from_bits(0x2480_0000);
    let exact_a = Rat::from_int(Int::from(1))
        .add(&Rat::new(Int::from(1), Int::from(1_i64 << 24))?)
        .add(&Rat::new(Int::from(1), Int::from(1_i64 << 54))?);
    assert_ne!(
        exact_a.to_f32_rne().to_bits(),
        (exact_a.to_f64_rne() as f32).to_bits(),
    );

    let mut arena = SymArena::new();
    let x = arena.var(0, SymCarrier::F32);
    let f1 = arena.f32(CanonF32::new(c1));
    let f2 = arena.f32(CanonF32::new(c2));
    let f3 = arena.f32(CanonF32::new(c3));
    let t1 = arena.mul(f1, x);
    let t2 = arena.mul(f2, x);
    let t3 = arena.mul(f3, x);
    let s12 = arena.add(t1, t2);
    let arg = arena.add(s12, t3);
    let expr = arena.exp(arg);

    let ass = BinderAssumptions::from_specs(vec![BinderSpec::new(SymCarrier::F32)]);
    let res = integral(&mut arena, expr, 0, 1, &ass, WorkBudget::new(256))?;
    let main_term = match arena.get(res.expr).ok_or("missing antiderivative")? {
        SymNode::Add(lhs, rhs) => {
            if matches!(arena.get(*lhs), Some(SymNode::Div(_, _))) {
                *lhs
            } else {
                *rhs
            }
        }
        _ => res.expr,
    };
    let SymNode::Div(_, denom) = arena.get(main_term).ok_or("missing main_term")? else {
        return Err(format!("expected Div(_, const_f32), got {:?}", arena.get(main_term)).into());
    };
    let SymNode::ConstF32(cf) = arena.get(*denom).ok_or("missing denom")? else {
        return Err(format!("expected ConstF32 denominator, got {:?}", arena.get(*denom)).into());
    };
    assert_eq!(cf.get().to_bits(), exact_a.to_f32_rne().to_bits());
    Ok(())
}

#[test]
fn vbl1_batched_contract_lifted_matches_reference_on_short_inputs() {
    let w = [1.25_f64, -0.75, 2.5, 0.5];
    let f = |v: f64| v * 2.0 + 1.5; // f(0.0) == 1.5 != 0.0

    for decision in [LiftDecision::LiftInward, LiftDecision::KeepContiguous] {
        let plan = BatchLiftPlan {
            outer: NodeId(0),
            inner: NodeId(1),
            batch_stride: 1,
            inner_stride: 0,
            decision,
            lanes: 8,
        };
        for batch in [1usize, 3, 4] {
            for x_len in [0usize, 1, batch - 1, batch, batch + 1, w.len() * batch - 1] {
                let x: Vec<f64> = (0..x_len).map(|i| (i as f64 + 1.0) * 0.25).collect();
                let reference = batched_contract_reference(&x, &w, batch, &f);
                let lifted = batched_contract_lifted(&plan, &x, &w, batch, &f);
                assert_eq!(reference.len(), lifted.len());
                for (b, (&r, &l)) in reference.iter().zip(&lifted).enumerate() {
                    assert_eq!(
                        r.to_bits(),
                        l.to_bits(),
                        "VBL-1 mismatch at {decision:?} batch={batch} x_len={x_len} lane={b}"
                    );
                }
            }
        }
    }
}

fn assert_linear(report: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    println!(
        "[scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.small_n,
        report.large_n,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    Ok(())
}

#[test]
fn vbl1_pmu_linear_scaling_and_negative_controls() -> Result<(), Box<dyn Error>> {
    let plan = BatchLiftPlan {
        outer: NodeId(0),
        inner: NodeId(1),
        batch_stride: 1,
        inner_stride: 0,
        decision: LiftDecision::LiftInward,
        lanes: 8,
    };

    let rep = check_scaling(
        "vbl1_batched_contract_lifted_linear",
        64,
        512,
        |d| {
            let batch = 32usize;
            let x: Vec<f64> = (0..d * batch).map(|i| (i as f64) * 0.001).collect();
            let w: Vec<f64> = (0..d).map(|j| (j as f64 + 1.0) * 0.01).collect();
            (x, w, batch)
        },
        |(x, w, batch)| {
            let out = batched_contract_lifted(&plan, x, w, *batch, &|v| v * v + 1.0);
            black_box(out);
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)?;

    let quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_neg = check_scaling(
        "neg_ctrl_unexpected_alloc",
        32,
        256,
        |n| n,
        |&n| {
            let v = vec![1u8; n * 64];
            black_box(v.len());
        },
    )?;
    assert!(matches!(
        alloc_neg.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

fn bad_plan(steps: usize, max_slots: usize, actions: Vec<RevolveAction>) -> RevolvePlan {
    RevolvePlan {
        steps,
        max_slots,
        actions,
        optimal_reps: 0,
        total_forward_steps: 0,
    }
}

#[test]
fn vbl1_scan_vjp_checkpointed_parity_and_inconsistent_plans() {
    // Happy-path Revolve parity against full-tape VJP.
    let xs = [0.25_f64, -0.5, 1.0];
    let full = scan_vjp_full_tape(0.9, 0.4, 1.1, 0.2, &xs);
    let plan = bad_plan(
        3,
        2,
        vec![
            RevolveAction::TakeCheckpoint { slot: 0, step: 0 },
            RevolveAction::Advance { from: 0, to: 2 },
            RevolveAction::FirstTurn { step: 2 },
            RevolveAction::Restore { slot: 0, step: 0 },
            RevolveAction::Advance { from: 0, to: 1 },
            RevolveAction::YouTurn { step: 1 },
            RevolveAction::Restore { slot: 0, step: 0 },
            RevolveAction::YouTurn { step: 0 },
        ],
    );
    let ckpt = scan_vjp_checkpointed(&plan, 0.9, 0.4, 1.1, 0.2, &xs);
    assert_eq!(
        ckpt.map(|(a, b)| (a.to_bits(), b.to_bits())),
        Some((full.0.to_bits(), full.1.to_bits()))
    );

    // Inconsistent plans must return None.
    let bad_cases = [
        (bad_plan(3, 1, Vec::new()), &[1.0, 2.0][..]),
        (
            bad_plan(
                1,
                0,
                vec![RevolveAction::TakeCheckpoint { slot: 0, step: 0 }],
            ),
            &[1.0][..],
        ),
        (
            bad_plan(
                1,
                1,
                vec![RevolveAction::TakeCheckpoint { slot: 0, step: 9 }],
            ),
            &[1.0][..],
        ),
        (
            bad_plan(1, 1, vec![RevolveAction::Advance { from: 1, to: 2 }]),
            &[1.0][..],
        ),
        (
            bad_plan(1, 1, vec![RevolveAction::FirstTurn { step: 2 }]),
            &[1.0][..],
        ),
        (
            bad_plan(
                1,
                1,
                vec![
                    RevolveAction::Restore { slot: 9, step: 0 },
                    RevolveAction::YouTurn { step: 0 },
                ],
            ),
            &[1.0][..],
        ),
    ];
    for (p, input) in bad_cases {
        assert!(scan_vjp_checkpointed(&p, 0.5, 0.5, 1.0, 0.0, input).is_none());
    }
}
