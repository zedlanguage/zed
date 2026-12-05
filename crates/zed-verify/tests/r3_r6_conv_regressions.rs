//! Ring-R3 Round-6 convergence (`R3-R6-CONV`) `#1077` regressions for
//! `zed-verify`:
//! - `R6-U1` Law 7 (`EmptyFold`): rejects forged steps over out-of-`i64`
//!   `RangeMake` bounds (`lo` overflow and `hi` underflow, exclusive and
//!   inclusive) and non-`i64`/atom `flags` (`inputs[1]`), while accepting valid
//!   in-range empty `RangeMake` side conditions;
//! - `R6-U3` Law 14 (`GenUnfoldingPeel`): rejects forged peel steps over
//!   1-parameter and 3-parameter step lambdas with `SCAN_FAST_OP_MASK == 0`,
//!   while passing the side condition on 2-parameter step lambdas.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, LawReplayContext, LawReplayError, RewriteStep, StepJustification, replay_law_step,
};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType,
    alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

const SCAN_FLAG_HAS_INIT: i64 = 16;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_rng_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)))
}

fn emit_add_lambda(b: &mut ModuleBuilder, rid: RegionId) -> Result<ValueId, Box<dyn Error>> {
    let (lr, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, res) = b.emit_prim(lr, PrimOp::Add, &[lp[0], lp[1]], f_int(), sp())?;
    b.set_region_results(lr, &[res])?;
    let fn_ty = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int, ZirType::Int],
        results: vec![ZirType::Int],
    });
    Ok(b.emit_lambda(rid, lr, 2, 1, &[], fn_ty, sp())?.1)
}

fn replay_forged(
    m: &zed_zir::ZirModule,
    law: AlgebraLawId,
    mut matched: Vec<u32>,
    interner: &Interner,
) -> Result<Result<(), LawReplayError>, Box<dyn Error>> {
    matched.sort_unstable();
    matched.dedup();
    let h = alpha_hash_module(m, interner)?;
    let forged = RewriteStep {
        before: h,
        after: h,
        matched,
        justification: StepJustification::Law { law, side: None },
    };
    Ok(replay_law_step(m, m, &forged, interner, &LawReplayContext::strict()).map(|_| ()))
}

fn is_side_condition_failure(res: &Result<(), LawReplayError>, expected: AlgebraLawId) -> bool {
    matches!(
        res,
        Err(LawReplayError::SideConditionFailed { law, .. }) if *law == expected
    )
}

#[test]
fn r6_u1_verify_law7_rejects_out_of_i64_range_and_non_i64_flags() -> TestRes {
    let mut interner = Interner::new();
    let boom = interner.intern("boom");

    // 1. Out-of-i64 `RangeMake` (both `lo` and `hi`, inclusive and exclusive).
    let range_cases = [
        (
            false,
            Int::from(i64::MAX).add(&Int::from(2)),
            Int::from(i64::MAX).add(&Int::from(1)),
            true,
        ),
        (
            true,
            Int::from(i64::MAX).add(&Int::from(2)),
            Int::from(i64::MAX).add(&Int::from(1)),
            true,
        ),
        (
            false,
            Int::from(i64::MAX).add(&Int::one()),
            Int::zero(),
            true,
        ),
        (
            false,
            Int::zero(),
            Int::from(i64::MIN).sub(&Int::one()),
            true,
        ),
        // Positive control: in-range empty `5..<3` passes side condition.
        (false, Int::from(5), Int::from(3), false),
    ];

    for (inclusive, lo, hi, expect_side_fail) in range_cases {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(interner.intern("v_l7_rng"), &[], true, sp())?;
        b.set_entry(fid);
        let (_, c_lo) = b.emit_const(rid, ConstVal::Int(lo), f_int(), sp())?;
        let (_, c_hi) = b.emit_const(rid, ConstVal::Int(hi), f_int(), sp())?;
        let (_, rng) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive },
            &[c_lo, c_hi],
            f_rng_int(),
            sp(),
        )?;
        let (_, fl) = b.emit_const(
            rid,
            ConstVal::Int(Int::from(SCAN_FLAG_HAS_INIT)),
            f_int(),
            sp(),
        )?;
        let add = emit_add_lambda(&mut b, rid)?;
        let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (sn, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[rng, fl, add, z0],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let res = replay_forged(&b.finish(), AlgebraLawId::EmptyFold, vec![sn.0], &interner)?;
        if expect_side_fail {
            assert!(
                is_side_condition_failure(&res, AlgebraLawId::EmptyFold),
                "out-of-i64 empty range must fail side condition (got {res:?})"
            );
        } else {
            assert!(
                res.is_err() && !is_side_condition_failure(&res, AlgebraLawId::EmptyFold),
                "in-range empty range must pass side condition (got {res:?})"
            );
        }
    }

    // 2. Non-i64 and atom `flags` (`inputs[1]`).
    let flag_cases = [
        (
            ConstVal::Atom(boom),
            EdgeFact::typed(ZirType::Atom(Some(boom))),
            true,
        ),
        (ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), true),
        (
            ConstVal::Int(Int::from(i64::MAX).add(&Int::one())),
            f_int(),
            true,
        ),
        (ConstVal::Int(Int::from(SCAN_FLAG_HAS_INIT)), f_int(), false),
    ];

    for (flag_val, flag_fact, expect_side_fail) in flag_cases {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(interner.intern("v_l7_flags"), &[], true, sp())?;
        b.set_entry(fid);
        let (_, empty) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (_, fl) = b.emit_const(rid, flag_val, flag_fact, sp())?;
        let add = emit_add_lambda(&mut b, rid)?;
        let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (sn, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[empty, fl, add, z0],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let res = replay_forged(&b.finish(), AlgebraLawId::EmptyFold, vec![sn.0], &interner)?;
        if expect_side_fail {
            assert!(
                is_side_condition_failure(&res, AlgebraLawId::EmptyFold),
                "invalid flags must fail side condition (got {res:?})"
            );
        } else {
            assert!(
                res.is_err() && !is_side_condition_failure(&res, AlgebraLawId::EmptyFold),
                "valid i64 flags must pass side condition (got {res:?})"
            );
        }
    }
    Ok(())
}

fn replay_forged_law14_for_step_arity(
    n_params: u32,
) -> Result<Result<(), LawReplayError>, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(interner.intern("v_l14_arity"), &[], true, sp())?;
    b.set_entry(fid);
    let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, c20) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
    let (cn, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c10, c20], f_arr_int(), sp())?;
    let (_, fl) = b.emit_const(
        rid,
        ConstVal::Int(Int::from(SCAN_FLAG_HAS_INIT)),
        f_int(),
        sp(),
    )?;
    let specs: Vec<ParamSpec> = (0..n_params).map(|_| ParamSpec::new(f_int())).collect();
    let (lr, lp) = b.create_region(RegionKind::Lambda, &specs)?;
    b.set_region_results(lr, &[lp[0]])?;
    let fn_ty = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int; n_params as usize],
        results: vec![ZirType::Int],
    });
    let (_, step) = b.emit_lambda(rid, lr, n_params, 1, &[], fn_ty, sp())?;
    let (_, init) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (sn, scan) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[arr, fl, step, init],
        f_arr_int(),
        sp(),
    )?;
    b.set_region_results(rid, &[scan])?;
    replay_forged(
        &b.finish(),
        AlgebraLawId::GenUnfoldingPeel,
        vec![cn.0, sn.0],
        &interner,
    )
}

#[test]
fn r6_u3_verify_law14_rejects_step_arity_other_than_two_without_fast_op() -> TestRes {
    for n_params in [1u32, 3] {
        let res = replay_forged_law14_for_step_arity(n_params)?;
        assert!(
            is_side_condition_failure(&res, AlgebraLawId::GenUnfoldingPeel),
            "{n_params}-parameter step must fail the side condition (got {res:?})"
        );
    }
    // Positive control: 2-parameter step passes side condition and fails later on before == after.
    let res = replay_forged_law14_for_step_arity(2)?;
    assert!(
        res.is_err() && !is_side_condition_failure(&res, AlgebraLawId::GenUnfoldingPeel),
        "2-parameter step must pass the side condition (got {res:?})"
    );
    Ok(())
}
