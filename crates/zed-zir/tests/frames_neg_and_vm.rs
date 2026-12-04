//! Adversarial codec truncation/tag fuzzing and defensive RVSDG VM negative
//! controls for `zed-zir::frames` (`R4-01b/frame-ring`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ConstId, ConstVal, EdgeFact, FrameAccessKind, FrameAccessSite, FrameBoundsProof,
    FrameEvalInput, FramePlanError, FrameVarWindowSpec, FrameWindowPlan, FuncId, IdSpan,
    ModuleBuilder, NodeId, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind, ThetaRetentionSpec,
    ThetaStepCountSpec, ZirModule, ZirType, decode_frame_window_plan, encode_frame_window_plan,
    eval_lowered_frame_zir, lower_frame_window_to_zir,
};

type TestResult = Result<(), Box<dyn Error>>;

#[test]
fn codec_exhaustive_truncation_and_invalid_tag_sweep() -> TestResult {
    let int_a = Interner::new();
    let mut dec_int = Interner::new();
    let sp = Span::synthetic();

    // Multi-mode plan covering all 4 retention kinds and all 3 access kinds.
    let full_plan = FrameWindowPlan::new(
        vec![
            FrameVarWindowSpec {
                slot: 0,
                ty: ZirType::Int,
                local: false,
                max_lookback: 0,
                retention: ThetaRetentionSpec::InPlaceZero,
                sentinel_depth: 0,
                may_carry_skipped_sentinel: false,
                debug_name: None,
            },
            FrameVarWindowSpec {
                slot: 1,
                ty: ZirType::Int,
                local: false,
                max_lookback: 1,
                retention: ThetaRetentionSpec::FixedRing(2),
                sentinel_depth: 0,
                may_carry_skipped_sentinel: false,
                debug_name: None,
            },
            FrameVarWindowSpec {
                slot: 2,
                ty: ZirType::Int,
                local: false,
                max_lookback: 1,
                retention: ThetaRetentionSpec::BoundedHistory(3),
                sentinel_depth: 0,
                may_carry_skipped_sentinel: false,
                debug_name: None,
            },
            FrameVarWindowSpec {
                slot: 3,
                ty: ZirType::Int,
                local: false,
                max_lookback: 0,
                retention: ThetaRetentionSpec::FullHistory,
                sentinel_depth: 0,
                may_carry_skipped_sentinel: false,
                debug_name: None,
            },
        ],
        ThetaStepCountSpec::ExactConst(6),
        None,
        false,
        vec![
            FrameAccessSite {
                var_slot: 1,
                kind: FrameAccessKind::RelativeLookback { dist: 1 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 6,
                span: sp,
            },
            FrameAccessSite {
                var_slot: 2,
                kind: FrameAccessKind::AbsoluteIndex { gen_index: 4 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 6,
                span: sp,
            },
            FrameAccessSite {
                var_slot: 3,
                kind: FrameAccessKind::SliceLastK { k: 2 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 6,
                span: sp,
            },
        ],
        sp,
        &int_a,
    )?;
    let full_bytes = encode_frame_window_plan(&full_plan, &int_a);
    for cut in 0..full_bytes.len() {
        assert!(decode_frame_window_plan(&full_bytes[..cut], &mut dec_int).is_err());
    }

    // Truncation sweep on PresburgerSymbolic, DomainLen, and RuntimeTested.
    for sc in [
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps: 2,
            has_upper_bound: true,
        },
        ThetaStepCountSpec::DomainLen { min_steps: 2 },
        ThetaStepCountSpec::RuntimeTested { min_steps: 1 },
    ] {
        let p = FrameWindowPlan::new(
            vec![FrameVarWindowSpec {
                slot: 0,
                ty: ZirType::Int,
                local: false,
                max_lookback: 1,
                retention: ThetaRetentionSpec::FixedRing(2),
                sentinel_depth: 0,
                may_carry_skipped_sentinel: false,
                debug_name: None,
            }],
            sc,
            Some(2),
            false,
            vec![FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::RelativeLookback { dist: 1 },
                bounds: FrameBoundsProof::RuntimeGuarded,
                min_step_at_site: 0,
                span: sp,
            }],
            sp,
            &int_a,
        )?;
        let bytes = encode_frame_window_plan(&p, &int_a);
        for cut in 0..bytes.len() {
            assert!(decode_frame_window_plan(&bytes[..cut], &mut dec_int).is_err());
        }
    }

    // Corrupt retention tag, access_kind tag, and bounds_proof tag deterministically.
    let ps_plan = FrameWindowPlan::new(
        vec![FrameVarWindowSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            max_lookback: 1,
            retention: ThetaRetentionSpec::FixedRing(2),
            sentinel_depth: 0,
            may_carry_skipped_sentinel: false,
            debug_name: None,
        }],
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps: 2,
            has_upper_bound: true,
        },
        Some(2),
        false,
        vec![FrameAccessSite {
            var_slot: 0,
            kind: FrameAccessKind::RelativeLookback { dist: 1 },
            bounds: FrameBoundsProof::StaticallyProved,
            min_step_at_site: 2,
            span: sp,
        }],
        sp,
        &int_a,
    )?;
    let ps_bytes = encode_frame_window_plan(&ps_plan, &int_a);
    let ret_tag_off = 4 + 2 + 1 + 8 + 1 + 5 + 1 + 4 + 4 + 1 + 1 + 4;
    assert_eq!(ps_bytes[ret_tag_off], 2);
    let mut bad_ret = ps_bytes.clone();
    bad_ret[ret_tag_off] = 99;
    assert!(matches!(
        decode_frame_window_plan(&bad_ret, &mut dec_int),
        Err(FramePlanError::Codec { .. })
    ));

    let kind_tag_off = ret_tag_off + 1 + 4 + 4 + 1 + 4 + 4;
    assert_eq!(ps_bytes[kind_tag_off], 1);
    let mut bad_kind = ps_bytes.clone();
    bad_kind[kind_tag_off] = 99;
    assert!(matches!(
        decode_frame_window_plan(&bad_kind, &mut dec_int),
        Err(FramePlanError::Codec { .. })
    ));

    let bounds_tag_off = kind_tag_off + 1 + 4;
    assert_eq!(ps_bytes[bounds_tag_off], 1);
    let mut bad_bounds = ps_bytes;
    bad_bounds[bounds_tag_off] = 99;
    assert!(matches!(
        decode_frame_window_plan(&bad_bounds, &mut dec_int),
        Err(FramePlanError::Codec { .. })
    ));
    Ok(())
}

fn make_single_fn(
    build_fn: impl FnOnce(&mut ModuleBuilder, &mut Interner) -> FuncId,
) -> (ZirModule, FuncId) {
    let mut b = ModuleBuilder::new();
    let mut int = Interner::new();
    let fid = build_fn(&mut b, &mut int);
    (b.finish(), fid)
}

#[test]
fn evaluator_vm_defensive_error_paths_fail_closed() -> TestResult {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let plan = FrameWindowPlan::new(
        vec![FrameVarWindowSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            max_lookback: 1,
            retention: ThetaRetentionSpec::FixedRing(2),
            sentinel_depth: 0,
            may_carry_skipped_sentinel: false,
            debug_name: None,
        }],
        ThetaStepCountSpec::ExactConst(4),
        None,
        false,
        vec![FrameAccessSite {
            var_slot: 0,
            kind: FrameAccessKind::RelativeLookback { dist: 1 },
            bounds: FrameBoundsProof::StaticallyProved,
            min_step_at_site: 4,
            span: sp,
        }],
        sp,
        &interner,
    )?;
    let (module, mut lowered) = lower_frame_window_to_zir(&plan, &mut interner)?;
    let base_in = FrameEvalInput {
        n_steps: 4,
        init_seed: 1,
        break_at: None,
        sentinels: vec![vec![]],
        slice_k: 1,
    };

    // 1. Missing FuncId on empty module.
    let empty_mod = ZirModule::new();
    assert!(matches!(
        eval_lowered_frame_zir(&empty_mod, &lowered, &plan, &base_in),
        Err(FramePlanError::Eval { .. })
    ));

    // 2. Non-terminating synthetic Theta exceeding input-derived step budget fails closed.
    let (m_inf, f_inf) = make_single_fn(|b, int| {
        let bf = EdgeFact::typed(ZirType::Bool);
        let inf_f = EdgeFact::typed(ZirType::Int);
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let c0 = b
            .emit_const(r, ConstVal::Int(zed_num::Int::from(0)), inf_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let (tb, tp) = b
            .create_region(RegionKind::ThetaBody, &[ParamSpec::new(inf_f.clone())])
            .ok()
            .unwrap_or_default();
        let ct = b
            .emit_const(tb, ConstVal::Bool(true), bf, sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let _ = b.set_region_results(tb, &[ct, tp[0]]);
        let tout = b
            .emit_theta(r, tb, &[c0], std::slice::from_ref(&inf_f), sp)
            .ok()
            .map(|x| x.1[0])
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[tout]);
        let name = int.intern("inf_theta");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    let mut low_inf = lowered.clone();
    low_inf.step_fn = f_inf;
    assert!(matches!(
        eval_lowered_frame_zir(&m_inf, &low_inf, &plan, &base_in),
        Err(FramePlanError::Eval { .. })
    ));

    // 3. StaticallyProved accessor invoked at n_steps = 0 triggers ArrayGet OOB error.
    let mut zero_in = base_in.clone();
    zero_in.n_steps = 0;
    assert!(matches!(
        eval_lowered_frame_zir(&module, &lowered, &plan, &zero_in),
        Err(FramePlanError::Eval { .. })
    ));

    // 4. Synthetic malformed ZIR modules exercising every defensive VM & unpack error arm.
    let any_f = EdgeFact::typed(ZirType::Unknown);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let int_f = EdgeFact::typed(ZirType::Int);

    // 4a. step_fn returning non-tuple (Bool).
    let (m_bool, f_bool) = make_single_fn(|b, int| {
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let c = b
            .emit_const(r, ConstVal::Bool(true), bool_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[c]);
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    lowered.step_fn = f_bool;
    assert!(eval_lowered_frame_zir(&m_bool, &lowered, &plan, &base_in).is_err());

    // 4b. step_fn returning 2-tuple (arity mismatch).
    let (m_t2, f_t2) = make_single_fn(|b, int| {
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let c = b
            .emit_const(r, ConstVal::Bool(false), bool_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let t = b
            .emit_prim(r, PrimOp::TupleMake, &[c, c], any_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[t]);
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    lowered.step_fn = f_t2;
    assert!(eval_lowered_frame_zir(&m_t2, &lowered, &plan, &base_in).is_err());

    // 4c. step_fn returning 3-tuple with non-Array rings.
    let (m_t3, f_t3) = make_single_fn(|b, int| {
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let c = b
            .emit_const(r, ConstVal::Bool(false), bool_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let t = b
            .emit_prim(r, PrimOp::TupleMake, &[c, c, c], any_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[t]);
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    lowered.step_fn = f_t3;
    assert!(eval_lowered_frame_zir(&m_t3, &lowered, &plan, &base_in).is_err());

    // 4d. step_fn returning (Bool, Bool, []) -> as_int() error.
    let (m_bad_int, f_bad_int) = make_single_fn(|b, int| {
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let cb = b
            .emit_const(r, ConstVal::Bool(true), bool_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let arr = b
            .emit_prim(r, PrimOp::ArrayMake, &[], any_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let t = b
            .emit_prim(r, PrimOp::TupleMake, &[cb, cb, arr], any_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[t]);
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    lowered.step_fn = f_bad_int;
    assert!(eval_lowered_frame_zir(&m_bad_int, &lowered, &plan, &base_in).is_err());

    // 4e. step_fn returning (0, Bool, []) -> as_int_vec() error.
    let (m_bad_lat, f_bad_lat) = make_single_fn(|b, int| {
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let ci = b
            .emit_const(r, ConstVal::Int(zed_num::Int::from(0)), int_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let cb = b
            .emit_const(r, ConstVal::Bool(true), bool_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let arr = b
            .emit_prim(r, PrimOp::ArrayMake, &[], any_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let t = b
            .emit_prim(r, PrimOp::TupleMake, &[ci, cb, arr], any_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[t]);
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    lowered.step_fn = f_bad_lat;
    assert!(eval_lowered_frame_zir(&m_bad_lat, &lowered, &plan, &base_in).is_err());

    // 4f. Unsupported const (Unit), unsupported PrimOp (Mul), non-Array ArrayLen, ArraySet OOB,
    //     non-Bool And, function with no results, uninitialized param, and unsupported NodeKind::Lambda.
    let (m_unit, f_unit) = make_single_fn(|b, int| {
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let u = b
            .emit_const(r, ConstVal::Unit, any_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[u]);
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    lowered.step_fn = f_unit;
    assert!(eval_lowered_frame_zir(&m_unit, &lowered, &plan, &base_in).is_err());

    let (m_mul, f_mul) = make_single_fn(|b, int| {
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let arr = b
            .emit_prim(r, PrimOp::ArrayMake, &[], any_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let m = b
            .emit_prim(r, PrimOp::Mul, &[arr, arr], any_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[m]);
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    lowered.step_fn = f_mul;
    assert!(eval_lowered_frame_zir(&m_mul, &lowered, &plan, &base_in).is_err());

    let (m_nonarr, f_nonarr) = make_single_fn(|b, int| {
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let ci = b
            .emit_const(r, ConstVal::Int(zed_num::Int::from(1)), int_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let l = b
            .emit_prim(r, PrimOp::ArrayLen, &[ci], int_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[l]);
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    lowered.step_fn = f_nonarr;
    assert!(eval_lowered_frame_zir(&m_nonarr, &lowered, &plan, &base_in).is_err());

    let (m_setoob, f_setoob) = make_single_fn(|b, int| {
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let arr = b
            .emit_prim(r, PrimOp::ArrayMake, &[], any_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let ci = b
            .emit_const(r, ConstVal::Int(zed_num::Int::from(5)), int_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let s = b
            .emit_prim(r, PrimOp::ArraySet, &[arr, ci, ci], any_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[s]);
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    lowered.step_fn = f_setoob;
    assert!(eval_lowered_frame_zir(&m_setoob, &lowered, &plan, &base_in).is_err());

    let (m_notbool, f_notbool) = make_single_fn(|b, int| {
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let ci = b
            .emit_const(r, ConstVal::Int(zed_num::Int::from(1)), int_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let a = b
            .emit_prim(r, PrimOp::And, &[ci, ci], bool_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[a]);
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    lowered.step_fn = f_notbool;
    assert!(eval_lowered_frame_zir(&m_notbool, &lowered, &plan, &base_in).is_err());

    let (m_nores, f_nores) = make_single_fn(|b, int| {
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    lowered.step_fn = f_nores;
    assert!(eval_lowered_frame_zir(&m_nores, &lowered, &plan, &base_in).is_err());

    let (m_uninit, f_uninit) = make_single_fn(|b, int| {
        let (r, p) = b
            .create_region(
                RegionKind::Function,
                &[
                    ParamSpec::new(int_f.clone()),
                    ParamSpec::new(int_f.clone()),
                    ParamSpec::new(int_f.clone()),
                    ParamSpec::new(int_f.clone()),
                ],
            )
            .ok()
            .unwrap_or_default();
        // Return 4th param (uninitialized since step_fn passes 3 args!).
        let _ = b.set_region_results(r, &[p[3]]);
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    lowered.step_fn = f_uninit;
    assert!(eval_lowered_frame_zir(&m_uninit, &lowered, &plan, &base_in).is_err());

    let (m_lam, f_lam) = make_single_fn(|b, int| {
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let (lb, _) = b
            .create_region(RegionKind::Lambda, &[])
            .ok()
            .unwrap_or_default();
        let l = b
            .emit_lambda(r, lb, 0, 0, &[], any_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[l]);
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    lowered.step_fn = f_lam;
    assert!(eval_lowered_frame_zir(&m_lam, &lowered, &plan, &base_in).is_err());

    // 4g. Bad second operands (`Add`, `And`, `ArrayGet`, `ArraySlice`) + non-Bool `Gamma` pred.
    let (m_add2, f_add2) = make_single_fn(|b, int| {
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let ci = b
            .emit_const(r, ConstVal::Int(zed_num::Int::from(1)), int_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let cb = b
            .emit_const(r, ConstVal::Bool(true), bool_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let s = b
            .emit_prim(r, PrimOp::Add, &[ci, cb], int_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[s]);
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    lowered.step_fn = f_add2;
    assert!(eval_lowered_frame_zir(&m_add2, &lowered, &plan, &base_in).is_err());

    let (m_and2, f_and2) = make_single_fn(|b, int| {
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let cb = b
            .emit_const(r, ConstVal::Bool(true), bool_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let ci = b
            .emit_const(r, ConstVal::Int(zed_num::Int::from(1)), int_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let s = b
            .emit_prim(r, PrimOp::And, &[cb, ci], bool_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[s]);
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    lowered.step_fn = f_and2;
    assert!(eval_lowered_frame_zir(&m_and2, &lowered, &plan, &base_in).is_err());

    let (m_get_bad, f_get_bad) = make_single_fn(|b, int| {
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let arr = b
            .emit_prim(r, PrimOp::ArrayMake, &[], any_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let cb = b
            .emit_const(r, ConstVal::Bool(true), bool_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let g = b
            .emit_prim(r, PrimOp::ArrayGet, &[arr, cb], any_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[g]);
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    lowered.step_fn = f_get_bad;
    assert!(eval_lowered_frame_zir(&m_get_bad, &lowered, &plan, &base_in).is_err());

    let (m_sl1, f_sl1) = make_single_fn(|b, int| {
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let arr = b
            .emit_prim(r, PrimOp::ArrayMake, &[], any_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let cb = b
            .emit_const(r, ConstVal::Bool(true), bool_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let s = b
            .emit_prim(r, PrimOp::ArraySlice, &[arr, cb, cb], any_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[s]);
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    lowered.step_fn = f_sl1;
    assert!(eval_lowered_frame_zir(&m_sl1, &lowered, &plan, &base_in).is_err());

    let (m_sl2, f_sl2) = make_single_fn(|b, int| {
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let arr = b
            .emit_prim(r, PrimOp::ArrayMake, &[], any_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let ci = b
            .emit_const(r, ConstVal::Int(zed_num::Int::from(0)), int_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let cb = b
            .emit_const(r, ConstVal::Bool(true), bool_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let s = b
            .emit_prim(r, PrimOp::ArraySlice, &[arr, ci, cb], any_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[s]);
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    lowered.step_fn = f_sl2;
    assert!(eval_lowered_frame_zir(&m_sl2, &lowered, &plan, &base_in).is_err());

    let (m_gam, f_gam) = make_single_fn(|b, int| {
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let ci = b
            .emit_const(r, ConstVal::Int(zed_num::Int::from(1)), int_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let (b0, _) = b
            .create_region(RegionKind::GammaBranch, &[])
            .ok()
            .unwrap_or_default();
        let (b1, _) = b
            .create_region(RegionKind::GammaBranch, &[])
            .ok()
            .unwrap_or_default();
        let g = b
            .emit_gamma(r, ci, &[], &[b0, b1], std::slice::from_ref(&int_f), sp)
            .ok()
            .map(|x| x.1[0])
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[g]);
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    lowered.step_fn = f_gam;
    assert!(eval_lowered_frame_zir(&m_gam, &lowered, &plan, &base_in).is_err());

    // 4h. Corrupt-ID & Theta-contract negative controls (`missing region/node/const/gamma/theta`,
    //     uninitialized node input, non-Bool theta cont, uninitialized theta carried).
    let (mut m_bad_body, mut low_bad) = lower_frame_window_to_zir(&plan, &mut interner)?;
    if let Some(f) = m_bad_body.funcs.get_mut(low_bad.step_fn) {
        f.body = RegionId(99_999);
    }
    assert!(eval_lowered_frame_zir(&m_bad_body, &low_bad, &plan, &base_in).is_err());

    let (mut m_bad_node, low_bn) = lower_frame_window_to_zir(&plan, &mut interner)?;
    let fn_body = m_bad_node.funcs.get(low_bn.step_fn).map(|f| f.body);
    if let Some(bid) = fn_body
        && let Some(reg) = m_bad_node.regions.get_mut(bid)
    {
        reg.nodes.insert(0, NodeId(99_999));
    }
    assert!(eval_lowered_frame_zir(&m_bad_node, &low_bn, &plan, &base_in).is_err());

    let (mut m_bad_const, low_bc) = lower_frame_window_to_zir(&plan, &mut interner)?;
    if let Some(bid) = m_bad_const.funcs.get(low_bc.step_fn).map(|f| f.body)
        && let Some(nid) = m_bad_const
            .regions
            .get(bid)
            .and_then(|r| r.nodes.first().copied())
        && let Some(node) = m_bad_const.nodes.get_mut(nid)
    {
        node.kind = NodeKind::Const(ConstId(99_999));
    }
    assert!(eval_lowered_frame_zir(&m_bad_const, &low_bc, &plan, &base_in).is_err());

    let (m_uninit_in, f_uninit_in) = make_single_fn(|b, int| {
        let (r, p) = b
            .create_region(
                RegionKind::Function,
                &[
                    ParamSpec::new(int_f.clone()),
                    ParamSpec::new(int_f.clone()),
                    ParamSpec::new(int_f.clone()),
                    ParamSpec::new(int_f.clone()),
                ],
            )
            .ok()
            .unwrap_or_default();
        let a = b
            .emit_prim(r, PrimOp::Add, &[p[0], p[3]], int_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[a]);
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    low_bad.step_fn = f_uninit_in;
    assert!(eval_lowered_frame_zir(&m_uninit_in, &low_bad, &plan, &base_in).is_err());

    let (mut m_bad_gam, f_bad_gam) = make_single_fn(|b, int| {
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let cb = b
            .emit_const(r, ConstVal::Bool(true), bool_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let (b0, _) = b
            .create_region(RegionKind::GammaBranch, &[])
            .ok()
            .unwrap_or_default();
        let (b1, _) = b
            .create_region(RegionKind::GammaBranch, &[])
            .ok()
            .unwrap_or_default();
        let g = b
            .emit_gamma(r, cb, &[], &[b0, b1], std::slice::from_ref(&int_f), sp)
            .ok()
            .map(|x| x.1[0])
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[g]);
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    if let Some(bid) = m_bad_gam.funcs.get(f_bad_gam).map(|f| f.body)
        && let Some(gnid) = m_bad_gam
            .regions
            .get(bid)
            .and_then(|r| r.nodes.get(1).copied())
        && let Some(node) = m_bad_gam.nodes.get_mut(gnid)
    {
        node.kind = NodeKind::Gamma {
            branches: IdSpan {
                start: 99_999,
                len: 2,
            },
        };
    }
    low_bad.step_fn = f_bad_gam;
    assert!(eval_lowered_frame_zir(&m_bad_gam, &low_bad, &plan, &base_in).is_err());

    let (m_bad_th, f_bad_th) = make_single_fn(|b, int| {
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let ci = b
            .emit_const(r, ConstVal::Int(zed_num::Int::from(1)), int_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let (tb, tp) = b
            .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])
            .ok()
            .unwrap_or_default();
        // Return Int (non-Bool!) as Theta cont result[0]!
        let _ = b.set_region_results(tb, &[tp[0], tp[0]]);
        let tout = b
            .emit_theta(r, tb, &[ci], std::slice::from_ref(&int_f), sp)
            .ok()
            .map(|x| x.1[0])
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[tout]);
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    low_bad.step_fn = f_bad_th;
    assert!(eval_lowered_frame_zir(&m_bad_th, &low_bad, &plan, &base_in).is_err());

    let (mut m_miss_th, f_miss_th) = make_single_fn(|b, int| {
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let ci = b
            .emit_const(r, ConstVal::Int(zed_num::Int::from(1)), int_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let (tb, tp) = b
            .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])
            .ok()
            .unwrap_or_default();
        let _ = b.set_region_results(tb, &[tp[0], tp[0]]);
        let tout = b
            .emit_theta(r, tb, &[ci], std::slice::from_ref(&int_f), sp)
            .ok()
            .map(|x| x.1[0])
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[tout]);
        let name = int.intern("f");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    if let Some(bid) = m_miss_th.funcs.get(f_miss_th).map(|f| f.body)
        && let Some(tnid) = m_miss_th
            .regions
            .get(bid)
            .and_then(|r| r.nodes.get(1).copied())
        && let Some(node) = m_miss_th.nodes.get_mut(tnid)
    {
        node.kind = NodeKind::Theta {
            body: RegionId(99_999),
        };
    }
    low_bad.step_fn = f_miss_th;
    assert!(eval_lowered_frame_zir(&m_miss_th, &low_bad, &plan, &base_in).is_err());

    // 4i. access_fn returning unexpected Bool value.
    let (mut mod_acc, mut low_acc) = lower_frame_window_to_zir(&plan, &mut interner)?;
    let (m_acc_bad, f_acc_bad) = make_single_fn(|b, int| {
        let (r, _) = b
            .create_region(RegionKind::Function, &[])
            .ok()
            .unwrap_or_default();
        let cb = b
            .emit_const(r, ConstVal::Bool(true), bool_f.clone(), sp)
            .ok()
            .map(|x| x.1)
            .unwrap_or_default();
        let _ = b.set_region_results(r, &[cb]);
        let name = int.intern("bad_acc");
        b.add_function(name, r, true, sp).ok().unwrap_or_default()
    });
    // Swap lowered's access_fn[0] body to return Bool directly inside `mod_acc` by replacing `mod_acc` consts?
    // Even simpler: use a `ZirModule` whose step_fn returns `(0, [0], [[]])` and access_fn returns `Bool(true)`!
    let mut b_both = ModuleBuilder::new();
    let (r_step, _) = b_both.create_region(RegionKind::Function, &[])?;
    let c0 = b_both
        .emit_const(
            r_step,
            ConstVal::Int(zed_num::Int::from(0)),
            int_f.clone(),
            sp,
        )?
        .1;
    let lat = b_both
        .emit_prim(r_step, PrimOp::ArrayMake, &[c0], any_f.clone(), sp)?
        .1;
    let empty = b_both
        .emit_prim(r_step, PrimOp::ArrayMake, &[], any_f.clone(), sp)?
        .1;
    let rngs = b_both
        .emit_prim(r_step, PrimOp::ArrayMake, &[empty], any_f.clone(), sp)?
        .1;
    let tup = b_both
        .emit_prim(
            r_step,
            PrimOp::TupleMake,
            &[c0, lat, rngs],
            any_f.clone(),
            sp,
        )?
        .1;
    b_both.set_region_results(r_step, &[tup])?;
    let nm_s = interner.intern("s");
    let fid_s = b_both.add_function(nm_s, r_step, true, sp)?;

    let (r_acc, _) = b_both.create_region(RegionKind::Function, &[])?;
    let c_true = b_both
        .emit_const(r_acc, ConstVal::Bool(true), bool_f.clone(), sp)?
        .1;
    b_both.set_region_results(r_acc, &[c_true])?;
    let nm_a = interner.intern("a");
    let fid_a = b_both.add_function(nm_a, r_acc, true, sp)?;
    let mod_both = b_both.finish();
    low_acc.step_fn = fid_s;
    low_acc.access_fns[0] = fid_a;
    assert!(matches!(
        eval_lowered_frame_zir(&mod_both, &low_acc, &plan, &base_in),
        Err(FramePlanError::Eval { .. })
    ));
    let _ = (&mut mod_acc, m_acc_bad, f_acc_bad);
    Ok(())
}
