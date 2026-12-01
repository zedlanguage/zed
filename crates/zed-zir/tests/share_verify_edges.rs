//! Targeted adversarial verifier tests covering every branch of
//! `share_verify.rs` and `share_verify_nodes.rs`:
//! - `Lambda` with parallel body, shared capture vs `Local` capture, capture-param
//!   mismatch, result mismatch, and uncaptured outer-ref mismatch,
//! - non-parallel `ApplyTarget::Direct` arg/param and out/res mismatches,
//! - non-parallel `ApplyTarget::Indirect` callee/arg and callee/out mismatches,
//! - `ElseHandle` `AtomWrap`, parallel catch param, `body.results` -> catch hub,
//!   and nested partial `ElseHandle` hub mismatches,
//! - `PromoteSite` referencing a `Local` heap value, and `exported_may_run_parallel`.

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, PromoteKind, PromoteSite, RegionKind, ShareError, ShareMode, SharePlan, ShareRoots,
    ZirType, analyze_share, verify_share_plan,
};

fn f(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ty)
}

fn f_i64() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0i64),
        Int::from(100i64),
    )))
}

fn resign(plan: &mut SharePlan) {
    plan.digest = plan.compute_digest();
}

#[test]
fn verifier_catches_all_lambda_and_indirect_apply_tamperings() -> Result<(), ShareError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let fn_ty = ZirType::Function {
        params: vec![ZirType::Str],
        results: vec![ZirType::Str],
    };

    let (fid, r, p) = b
        .begin_function(
            interner.intern("lam_edges"),
            &[
                ParamSpec::new(f(ZirType::Str)),
                ParamSpec::new(f(ZirType::Str)),
                ParamSpec::new(f(ZirType::Str)),
            ],
            true,
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_entry(fid);
    // Lambda with parallel body `lb`, capturing `p[0]` explicitly and referencing `p[1]` as outer ref.
    let (lb, lbp) = b
        .create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::new(f(ZirType::Str)),
                ParamSpec::new(f(ZirType::Str)),
            ],
        )
        .map_err(ShareError::InvalidZir)?;
    let _ = b
        .emit_prim(lb, PrimOp::ArrayLen, &[p[1]], f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, lam_res) = b
        .emit_const(lb, ConstVal::Str("ret".to_owned()), f(ZirType::Str), sp)
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(lb, &[lam_res])
        .map_err(ShareError::InvalidZir)?;
    let (_, lam_val) = b
        .emit_lambda(r, lb, 1, 1, &[p[0]], f(fn_ty), sp)
        .map_err(ShareError::InvalidZir)?;
    // Non-parallel indirect call on `lam_val` with argument `p[2]`.
    let (_, ind_outs) = b
        .emit_apply(
            r,
            ApplyTarget::Indirect,
            &[lam_val, p[2]],
            &[f(ZirType::Str)],
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(r, &[ind_outs[0]])
        .map_err(ShareError::InvalidZir)?;

    let module = b.finish();
    // Case A: `lb` is a parallel region -> hits parallel-lambda-body check.
    let roots_par_lb = ShareRoots::new().with_parallel_region(lb);
    let plan_a = analyze_share(&module, &roots_par_lb)?;
    verify_share_plan(&module, &roots_par_lb, &plan_a)?;

    let mut bad_par_lam = plan_a.clone();
    bad_par_lam.value_modes.insert(lam_val, ShareMode::Local);
    resign(&mut bad_par_lam);
    assert!(matches!(
        verify_share_plan(&module, &roots_par_lb, &bad_par_lam),
        Err(ShareError::UnpromotedEscape { .. })
    ));

    // Case B: `lam_val` shared via `shared_values` (so `lb` is NOT in `parallel_regions`),
    // allowing direct surgical tests of every closure & indirect-apply check!
    let roots_shared_lam = ShareRoots::new().with_shared_value(lam_val);
    let plan_b = analyze_share(&module, &roots_shared_lam)?;
    verify_share_plan(&module, &roots_shared_lam, &plan_b)?;

    // B1. Shared lambda references `Local` uncaptured outer value `p[1]`.
    let mut bad_outer = plan_b.clone();
    bad_outer.value_modes.insert(p[1], ShareMode::Local);
    resign(&mut bad_outer);
    assert!(matches!(
        verify_share_plan(&module, &roots_shared_lam, &bad_outer),
        Err(ShareError::ClosureShareMismatch { .. })
    ));

    // B2. Shared lambda captures `Local` explicit capture `p[0]`.
    let mut bad_cap = plan_b.clone();
    bad_cap.value_modes.insert(p[0], ShareMode::Local);
    resign(&mut bad_cap);
    assert!(matches!(
        verify_share_plan(&module, &roots_shared_lam, &bad_cap),
        Err(ShareError::ClosureShareMismatch { .. })
    ));

    // B3. Capture input (`p[0]` = Shared) disagrees with body `cap_param` (`lbp[1]` = Local).
    let mut bad_cap_param = plan_b.clone();
    bad_cap_param.value_modes.insert(lbp[1], ShareMode::Local);
    resign(&mut bad_cap_param);
    assert!(matches!(
        verify_share_plan(&module, &roots_shared_lam, &bad_cap_param),
        Err(ShareError::ClosureShareMismatch { .. })
    ));

    // B4. Lambda closure (`lam_val` = Shared) disagrees with `lam_res` (= Local).
    let mut bad_lam_res = plan_b.clone();
    bad_lam_res.value_modes.insert(lam_res, ShareMode::Local);
    resign(&mut bad_lam_res);
    assert!(matches!(
        verify_share_plan(&module, &roots_shared_lam, &bad_lam_res),
        Err(ShareError::ClosureShareMismatch { .. })
    ));

    // B5. Indirect apply callee (`lam_val` = Shared) disagrees with argument (`p[2]` = Local).
    let mut bad_ind_arg = plan_b.clone();
    bad_ind_arg.value_modes.insert(p[2], ShareMode::Local);
    resign(&mut bad_ind_arg);
    assert!(matches!(
        verify_share_plan(&module, &roots_shared_lam, &bad_ind_arg),
        Err(ShareError::ClosureShareMismatch { .. })
    ));

    // B6. Indirect apply callee (`lam_val` = Shared) disagrees with result (`ind_outs[0]` = Local).
    let mut bad_ind_out = plan_b.clone();
    bad_ind_out
        .value_modes
        .insert(ind_outs[0], ShareMode::Local);
    resign(&mut bad_ind_out);
    assert!(matches!(
        verify_share_plan(&module, &roots_shared_lam, &bad_ind_out),
        Err(ShareError::ClosureShareMismatch { .. })
    ));
    Ok(())
}

#[test]
fn verifier_catches_direct_call_else_handle_and_local_promote_tamperings() -> Result<(), ShareError>
{
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let err_a = interner.intern("eA");
    let err_b = interner.intern("eB");

    // Non-parallel callee `id(x) -> x`.
    let (callee_fid, cr, cp) = b
        .begin_function(
            interner.intern("id_nonpar"),
            &[ParamSpec::new(f(ZirType::Str))],
            false,
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(cr, &[cp[0]])
        .map_err(ShareError::InvalidZir)?;

    let (main_fid, r, p) = b
        .begin_function(
            interner.intern("main_edges"),
            &[
                ParamSpec::new(f(ZirType::Str)),
                ParamSpec::new(f(ZirType::Str)),
            ],
            true,
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_entry(main_fid);
    let (_, call_outs) = b
        .emit_apply(
            r,
            ApplyTarget::Direct(callee_fid),
            &[p[0]],
            &[f(ZirType::Str)],
            sp,
        )
        .map_err(ShareError::InvalidZir)?;

    // ElseHandle with AtomWrap inside `eb` + arm `#eA` + default arm.
    let (eb, ebp) = b
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(f(ZirType::Str))])
        .map_err(ShareError::InvalidZir)?;
    let (_, wrapped) = b
        .emit_prim(
            eb,
            PrimOp::AtomWrap(err_a),
            &[ebp[0]],
            f(ZirType::Atom(None)),
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(eb, &[wrapped])
        .map_err(ShareError::InvalidZir)?;
    let (eh, ehp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(f(ZirType::Atom(None))),
                ParamSpec::new(f(ZirType::Str)),
            ],
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(eh, &[ehp[0]])
        .map_err(ShareError::InvalidZir)?;
    let (ed, edp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(f(ZirType::Atom(None))),
                ParamSpec::new(f(ZirType::Str)),
            ],
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(ed, &[edp[0]])
        .map_err(ShareError::InvalidZir)?;
    let (_, eh_outs) = b
        .emit_else_handle(
            r,
            eb,
            &[ElseArm {
                atom: err_b,
                handler: eh,
            }],
            Some(ed),
            &[call_outs[0]],
            &[f(ZirType::Atom(None))],
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(r, &[eh_outs[0], p[1]])
        .map_err(ShareError::InvalidZir)?;

    let module = b.finish();

    // 1. Direct call arg/param & out/res mismatches (`p[0]` seeded shared, `callee` non-parallel).
    let roots_shared = ShareRoots::new().with_shared_value(p[0]);
    let plan = analyze_share(&module, &roots_shared)?;
    verify_share_plan(&module, &roots_shared, &plan)?;

    let mut bad_call_param = plan.clone();
    bad_call_param.value_modes.insert(cp[0], ShareMode::Local);
    resign(&mut bad_call_param);
    assert!(matches!(
        verify_share_plan(&module, &roots_shared, &bad_call_param),
        Err(ShareError::CallShareMismatch { .. })
    ));

    let mut bad_call_out = plan.clone();
    bad_call_out
        .value_modes
        .insert(call_outs[0], ShareMode::Local);
    bad_call_out.value_modes.insert(ebp[0], ShareMode::Local);
    bad_call_out.value_modes.insert(wrapped, ShareMode::Local);
    bad_call_out.value_modes.insert(ehp[0], ShareMode::Local);
    bad_call_out.value_modes.insert(ehp[1], ShareMode::Local);
    bad_call_out.value_modes.insert(edp[0], ShareMode::Local);
    bad_call_out.value_modes.insert(edp[1], ShareMode::Local);
    bad_call_out
        .value_modes
        .insert(eh_outs[0], ShareMode::Local);
    resign(&mut bad_call_out);
    assert!(matches!(
        verify_share_plan(&module, &roots_shared, &bad_call_out),
        Err(ShareError::CallShareMismatch { .. })
    ));

    // 2. AtomWrap output vs ElseHandle catch hub mismatch.
    let mut bad_atom = plan.clone();
    bad_atom.value_modes.insert(ehp[0], ShareMode::Local);
    bad_atom.value_modes.insert(edp[0], ShareMode::Local);
    resign(&mut bad_atom);
    assert!(matches!(
        verify_share_plan(&module, &roots_shared, &bad_atom),
        Err(ShareError::ControlFlowShareMismatch { .. })
    ));

    // 3. Parallel ElseHandle body verifies cleanly with catch param shared.
    let roots_par_eb = ShareRoots::new().with_parallel_region(eb);
    let plan_eb = analyze_share(&module, &roots_par_eb)?;
    verify_share_plan(&module, &roots_par_eb, &plan_eb)?;
    assert_eq!(plan_eb.value_mode(ehp[0]), ShareMode::MaybeShared);

    // 4. `PromoteSite` referencing a `Local` heap value (`p[1]`) -> `InvalidPromoteSite`!
    let mut local_promote = plan.clone();
    local_promote.promote_to_atomic.push(PromoteSite {
        region: r,
        node: None,
        slot: 0,
        value: p[1],
        kind: PromoteKind::ParallelRegionEntry,
    });
    local_promote.promote_to_atomic.sort_unstable();
    resign(&mut local_promote);
    assert!(matches!(
        verify_share_plan(&module, &roots_shared, &local_promote),
        Err(ShareError::InvalidPromoteSite { .. })
    ));

    // 5. `exported_may_run_parallel = true` marks exported `main_edges`'s params/results shared.
    let roots_exp = ShareRoots::new().with_exported_parallel(true);
    let plan_exp = analyze_share(&module, &roots_exp)?;
    verify_share_plan(&module, &roots_exp, &plan_exp)?;
    assert_eq!(plan_exp.value_mode(p[1]), ShareMode::MaybeShared);
    assert!(plan_exp.is_region_parallel(r));

    // 6. Exercise ShareError Display/Debug formatting on representative errors.
    let err_str = format!(
        "{} {:?}",
        ShareError::DigestMismatch {
            expected: plan.digest,
            found: zed_hash::Digest::ZERO,
        },
        ShareError::RegionParallelMismatch {
            region: r,
            expected: true,
            got: false,
        }
    );
    assert!(!err_str.is_empty());

    // 7. Invalid ZIR rejected by both analyze_share and verify_share_plan.
    let mut bad_mod = module.clone();
    bad_mod.entry = Some(zed_zir::FuncId(99_999));
    assert!(matches!(
        analyze_share(&bad_mod, &ShareRoots::new()),
        Err(ShareError::InvalidZir(_))
    ));
    assert!(matches!(
        verify_share_plan(&bad_mod, &ShareRoots::new(), &plan),
        Err(ShareError::InvalidZir(_))
    ));
    let _ = f_i64();
    Ok(())
}

#[test]
fn verifier_catches_else_body_result_to_hub_mismatch_without_atom_wrap() -> Result<(), ShareError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let err_a = interner.intern("eOnly");

    let (fid, r, p) = b
        .begin_function(
            interner.intern("else_res_hub"),
            &[ParamSpec::new(f(ZirType::Str))],
            true,
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_entry(fid);
    let (eb, ebp) = b
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(f(ZirType::Str))])
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(eb, &[ebp[0]])
        .map_err(ShareError::InvalidZir)?;
    let (eh, ehp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(f(ZirType::Atom(None))),
                ParamSpec::new(f(ZirType::Str)),
            ],
        )
        .map_err(ShareError::InvalidZir)?;
    let (_, eh_res) = b
        .emit_const(
            eh,
            ConstVal::Str("fallback".to_owned()),
            f(ZirType::Str),
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(eh, &[eh_res])
        .map_err(ShareError::InvalidZir)?;
    let (_, outs) = b
        .emit_else_handle(
            r,
            eb,
            &[ElseArm {
                atom: err_a,
                handler: eh,
            }],
            None,
            &[p[0]],
            &[f(ZirType::Str)],
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(r, &[outs[0]])
        .map_err(ShareError::InvalidZir)?;

    let module = b.finish();
    let roots = ShareRoots::new().with_shared_value(p[0]);
    let plan = analyze_share(&module, &roots)?;
    verify_share_plan(&module, &roots, &plan)?;

    // Downgrade catch param `ehp[0]` while `eb` result `ebp[0]` is shared -> hits `bres -> h0` check!
    let mut bad_hub = plan.clone();
    bad_hub.value_modes.insert(ehp[0], ShareMode::Local);
    resign(&mut bad_hub);
    assert!(matches!(
        verify_share_plan(&module, &roots, &bad_hub),
        Err(ShareError::ControlFlowShareMismatch { .. })
    ));

    // ElseHandle body param, handler forwarded param, and handler result mismatches (non-parallel).
    for v in [ebp[0], ehp[1], eh_res] {
        let mut bad_eh = plan.clone();
        bad_eh.value_modes.insert(v, ShareMode::Local);
        resign(&mut bad_eh);
        assert!(matches!(
            verify_share_plan(&module, &roots, &bad_eh),
            Err(ShareError::ControlFlowShareMismatch { .. })
        ));
    }

    // Invalid roots rejected by analyze_share as well as verify_share_plan.
    let bad_roots = ShareRoots::new().with_shared_value(zed_zir::ValueId(99_999));
    assert!(matches!(
        analyze_share(&module, &bad_roots),
        Err(ShareError::InvalidRoot { .. })
    ));

    // Parallel ElseHandle body (without AtomWrap): downgrading catch param hits `UnpromotedEscape`!
    let roots_par_eb = ShareRoots::new().with_parallel_region(eb);
    let plan_eb = analyze_share(&module, &roots_par_eb)?;
    verify_share_plan(&module, &roots_par_eb, &plan_eb)?;
    let mut bad_par_catch = plan_eb;
    bad_par_catch.value_modes.insert(ehp[0], ShareMode::Local);
    resign(&mut bad_par_catch);
    assert!(matches!(
        verify_share_plan(&module, &roots_par_eb, &bad_par_catch),
        Err(ShareError::UnpromotedEscape { .. })
    ));
    Ok(())
}
