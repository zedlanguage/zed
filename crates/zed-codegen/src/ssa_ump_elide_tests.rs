//! Unit tests for `ssa_ump_elide` stack-origin propagation and depth bounds.

use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType};

use super::UmpLowerState;

#[test]
fn stack_origin_tracks_gamma_load_param_and_depth_limit() -> Result<(), Box<dyn std::error::Error>>
{
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let f_main = it.intern("main");
    let af = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let bf = EdgeFact::typed(ZirType::Bool);
    let mut mb = ModuleBuilder::new();
    let (mf, mr, mps) = mb.begin_function(f_main, &[ParamSpec::new(af.clone())], true, sp)?;
    mb.set_entry(mf);
    let (_, lp) = mb.emit_load_param(mr, 0, af.clone(), sp)?;
    let (_, kt) = mb.emit_const(mr, ConstVal::Bool(true), bf, sp)?;
    let (gf, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(gf, &[lp])?;
    let (gt, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c0) = mb.emit_const(
        gt,
        ConstVal::Int(Int::from(0)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, a0) = mb.emit_prim(gt, PrimOp::ArrayMake, &[c0], af.clone(), sp)?;
    mb.set_region_results(gt, &[a0])?;
    let (_, gm) = mb.emit_gamma(mr, kt, &[], &[gf, gt], &[af], sp)?;
    mb.set_region_results(mr, &[gm[0]])?;
    let m = mb.finish();
    let rc = zed_zir::plan_module_rc(&m)?;
    let mut st = UmpLowerState::build(
        &m,
        &rc,
        &crate::proof_opts::analyze_module_opts(&m, &rc, true),
        &crate::ssa_lower_frame::FrameLowerIndex::default(),
        &crate::scalar_ret_lower::ScalarRetState::default(),
    );
    let mut ex = FastHashSet::default();
    ex.insert(mps[0]);
    assert!(st.is_stack_excluded(&m, &ex, gm[0]));
    assert!(!st.stack.may_originate_on_stack(&m, &ex, gm[0], 0));
    st.stack.frame_excluded.insert(a0);
    assert!(st.is_stack_excluded(&m, &FastHashSet::default(), a0));
    assert!(UmpLowerState::disabled().plan.is_none());
    Ok(())
}

#[test]
fn stack_origin_tracks_gamma_branch_else_handle_record_and_push_params()
-> Result<(), Box<dyn std::error::Error>> {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let f_main = it.intern("main");
    let k_arr = it.intern("arr");
    let err_a = it.intern("outOfBounds");
    let af = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let bf = EdgeFact::typed(ZirType::Bool);
    let ifact = EdgeFact::typed(ZirType::Int);
    let mut mb = ModuleBuilder::new();
    let (mf, mr, mps) = mb.begin_function(f_main, &[ParamSpec::new(bf)], true, sp)?;
    mb.set_entry(mf);
    let (_, a_empty) = mb.emit_prim(mr, PrimOp::ArrayMake, &[], af.clone(), sp)?;
    let (_, b_empty) = mb.emit_prim(mr, PrimOp::ArrayMake, &[], af.clone(), sp)?;
    let (gf, gfp) = mb.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(af.clone()), ParamSpec::new(af.clone())],
    )?;
    mb.set_region_results(gf, &[gfp[0]])?;
    let (gt, gtp) = mb.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(af.clone()), ParamSpec::new(af.clone())],
    )?;
    mb.set_region_results(gt, &[gtp[1]])?;
    let (_, gm) = mb.emit_gamma(
        mr,
        mps[0],
        &[a_empty, b_empty],
        &[gf, gt],
        std::slice::from_ref(&af),
        sp,
    )?;
    let (_, ka) = mb.emit_const(mr, ConstVal::Atom(k_arr), EdgeFact::unknown(), sp)?;
    let (_, rec) = mb.emit_prim(
        mr,
        PrimOp::RecordMake,
        &[ka, gm[0]],
        EdgeFact::unknown(),
        sp,
    )?;
    let (_, proj) = mb.emit_prim(mr, PrimOp::RecordGet(k_arr), &[rec], af.clone(), sp)?;
    let (_, c1) = mb.emit_const(mr, ConstVal::Int(Int::from(1)), ifact, sp)?;
    let (_, pushed) = mb.emit_prim(mr, PrimOp::ArrayPush, &[proj, c1], af.clone(), sp)?;
    let (eb, ebp) = mb.create_region(RegionKind::ElseBody, &[ParamSpec::new(af.clone())])?;
    mb.set_region_results(eb, &[ebp[0]])?;
    let (eh, ehp) = mb.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::unknown()),
            ParamSpec::new(af.clone()),
        ],
    )?;
    mb.set_region_results(eh, &[ehp[1]])?;
    let (ed, edp) = mb.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::unknown()),
            ParamSpec::new(af.clone()),
        ],
    )?;
    mb.set_region_results(ed, &[edp[1]])?;
    let (_, eh_out) = mb.emit_else_handle(
        mr,
        eb,
        &[zed_zir::ElseArm {
            atom: err_a,
            handler: eh,
        }],
        Some(ed),
        &[pushed],
        std::slice::from_ref(&af),
        sp,
    )?;
    mb.set_region_results(mr, &[eh_out[0]])?;
    let m = mb.finish();
    let rc = zed_zir::plan_module_rc(&m)?;
    let mut st = UmpLowerState::build(
        &m,
        &rc,
        &crate::proof_opts::analyze_module_opts(&m, &rc, true),
        &crate::ssa_lower_frame::FrameLowerIndex::default(),
        &crate::scalar_ret_lower::ScalarRetState::default(),
    );
    st.mark_func_stack_resident(a_empty);
    let empty = FastHashSet::default();
    assert!(st.is_stack_excluded(&m, &empty, gfp[0]));
    assert!(st.is_stack_excluded(&m, &empty, gm[0]));
    assert!(st.is_stack_excluded(&m, &empty, proj));
    assert!(st.is_stack_excluded(&m, &empty, pushed));
    assert!(st.is_stack_excluded(&m, &empty, ebp[0]));
    assert!(st.is_stack_excluded(&m, &empty, ehp[1]));
    assert!(st.is_stack_excluded(&m, &empty, edp[1]));
    assert!(st.is_stack_excluded(&m, &empty, eh_out[0]));
    assert!(!st.is_stack_excluded(&m, &empty, gtp[1]));
    assert!(!st.is_stack_excluded(&m, &empty, ehp[0]));
    Ok(())
}

#[test]
fn ump6_firewall_rejects_forged_or_tampered_static_memory_plan()
-> Result<(), Box<dyn std::error::Error>> {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let f_main = it.intern("main");
    let af = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let ifact = EdgeFact::typed(ZirType::Int);
    let mut mb = ModuleBuilder::new();
    let (mf, mr, mps) = mb.begin_function(f_main, &[ParamSpec::new(af.clone())], true, sp)?;
    mb.set_entry(mf);
    let (_, c1) = mb.emit_const(mr, ConstVal::Int(Int::from(1)), ifact, sp)?;
    let (push_nid, pushed) = mb.emit_prim(mr, PrimOp::ArrayPush, &[mps[0], c1], af, sp)?;
    mb.set_region_results(mr, &[pushed])?;
    let m = mb.finish();
    let rc = zed_zir::plan_module_rc(&m)?;
    let opt = crate::proof_opts::analyze_module_opts(&m, &rc, true);
    let frame = crate::ssa_lower_frame::FrameLowerIndex::default();
    let scalar = crate::scalar_ret_lower::ScalarRetState::default();

    let good_plan = zed_zir::plan_static_memory(&m, &rc)?;
    let good_cert = zed_verify::build_memory_plan_cert(&m, &it, &good_plan)?;
    let ok_st = UmpLowerState::build_certified(
        &m,
        &it,
        &rc,
        &opt,
        &frame,
        &scalar,
        (good_plan.clone(), &good_cert),
    )?;
    assert!(ok_st.plan.is_some());

    // Negative control 1: forge `elide_cow_check = true` on exported-param ArrayPush (re-signed cert).
    let mut forged_cow = good_plan.clone();
    let mut nel = forged_cow.node_elision(push_nid);
    nel.elide_cow_check = true;
    forged_cow.node_elisions.insert(push_nid, nel);
    let forged_cow_cert = zed_verify::build_memory_plan_cert(&m, &it, &forged_cow)?;
    assert!(
        UmpLowerState::build_certified(
            &m,
            &it,
            &rc,
            &opt,
            &frame,
            &scalar,
            (forged_cow, &forged_cow_cert),
        )
        .is_err(),
        "forged elide_cow_check on Dynamic exported param must be rejected fail-closed"
    );

    // Negative control 2: forge `StaticCard::Unique` on exported entry param (re-signed cert).
    let mut forged_card = good_plan.clone();
    forged_card
        .value_card
        .insert(mps[0], zed_zir::StaticCard::Unique);
    let forged_card_cert = zed_verify::build_memory_plan_cert(&m, &it, &forged_card)?;
    assert!(
        UmpLowerState::build_certified(
            &m,
            &it,
            &rc,
            &opt,
            &frame,
            &scalar,
            (forged_card, &forged_card_cert),
        )
        .is_err(),
        "forged StaticCard::Unique on exported param must be rejected fail-closed"
    );

    // Negative control 3: tamper with certificate commitment digest.
    let mut bad_cert = good_cert;
    bad_cert.plan_digest = zed_hash::Digest::from_bytes([0xA5; 32]);
    assert!(
        UmpLowerState::build_certified(&m, &it, &rc, &opt, &frame, &scalar, (good_plan, &bad_cert),)
            .is_err(),
        "tampered plan_digest certificate must be rejected fail-closed"
    );
    Ok(())
}
