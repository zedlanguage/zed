//! Targeted branch-coverage tests for §2.4.1/§2.4.2 verifier fault paths
//! (`rc_verify_dismantle`, `rc_verify_ext`, `rc_verify_modes`, `rc_verify_restitute`).

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder,
    OwnershipMode, ParamSpec, PrimOp, RcOp, RcPlanError, RegionKind, ZirType, plan_module_rc,
    verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
fn verify_rejects_remaining_dismantle_ext_restitute_and_mode_faults() -> TestRes {
    let mut interner = Interner::new();
    let f_xs = interner.intern("xs");
    let f_ys = interner.intern("ys");
    let f_miss = interner.intern("missing");
    let oob = interner.intern("outOfBounds");
    let nf = interner.intern("notFound");
    let bad = interner.intern("badKey");
    let sp = Span::synthetic();

    let int_f = bounded(0, 100);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let rec_t = ZirType::Record(vec![(f_xs, arr_t.clone()), (f_ys, arr_t.clone())]);
    let rec_f = EdgeFact::typed(rec_t);
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let nf_f = EdgeFact::typed(ZirType::Atom(Some(nf)));
    let bad_f = EdgeFact::typed(ZirType::Atom(Some(bad)));
    let arr_oob_f = EdgeFact::typed(ZirType::Union(vec![
        arr_t.clone(),
        ZirType::Atom(Some(oob)),
    ]));
    let arr_2err_f = EdgeFact::typed(ZirType::Union(vec![
        arr_t,
        ZirType::Atom(Some(nf)),
        ZirType::Atom(Some(bad)),
    ]));

    let mut b = ModuleBuilder::new();
    // 2-tag callee (`#nf` & `#bad` both untouched) for Gamma sole-tag verifier fault.
    let (fid_2t, r2t, p2t) = b.begin_function(
        interner.intern("two_tag_c"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (b20, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c2n) = b.emit_const(b20, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(b20, &[c2n])?;
    let (b21, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c2b) = b.emit_const(b21, ConstVal::Atom(bad), bad_f.clone(), sp)?;
    b.set_region_results(b21, &[c2b])?;
    let (b22, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ap2) = b.emit_prim(b22, PrimOp::ArrayPush, &[p2t[0], p2t[1]], arr_f.clone(), sp)?;
    b.set_region_results(b22, &[ap2])?;
    let (_, g2t) = b.emit_gamma(
        r2t,
        p2t[1],
        &[],
        &[b20, b21, b22],
        std::slice::from_ref(&arr_2err_f),
        sp,
    )?;
    b.set_region_results(r2t, &[g2t[0]])?;

    // Fn1: Residual shell passed to `RecordWith(f_miss)` AND to non-refill `ArrayLen` (using `rec` in slot 0).
    let (_, r1, p1) = b.begin_function(
        interner.intern("residual_consumer_faults"),
        &[
            ParamSpec::new(rec_f.clone()),
            ParamSpec::new(rec_f.clone()),
            ParamSpec::new(arr_f.clone()),
        ],
        false,
        sp,
    )?;
    let (nid_g1, v_g1) = b.emit_prim(r1, PrimOp::RecordGet(f_xs), &[p1[0]], arr_f.clone(), sp)?;
    let (_, _rw_miss) = b.emit_prim(
        r1,
        PrimOp::RecordWith(f_miss),
        &[p1[0], v_g1],
        rec_f.clone(),
        sp,
    )?;
    let (nid_g2, v_g2) = b.emit_prim(r1, PrimOp::RecordGet(f_xs), &[p1[1]], arr_f.clone(), sp)?;
    let (_, _non_refill) = b.emit_prim(r1, PrimOp::ArrayPush, &[p1[1], v_g2], arr_f.clone(), sp)?;
    b.set_region_results(r1, &[p1[2]])?;

    // Fn2: Gamma sole-tag fault + outer Gamma live-in-other-branch fault.
    let (_, r2, p2) = b.begin_function(
        interner.intern("gamma_restitute_faults"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (nid_c2t, v_c2t) = b.emit_apply(
        r2,
        ApplyTarget::Direct(fid_2t),
        &[p2[0], p2[2]],
        std::slice::from_ref(&arr_2err_f),
        sp,
    )?;
    let (_, is_nf2) = b.emit_prim(r2, PrimOp::AtomIs(nf), &[v_c2t[0]], bool_f.clone(), sp)?;
    let (g2a0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, fb2a) = b.emit_prim(g2a0, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    b.set_region_results(g2a0, &[fb2a])?;
    let (g2a1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g2a1, &[p2[0]])?;
    let (_, _) = b.emit_gamma(
        r2,
        is_nf2,
        &[],
        &[g2a0, g2a1],
        std::slice::from_ref(&arr_f),
        sp,
    )?;

    let (nid_as2, v_as2) = b.emit_prim(
        r2,
        PrimOp::ArraySet,
        &[p2[1], p2[2], p2[2]],
        arr_oob_f.clone(),
        sp,
    )?;
    let (_, is_o2) = b.emit_prim(r2, PrimOp::AtomIs(oob), &[v_as2], bool_f.clone(), sp)?;
    let (g2b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    // Both branches mention p2[1] -> outer Gamma Restitute must be rejected!
    let (_, _l_o2) = b.emit_prim(g2b0, PrimOp::ArrayLen, &[p2[1]], int_f.clone(), sp)?;
    let (_, fb2b) = b.emit_prim(g2b0, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    b.set_region_results(g2b0, &[fb2b])?;
    let (g2b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g2b1, &[p2[1]])?;
    let (_, g2b_o) = b.emit_gamma(
        r2,
        is_o2,
        &[],
        &[g2b0, g2b1],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(r2, &[g2b_o[0]])?;

    // Fn3: Four ElseHandle shapes for `rc_verify_ext.rs` (303,306,310,313,434,460) + `rc_verify_restitute.rs` (414,477).
    let (_, r3, p3) = b.begin_function(
        interner.intern("else_ext_and_rest_faults"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    // 3a. ElseBody returns RegionParam (`else_body_result_node` == None -> ext:303)
    let (eb3a, ebp3a) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f.clone())])?;
    b.set_region_results(eb3a, &[ebp3a[0]])?;
    let (ha3a, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(oob_f.clone()), ParamSpec::new(arr_f.clone())],
    )?;
    let (_, fb3a) = b.emit_prim(ha3a, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    b.set_region_results(ha3a, &[fb3a])?;
    let (nid_eh3a, _) = b.emit_else_handle(
        r3,
        eb3a,
        &[ElseArm {
            atom: oob,
            handler: ha3a,
        }],
        None,
        &[p3[0]],
        std::slice::from_ref(&arr_f),
        sp,
    )?;

    // 3b. ElseBody calls ArraySet(ebp, i, ebp) (`single_owned_call_slot` == None -> ext:306,434)
    let (eb3b, ebp3b) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f.clone())])?;
    let (nid_s3b, s3b) = b.emit_prim(
        eb3b,
        PrimOp::ArraySet,
        &[ebp3b[0], p3[2], ebp3b[0]],
        arr_oob_f.clone(),
        sp,
    )?;
    b.set_region_results(eb3b, &[s3b])?;
    let (ha3b, hap3b) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(oob_f.clone()), ParamSpec::new(arr_f.clone())],
    )?;
    let (_, fb3b) = b.emit_prim(ha3b, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    b.set_region_results(ha3b, &[fb3b])?;
    let (nid_eh3b, _) = b.emit_else_handle(
        r3,
        eb3b,
        &[ElseArm {
            atom: oob,
            handler: ha3b,
        }],
        None,
        &[p3[0]],
        std::slice::from_ref(&arr_f),
        sp,
    )?;

    // 3c. ElseBody calls ArrayPush (`tags.is_empty()` -> ext:310)
    let (eb3c, ebp3c) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f.clone())])?;
    let (_, ap3c) = b.emit_prim(
        eb3c,
        PrimOp::ArrayPush,
        &[ebp3c[0], p3[2]],
        arr_f.clone(),
        sp,
    )?;
    b.set_region_results(eb3c, &[ap3c])?;
    let (ha3c, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(oob_f.clone()), ParamSpec::new(arr_f.clone())],
    )?;
    let (_, fb3c) = b.emit_prim(ha3c, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    b.set_region_results(ha3c, &[fb3c])?;
    let (nid_eh3c, _) = b.emit_else_handle(
        r3,
        eb3c,
        &[ElseArm {
            atom: oob,
            handler: ha3c,
        }],
        None,
        &[p3[0]],
        std::slice::from_ref(&arr_f),
        sp,
    )?;

    // 3d. ElseHandle with `default_arm: Some(def3d)` and NO explicit arm for `#oob` (`ext:313` + `restitute:477`)
    //     + nested Gamma using `ebp3d[0]` AFTER `ArraySet` (`ext:460`)!
    let (eb3d, ebp3d) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f.clone())])?;
    let (nid_s3d, s3d) = b.emit_prim(
        eb3d,
        PrimOp::ArraySet,
        &[ebp3d[0], p3[2], p3[2]],
        arr_oob_f,
        sp,
    )?;
    let (gb3d0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, _l3d) = b.emit_prim(gb3d0, PrimOp::ArrayLen, &[ebp3d[0]], int_f.clone(), sp)?;
    b.set_region_results(gb3d0, &[p3[2]])?;
    let (gb3d1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb3d1, &[p3[2]])?;
    let (_, _) = b.emit_gamma(
        eb3d,
        p3[3],
        &[],
        &[gb3d0, gb3d1],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(eb3d, &[s3d])?;
    let (ha3d, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(oob_f.clone()), ParamSpec::new(arr_f.clone())],
    )?;
    let (_, fb3d1) = b.emit_prim(ha3d, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    b.set_region_results(ha3d, &[fb3d1])?;
    let (def3d, def3dp) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(None))),
            ParamSpec::new(arr_f.clone()),
        ],
    )?;
    let (_, fb3d2) = b.emit_prim(def3d, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    b.set_region_results(def3d, &[fb3d2])?;
    let (nid_eh3d, o3d) = b.emit_else_handle(
        r3,
        eb3d,
        &[ElseArm {
            atom: oob,
            handler: ha3d,
        }],
        Some(def3d),
        &[p3[0]],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    // Second ElseHandle without explicit oob arm (for ext:313)!
    let (eb3e, ebp3e) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f.clone())])?;
    let (_, s3e) = b.emit_prim(
        eb3e,
        PrimOp::ArraySet,
        &[ebp3e[0], p3[2], p3[2]],
        EdgeFact::typed(ZirType::Union(vec![
            ZirType::Array(Box::new(ZirType::Int)),
            ZirType::Atom(Some(oob)),
        ])),
        sp,
    )?;
    b.set_region_results(eb3e, &[s3e])?;
    let (def3e, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(oob_f), ParamSpec::new(arr_f.clone())],
    )?;
    let (_, fb3e) = b.emit_prim(def3e, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    b.set_region_results(def3e, &[fb3e])?;
    let (nid_eh3e, _) = b.emit_else_handle(
        r3,
        eb3e,
        &[],
        Some(def3e),
        &[p3[1]],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(r3, &[o3d[0]])?;

    // Fn4: Indirect Apply, Theta, Lambda (with RC capture), and Gamma (with Unknown selector & fwd param)
    //      for `rc_verify_modes.rs` error propagation paths!
    let (_, r4, p4) = b.begin_function(
        interner.intern("mode_fault_targets"),
        &[
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(bool_f),
        ],
        false,
        sp,
    )?;
    let (nid_ind, _) = b.emit_apply(
        r4,
        ApplyTarget::Indirect,
        &[p4[0], p4[1]],
        std::slice::from_ref(&unk_f),
        sp,
    )?;
    let (th4, tp4) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(arr_f.clone())])?;
    b.set_region_results(th4, &[p4[2], tp4[0]])?;
    let (nid_th4, _) = b.emit_theta(r4, th4, &[p4[1]], std::slice::from_ref(&arr_f), sp)?;
    let (lam4, lp4) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(arr_f.clone())],
    )?;
    b.set_region_results(lam4, &[lp4[0]])?;
    let (nid_lam4, v_lam4) = b.emit_lambda(r4, lam4, 1, 1, &[p4[1]], unk_f.clone(), sp)?;
    let (gm0, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_f.clone())])?;
    let (_, ma0) = b.emit_prim(gm0, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    b.set_region_results(gm0, &[ma0])?;
    let (gm1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_f.clone())])?;
    let (_, ma1) = b.emit_prim(gm1, PrimOp::ArrayMake, &[], arr_f, sp)?;
    b.set_region_results(gm1, &[ma1])?;
    let (nid_gm4, _) = b.emit_gamma(
        r4,
        p4[0],
        &[p4[1]],
        &[gm0, gm1],
        std::slice::from_ref(&unk_f),
        sp,
    )?;
    b.set_region_results(r4, &[v_lam4])?;

    let m = b.finish();
    let base = plan_module_rc(&m)?;
    verify_rc_balance(&m, &base)?;

    // 1. Residual shell passed to `RecordWith(f_miss)` (`rc_verify_dismantle.rs:217-222`).
    let mut bad_p = base.clone();
    bad_p
        .node_ops
        .get_mut(nid_g1)
        .unwrap()
        .pre
        .push(RcOp::DismantleTake {
            agg: p1[0],
            field_index: 0,
            slot_mask: 1,
            dst: v_g1,
        });
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 2. Residual shell passed to non-refill `ArrayPush` (`rc_verify_dismantle.rs:228-233`).
    let mut bad_p = base.clone();
    bad_p
        .node_ops
        .get_mut(nid_g2)
        .unwrap()
        .pre
        .push(RcOp::DismantleTake {
            agg: p1[1],
            field_index: 0,
            slot_mask: 1,
            dst: v_g2,
        });
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 3. Gamma Restitute on 2-tag callee (`rc_verify_restitute.rs:123-128`).
    let mut bad_p = base.clone();
    bad_p.regions.get_mut(g2a1).unwrap().entry_ops.insert(
        0,
        RcOp::Restitute {
            value: p2[0],
            source_node: nid_c2t,
            tag: nf,
        },
    );
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // 4. Outer Gamma Restitute when also live in other branch (`rc_verify_restitute.rs:242-247`).
    let mut bad_p = base.clone();
    bad_p.regions.get_mut(g2b1).unwrap().entry_ops.insert(
        0,
        RcOp::Restitute {
            value: p2[1],
            source_node: nid_as2,
            tag: oob,
        },
    );
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // 5. ElseHandle Restitute where value is NOT unique Owned input (`rc_verify_restitute.rs:414-419`).
    let mut bad_p = base.clone();
    bad_p.regions.get_mut(ha3b).unwrap().entry_ops.insert(
        0,
        RcOp::Restitute {
            value: hap3b[1],
            source_node: nid_s3b,
            tag: oob,
        },
    );
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // 6. ElseHandle default_arm Restitute when uncaught atoms are empty (`rc_verify_restitute.rs:477-482`)
    //    AND when value is used in nested Gamma after call (`rc_verify_ext.rs:460`).
    let mut bad_p = base.clone();
    // First remove nested Gamma from node_order? No: nid_s3d is followed by Gamma mentioning ebp3d[0], so
    // putting Restitute on ha3d triggers `value_used_after_node_in_region` -> line 460!
    bad_p.regions.get_mut(ha3d).unwrap().entry_ops.insert(
        0,
        RcOp::Restitute {
            value: p3[0],
            source_node: nid_s3d,
            tag: oob,
        },
    );
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidRestitution { .. })
    ));
    // Put Restitute on def3d (with nid_s3d followed by Gamma removed? No: use eb3e's nid_s3e? Use nid_s3d with Gamma moved before s3d?
    // Even simpler: in bad_p, swap node_order of eb3d so Gamma is before nid_s3d? Better: forge on def3d AFTER putting Gamma before nid_s3d -> hits 477!)
    let mut bad_p = base.clone();
    bad_p.regions.get_mut(eb3d).unwrap().node_order.reverse();
    bad_p.regions.get_mut(def3d).unwrap().entry_ops.insert(
        0,
        RcOp::Restitute {
            value: def3dp[1],
            source_node: nid_s3d,
            tag: bad,
        },
    );
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // 7. `rc_verify_ext.rs` lines 303, 306, 310, 313: forge Owned on forwarded ElseHandle inputs.
    for (eh_nid, b_rid) in [
        (nid_eh3a, eb3a),
        (nid_eh3b, eb3b),
        (nid_eh3c, eb3c),
        (nid_eh3e, eb3e),
    ] {
        let mut bad_p = base.clone();
        bad_p.node_ops.get_mut(eh_nid).unwrap().input_modes[0] = OwnershipMode::Owned;
        bad_p.regions.get_mut(b_rid).unwrap().param_modes[0] = OwnershipMode::Owned;
        assert!(matches!(
            verify_rc_balance(&m, &bad_p),
            Err(RcPlanError::ModeMismatch { .. })
        ));
    }

    // 8. `rc_verify_modes.rs` error propagation paths on Gamma selector/fwd, default_arm handler, Lambda capture!
    //    Keep region RC balance valid so `verify_region` passes and `verify_cross_region_modes` rejects!
    let mut bad_p = base.clone();
    bad_p.node_ops.get_mut(nid_gm4).unwrap().input_modes[0] = OwnershipMode::Owned;
    bad_p
        .node_ops
        .get_mut(nid_gm4)
        .unwrap()
        .pre
        .push(RcOp::Dup(p4[0]));
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::ModeMismatch { .. })
    ));

    let mut bad_p = base.clone();
    bad_p.node_ops.get_mut(nid_gm4).unwrap().input_modes[1] = OwnershipMode::Owned;
    bad_p
        .node_ops
        .get_mut(nid_gm4)
        .unwrap()
        .pre
        .push(RcOp::Dup(p4[1]));
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::ModeMismatch { .. })
    ));

    let mut bad_p = base.clone();
    bad_p.regions.get_mut(def3d).unwrap().param_modes[1] = OwnershipMode::Owned;
    bad_p
        .regions
        .get_mut(def3d)
        .unwrap()
        .exit_ops
        .push(RcOp::Drop(def3dp[1]));
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::ModeMismatch { .. })
    ));

    let mut bad_p = base.clone();
    bad_p.node_ops.get_mut(nid_lam4).unwrap().input_modes[0] = OwnershipMode::Borrowed;
    bad_p
        .node_ops
        .get_mut(nid_lam4)
        .unwrap()
        .post
        .push(RcOp::Drop(p4[1]));
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::ModeMismatch { .. })
    ));
    let _ = (nid_eh3d, nid_ind, nid_th4, lam4, ha3a);
    Ok(())
}
