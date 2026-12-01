//! Targeted branch-coverage sweep for `zed-zir` §2.4.1 outcome analysis /
//! restitution and §2.4.2 residual-shell dismantling + verifier edge cases.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, OwnershipMode,
    ParamSpec, PrimOp, RcOp, RcPlanError, RegionKind, ZirType, plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
fn sweep_remaining_verifier_forgery_branches() -> TestRes {
    let mut interner = Interner::new();
    let f_xs = interner.intern("xs");
    let f_ys = interner.intern("ys");
    let f_miss = interner.intern("missing");
    let oob = interner.intern("outOfBounds");
    let empty = interner.intern("empty");
    let bad_tag = interner.intern("badTag");
    let sp = Span::synthetic();
    let int_f = bounded(0, 100);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let rec_t = ZirType::Record(vec![(f_xs, arr_t.clone()), (f_ys, arr_t.clone())]);
    let rec_f = EdgeFact::typed(rec_t);
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let arr_ret_f = EdgeFact::typed(ZirType::Union(vec![
        arr_t.clone(),
        ZirType::Atom(Some(oob)),
    ]));
    let pop_t = ZirType::Tuple(vec![arr_t, ZirType::Int]);
    let pop_ret_f = EdgeFact::typed(ZirType::Union(vec![pop_t, ZirType::Atom(Some(empty))]));

    let mut b = ModuleBuilder::new();
    // Fn 0: Non-restituting forwarded ElseHandle -> hits `rc_verify_modes.rs:326` AND `342` AND `rc_verify_ext.rs:250`!
    let (_, r0, p0) = b.begin_function(
        interner.intern("non_rest_fwd_else"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (eb0, ebp0) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f.clone())])?;
    let (_, l0) = b.emit_prim(eb0, PrimOp::ArrayLen, &[ebp0[0]], int_f.clone(), sp)?;
    b.set_region_results(eb0, &[l0])?;
    let (ha0, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(oob_f.clone()), ParamSpec::new(arr_f.clone())],
    )?;
    b.set_region_results(ha0, &[p0[1]])?;
    let (nid_eh0, eh0_o) = b.emit_else_handle(
        r0,
        eb0,
        &[ElseArm {
            atom: oob,
            handler: ha0,
        }],
        None,
        &[p0[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(r0, &[eh0_o[0]])?;

    // Fn 1: Residual-shell verifier faults:
    //   - `RecordGet(f_miss)` (invalid field on residual shell -> `rc_verify_dismantle.rs:187,323`)
    //   - `RecordWith(f_miss)` (invalid field on residual shell -> `rc_verify_dismantle.rs:217`)
    //   - `TupleMake` (non-refill consumer of residual shell -> `rc_verify_dismantle.rs:228`)
    //   - `Gamma` borrowing incomplete residual shell (`rc_verify.rs:462`) & `moved_outer` incomplete shell (`rc_verify.rs:411`)
    //   - `DismantleTake` on scalar (`rc_verify_dismantle.rs:315`)
    let (_, r1, p1) = b.begin_function(
        interner.intern("shell_faults"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (_, k_xs) = b.emit_const(
        r1,
        ConstVal::Atom(f_xs),
        EdgeFact::typed(ZirType::Atom(Some(f_xs))),
        sp,
    )?;
    let (_, k_ys) = b.emit_const(
        r1,
        ConstVal::Atom(f_ys),
        EdgeFact::typed(ZirType::Atom(Some(f_ys))),
        sp,
    )?;
    let (_, rec1) = b.emit_prim(
        r1,
        PrimOp::RecordMake,
        &[k_xs, p1[0], k_ys, p1[1]],
        rec_f.clone(),
        sp,
    )?;
    let (nid_g1, v_g1) = b.emit_prim(r1, PrimOp::RecordGet(f_xs), &[rec1], arr_f.clone(), sp)?;
    let (nid_bad_get, _vbg) =
        b.emit_prim(r1, PrimOp::RecordGet(f_miss), &[rec1], arr_f.clone(), sp)?;
    let (nid_bad_rw, _vbrw) = b.emit_prim(
        r1,
        PrimOp::RecordWith(f_miss),
        &[rec1, p1[0]],
        rec_f.clone(),
        sp,
    )?;
    let (nid_bad_tup, _vbt) = b.emit_prim(
        r1,
        PrimOp::TupleMake,
        &[rec1, v_g1],
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    let (nid_scalar_get, v_sg) =
        b.emit_prim(r1, PrimOp::RecordGet(f_xs), &[p1[0]], arr_f.clone(), sp)?;
    let (bg1a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, _gy) = b.emit_prim(bg1a, PrimOp::RecordGet(f_ys), &[rec1], arr_f.clone(), sp)?;
    b.set_region_results(bg1a, &[v_sg])?;
    let (bg1b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(bg1b, &[p1[0]])?;
    let (nid_g_sh, gsh_o) = b.emit_gamma(
        r1,
        p1[3],
        &[],
        &[bg1a, bg1b],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(r1, &[gsh_o[0]])?;

    // Fn 2: ShellRefill already-occupied slot (`rc_verify_dismantle.rs:147`) & parent already-taken (`257`)
    //       & ElseBody without result call node (`rc_verify_ext.rs:355`)
    //       & ElseHandle moved_outer on `default_arm` (`rc_verify_ext.rs:166`) & value used after call (`rc_verify_restitute.rs:422`).
    let (_, r2, p2) = b.begin_function(
        interner.intern("else_shell_and_rest_faults"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (_, k_xs2) = b.emit_const(
        r2,
        ConstVal::Atom(f_xs),
        EdgeFact::typed(ZirType::Atom(Some(f_xs))),
        sp,
    )?;
    let (_, k_ys2) = b.emit_const(
        r2,
        ConstVal::Atom(f_ys),
        EdgeFact::typed(ZirType::Atom(Some(f_ys))),
        sp,
    )?;
    let (_, rec2) = b.emit_prim(
        r2,
        PrimOp::RecordMake,
        &[k_xs2, p2[0], k_ys2, p2[1]],
        rec_f.clone(),
        sp,
    )?;
    let (nid_pre_take, v_pre_take) =
        b.emit_prim(r2, PrimOp::RecordGet(f_xs), &[rec2], arr_f.clone(), sp)?;
    let (eb2, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, v_eb2) = b.emit_prim(eb2, PrimOp::RecordGet(f_xs), &[rec2], arr_f.clone(), sp)?;
    let (nid_set2, s2) = b.emit_prim(
        eb2,
        PrimOp::ArraySet,
        &[v_eb2, p2[2], p2[2]],
        arr_ret_f.clone(),
        sp,
    )?;
    b.set_region_results(eb2, &[s2])?;
    let (ha2, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f.clone())])?;
    let (_, v_ha2) = b.emit_prim(ha2, PrimOp::RecordGet(f_xs), &[rec2], arr_f.clone(), sp)?;
    b.set_region_results(ha2, &[v_ha2])?;
    let (_, eh2_o) = b.emit_else_handle(
        r2,
        eb2,
        &[ElseArm {
            atom: oob,
            handler: ha2,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    let (_, rw2) = b.emit_prim(
        r2,
        PrimOp::RecordWith(f_xs),
        &[rec2, eh2_o[0]],
        rec_f.clone(),
        sp,
    )?;
    let (_, _keep_pre) = b.emit_prim(r2, PrimOp::ArrayLen, &[v_pre_take], int_f.clone(), sp)?;
    // Second ElseHandle whose ElseBody returns a RegionParam (for `rc_verify_ext.rs:355`) + has default_arm!
    let (eb2p, ebp2p) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f.clone())])?;
    let (nid_eb2p_get, v_eb2p_g) =
        b.emit_prim(eb2p, PrimOp::RecordGet(f_xs), &[rw2], arr_f.clone(), sp)?;
    b.set_region_results(eb2p, &[ebp2p[0]])?;
    let (ha2p, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(oob_f.clone()), ParamSpec::new(arr_f.clone())],
    )?;
    b.set_region_results(ha2p, &[p2[0]])?;
    let (def2p, _) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(None))),
            ParamSpec::new(arr_f.clone()),
        ],
    )?;
    b.set_region_results(def2p, &[p2[0]])?;
    let (nid_eh2p, eh2p_o) = b.emit_else_handle(
        r2,
        eb2p,
        &[ElseArm {
            atom: oob,
            handler: ha2p,
        }],
        Some(def2p),
        &[p2[1]],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    // Third ElseHandle where v_body is used AFTER call (`rc_verify_restitute.rs:422` & `rc_verify_ext.rs:451-461`)
    // AND arm tag is `bad_tag` (not untouched -> `rc_verify_restitute.rs:441`).
    let (eb2u, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (nid_set2u, s2u) = b.emit_prim(
        eb2u,
        PrimOp::ArraySet,
        &[eh2p_o[0], p2[2], p2[2]],
        arr_ret_f,
        sp,
    )?;
    let (nid_use_after, _use_after) =
        b.emit_prim(eb2u, PrimOp::ArrayLen, &[eh2p_o[0]], int_f.clone(), sp)?;
    b.set_region_results(eb2u, &[s2u])?;
    let (ha2u, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])?;
    b.set_region_results(ha2u, &[eh2p_o[0]])?;
    let (ha2_bad, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(
            bad_tag,
        ))))],
    )?;
    b.set_region_results(ha2_bad, &[eh2p_o[0]])?;
    let (nid_eh2u, eh2u_o) = b.emit_else_handle(
        r2,
        eb2u,
        &[
            ElseArm {
                atom: oob,
                handler: ha2u,
            },
            ElseArm {
                atom: bad_tag,
                handler: ha2_bad,
            },
        ],
        None,
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(r2, &[eh2u_o[0]])?;

    // Fn 3: Gamma Restitute forgeries (`rc_verify_restitute.rs:123, 176, 191, 225, 242, 279` & `rc_verify_ext.rs:170`).
    let (_, r3, p3) = b.begin_function(
        interner.intern("gamma_rest_faults"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (nid_pop3, v_pop3) = b.emit_prim(r3, PrimOp::ArrayPop, &[p3[0]], pop_ret_f.clone(), sp)?;
    let (_, _mid_len) = b.emit_prim(r3, PrimOp::ArrayLen, &[p3[0]], int_f.clone(), sp)?;
    let (_, isa3) = b.emit_prim(r3, PrimOp::AtomIs(empty), &[v_pop3], bool_f.clone(), sp)?;
    let (bg3_ok, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, _len_other) = b.emit_prim(bg3_ok, PrimOp::ArrayLen, &[p3[0]], int_f.clone(), sp)?;
    let (_, t3) = b.emit_prim(bg3_ok, PrimOp::TupleGet(0), &[v_pop3], arr_f.clone(), sp)?;
    b.set_region_results(bg3_ok, &[t3])?;
    let (bg3_emp, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, local_a) = b.emit_prim(bg3_emp, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    b.set_region_results(bg3_emp, &[local_a])?;
    let (_, g3_o) = b.emit_gamma(
        r3,
        isa3,
        &[],
        &[bg3_ok, bg3_emp],
        std::slice::from_ref(&arr_f),
        sp,
    )?;

    // Forwarded Gamma where other branch also uses forwarded param (`rc_verify_restitute.rs:225`).
    let (nid_pop3b, v_pop3b) = b.emit_prim(r3, PrimOp::ArrayPop, &[p3[1]], pop_ret_f, sp)?;
    let (_, isa3b) = b.emit_prim(r3, PrimOp::AtomIs(empty), &[v_pop3b], bool_f, sp)?;
    let (bg3b_ok, bp3b_ok) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_f.clone())])?;
    b.set_region_results(bg3b_ok, &[bp3b_ok[0]])?;
    let (bg3b_emp, bp3b_emp) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_f.clone())])?;
    b.set_region_results(bg3b_emp, &[bp3b_emp[0]])?;
    let (_, g3b_o) = b.emit_gamma(
        r3,
        isa3b,
        &[p3[1]],
        &[bg3b_ok, bg3b_emp],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    let _ = (g3_o, nid_set2);
    b.set_region_results(r3, &[g3b_o[0]])?;

    let m = b.finish();
    let base = plan_module_rc(&m)?;
    verify_rc_balance(&m, &base)?;

    // 1. Non-restituting forwarded ElseHandle ModeMismatch (`rc_verify_modes.rs:326` and `342`)!
    let mut bad = base.clone();
    bad.node_ops.get_mut(nid_eh0).unwrap().input_modes[0] = OwnershipMode::Owned;
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::ModeMismatch { .. })
    ));
    let mut bad = base.clone();
    bad.regions.get_mut(eb0).unwrap().param_modes[0] = OwnershipMode::Owned;
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::ModeMismatch { .. })
    ));

    // 2. `rc_verify_dismantle.rs`:
    //    - 187: residual RecordGet invalid field (`f_miss`)
    //    - 217: residual RecordWith invalid field (`f_miss`)
    //    - 228: incomplete residual shell passed to non-refill consumer (`TupleMake`)
    //    - 315: DismantleTake target is not dismantle-eligible (`p1[2]` scalar)
    //    - 323: DismantleTake field does not exist in aggregate layout (`f_miss`)
    let reorder_after =
        |order: &mut Vec<zed_zir::NodeId>, anchor: zed_zir::NodeId, target: zed_zir::NodeId| {
            order.retain(|&n| n != target);
            if let Some(pos) = order.iter().position(|&n| n == anchor) {
                order.insert(pos + 1, target);
            }
        };
    let prep_r1_take = |bad: &mut zed_zir::ModuleRcPlan| {
        for &n in &bad.regions.get(r1).unwrap().node_order.clone() {
            if n == nid_g1 {
                break;
            }
            bad.node_ops
                .get_mut(n)
                .unwrap()
                .pre
                .retain(|op| *op != RcOp::Dup(rec1));
        }
        bad.node_ops.get_mut(nid_g1).unwrap().pre = vec![RcOp::DismantleTake {
            agg: rec1,
            field_index: 0,
            slot_mask: 1,
            dst: v_g1,
        }];
    };

    // Order: nid_g1 -> nid_bad_get (hits line 187!)
    let mut bad = base.clone();
    prep_r1_take(&mut bad);
    reorder_after(
        &mut bad.regions.get_mut(r1).unwrap().node_order,
        nid_g1,
        nid_bad_get,
    );
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // Order: nid_g1 -> nid_bad_rw (hits line 217!)
    let mut bad = base.clone();
    prep_r1_take(&mut bad);
    reorder_after(
        &mut bad.regions.get_mut(r1).unwrap().node_order,
        nid_g1,
        nid_bad_rw,
    );
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // Order: nid_g1 -> nid_bad_tup (hits line 228!)
    let mut bad = base.clone();
    prep_r1_take(&mut bad);
    reorder_after(
        &mut bad.regions.get_mut(r1).unwrap().node_order,
        nid_g1,
        nid_bad_tup,
    );
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // Order: nid_g1 -> nid_scalar_get -> nid_g_sh (hits `rc_verify.rs:462` incomplete shell borrowed by child region!)
    let mut bad = base.clone();
    prep_r1_take(&mut bad);
    reorder_after(
        &mut bad.regions.get_mut(r1).unwrap().node_order,
        nid_g1,
        nid_scalar_get,
    );
    reorder_after(
        &mut bad.regions.get_mut(r1).unwrap().node_order,
        nid_scalar_get,
        nid_g_sh,
    );
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // Move incomplete residual shell via moved_outer (hits `rc_verify.rs:411`!)
    let mut bad = base.clone();
    prep_r1_take(&mut bad);
    let mo = bad.moved_outer.entry(nid_g_sh).or_default();
    if !mo.contains(&rec1) {
        mo.push(rec1);
    }
    let bg1a_has_drop = bad
        .regions
        .get(bg1a)
        .unwrap()
        .entry_ops
        .contains(&RcOp::Drop(rec1))
        || bad.regions.get(bg1a).unwrap().node_order.iter().any(|&n| {
            bad.node_ops
                .get(n)
                .unwrap()
                .post
                .contains(&RcOp::Drop(rec1))
        });
    if !bg1a_has_drop && let Some(&last_n) = bad.regions.get(bg1a).unwrap().node_order.last() {
        bad.node_ops
            .get_mut(last_n)
            .unwrap()
            .post
            .push(RcOp::Drop(rec1));
    }
    let b1b_e = &mut bad.regions.get_mut(bg1b).unwrap().entry_ops;
    if !b1b_e.contains(&RcOp::Drop(rec1)) {
        b1b_e.push(RcOp::Drop(rec1));
    }
    reorder_after(
        &mut bad.regions.get_mut(r1).unwrap().node_order,
        nid_g1,
        nid_scalar_get,
    );
    reorder_after(
        &mut bad.regions.get_mut(r1).unwrap().node_order,
        nid_scalar_get,
        nid_g_sh,
    );
    let res = verify_rc_balance(&m, &bad);
    assert!(
        matches!(res, Err(RcPlanError::InvalidDismantle { .. })),
        "expected InvalidDismantle for moved_outer residual shell, got {res:?}"
    );

    // DismantleTake on non-aggregate RC value (`rc_verify_dismantle.rs:315`) and missing field (`323`).
    let mut bad = base.clone();
    bad.node_ops.get_mut(nid_scalar_get).unwrap().pre = vec![RcOp::DismantleTake {
        agg: p1[0],
        field_index: 0,
        slot_mask: 1,
        dst: v_sg,
    }];
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    let mut bad = base.clone();
    bad.node_ops.get_mut(nid_bad_get).unwrap().pre = vec![RcOp::DismantleTake {
        agg: rec1,
        field_index: 0,
        slot_mask: 1,
        dst: _vbg,
    }];
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 3. `rc_verify_dismantle.rs:147` (ShellRefill already-occupied slot) & `257` (ElseHandle outer-shell already-taken)
    //    & `rc_verify_ext.rs:166,170,355`!
    // Line 147: On `ha2`, `rec2` has `slot 0` taken (`cur = 0b10`). Try refilling `slot 1` (`slot_mask = 2`)!
    let mut bad = base.clone();
    if let Some(v) = bad.refill_sites.get_mut(&ha2) {
        v[0].field_index = 1;
        v[0].field_name = Some(f_ys);
        v[0].slot_mask = 2;
    }
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // Line 257: Take `f_xs` at `nid_pre_take` right before `eh2`, so `eh2` sees slot 0 already taken!
    let mut bad = base.clone();
    bad.node_ops.get_mut(nid_pre_take).unwrap().pre = vec![RcOp::DismantleTake {
        agg: rec2,
        field_index: 0,
        slot_mask: 1,
        dst: v_pre_take,
    }];
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // `rc_verify_ext.rs:355`: ElseBody outer DismantleTake without result call node (`eb2p` returns RegionParam!).
    let mut bad = base.clone();
    bad.node_ops.get_mut(nid_eb2p_get).unwrap().pre = vec![RcOp::DismantleTake {
        agg: rw2,
        field_index: 0,
        slot_mask: 1,
        dst: v_eb2p_g,
    }];
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // `rc_verify_ext.rs:166`: moved_outer on ElseHandle with default_arm (`nid_eh2p` with `rw2` live in `eb2p`!).
    let mut bad = base.clone();
    bad.moved_outer.insert(nid_eh2p, vec![rw2]);
    assert!(verify_rc_balance(&m, &bad).is_err());

    // `rc_verify_ext.rs:170`: moved_outer on non-Gamma/ElseHandle using non-input value (`p3[1]` on `nid_pop3`!).
    let mut bad = base.clone();
    bad.moved_outer.insert(nid_pop3, vec![p3[1]]);
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // 4. `rc_verify_restitute.rs`:
    //    - 422 (`ElseHandle Restitute value is used after body call`) & `rc_verify_ext.rs:451-461`
    let mut bad = base.clone();
    let mo2u = bad.moved_outer.entry(nid_eh2u).or_default();
    if !mo2u.contains(&eh2p_o[0]) {
        mo2u.push(eh2p_o[0]);
    }
    bad.regions.get_mut(eb2u).unwrap().node_order = vec![nid_set2u, nid_use_after];
    bad.node_ops.get_mut(nid_set2u).unwrap().pre = vec![RcOp::Dup(eh2p_o[0])];
    bad.node_ops.get_mut(nid_use_after).unwrap().post = vec![RcOp::Drop(eh2p_o[0])];
    bad.regions.get_mut(ha2u).unwrap().entry_ops.insert(
        0,
        RcOp::Restitute {
            value: eh2p_o[0],
            source_node: nid_set2u,
            tag: oob,
        },
    );
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    //    - 441 (`outcome analysis does not prove value untouched on this failure tag` via `ha2_bad`)
    let mut bad = base.clone();
    let mo2b = bad.moved_outer.entry(nid_eh2u).or_default();
    if !mo2b.contains(&eh2p_o[0]) {
        mo2b.push(eh2p_o[0]);
    }
    bad.regions.get_mut(eb2u).unwrap().node_order = vec![nid_use_after, nid_set2u];
    bad.node_ops.get_mut(nid_set2u).unwrap().pre.clear();
    bad.node_ops.get_mut(nid_use_after).unwrap().post.clear();
    let ha2u_reg = bad.regions.get_mut(ha2u).unwrap();
    ha2u_reg.entry_ops.retain(|op| *op != RcOp::Dup(eh2p_o[0]));
    ha2u_reg.exit_ops.retain(|op| *op != RcOp::Dup(eh2p_o[0]));
    ha2u_reg.entry_ops.insert(
        0,
        RcOp::Restitute {
            value: eh2p_o[0],
            source_node: nid_set2u,
            tag: oob,
        },
    );
    let ha2b_reg = bad.regions.get_mut(ha2_bad).unwrap();
    ha2b_reg.entry_ops.retain(|op| *op != RcOp::Dup(eh2p_o[0]));
    ha2b_reg.exit_ops.retain(|op| *op != RcOp::Dup(eh2p_o[0]));
    ha2b_reg.entry_ops.insert(
        0,
        RcOp::Restitute {
            value: eh2p_o[0],
            source_node: nid_set2u,
            tag: bad_tag,
        },
    );
    let res = verify_rc_balance(&m, &bad);
    assert!(
        matches!(res, Err(RcPlanError::InvalidRestitution { .. })),
        "expected InvalidRestitution on ha2_bad, got {res:?}"
    );

    //    - 191 (`Gamma Restitute value used between source_node and Gamma`: `nid_pop3` -> `_mid_len` -> `g3_o`)
    let mut bad = base.clone();
    bad.regions
        .get_mut(bg3_emp)
        .unwrap()
        .entry_ops
        .push(RcOp::Restitute {
            value: p3[0],
            source_node: nid_pop3,
            tag: empty,
        });
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    //    - 176 (`Gamma Restitute source_node not in parent region schedule`)
    let mut bad = base.clone();
    bad.regions
        .get_mut(r3)
        .unwrap()
        .node_order
        .retain(|&n| n != nid_pop3);
    bad.regions
        .get_mut(bg3_emp)
        .unwrap()
        .entry_ops
        .push(RcOp::Restitute {
            value: p3[0],
            source_node: nid_pop3,
            tag: empty,
        });
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    //    - 225 (`forwarded Gamma Restitute value aliases other branch`)
    let mut bad = base.clone();
    bad.regions
        .get_mut(bg3b_emp)
        .unwrap()
        .entry_ops
        .push(RcOp::Restitute {
            value: bp3b_emp[0],
            source_node: nid_pop3b,
            tag: empty,
        });
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    //    - 279 (`local Gamma Restitute value is not a forwarded branch parameter`: `local_a` in `bg3_emp`)
    let mut bad = base.clone();
    bad.regions
        .get_mut(bg3_emp)
        .unwrap()
        .entry_ops
        .push(RcOp::Restitute {
            value: local_a,
            source_node: nid_pop3,
            tag: empty,
        });
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    Ok(())
}
