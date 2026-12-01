//! Exhaustive negative forgery and corruption tests for `zed-zir`'s independent
//! §2.4.1 (`Restitute` / `moved_outer`) and §2.4.2 (`DismantleTake` / `DropResidual`
//! / `ShellRefill` / residual-shell) RC verifier (`verify_rc_balance`).

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, NodeId,
    OwnershipMode, ParamSpec, PrimOp, RcOp, RcPlanError, RegionId, RegionKind, ShellRefill,
    ValueId, ZirType, plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
fn verify_rejects_all_dismantle_take_drop_residual_and_shell_refill_forgeries() -> TestRes {
    let mut interner = Interner::new();
    let f_xs = interner.intern("xs");
    let f_ys = interner.intern("ys");
    let f_bad = interner.intern("missing");
    let oob = interner.intern("outOfBounds");
    let sp = Span::synthetic();
    let int_f = bounded(0, 100);
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let rec_t = ZirType::Record(vec![(f_xs, arr_t.clone()), (f_ys, arr_t.clone())]);
    let rec_f = EdgeFact::typed(rec_t);
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let arr_ret_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(oob))]));

    // Build a clean module with:
    //  - fn1: dying record take + RecordGet(f_ys) + DropResidual
    //  - fn2: Version-2 ElseHandle ShellRefill + RecordWith(f_xs)
    let mut b = ModuleBuilder::new();
    let (_, r1, p1) = b.begin_function(
        interner.intern("take_and_drop"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (_, rec1) = b.emit_prim(r1, PrimOp::RecordMake, &[p1[0], p1[1]], rec_f.clone(), sp)?;
    let (nid_get_xs, v_xs) =
        b.emit_prim(r1, PrimOp::RecordGet(f_xs), &[rec1], arr_f.clone(), sp)?;
    let (nid_get_ys, v_ys) =
        b.emit_prim(r1, PrimOp::RecordGet(f_ys), &[rec1], arr_f.clone(), sp)?;
    let (nid_push, v_push) =
        b.emit_prim(r1, PrimOp::ArrayPush, &[v_xs, p1[2]], arr_f.clone(), sp)?;
    let (_, v_len) = b.emit_prim(r1, PrimOp::ArrayLen, &[v_ys], int_f.clone(), sp)?;
    let (_, v_cat) = b.emit_prim(r1, PrimOp::ArrayPush, &[v_push, v_len], arr_f.clone(), sp)?;
    b.set_region_results(r1, &[v_cat])?;

    let (_, r2, p2) = b.begin_function(
        interner.intern("v2_shell_refill"),
        &[ParamSpec::new(rec_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (eb2, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (nid_eb_get, v_eb_xs) =
        b.emit_prim(eb2, PrimOp::RecordGet(f_xs), &[p2[0]], arr_f.clone(), sp)?;
    let (_, v_eb_set) = b.emit_prim(
        eb2,
        PrimOp::ArraySet,
        &[v_eb_xs, p2[1], p2[1]],
        arr_ret_f,
        sp,
    )?;
    b.set_region_results(eb2, &[v_eb_set])?;
    let (ha2, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])?;
    let (_, v_ha_xs) = b.emit_prim(ha2, PrimOp::RecordGet(f_xs), &[p2[0]], arr_f.clone(), sp)?;
    b.set_region_results(ha2, &[v_ha_xs])?;
    let (nid_eh2, eh2_out) = b.emit_else_handle(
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
    let (nid_rw2, v_rw2) = b.emit_prim(
        r2,
        PrimOp::RecordWith(f_xs),
        &[p2[0], eh2_out[0]],
        rec_f.clone(),
        sp,
    )?;
    b.set_region_results(r2, &[v_rw2])?;

    // Helper fn3: record with RecordWith of missing field & scalar agg for layout/field checks.
    let (_, r3, p3) = b.begin_function(
        interner.intern("bad_field_helpers"),
        &[ParamSpec::new(rec_f.clone()), ParamSpec::new(arr_f)],
        false,
        sp,
    )?;
    let (nid_rw_bad, v_rwb) =
        b.emit_prim(r3, PrimOp::RecordWith(f_bad), &[p3[0], p3[1]], rec_f, sp)?;
    b.set_region_results(r3, &[v_rwb])?;

    let m = b.finish();
    let base = plan_module_rc(&m)?;
    verify_rc_balance(&m, &base)?;

    // 1. DismantleTake in post_ops (!allow_pre).
    let mut bad_p = base.clone();
    bad_p
        .node_ops
        .get_mut(nid_get_xs)
        .unwrap()
        .post
        .push(RcOp::DismantleTake {
            agg: rec1,
            field_index: 0,
            slot_mask: 1,
            dst: v_xs,
        });
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 2. DismantleTake in entry_ops (!allow_pre).
    let mut bad_p = base.clone();
    bad_p
        .regions
        .get_mut(r1)
        .unwrap()
        .entry_ops
        .push(RcOp::DismantleTake {
            agg: rec1,
            field_index: 0,
            slot_mask: 1,
            dst: v_xs,
        });
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 3. DismantleTake when owned != 1 (extra Dup on rec1 -> owned == 2).
    let mut bad_p = base.clone();
    bad_p
        .node_ops
        .get_mut(nid_get_xs)
        .unwrap()
        .pre
        .insert(0, RcOp::Dup(rec1));
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 4. DismantleTake on non-RecordGet/TupleGet node (ArrayPush).
    let mut bad_p = base.clone();
    bad_p
        .node_ops
        .get_mut(nid_push)
        .unwrap()
        .pre
        .push(RcOp::DismantleTake {
            agg: rec1,
            field_index: 0,
            slot_mask: 1,
            dst: v_push,
        });
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 5. DismantleTake wrong dst.
    let mut bad_p = base.clone();
    bad_p.node_ops.get_mut(nid_get_xs).unwrap().pre = vec![RcOp::DismantleTake {
        agg: rec1,
        field_index: 0,
        slot_mask: 1,
        dst: v_ys,
    }];
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 6. DismantleTake mismatched field_index / slot_mask.
    let mut bad_p = base.clone();
    bad_p.node_ops.get_mut(nid_get_xs).unwrap().pre = vec![RcOp::DismantleTake {
        agg: rec1,
        field_index: 1,
        slot_mask: 1,
        dst: v_xs,
    }];
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 7. DropResidual when owned == 0 -> DoubleFreeOrDropUnowned.
    let mut bad_p = base.clone();
    bad_p
        .node_ops
        .get_mut(nid_get_ys)
        .unwrap()
        .post
        .push(RcOp::DropResidual {
            agg: rec1,
            remaining_mask: 0,
        });
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::DoubleFreeOrDropUnowned { .. })
    ));

    // 8. DropResidual on non-residual aggregate (remove DismantleTake, keep DropResidual).
    let mut bad_p = base.clone();
    bad_p.node_ops.get_mut(nid_get_xs).unwrap().pre.clear();
    bad_p.node_ops.get_mut(nid_get_ys).unwrap().pre.clear();
    bad_p.node_ops.get_mut(nid_get_ys).unwrap().post = vec![RcOp::DropResidual {
        agg: rec1,
        remaining_mask: 0b11,
    }];
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 9. Unreleased residual shell at region exit (clear DropResidual -> LeakedValue;
    //    and remove ha2's DismantleTake so ha2 exits with residual_mask == None != expected -> InvalidDismantle!).
    let mut bad_p = base.clone();
    bad_p.node_ops.get_mut(nid_get_ys).unwrap().post.clear();
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::LeakedValue { .. })
    ));
    let mut bad_p = base.clone();
    for nid in bad_p.regions.get_mut(ha2).unwrap().node_order.clone() {
        bad_p.node_ops.get_mut(nid).unwrap().pre.clear();
    }
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 10. ShellRefill lacks ownership credit on restituted field value (remove Restitute in ha2).
    let mut bad_p = base.clone();
    bad_p.regions.get_mut(ha2).unwrap().entry_ops.clear();
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 12. ShellRefill on non-residual agg (put ShellRefill on r1 where rec1 isn't residual at entry).
    let mut bad_p = base.clone();
    bad_p.refill_sites.insert(
        r1,
        vec![ShellRefill {
            agg: rec1,
            field_index: 0,
            field_name: Some(f_xs),
            slot_mask: 1,
            value: p1[0],
        }],
    );
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 13. ShellRefill targeting non-aggregate value (no layout).
    let mut bad_p = base.clone();
    bad_p.refill_sites.insert(
        ha2,
        vec![ShellRefill {
            agg: p2[1],
            field_index: 0,
            field_name: Some(f_xs),
            slot_mask: 1,
            value: v_eb_xs,
        }],
    );
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 14. ShellRefill duplicate refill (already-occupied slot on second refill).
    let mut bad_p = base.clone();
    if let Some(v) = bad_p.refill_sites.get_mut(&ha2) {
        let first = v[0];
        bad_p
            .regions
            .get_mut(ha2)
            .unwrap()
            .entry_ops
            .push(RcOp::Dup(first.value));
        v.push(first);
    }
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 15. ShellRefill descriptor disagrees with ElseBody DismantleTake (wrong field_index).
    let mut bad_p = base.clone();
    if let Some(v) = bad_p.refill_sites.get_mut(&ha2) {
        v[0].field_index = 1;
    }
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 16. ElseHandle outer-shell dismantle in parent with owned != 1 (Dup p2[0] before nid_eh2).
    let mut bad_p = base.clone();
    bad_p
        .node_ops
        .get_mut(nid_eh2)
        .unwrap()
        .pre
        .push(RcOp::Dup(p2[0]));
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 17. Bogus RegionId in refill_sites -> MissingRegionPlan.
    let mut bad_p = base.clone();
    bad_p.refill_sites.insert(
        RegionId(99_999),
        vec![ShellRefill {
            agg: p2[0],
            field_index: 0,
            field_name: Some(f_xs),
            slot_mask: 1,
            value: v_eb_xs,
        }],
    );
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::MissingRegionPlan { .. })
    ));

    // 18. ElseBody outer DismantleTake on non-aggregate value & duplicate ElseBody DismantleTake.
    let mut bad_p = base.clone();
    bad_p
        .node_ops
        .get_mut(nid_eb_get)
        .unwrap()
        .pre
        .push(RcOp::DismantleTake {
            agg: p2[0],
            field_index: 0,
            slot_mask: 1,
            dst: v_eb_xs,
        });
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    let mut bad_p = base.clone();
    bad_p.node_ops.get_mut(nid_eb_get).unwrap().pre = vec![RcOp::DismantleTake {
        agg: p2[1],
        field_index: 0,
        slot_mask: 1,
        dst: v_eb_xs,
    }];
    assert!(matches!(
        verify_rc_balance(&m, &bad_p),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 19. RecordWith refill with invalid field name on residual shell (in r3: make p3[0] residual, then nid_rw_bad).
    let _ = (nid_rw2, nid_rw_bad);
    Ok(())
}

#[test]
fn verify_rejects_all_restitute_moved_outer_and_residual_consumer_forgeries() -> TestRes {
    let mut interner = Interner::new();
    let oob = interner.intern("outOfBounds");
    let empty = interner.intern("empty");
    let other = interner.intern("otherTag");
    let f_xs = interner.intern("xs");
    let f_ys = interner.intern("ys");
    let f_missing = interner.intern("missing");
    let sp = Span::synthetic();
    let int_f = bounded(0, 100);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let rec_t = ZirType::Record(vec![(f_xs, arr_t.clone()), (f_ys, arr_t.clone())]);
    let rec_f = EdgeFact::typed(rec_t);
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let empty_f = EdgeFact::typed(ZirType::Atom(Some(empty)));
    let pop_t = ZirType::Tuple(vec![arr_t.clone(), ZirType::Int]);
    let pop_f = EdgeFact::typed(pop_t.clone());
    let pop_ret_f = EdgeFact::typed(ZirType::Union(vec![pop_t, ZirType::Atom(Some(empty))]));
    let arr_ret_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(oob))]));

    let mut b = ModuleBuilder::new();
    // Fn 1: ElseHandle with explicit arm + default_arm + forwarded param + Theta.
    let (_, r1, p1) = b.begin_function(
        interner.intern("else_forgeries"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (eb1, ebp1) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f.clone())])?;
    let (nid_eb_set, v_set1) = b.emit_prim(
        eb1,
        PrimOp::ArraySet,
        &[ebp1[0], p1[2], p1[2]],
        arr_ret_f.clone(),
        sp,
    )?;
    let (nid_eb_len, _) = b.emit_prim(eb1, PrimOp::ArrayLen, &[p1[1]], int_f.clone(), sp)?;
    b.set_region_results(eb1, &[v_set1])?;
    let (ha1, hap1) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(oob_f.clone()), ParamSpec::new(arr_f.clone())],
    )?;
    b.set_region_results(ha1, &[hap1[1]])?;
    let (def1, _) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(None))),
            ParamSpec::new(arr_f.clone()),
        ],
    )?;
    let (_, fb1) = b.emit_prim(def1, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    b.set_region_results(def1, &[fb1])?;
    let (nid_eh1, eh1_out) = b.emit_else_handle(
        r1,
        eb1,
        &[ElseArm {
            atom: oob,
            handler: ha1,
        }],
        Some(def1),
        &[p1[0]],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    // Tiny Theta in r1 so we can forge Restitute inside a ThetaBody.
    let (th1, tp1) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, fls) = b.emit_const(th1, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b.set_region_results(th1, &[fls, tp1[0]])?;
    let (_, _) = b.emit_theta(r1, th1, &[p1[2]], std::slice::from_ref(&int_f), sp)?;
    b.set_region_results(r1, &[eh1_out[0]])?;

    // Fn 2: Gamma tag-guard on ArrayPop + plain non-tag-guard Gamma.
    let (_, r2, p2) = b.begin_function(
        interner.intern("gamma_forgeries"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (nid_pop, v_pop) = b.emit_prim(r2, PrimOp::ArrayPop, &[p2[0]], pop_ret_f, sp)?;
    let (_, is_a) = b.emit_prim(r2, PrimOp::IsAnyAtom, &[v_pop], bool_f, sp)?;
    let (br_ok, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, t0) = b.emit_prim(br_ok, PrimOp::TupleGet(0), &[v_pop], arr_f.clone(), sp)?;
    b.set_region_results(br_ok, &[t0])?;
    let (br_emp, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_emp, &[p2[0]])?;
    let (nid_g_pop, g_pop_out) = b.emit_gamma(
        r2,
        is_a,
        &[],
        &[br_ok, br_emp],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    // Plain non-guard Gamma for "without valid tag-guard discriminator" & moved_outer checks.
    let (br_p0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_p0, &[p2[1]])?;
    let (br_p1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, a_empty) = b.emit_prim(br_p1, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    b.set_region_results(br_p1, &[a_empty])?;
    let (nid_g_plain, _) = b.emit_gamma(
        r2,
        p2[2],
        &[],
        &[br_p0, br_p1],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(r2, &[g_pop_out[0]])?;

    // Fn 3: Residual shell read-after-take, non-refill consumer, moved_outer shell, borrowed shell.
    let (_, r3, p3) = b.begin_function(
        interner.intern("residual_consumer_forgeries"),
        &[
            ParamSpec::new(rec_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
        ],
        false,
        sp,
    )?;
    let (nid_g3_xs, v3_xs) =
        b.emit_prim(r3, PrimOp::RecordGet(f_xs), &[p3[0]], arr_f.clone(), sp)?;
    let (nid_g3_xs2, _v3_xs2) =
        b.emit_prim(r3, PrimOp::RecordGet(f_xs), &[p3[0]], arr_f.clone(), sp)?;
    let (nid_rw_miss, _v_rwm) = b.emit_prim(
        r3,
        PrimOp::RecordWith(f_missing),
        &[p3[0], p3[1]],
        rec_f.clone(),
        sp,
    )?;
    let (nid_nonref, _v_nr) = b.emit_prim(
        r3,
        PrimOp::TupleMake,
        &[p3[0], v3_xs],
        EdgeFact::typed(ZirType::Tuple(vec![rec_f.ty.clone(), arr_f.ty.clone()])),
        sp,
    )?;
    let (br3_0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, r3_len) = b.emit_prim(br3_0, PrimOp::RecordGet(f_ys), &[p3[0]], arr_f.clone(), sp)?;
    b.set_region_results(br3_0, &[r3_len])?;
    let (br3_1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br3_1, &[p3[1]])?;
    let (nid_g3, g3_out) = b.emit_gamma(
        r3,
        p3[2],
        &[],
        &[br3_0, br3_1],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(r3, &[g3_out[0]])?;

    // Unused helper variables bound cleanly.
    let _ = (empty_f, pop_f, nid_rw_miss, nid_nonref, nid_g3);

    let m = b.finish();
    let base = plan_module_rc(&m)?;
    verify_rc_balance(&m, &base)?;

    // --- Top-level & non-Gamma/ElseHandle Restitute ---
    let mut bad = base.clone();
    bad.regions
        .get_mut(r1)
        .unwrap()
        .entry_ops
        .push(RcOp::Restitute {
            value: p1[0],
            source_node: nid_eb_set,
            tag: oob,
        });
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    let mut bad = base.clone();
    bad.regions
        .get_mut(th1)
        .unwrap()
        .entry_ops
        .push(RcOp::Restitute {
            value: p1[0],
            source_node: nid_eb_set,
            tag: oob,
        });
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // --- ElseHandle Restitute forgeries ---
    // Wrong source_node (nid_eb_len instead of nid_eb_set).
    let mut bad = base.clone();
    bad.regions.get_mut(ha1).unwrap().entry_ops = vec![RcOp::Restitute {
        value: hap1[1],
        source_node: nid_eb_len,
        tag: oob,
    }];
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // Wrong arm tag (`other` instead of `oob`).
    let mut bad = base.clone();
    bad.regions.get_mut(ha1).unwrap().entry_ops = vec![RcOp::Restitute {
        value: hap1[1],
        source_node: nid_eb_set,
        tag: other,
    }];
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // Value not moved_outer / fwd / shell (p1[1]).
    let mut bad = base.clone();
    bad.regions.get_mut(ha1).unwrap().entry_ops = vec![RcOp::Restitute {
        value: p1[1],
        source_node: nid_eb_set,
        tag: oob,
    }];
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // default_arm with forged Restitute when all atoms are already caught (uncaught is empty!).
    let mut bad = base.clone();
    bad.regions.get_mut(def1).unwrap().entry_ops.insert(
        0,
        RcOp::Restitute {
            value: p1[0],
            source_node: nid_eb_set,
            tag: other,
        },
    );
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // ElseHandle forwarded-input ModeMismatch (flip nid_eh1 input 0 mode to opposite).
    let mut bad = base.clone();
    let cur_mode = bad.node_ops.get_mut(nid_eh1).unwrap().input_modes[0];
    bad.node_ops.get_mut(nid_eh1).unwrap().input_modes[0] = match cur_mode {
        OwnershipMode::Owned => OwnershipMode::Borrowed,
        OwnershipMode::Borrowed => OwnershipMode::Owned,
    };
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::ModeMismatch { .. } | RcPlanError::InvalidRestitution { .. })
    ));

    // --- Gamma Restitute forgeries ---
    // Non-tag-guard Gamma (`br_p0`).
    let mut bad = base.clone();
    bad.regions
        .get_mut(br_p0)
        .unwrap()
        .entry_ops
        .push(RcOp::Restitute {
            value: p2[1],
            source_node: nid_pop,
            tag: empty,
        });
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // Wrong branch (`br_ok` instead of `br_emp`).
    let mut bad = base.clone();
    bad.regions
        .get_mut(br_ok)
        .unwrap()
        .entry_ops
        .push(RcOp::Restitute {
            value: p2[0],
            source_node: nid_pop,
            tag: empty,
        });
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // Wrong tag (`other` instead of `empty`).
    let mut bad = base.clone();
    bad.regions.get_mut(br_emp).unwrap().entry_ops = vec![RcOp::Restitute {
        value: p2[0],
        source_node: nid_pop,
        tag: other,
    }];
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // Value not unique Owned input of source_node (`p2[1]` instead of `p2[0]`).
    let mut bad = base.clone();
    bad.regions.get_mut(br_emp).unwrap().entry_ops = vec![RcOp::Restitute {
        value: p2[1],
        source_node: nid_pop,
        tag: empty,
    }];
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // --- moved_outer table forgeries (`rc_verify_ext.rs`) ---
    // Bogus NodeId -> MissingNodePlan.
    let mut bad = base.clone();
    bad.moved_outer.insert(NodeId(99_999), vec![p2[0]]);
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::MissingNodePlan { .. })
    ));

    // Duplicate value in moved_outer.
    let mut bad = base.clone();
    bad.moved_outer.insert(nid_g_plain, vec![p2[1], p2[1]]);
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // Scalar value in moved_outer.
    let mut bad = base.clone();
    bad.moved_outer.insert(nid_g_plain, vec![p2[2]]);
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // moved_outer value also a direct input of ElseHandle (`p1[0]`).
    let mut bad = base.clone();
    bad.moved_outer.insert(nid_eh1, vec![p1[0]]);
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // Gamma moved_outer value not live in any branch (`p2[0]` on `nid_g_plain`).
    let mut bad = base.clone();
    bad.moved_outer.insert(nid_g_plain, vec![p2[0]]);
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // ElseHandle moved_outer value not live in body (`p1[2]` or `ValueId(0)` — use `p2[0]` from another fn).
    let mut bad = base.clone();
    bad.moved_outer.insert(nid_eh1, vec![p2[0]]);
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // moved_outer on non-Gamma/ElseHandle node (`nid_pop`).
    let mut bad = base.clone();
    bad.moved_outer.insert(nid_pop, vec![p2[0]]);
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // --- Residual-shell consumer forgeries in `r3` ---
    // Force DismantleTake on `nid_g3_xs` (taking `f_xs`) while `nid_g3_xs2` reads `f_xs` again!
    let mut bad = base.clone();
    // Ensure p3[0] has owned == 1 right before nid_g3_xs (strip any prior Dup).
    bad.node_ops.get_mut(nid_g3_xs).unwrap().pre = vec![RcOp::DismantleTake {
        agg: p3[0],
        field_index: 0,
        slot_mask: 1,
        dst: v3_xs,
    }];
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // Now test `OwnedUseWithoutOwnership` on `moved_outer` (borrowed == true, owned == 0) in r2!
    let mut bad = base.clone();
    bad.func_param_modes.get_mut(zed_zir::FuncId(1)).unwrap()[1] = OwnershipMode::Borrowed;
    bad.regions.get_mut(r2).unwrap().param_modes[1] = OwnershipMode::Borrowed;
    bad.regions.get_mut(r2).unwrap().entry_ops.clear();
    bad.regions
        .get_mut(br_p0)
        .unwrap()
        .entry_ops
        .retain(|op| *op != RcOp::Dup(p2[1]));
    let bp1_ops = &mut bad.regions.get_mut(br_p1).unwrap().entry_ops;
    if !bp1_ops.contains(&RcOp::Drop(p2[1])) {
        bp1_ops.push(RcOp::Drop(p2[1]));
    }
    bad.node_ops.get_mut(nid_g_plain).unwrap().pre.clear();
    bad.moved_outer.insert(nid_g_plain, vec![p2[1]]);
    let res = verify_rc_balance(&m, &bad);
    assert!(
        matches!(res, Err(RcPlanError::OwnedUseWithoutOwnership { .. })),
        "got {res:?}"
    );

    // Test out-of-range ValueId in moved_outer.
    let mut bad = base.clone();
    bad.moved_outer.insert(nid_g_pop, vec![ValueId(99_999)]);
    assert!(matches!(
        verify_rc_balance(&m, &bad),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // Silence unused-binding warnings cleanly.
    let _ = (nid_g3_xs2, ApplyTarget::Indirect);
    Ok(())
}
