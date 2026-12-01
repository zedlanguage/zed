//! Comprehensive positive and negative tests for §2.4.1 outcome-conditioned
//! argument restitution (`RcOp::Restitute`) and §2.4.2 dying-aggregate
//! residual-shell dismantling (`RcOp::DismantleTake` / `RcOp::DropResidual` /
//! `ShellRefill`) in `zed-zir`.

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, RcOp, RcPlanError, RegionKind, ShellRefill, ZirModule, ZirType,
    compute_ownership_layout, plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(100),
    )))
}

fn arr_int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn union_arr_err(tag: SymId) -> EdgeFact {
    EdgeFact::typed(ZirType::Union(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Atom(Some(tag)),
    ]))
}

fn build_array_set_else_module(forwarded: bool) -> Result<(ZirModule, SymId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let f_main = interner.intern("set_else");
    let oob = interner.intern("outOfBounds");
    let sp = Span::synthetic();
    let arr_f = arr_int_fact();
    let int_f = bounded_int();
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));

    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        f_main,
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);

    // For forwarded Pattern B, produce a locally owned vector via ArrayPush so
    // `owned_in_rid` owns it prior to ElseHandle; for Pattern A, `ps[0]` itself is owned.
    let target_xs = if forwarded {
        b.emit_prim(root, PrimOp::ArrayPush, &[ps[0], ps[2]], arr_f.clone(), sp)?
            .1
    } else {
        ps[0]
    };

    let (ebody, bp) = if forwarded {
        b.create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f.clone())])?
    } else {
        b.create_region(RegionKind::ElseBody, &[])?
    };
    let xs_in_body = if forwarded { bp[0] } else { target_xs };
    let (_, set_res) = b.emit_prim(
        ebody,
        PrimOp::ArraySet,
        &[xs_in_body, ps[1], ps[2]],
        union_arr_err(oob),
        sp,
    )?;
    b.set_region_results(ebody, &[set_res])?;

    let (harm, hp) = if forwarded {
        b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(oob_f), ParamSpec::new(arr_f.clone())],
        )?
    } else {
        b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])?
    };
    let xs_in_arm = if forwarded { hp[1] } else { target_xs };
    b.set_region_results(harm, &[xs_in_arm])?;

    let eh_in: &[zed_zir::ValueId] = if forwarded { &[target_xs] } else { &[] };
    let (_, eh_out) = b.emit_else_handle(
        root,
        ebody,
        &[ElseArm {
            atom: oob,
            handler: harm,
        }],
        None,
        eh_in,
        &[arr_f],
        sp,
    )?;
    b.set_region_results(root, &[eh_out[0]])?;
    Ok((b.finish(), oob))
}

#[test]
fn section_2_4_1_else_handle_outer_and_forwarded_restitution() -> TestRes {
    for forwarded in [false, true] {
        let (m, _oob) = build_array_set_else_module(forwarded)?;
        let plan = plan_module_rc(&m)?;
        verify_rc_balance(&m, &plan)?;
        assert_eq!(plan.restitute_count(), 1, "forwarded={forwarded}");
        assert_eq!(
            plan.rc_stats().dups,
            0,
            "expected zero Dup(xs) forwarded={forwarded}"
        );
        assert_eq!(plan.op_counts().0, 0);
        assert_eq!(plan.restituted_calls.len(), 1);
    }
    Ok(())
}

#[test]
fn section_2_4_1_gamma_tag_guard_array_pop_outer_and_forwarded() -> TestRes {
    for forwarded in [false, true] {
        let mut interner = Interner::new();
        let f_pop = interner.intern("pop_guard");
        let empty = interner.intern("empty");
        let sp = Span::synthetic();
        let arr_f = arr_int_fact();
        let tup_f = EdgeFact::typed(ZirType::Tuple(vec![
            ZirType::Array(Box::new(ZirType::Int)),
            ZirType::Int,
        ]));
        let pop_f = EdgeFact::typed(ZirType::Union(vec![
            ZirType::Tuple(vec![ZirType::Array(Box::new(ZirType::Int)), ZirType::Int]),
            ZirType::Atom(Some(empty)),
        ]));
        let bool_f = EdgeFact::typed(ZirType::Bool);

        let mut b = ModuleBuilder::new();
        let (fid, root, ps) =
            b.begin_function(f_pop, &[ParamSpec::new(arr_f.clone())], true, sp)?;
        b.set_entry(fid);
        let (_, popped) = b.emit_prim(root, PrimOp::ArrayPop, &[ps[0]], pop_f, sp)?;
        let (_, is_empty) = b.emit_prim(root, PrimOp::AtomIs(empty), &[popped], bool_f, sp)?;

        let (br_other, op) = if forwarded {
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_f.clone())])?
        } else {
            b.create_region(RegionKind::GammaBranch, &[])?
        };
        let _ = op;
        let (_, rest_arr) =
            b.emit_prim(br_other, PrimOp::TupleGet(0), &[popped], arr_f.clone(), sp)?;
        b.set_region_results(br_other, &[rest_arr])?;

        let (br_empty, ep) = if forwarded {
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_f.clone())])?
        } else {
            b.create_region(RegionKind::GammaBranch, &[])?
        };
        let ret_empty = if forwarded { ep[0] } else { ps[0] };
        b.set_region_results(br_empty, &[ret_empty])?;

        let g_fwd: &[zed_zir::ValueId] = if forwarded { &[ps[0]] } else { &[] };
        let (_, gout) = b.emit_gamma(root, is_empty, g_fwd, &[br_other, br_empty], &[arr_f], sp)?;
        b.set_region_results(root, &[gout[0]])?;
        let _ = tup_f;

        let m = b.finish();
        let plan = plan_module_rc(&m)?;
        verify_rc_balance(&m, &plan)?;
        assert_eq!(plan.restitute_count(), 1, "forwarded={forwarded}");
        assert_eq!(plan.rc_stats().dups, 0, "expected zero Dup(s) on pop match");
    }
    Ok(())
}

#[test]
fn section_2_4_1_interprocedural_user_checked_transitive_and_recursive() -> TestRes {
    let mut interner = Interner::new();
    let f_upd = interner.intern("update_checked");
    let f_wrap = interner.intern("wrap_update");
    let f_rec = interner.intern("rec_checked");
    let f_caller = interner.intern("caller");
    let nf = interner.intern("notFound");
    let err2 = interner.intern("badKey");
    let sp = Span::synthetic();
    let map_t = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
    let map_f = EdgeFact::typed(map_t.clone());
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let nf_f = EdgeFact::typed(ZirType::Atom(Some(nf)));
    let err2_f = EdgeFact::typed(ZirType::Atom(Some(err2)));
    let ret_f = EdgeFact::typed(ZirType::Union(vec![
        map_t.clone(),
        ZirType::Atom(Some(nf)),
        ZirType::Atom(Some(err2)),
    ]));

    let mut b = ModuleBuilder::new();
    // update_checked(m, k, v) -> if k < 0 { #badKey } else if k in m { m.set(k, v) } else { #notFound }
    let (fid_u, ru, pu) = b.begin_function(
        f_upd,
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (_, z) = b.emit_const(ru, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, is_neg) = b.emit_prim(ru, PrimOp::Lt, &[pu[1], z], bool_f.clone(), sp)?;
    let (br_ok, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, has_k) = b.emit_prim(
        br_ok,
        PrimOp::MapContains,
        &[pu[0], pu[1]],
        bool_f.clone(),
        sp,
    )?;
    let (br_miss, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_nf) = b.emit_const(br_miss, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(br_miss, &[c_nf])?;
    let (br_hit, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, m2) = b.emit_prim(
        br_hit,
        PrimOp::MapSet,
        &[pu[0], pu[1], pu[2]],
        map_f.clone(),
        sp,
    )?;
    b.set_region_results(br_hit, &[m2])?;
    let (_, g_in) = b.emit_gamma(
        br_ok,
        has_k,
        &[],
        &[br_miss, br_hit],
        std::slice::from_ref(&ret_f),
        sp,
    )?;
    b.set_region_results(br_ok, &[g_in[0]])?;
    let (br_neg, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_e2) = b.emit_const(br_neg, ConstVal::Atom(err2), err2_f, sp)?;
    b.set_region_results(br_neg, &[c_e2])?;
    let (_, g_u) = b.emit_gamma(
        ru,
        is_neg,
        &[],
        &[br_ok, br_neg],
        std::slice::from_ref(&ret_f),
        sp,
    )?;
    b.set_region_results(ru, &[g_u[0]])?;

    // wrap_update(m, k, v) = update_checked(m, k, v)
    let (fid_w, rw, pw) = b.begin_function(
        f_wrap,
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (_, wres) = b.emit_apply(
        rw,
        ApplyTarget::Direct(fid_u),
        &[pw[0], pw[1], pw[2]],
        std::slice::from_ref(&ret_f),
        sp,
    )?;
    b.set_region_results(rw, &[wres[0]])?;

    // Self-recursive fallible function: rec_checked(n, m, k, v)
    let (fid_r, rr, pr) = b.begin_function(
        f_rec,
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (_, rz) = b.emit_const(rr, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, ro) = b.emit_const(rr, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, rdone) = b.emit_prim(rr, PrimOp::Le, &[pr[0], rz], bool_f, sp)?;
    let (br_step, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, n1) = b.emit_prim(br_step, PrimOp::Sub, &[pr[0], ro], int_f.clone(), sp)?;
    let (_, rsub) = b.emit_apply(
        br_step,
        ApplyTarget::Direct(fid_r),
        &[n1, pr[1], pr[2], pr[3]],
        std::slice::from_ref(&ret_f),
        sp,
    )?;
    b.set_region_results(br_step, &[rsub[0]])?;
    let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, bu) = b.emit_apply(
        br_base,
        ApplyTarget::Direct(fid_w),
        &[pr[1], pr[2], pr[3]],
        std::slice::from_ref(&ret_f),
        sp,
    )?;
    b.set_region_results(br_base, &[bu[0]])?;
    let (_, gr) = b.emit_gamma(
        rr,
        rdone,
        &[],
        &[br_step, br_base],
        std::slice::from_ref(&ret_f),
        sp,
    )?;
    b.set_region_results(rr, &[gr[0]])?;

    // caller: calls rec_checked catching ONLY #notFound (partial multi-error -> unhandled_drops has #badKey!)
    let (fid_c, rc_rid, pc) = b.begin_function(
        f_caller,
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid_c);
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, ec) = b.emit_apply(
        eb,
        ApplyTarget::Direct(fid_r),
        &[pc[0], pc[1], pc[2], pc[3]],
        std::slice::from_ref(&ret_f),
        sp,
    )?;
    b.set_region_results(eb, &[ec[0]])?;
    let (h_nf, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(nf_f)])?;
    b.set_region_results(h_nf, &[pc[1]])?;
    let (_, eh_out) = b.emit_else_handle(
        rc_rid,
        eb,
        &[ElseArm {
            atom: nf,
            handler: h_nf,
        }],
        None,
        &[],
        &[ret_f],
        sp,
    )?;
    b.set_region_results(rc_rid, &[eh_out[0]])?;

    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    let out_u = plan
        .outcomes()
        .func_summary(fid_u)
        .ok_or("missing u summary")?;
    assert!(out_u.is_param_untouched(0, nf));
    assert!(out_u.is_param_untouched(0, err2));
    let out_r = plan
        .outcomes()
        .func_summary(fid_r)
        .ok_or("missing r summary")?;
    assert!(out_r.is_param_untouched(1, nf));
    assert!(out_r.is_param_untouched(1, err2));
    // `m`, `k` (unbounded BigInt), and `v` (unbounded BigInt) are all proven untouched.
    assert!(plan.restitute_count() >= 1);
    assert_eq!(plan.rc_stats().dups, 0);
    // Partial handling records unhandled drop for #badKey.
    let call_site = plan
        .restituted_calls
        .values()
        .next()
        .ok_or("missing call")?;
    assert!(call_site.unhandled_drops.iter().any(|&(_, t)| t == err2));
    assert!(!plan.callee_restitute().guarded_drops.is_empty());
    assert!(!plan.callee_restitute().propagated_calls.is_empty());
    Ok(())
}

#[test]
fn section_2_4_2_ownership_layouts_direct_dismantle_refill_and_v1_v2_composition() -> TestRes {
    let mut interner = Interner::new();
    let f_xs = interner.intern("xs");
    let f_ys = interner.intern("ys");
    let f_cnt = interner.intern("count");
    let f_inner = interner.intern("inner");
    let oob = interner.intern("outOfBounds");
    let sp = Span::synthetic();

    // 1. Layout flattening: unboxed scalars (Bool/F64/Atom) = 0 bits, nested records flatten, >64 returns None.
    let inner_t = ZirType::Record(vec![
        (f_xs, ZirType::Array(Box::new(ZirType::Int))),
        (f_cnt, ZirType::F64),
    ]);
    let outer_t = ZirType::Record(vec![
        (f_cnt, ZirType::Bool),
        (f_inner, inner_t),
        (f_ys, ZirType::Str),
    ]);
    let lay = compute_ownership_layout(&outer_t).ok_or("layout")?;
    assert_eq!(lay.ownership_slots, 2);
    assert_eq!(lay.full_mask, 0b11);
    assert_eq!(lay.fields[0].slot_count, 0);
    assert_eq!(lay.fields[0].mask, 0);
    assert_eq!(lay.fields[1].mask, 0b01);
    assert_eq!(lay.fields[2].mask, 0b10);
    assert!(compute_ownership_layout(&ZirType::Bool).is_none());
    let huge = ZirType::Tuple(vec![ZirType::Str; 65]);
    assert!(compute_ownership_layout(&huge).is_none());

    // 2. Direct dismantle + DropResidual (take xs, read scalar flag after take, drop residual ys).
    let rec_t = ZirType::Record(vec![
        (f_cnt, ZirType::Bool),
        (f_xs, ZirType::Array(Box::new(ZirType::Int))),
        (f_ys, ZirType::Array(Box::new(ZirType::Int))),
    ]);
    let rec_f = EdgeFact::typed(rec_t.clone());
    let arr_f = arr_int_fact();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));

    let mut b = ModuleBuilder::new();
    let (fid_d, rd, pd) = b.begin_function(
        interner.intern("dismantle_drop"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(arr_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid_d);
    let (_, k_c) = b.emit_const(
        rd,
        ConstVal::Atom(f_cnt),
        EdgeFact::typed(ZirType::Atom(Some(f_cnt))),
        sp,
    )?;
    let (_, k_x) = b.emit_const(
        rd,
        ConstVal::Atom(f_xs),
        EdgeFact::typed(ZirType::Atom(Some(f_xs))),
        sp,
    )?;
    let (_, k_y) = b.emit_const(
        rd,
        ConstVal::Atom(f_ys),
        EdgeFact::typed(ZirType::Atom(Some(f_ys))),
        sp,
    )?;
    let (_, c0) = b.emit_const(rd, ConstVal::Bool(true), bool_f.clone(), sp)?;
    let (_, rec) = b.emit_prim(
        rd,
        PrimOp::RecordMake,
        &[k_c, c0, k_x, pd[0], k_y, pd[1]],
        rec_f.clone(),
        sp,
    )?;
    let (_, xs_v) = b.emit_prim(rd, PrimOp::RecordGet(f_xs), &[rec], arr_f.clone(), sp)?;
    let (_, flag_v) = b.emit_prim(rd, PrimOp::RecordGet(f_cnt), &[rec], bool_f, sp)?;
    let (_, xs_new) = b.emit_prim(rd, PrimOp::ArrayPush, &[xs_v, flag_v], arr_f.clone(), sp)?;
    b.set_region_results(rd, &[xs_new])?;

    // 3. Version 2 composition: state with { xs = state.xs.set(i, v) else #outOfBounds -> state.xs }
    let (fid_v2, rv2, pv2) = b.begin_function(
        interner.intern("dismantle_v2"),
        &[
            ParamSpec::new(rec_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f),
        ],
        false,
        sp,
    )?;
    let _ = fid_v2;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, b_xs) = b.emit_prim(eb, PrimOp::RecordGet(f_xs), &[pv2[0]], arr_f.clone(), sp)?;
    let (_, b_set) = b.emit_prim(
        eb,
        PrimOp::ArraySet,
        &[b_xs, pv2[1], pv2[2]],
        union_arr_err(oob),
        sp,
    )?;
    b.set_region_results(eb, &[b_set])?;
    let (ha, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])?;
    let (_, h_xs) = b.emit_prim(ha, PrimOp::RecordGet(f_xs), &[pv2[0]], arr_f.clone(), sp)?;
    b.set_region_results(ha, &[h_xs])?;
    let (_, eh_res) = b.emit_else_handle(
        rv2,
        eb,
        &[ElseArm {
            atom: oob,
            handler: ha,
        }],
        None,
        &[],
        &[arr_f],
        sp,
    )?;
    let (_, rec_out) = b.emit_prim(
        rv2,
        PrimOp::RecordWith(f_xs),
        &[pv2[0], eh_res[0]],
        rec_f,
        sp,
    )?;
    b.set_region_results(rv2, &[rec_out])?;

    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    assert!(plan.dismantle_take_count() >= 3);
    assert_eq!(plan.drop_residual_count(), 1);
    assert!(plan.restitute_count() >= 1);
    assert_eq!(plan.region_refills(ha).len(), 1);
    assert_eq!(plan.rc_stats().dups, 0);
    Ok(())
}

#[test]
fn rc_verify_rejects_forged_restitution_and_corrupted_dismantle_masks() -> TestRes {
    // A. Forged Restitute tests on ArraySet ElseHandle.
    let (m, oob) = build_array_set_else_module(false)?;
    let base = plan_module_rc(&m)?;
    verify_rc_balance(&m, &base)?;

    // 1. Duplicate Restitute in handler entry_ops -> InvalidRestitution.
    let (harm_rid, orig_rest) = base
        .regions
        .iter()
        .find_map(|(rid, rp)| {
            rp.entry_ops
                .iter()
                .find(|op| matches!(op, RcOp::Restitute { .. }))
                .copied()
                .map(|op| (rid, op))
        })
        .ok_or("missing restitute op")?;
    let mut dup_rest = base.clone();
    dup_rest
        .regions
        .get_mut(harm_rid)
        .ok_or("r")?
        .entry_ops
        .push(orig_rest);
    assert!(matches!(
        verify_rc_balance(&m, &dup_rest),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // 2. Wrong tag in Restitute -> InvalidRestitution.
    let mut bad_tag = base.clone();
    if let RcOp::Restitute {
        value, source_node, ..
    } = orig_rest
    {
        bad_tag.regions.get_mut(harm_rid).ok_or("r")?.entry_ops[0] = RcOp::Restitute {
            value,
            source_node,
            tag: SymId(oob.0 + 99),
        };
    }
    assert!(matches!(
        verify_rc_balance(&m, &bad_tag),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // 3. Restitute placed in node.pre instead of entry_ops -> InvalidRestitution.
    let mut in_pre = base.clone();
    let any_nid = m.regions.get(harm_rid).ok_or("r")?.nodes.first().copied();
    let root_nid = m.regions.get(zed_zir::RegionId(0)).ok_or("r0")?.nodes[0];
    let _ = any_nid;
    in_pre
        .node_ops
        .get_mut(root_nid)
        .ok_or("n")?
        .pre
        .push(orig_rest);
    assert!(matches!(
        verify_rc_balance(&m, &in_pre),
        Err(RcPlanError::InvalidRestitution { .. })
    ));

    // 4. Forged ShellRefill on non-shell region -> InvalidDismantle.
    let mut bad_rf = base.clone();
    bad_rf.refill_sites.insert(
        harm_rid,
        vec![ShellRefill {
            agg: zed_zir::ValueId(0),
            value: zed_zir::ValueId(0),
            field_name: None,
            field_index: 0,
            slot_mask: 1,
        }],
    );
    assert!(matches!(
        verify_rc_balance(&m, &bad_rf),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // B. Corrupted DismantleTake & DropResidual masks on dying tuple.
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let arr_f = arr_int_fact();
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Array(Box::new(ZirType::Int)),
    ]));
    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("bad_dis"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(arr_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, tup) = b.emit_prim(r0, PrimOp::TupleMake, &[ps[0], ps[1]], tup_f, sp)?;
    let (n_g0, g0) = b.emit_prim(r0, PrimOp::TupleGet(0), &[tup], arr_f, sp)?;
    b.set_region_results(r0, &[g0])?;
    let mt = b.finish();
    let pt = plan_module_rc(&mt)?;
    verify_rc_balance(&mt, &pt)?;
    assert_eq!(pt.dismantle_take_count(), 1);
    assert_eq!(pt.drop_residual_count(), 1);

    // 5. Wrong remaining_mask (extra bit -> double-drop) -> InvalidDismantle.
    let mut bad_mask_hi = pt.clone();
    bad_mask_hi.node_ops.get_mut(n_g0).ok_or("g0")?.post[0] = RcOp::DropResidual {
        agg: tup,
        remaining_mask: 0b11,
    };
    assert!(matches!(
        verify_rc_balance(&mt, &bad_mask_hi),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 6. Wrong remaining_mask (missing bit -> leaked slot) -> InvalidDismantle.
    let mut bad_mask_lo = pt.clone();
    bad_mask_lo.node_ops.get_mut(n_g0).ok_or("g0")?.post[0] = RcOp::DropResidual {
        agg: tup,
        remaining_mask: 0,
    };
    assert!(matches!(
        verify_rc_balance(&mt, &bad_mask_lo),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 7. Plain Drop instead of DropResidual on dismantled shell -> InvalidDismantle.
    let mut plain_drop = pt.clone();
    plain_drop.node_ops.get_mut(n_g0).ok_or("g0")?.post[0] = RcOp::Drop(tup);
    assert!(matches!(
        verify_rc_balance(&mt, &plain_drop),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 8. Dup of dismantled residual shell -> InvalidDismantle.
    let mut dup_shell = pt.clone();
    dup_shell
        .node_ops
        .get_mut(n_g0)
        .ok_or("g0")?
        .post
        .insert(0, RcOp::Dup(tup));
    assert!(matches!(
        verify_rc_balance(&mt, &dup_shell),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 9. Double DismantleTake on same slot -> InvalidDismantle.
    let mut dbl_take = pt.clone();
    let take_op = dbl_take.node_ops.get(n_g0).ok_or("g0")?.pre[0];
    dbl_take
        .node_ops
        .get_mut(n_g0)
        .ok_or("g0")?
        .pre
        .push(take_op);
    assert!(matches!(
        verify_rc_balance(&mt, &dbl_take),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 10. Incomplete residual shell returned from region -> InvalidDismantle.
    let mut ret_shell = pt;
    ret_shell.node_ops.get_mut(n_g0).ok_or("g0")?.post.clear();
    let mut mt_ret = mt;
    mt_ret.regions.get_mut(r0).ok_or("r0")?.results = vec![tup];
    assert!(matches!(
        verify_rc_balance(&mt_ret, &ret_shell),
        Err(RcPlanError::InvalidDismantle { .. })
    ));
    Ok(())
}
