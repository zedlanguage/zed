//! Comprehensive edge-case tests for §2.4.1 outcome analysis / restitution and
//! §2.4.2 ownership-slot layouts / residual-shell dismantling across `zed-zir`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval,
    ModuleBuilder, NodeId, ParamSpec, PortOp, PrimOp, RegionKind, ZirType,
    compute_ownership_layout, plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
fn outcomes_default_arm_atom_wrap_prim_forwarded_and_opaque_nodes() -> TestRes {
    let mut interner = Interner::new();
    let nf = interner.intern("notFound");
    let bad = interner.intern("badKey");
    let oob = interner.intern("outOfBounds");
    let empty = interner.intern("empty");
    let wrap_a = interner.intern("wrapped");
    let port_s = interner.intern("io");
    let sp = Span::synthetic();

    let int_f = bounded(0, 100);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let map_t = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
    let map_f = EdgeFact::typed(map_t.clone());
    let nf_f = EdgeFact::typed(ZirType::Atom(Some(nf)));
    let bad_f = EdgeFact::typed(ZirType::Atom(Some(bad)));
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let wrap_f = EdgeFact::typed(ZirType::Atom(Some(wrap_a)));
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let any_atom_f = EdgeFact::typed(ZirType::Atom(None));
    let two_err_f = EdgeFact::typed(ZirType::Union(vec![
        map_t.clone(),
        ZirType::Atom(Some(nf)),
        ZirType::Atom(Some(bad)),
    ]));
    let wrap_ret_f = EdgeFact::typed(ZirType::Union(vec![map_t, ZirType::Atom(Some(wrap_a))]));
    let arr_ret_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(oob))]));

    let mut b = ModuleBuilder::new();

    // 1. Callee returning AtomWrap(wrap_a) untouched on branch 0, and wrapping p0 on branch 1.
    let (fid_wrap_ok, r1, p1) = b.begin_function(
        interner.intern("atom_wrap_untouched"),
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (b1a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b.emit_const(b1a, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, aw1) = b.emit_prim(b1a, PrimOp::AtomWrap(wrap_a), &[c1], wrap_f.clone(), sp)?;
    b.set_region_results(b1a, &[aw1])?;
    let (b1b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, k1) = b.emit_const(b1b, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, ms1) = b.emit_prim(b1b, PrimOp::MapSet, &[p1[0], k1, k1], map_f.clone(), sp)?;
    b.set_region_results(b1b, &[ms1])?;
    let (_, g1) = b.emit_gamma(
        r1,
        p1[1],
        &[],
        &[b1a, b1b],
        std::slice::from_ref(&wrap_ret_f),
        sp,
    )?;
    b.set_region_results(r1, &[g1[0]])?;

    // 2. Callee wrapping ArraySet (covers eval_prim_untouched & trace_callee_node Prim!).
    let (fid_prim_wrap, r2, p2) = b.begin_function(
        interner.intern("prim_wrap_set"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (nid_aset, aset) = b.emit_prim(
        r2,
        PrimOp::ArraySet,
        &[p2[0], p2[1], p2[2]],
        arr_ret_f.clone(),
        sp,
    )?;
    b.set_region_results(r2, &[aset])?;

    // 3. Callee with Gamma forwarded param + duplicate forwarded param + ElseHandle with default_arm.
    let (fid_fwd_callee, r3, p3) = b.begin_function(
        interner.intern("fwd_callee"),
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (_, z3) = b.emit_const(r3, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, lt3) = b.emit_prim(r3, PrimOp::Lt, &[p3[1], z3], bool_f.clone(), sp)?;
    let (g3_ok, gp3_ok) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(map_f.clone())])?;
    let (_, has3) = b.emit_prim(
        g3_ok,
        PrimOp::MapContains,
        &[gp3_ok[0], p3[1]],
        bool_f.clone(),
        sp,
    )?;
    let (g3_nf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cnf3) = b.emit_const(g3_nf, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(g3_nf, &[cnf3])?;
    let (g3_set, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, m3) = b.emit_prim(
        g3_set,
        PrimOp::MapSet,
        &[gp3_ok[0], p3[1], p3[2]],
        map_f.clone(),
        sp,
    )?;
    b.set_region_results(g3_set, &[m3])?;
    let (_, g3_in) = b.emit_gamma(
        g3_ok,
        has3,
        &[],
        &[g3_nf, g3_set],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(g3_ok, &[g3_in[0]])?;
    let (g3_bad, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(map_f.clone())])?;
    let (_, cbad3) = b.emit_const(g3_bad, ConstVal::Atom(bad), bad_f.clone(), sp)?;
    b.set_region_results(g3_bad, &[cbad3])?;
    let (_, g3) = b.emit_gamma(
        r3,
        lt3,
        &[p3[0]],
        &[g3_ok, g3_bad],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(r3, &[g3[0]])?;

    // 4. Callee with nested ElseHandle (forwarded param + default_arm) calling fid_fwd_callee.
    let (fid_nested_else, r4, p4) = b.begin_function(
        interner.intern("nested_else_callee"),
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (eb4, ebp4) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(map_f.clone())])?;
    let (_, c4) = b.emit_apply(
        eb4,
        ApplyTarget::Direct(fid_fwd_callee),
        &[ebp4[0], p4[1], p4[2]],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(eb4, &[c4[0]])?;
    let (ha4, hap4) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(nf_f.clone()), ParamSpec::new(map_f.clone())],
    )?;
    b.set_region_results(ha4, &[hap4[1]])?;
    let (def4, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(bad_f.clone()), ParamSpec::new(map_f.clone())],
    )?;
    let (_, cbad4) = b.emit_const(def4, ConstVal::Atom(bad), bad_f.clone(), sp)?;
    b.set_region_results(def4, &[cbad4])?;
    let (_, eh4) = b.emit_else_handle(
        r4,
        eb4,
        &[ElseArm {
            atom: nf,
            handler: ha4,
        }],
        Some(def4),
        &[p4[0]],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(r4, &[eh4[0]])?;

    // 5. Callee with opaque nodes (Theta, Lambda, PortCall, Indirect Apply, Param, 2-result, AtomWrap spending p0).
    let (_, r5, p5) = b.begin_function(
        interner.intern("opaque_and_spent_callee"),
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(unk_f.clone()),
        ],
        false,
        sp,
    )?;
    let (th5, tp5) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, f5) = b.emit_const(th5, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b.set_region_results(th5, &[f5, tp5[0]])?;
    let (_, _th5_out) = b.emit_theta(r5, th5, &[p5[1]], std::slice::from_ref(&int_f), sp)?;
    let (lam5, _) = b.create_region(RegionKind::Lambda, &[])?;
    let (_, cl5) = b.emit_const(lam5, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(lam5, &[cl5])?;
    let (_, _lam_v) = b.emit_lambda(r5, lam5, 0, 1, &[], unk_f.clone(), sp)?;
    let (_, st_tok5) = b.emit_const(r5, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, pc5) = b.emit_port_call(
        r5,
        port_s,
        PortOp::Read,
        &[st_tok5],
        &[unk_f, EdgeFact::typed(ZirType::State(port_s))],
        sp,
    )?;
    let (_, _ind5) = b.emit_apply(
        r5,
        ApplyTarget::Indirect,
        &[p5[2], pc5[0]],
        std::slice::from_ref(&any_atom_f),
        sp,
    )?;
    let (_, aw_spent) = b.emit_prim(r5, PrimOp::AtomWrap(wrap_a), &[p5[0]], wrap_f.clone(), sp)?;
    b.set_region_results(r5, &[aw_spent])?;

    // 6. Caller exercising:
    //    - ElseHandle with default_arm (uses restituted outer value)
    //    - ElseHandle with forwarded param (handles #notFound, default_arm ignores forwarded param -> dead)
    //    - ElseHandle with forwarded param + partial multi-error (unhandled_drops on forwarded param!)
    //    - ElseHandle rejecting restitution because v_body is used after body call
    //    - ElseHandle calling fid_wrap_ok (AtomWrap) & fid_prim_wrap (ArraySet)
    let (_, rc, pc) = b.begin_function(
        interner.intern("caller_all_else"),
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        true,
        sp,
    )?;
    // 6a. ElseHandle default_arm on fid_fwd_callee (outer moved, catches #badKey via default_arm).
    let (eb6a, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, c6a) = b.emit_apply(
        eb6a,
        ApplyTarget::Direct(fid_fwd_callee),
        &[pc[0], pc[2], pc[2]],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(eb6a, &[c6a[0]])?;
    let (ha6a, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(nf_f.clone())])?;
    b.set_region_results(ha6a, &[pc[0]])?;
    let (def6a, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(bad_f.clone())])?;
    b.set_region_results(def6a, &[pc[0]])?;
    let (_, r6a) = b.emit_else_handle(
        rc,
        eb6a,
        &[ElseArm {
            atom: nf,
            handler: ha6a,
        }],
        Some(def6a),
        &[],
        std::slice::from_ref(&map_f),
        sp,
    )?;

    // 6b. Forwarded param with unused handler arm + unused default_arm + AtomWrap callee.
    let (eb6b, ebp6b) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(map_f.clone())])?;
    let (_, c6b) = b.emit_apply(
        eb6b,
        ApplyTarget::Direct(fid_wrap_ok),
        &[ebp6b[0], pc[3]],
        std::slice::from_ref(&wrap_ret_f),
        sp,
    )?;
    b.set_region_results(eb6b, &[c6b[0]])?;
    let (ha6b, hap6b) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(wrap_f), ParamSpec::new(map_f.clone())],
    )?;
    b.set_region_results(ha6b, &[hap6b[1]])?;
    let (def6b, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(any_atom_f), ParamSpec::new(map_f.clone())],
    )?;
    let (_, m_empty) = b.emit_prim(def6b, PrimOp::MapMake, &[], map_f.clone(), sp)?;
    b.set_region_results(def6b, &[m_empty])?;
    let (_, r6b) = b.emit_else_handle(
        rc,
        eb6b,
        &[ElseArm {
            atom: wrap_a,
            handler: ha6b,
        }],
        Some(def6b),
        &[r6a[0]],
        std::slice::from_ref(&map_f),
        sp,
    )?;

    // 6c. Forwarded param + partial multi-error (handles #notFound, lets #badKey propagate -> unhandled_drops!).
    let (eb6c, ebp6c) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(map_f.clone())])?;
    let (_, c6c) = b.emit_apply(
        eb6c,
        ApplyTarget::Direct(fid_fwd_callee),
        &[ebp6c[0], pc[2], pc[2]],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(eb6c, &[c6c[0]])?;
    let (ha6c, hap6c) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(nf_f.clone()), ParamSpec::new(map_f.clone())],
    )?;
    b.set_region_results(ha6c, &[hap6c[1]])?;
    let (_, _r6c) = b.emit_else_handle(
        rc,
        eb6c,
        &[ElseArm {
            atom: nf,
            handler: ha6c,
        }],
        None,
        &[r6b[0]],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;

    // 6d. ElseHandle calling fid_prim_wrap (ArraySet wrapper) + rejected ElseHandle using v_body after call.
    let (eb6d, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, c6d) = b.emit_apply(
        eb6d,
        ApplyTarget::Direct(fid_prim_wrap),
        &[pc[1], pc[2], pc[2]],
        std::slice::from_ref(&arr_ret_f),
        sp,
    )?;
    b.set_region_results(eb6d, &[c6d[0]])?;
    let (ha6d, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f.clone())])?;
    b.set_region_results(ha6d, &[pc[1]])?;
    let (_, r6d) = b.emit_else_handle(
        rc,
        eb6d,
        &[ElseArm {
            atom: oob,
            handler: ha6d,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;

    // 6e. ElseBody where v_body is used AFTER the call -> restitution must be rejected cleanly.
    let (eb6e, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, c6e) = b.emit_apply(
        eb6e,
        ApplyTarget::Direct(fid_prim_wrap),
        &[r6d[0], pc[2], pc[2]],
        std::slice::from_ref(&arr_ret_f),
        sp,
    )?;
    let (_, _after_len) = b.emit_prim(eb6e, PrimOp::ArrayLen, &[r6d[0]], int_f.clone(), sp)?;
    b.set_region_results(eb6e, &[c6e[0]])?;
    let (ha6e, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])?;
    b.set_region_results(ha6e, &[r6d[0]])?;
    let (_, r6e) = b.emit_else_handle(
        rc,
        eb6e,
        &[ElseArm {
            atom: oob,
            handler: ha6e,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;

    // Also invoke fid_nested_else once so its callee map is exercised.
    let (_, m_fresh) = b.emit_prim(rc, PrimOp::MapMake, &[], map_f, sp)?;
    let (nid_add, _sum) = b.emit_prim(rc, PrimOp::Add, &[pc[2], pc[2]], int_f, sp)?;
    let (nid_ne, _ne_out) = b.emit_apply(
        rc,
        ApplyTarget::Direct(fid_nested_else),
        &[m_fresh, pc[2], pc[2]],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(rc, &[r6e[0]])?;

    let m = b.finish();
    let rc_plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &rc_plan)?;
    assert!(
        rc_plan.restitute_count() >= 1,
        "got restitute_count={}",
        rc_plan.restitute_count()
    );

    // Direct outcome query API checks (Prim, Apply, Add, invalid NodeId).
    let out = rc_plan.outcomes();
    assert!(out.is_node_slot_untouched(&m, nid_aset, 0, oob));
    assert!(!out.is_node_slot_untouched(&m, nid_add, 0, oob));
    assert!(!out.is_node_slot_untouched(&m, NodeId(99_999), 0, empty));
    assert_eq!(out.node_untouched_tags(&m, nid_aset, 0), vec![oob]);
    assert!(out.node_untouched_tags(&m, nid_aset, 1).is_empty());
    assert!(out.node_untouched_tags(&m, nid_add, 0).is_empty());
    assert!(out.node_untouched_tags(&m, NodeId(99_999), 0).is_empty());
    let (aset_atoms, aset_unk) = out.node_possible_atoms(&m, nid_aset);
    assert!(!aset_unk && aset_atoms.contains(&oob));
    let (add_atoms, add_unk) = out.node_possible_atoms(&m, nid_add);
    assert!(!add_unk && add_atoms.is_empty());
    let (ne_atoms, ne_unk) = out.node_possible_atoms(&m, nid_ne);
    assert!(!ne_unk && ne_atoms.contains(&bad));
    assert!(out.node_possible_atoms(&m, NodeId(99_999)).1);
    Ok(())
}

#[test]
fn gamma_tag_guard_forwarded_nested_else_and_union_edge_cases() -> TestRes {
    let mut interner = Interner::new();
    let empty = interner.intern("empty");
    let nf = interner.intern("notFound");
    let bad = interner.intern("badKey");
    let sp = Span::synthetic();
    let int_f = bounded(0, 100);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let pop_t = ZirType::Tuple(vec![arr_t.clone(), ZirType::Int]);
    let pop_f = EdgeFact::typed(pop_t.clone());
    let pop_ret_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Union(vec![pop_t]),
        ZirType::Atom(Some(empty)),
    ]));
    let two_atom_f = EdgeFact::typed(ZirType::Union(vec![
        arr_t.clone(),
        ZirType::Atom(Some(nf)),
        ZirType::Atom(Some(bad)),
    ]));
    let unk_atom_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(None)]));

    let mut b = ModuleBuilder::new();
    // Helper callee returning single atom #nf with param 0 untouched (for Apply IsAtom Gamma guard).
    let (fid_one, r1, p1) = b.begin_function(
        interner.intern("single_atom_fn"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (b1a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cnf) = b.emit_const(
        b1a,
        ConstVal::Atom(nf),
        EdgeFact::typed(ZirType::Atom(Some(nf))),
        sp,
    )?;
    b.set_region_results(b1a, &[cnf])?;
    let (b1b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z1) = b.emit_const(b1b, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, ap1) = b.emit_prim(b1b, PrimOp::ArrayPush, &[p1[0], z1], arr_f.clone(), sp)?;
    b.set_region_results(b1b, &[ap1])?;
    let (_, g1) = b.emit_gamma(
        r1,
        p1[1],
        &[],
        &[b1a, b1b],
        &[EdgeFact::typed(ZirType::Union(vec![
            ZirType::Array(Box::new(ZirType::Int)),
            ZirType::Atom(Some(nf)),
        ]))],
        sp,
    )?;
    b.set_region_results(r1, &[g1[0]])?;

    // Function 1: Forwarded param Gamma tag-guard on ArrayPop (restituted cleanly!).
    let (_, rf1, pf1) = b.begin_function(
        interner.intern("gamma_fwd_pop"),
        &[ParamSpec::new(arr_f.clone())],
        false,
        sp,
    )?;
    let (_, pop1) = b.emit_prim(rf1, PrimOp::ArrayPop, &[pf1[0]], pop_ret_f.clone(), sp)?;
    let (_, is_a1) = b.emit_prim(rf1, PrimOp::IsAnyAtom, &[pop1], bool_f.clone(), sp)?;
    let (br_ok1, bp_ok1) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(pop_f)],
    )?;
    let (_, t0) = b.emit_prim(br_ok1, PrimOp::TupleGet(0), &[bp_ok1[1]], arr_f.clone(), sp)?;
    b.set_region_results(br_ok1, &[t0])?;
    let (br_e1, bp_e1) = b.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(empty)))),
        ],
    )?;
    b.set_region_results(br_e1, &[bp_e1[0]])?;
    let (_, g_fwd) = b.emit_gamma(
        rf1,
        is_a1,
        &[pf1[0], pop1],
        &[br_ok1, br_e1],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(rf1, &[g_fwd[0]])?;

    // Function 2: Gamma tag-guard on Direct Apply (single_atom_fn) + rejected 2-atom & Atom(None) guards
    // + Gamma containing nested ElseHandle referencing outer value.
    let (_, rf2, pf2) = b.begin_function(
        interner.intern("gamma_apply_and_rejections"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(two_atom_f),
            ParamSpec::new(unk_atom_f),
        ],
        false,
        sp,
    )?;
    let (_, call1) = b.emit_apply(
        rf2,
        ApplyTarget::Direct(fid_one),
        &[pf2[0], pf2[1]],
        &[EdgeFact::typed(ZirType::Unknown)],
        sp,
    )?;
    let (_, is_a2) = b.emit_prim(rf2, PrimOp::IsAnyAtom, &[call1[0]], bool_f.clone(), sp)?;
    let (b2_ok, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, _len2) = b.emit_prim(b2_ok, PrimOp::ArrayLen, &[call1[0]], int_f.clone(), sp)?;
    b.set_region_results(b2_ok, &[call1[0]])?;
    let (b2_nf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b2_nf, &[pf2[0]])?;
    let (_, g2) = b.emit_gamma(
        rf2,
        is_a2,
        &[],
        &[b2_ok, b2_nf],
        std::slice::from_ref(&arr_f),
        sp,
    )?;

    // Rejected IsAtom on 2-atom union and Atom(None) union (exercises single_atom_in_type rejections).
    let (_, isa_two) = b.emit_prim(rf2, PrimOp::IsAnyAtom, &[pf2[2]], bool_f.clone(), sp)?;
    let (bt0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(bt0, &[g2[0]])?;
    let (bt1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (eb_in, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, z2) = b.emit_const(eb_in, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, as_in) = b.emit_prim(eb_in, PrimOp::ArraySet, &[g2[0], z2, z2], pop_ret_f, sp)?;
    b.set_region_results(eb_in, &[as_in])?;
    let (ha_in, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(empty))))],
    )?;
    b.set_region_results(ha_in, &[g2[0]])?;
    let (_, eh_in) = b.emit_else_handle(
        bt1,
        eb_in,
        &[ElseArm {
            atom: empty,
            handler: ha_in,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(bt1, &[eh_in[0]])?;
    let (_, g_two) = b.emit_gamma(
        rf2,
        isa_two,
        &[],
        &[bt0, bt1],
        std::slice::from_ref(&arr_f),
        sp,
    )?;

    let (_, isa_unk) = b.emit_prim(rf2, PrimOp::IsAnyAtom, &[pf2[3]], bool_f, sp)?;
    let (bu0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c0) = b.emit_const(bu0, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    b.set_region_results(bu0, &[c0])?;
    let (bu1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, l_end) = b.emit_prim(bu1, PrimOp::ArrayLen, &[g_two[0]], int_f.clone(), sp)?;
    b.set_region_results(bu1, &[l_end])?;
    let (_, g_unk) = b.emit_gamma(
        rf2,
        isa_unk,
        &[],
        &[bu0, bu1],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(rf2, &[g_unk[0]])?;

    let m = b.finish();
    let rc_plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &rc_plan)?;
    assert!(rc_plan.restitute_count() >= 2);
    Ok(())
}

#[test]
fn dismantle_layout_boundaries_multi_record_with_chains_and_else_edges() -> TestRes {
    let mut interner = Interner::new();
    let f_a = interner.intern("a");
    let f_b = interner.intern("b");
    let f_c = interner.intern("c");
    let nf = interner.intern("notFound");
    let bad = interner.intern("badKey");
    let oob = interner.intern("outOfBounds");
    let sp = Span::synthetic();

    // 1. Layout boundary checks: 64-slot full_mask == u64::MAX, 65-slot overflow -> None,
    //    nested >64 overflow -> None, field_for_op mismatch -> None.
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let fields64: Vec<_> = (0..64)
        .map(|i| (interner.intern(&format!("f{i}")), arr_t.clone()))
        .collect();
    let lay64 = compute_ownership_layout(&ZirType::Record(fields64.clone()))
        .ok_or("expected 64-slot layout")?;
    assert_eq!(lay64.ownership_slots, 64);
    assert_eq!(lay64.full_mask, u64::MAX);
    assert!(lay64.field_for_op(PrimOp::TupleGet(0)).is_none());
    assert!(lay64.field_for_op(PrimOp::Add).is_none());

    let mut fields65 = fields64;
    fields65.push((interner.intern("f64"), arr_t.clone()));
    assert!(compute_ownership_layout(&ZirType::Record(fields65.clone())).is_none());
    let nested_overflow = ZirType::Tuple(vec![ZirType::Record(fields65)]);
    assert!(compute_ownership_layout(&nested_overflow).is_none());

    // 2. Multi-field RecordWith refill chain (`RecordWith(a) -> RecordWith(b)`),
    //    plus dying-record escape/dup rejections and Version-2 ElseHandle default_arm + unhandled_drops!
    let int_f = bounded(0, 100);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(arr_t.clone());
    let map_t = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
    let map_f = EdgeFact::typed(map_t.clone());
    let rec3_t = ZirType::Record(vec![
        (f_a, arr_t.clone()),
        (f_b, arr_t.clone()),
        (f_c, ZirType::Bool),
    ]);
    let rec3_f = EdgeFact::typed(rec3_t);
    let rec_m_t = ZirType::Record(vec![(f_a, map_t.clone()), (f_c, ZirType::Bool)]);
    let rec_m_f = EdgeFact::typed(rec_m_t);
    let two_err_f = EdgeFact::typed(ZirType::Union(vec![
        map_t,
        ZirType::Atom(Some(nf)),
        ZirType::Atom(Some(bad)),
    ]));
    let nf_f = EdgeFact::typed(ZirType::Atom(Some(nf)));
    let bad_f = EdgeFact::typed(ZirType::Atom(Some(bad)));
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let arr_ret_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(oob))]));

    let mut b = ModuleBuilder::new();

    // Multi-error checked map callee for Version-2 ElseHandle with default_arm & unhandled_drops.
    let (fid_chk, rchk, pchk) = b.begin_function(
        interner.intern("chk_map"),
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (_, z) = b.emit_const(rchk, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, lt) = b.emit_prim(rchk, PrimOp::Lt, &[pchk[1], z], bool_f.clone(), sp)?;
    let (b_bad, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cb) = b.emit_const(b_bad, ConstVal::Atom(bad), bad_f.clone(), sp)?;
    b.set_region_results(b_bad, &[cb])?;
    let (b_ok, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, has) = b.emit_prim(
        b_ok,
        PrimOp::MapContains,
        &[pchk[0], pchk[1]],
        bool_f.clone(),
        sp,
    )?;
    let (b_nf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cn) = b.emit_const(b_nf, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(b_nf, &[cn])?;
    let (b_set, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ms) = b.emit_prim(
        b_set,
        PrimOp::MapSet,
        &[pchk[0], pchk[1], pchk[2]],
        map_f.clone(),
        sp,
    )?;
    b.set_region_results(b_set, &[ms])?;
    let (_, g_in) = b.emit_gamma(
        b_ok,
        has,
        &[],
        &[b_nf, b_set],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(b_ok, &[g_in[0]])?;
    let (_, g_top) = b.emit_gamma(
        rchk,
        lt,
        &[],
        &[b_ok, b_bad],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(rchk, &[g_top[0]])?;

    // Fn 1: Multi-field RecordWith chain `r -> RecordWith(a) -> RecordWith(b)` where intermediate
    // RecordWith has erased `ZirType::Unknown` (matching real `zed-check` output!).
    let (_, rm, pm) = b.begin_function(
        interner.intern("multi_record_with_chain"),
        &[
            ParamSpec::new(rec3_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (_, a_v) = b.emit_prim(rm, PrimOp::RecordGet(f_a), &[pm[0]], arr_f.clone(), sp)?;
    let (_, b_v) = b.emit_prim(rm, PrimOp::RecordGet(f_b), &[pm[0]], arr_f.clone(), sp)?;
    let (_, a2) = b.emit_prim(rm, PrimOp::ArrayPush, &[a_v, pm[1]], arr_f.clone(), sp)?;
    let (_, b2) = b.emit_prim(rm, PrimOp::ArrayPush, &[b_v, pm[1]], arr_f.clone(), sp)?;
    let (_, rw1) = b.emit_prim(
        rm,
        PrimOp::RecordWith(f_a),
        &[pm[0], a2],
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    let (_, rw2) = b.emit_prim(rm, PrimOp::RecordWith(f_b), &[rw1, b2], rec3_f.clone(), sp)?;
    b.set_region_results(rm, &[rw2])?;

    // Fn 2: Version-2 ElseHandle with default_arm (catches #badKey via default_arm, refills shell!).
    let (_, rv2d, pv2d) = b.begin_function(
        interner.intern("v2_else_default_arm"),
        &[
            ParamSpec::new(rec_m_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (eb_d, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, ma_d) = b.emit_prim(eb_d, PrimOp::RecordGet(f_a), &[pv2d[0]], map_f.clone(), sp)?;
    let (_, call_d) = b.emit_apply(
        eb_d,
        ApplyTarget::Direct(fid_chk),
        &[ma_d, pv2d[1], pv2d[1]],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(eb_d, &[call_d[0]])?;
    let (ha_d, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(nf_f.clone())])?;
    let (_, ma_h) = b.emit_prim(ha_d, PrimOp::RecordGet(f_a), &[pv2d[0]], map_f.clone(), sp)?;
    b.set_region_results(ha_d, &[ma_h])?;
    let (def_d, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(bad_f)])?;
    let (_, ma_def) = b.emit_prim(def_d, PrimOp::RecordGet(f_a), &[pv2d[0]], map_f.clone(), sp)?;
    b.set_region_results(def_d, &[ma_def])?;
    let (_, eh_d) = b.emit_else_handle(
        rv2d,
        eb_d,
        &[ElseArm {
            atom: nf,
            handler: ha_d,
        }],
        Some(def_d),
        &[],
        std::slice::from_ref(&map_f),
        sp,
    )?;
    let (_, r_out) = b.emit_prim(
        rv2d,
        PrimOp::RecordWith(f_a),
        &[pv2d[0], eh_d[0]],
        rec_m_f.clone(),
        sp,
    )?;
    b.set_region_results(rv2d, &[r_out])?;

    // Fn 3: Version-2 ElseHandle partial multi-error (handles #notFound WITHOUT reading agg, lets #badKey unhandled_drop!).
    let (_, rv2p, pv2p) = b.begin_function(
        interner.intern("v2_else_partial_unhandled"),
        &[ParamSpec::new(map_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, b_true) = b.emit_const(rv2p, ConstVal::Bool(true), bool_f.clone(), sp)?;
    let (_, loc_rec) = b.emit_prim(rv2p, PrimOp::RecordMake, &[pv2p[0], b_true], rec_m_f, sp)?;
    let (eb_p, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, ma_p) = b.emit_prim(eb_p, PrimOp::RecordGet(f_a), &[loc_rec], map_f.clone(), sp)?;
    let (_, call_p) = b.emit_apply(
        eb_p,
        ApplyTarget::Direct(fid_chk),
        &[ma_p, pv2p[1], pv2p[1]],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(eb_p, &[call_p[0]])?;
    let (ha_p, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(nf_f)])?;
    let (_, m_fb) = b.emit_prim(ha_p, PrimOp::MapMake, &[], map_f.clone(), sp)?;
    b.set_region_results(ha_p, &[m_fb])?;
    let (_, eh_p) = b.emit_else_handle(
        rv2p,
        eb_p,
        &[ElseArm {
            atom: nf,
            handler: ha_p,
        }],
        None,
        &[],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(rv2p, &[eh_p[0]])?;

    // Fn 4: Rejection cases (Shared agg, Dup'd agg, agg escaped into tuple, V2 with live-after agg).
    let shared_rec3 = rec3_f.clone().with_alias(AliasClass::Shared);
    let (_, rrej, prej) = b.begin_function(
        interner.intern("dismantle_rejections"),
        &[
            ParamSpec::new(shared_rec3),
            ParamSpec::new(rec3_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f),
        ],
        false,
        sp,
    )?;
    // 4a. Shared agg inside ElseHandle -> V2 must bail cleanly.
    let (eb_sh, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, a_sh) = b.emit_prim(eb_sh, PrimOp::RecordGet(f_a), &[prej[0]], arr_f.clone(), sp)?;
    let (_, s_sh) = b.emit_prim(
        eb_sh,
        PrimOp::ArraySet,
        &[a_sh, prej[2], prej[2]],
        arr_ret_f.clone(),
        sp,
    )?;
    b.set_region_results(eb_sh, &[s_sh])?;
    let (ha_sh, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f.clone())])?;
    let (_, a_sh2) = b.emit_prim(ha_sh, PrimOp::RecordGet(f_a), &[prej[0]], arr_f.clone(), sp)?;
    b.set_region_results(ha_sh, &[a_sh2])?;
    let (_, eh_sh) = b.emit_else_handle(
        rrej,
        eb_sh,
        &[ElseArm {
            atom: oob,
            handler: ha_sh,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    // 4b. Unique agg live after ElseHandle (read again + escaped into TupleMake) -> must bail cleanly.
    let (eb_lv, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, a_lv) = b.emit_prim(eb_lv, PrimOp::RecordGet(f_a), &[prej[1]], arr_f.clone(), sp)?;
    let (_, s_lv) = b.emit_prim(
        eb_lv,
        PrimOp::ArraySet,
        &[a_lv, prej[2], prej[2]],
        arr_ret_f,
        sp,
    )?;
    b.set_region_results(eb_lv, &[s_lv])?;
    let (ha_lv, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])?;
    let (_, a_lv2) = b.emit_prim(ha_lv, PrimOp::RecordGet(f_a), &[prej[1]], arr_f.clone(), sp)?;
    b.set_region_results(ha_lv, &[a_lv2])?;
    let (_, _eh_lv) = b.emit_else_handle(
        rrej,
        eb_lv,
        &[ElseArm {
            atom: oob,
            handler: ha_lv,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    let (_, _after_get) = b.emit_prim(rrej, PrimOp::RecordGet(f_a), &[prej[1]], arr_f, sp)?;
    let (_, _esc_tup) = b.emit_prim(
        rrej,
        PrimOp::TupleMake,
        &[prej[1], eh_sh[0]],
        EdgeFact::typed(ZirType::Tuple(vec![
            ZirType::Unknown,
            ZirType::Array(Box::new(ZirType::Int)),
        ])),
        sp,
    )?;
    // 4c. Gamma branch where moved_outer record is dropped in entry_ops of unused branch.
    let (bg0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, k0) = b.emit_const(bg0, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    b.set_region_results(bg0, &[k0])?;
    let (bg1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g_a) = b.emit_prim(
        bg1,
        PrimOp::RecordGet(f_a),
        &[prej[0]],
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
        sp,
    )?;
    let (_, l_a) = b.emit_prim(bg1, PrimOp::ArrayLen, &[g_a], int_f.clone(), sp)?;
    b.set_region_results(bg1, &[l_a])?;
    let (_, g_end) = b.emit_gamma(rrej, prej[3], &[], &[bg0, bg1], &[int_f], sp)?;
    b.set_region_results(rrej, &[g_end[0]])?;

    let m = b.finish();
    let rc_plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &rc_plan)?;
    assert!(rc_plan.dismantle_take_count() >= 4);
    assert!(rc_plan.drop_residual_count() >= 1);
    Ok(())
}
