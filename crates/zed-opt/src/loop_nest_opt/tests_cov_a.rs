//! Exhaustive unit coverage for `signs`, `util`, and `iv_mod_sr` (`Wave O23`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, ElseArm, FuncId, IntInterval, NodeId, NodeKind, PrimOp,
    Purity, RegionId, RegionKind, ValueId, ZirModule, ZirType, validate_module,
};

use crate::laws::index::{ModuleIndex, RewriteBatch};
use crate::vectorize::SimdElemKind;

use super::signs::{
    array_elem_type, const_int_i64, elem_kind_of_type, int_interval_fact, is_exact_int_carrier,
    is_float_carrier, is_int_or_atom_carrier, is_trivial_slot, is_unit_increment_of,
    peel_load_param, propagate_aliases, prove_value_signs, value_bounds_i128,
};
use super::strength_reduce_unit_stride_mods;
use super::tests::{EF, Res, Tb, dom_iv, f_arr_i, f_bool, f_int, f_unit, n_inner_mods, ps};
use super::util::{
    MatScope, can_materialize_outer, check_inner_reduction, collect_external_values,
    collect_subtree_regions, emit_zero_const, is_additive_acc, is_wrap_rem_slot,
    materialize_outer_val, push_owned_child_regions, region_subtree_is_pure,
    region_subtree_may_trap, sole_used_slot,
};

#[test]
fn signs_type_predicates_and_bounds_exhaustive() -> Res {
    let mut t = Tb::new();
    let open_hi = EF::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::at_most(Int::from(9)),
    ));
    let (root, pv) = t.entry("sp", &[dom_iv(2, 8), open_hi, f_unit()])?;
    let cn7 = t.ci(root, -7)?;
    let c1 = t.ci(root, 1)?;
    let c2 = t.ci(root, 2)?;
    let (_, cb) = t.b.emit_const(root, ConstVal::Bool(true), f_bool(), t.sp)?;
    let big = Int::from(i128::from(i64::MAX) + 50);
    let (_, cbig) = t.b.emit_const(root, ConstVal::Int(big), f_int(), t.sp)?;
    let (_, lp0) = t.b.emit_load_param(root, 0, dom_iv(2, 8), t.sp)?;
    let add_r = t.pi(root, PrimOp::Add, &[pv[0], c1])?;
    let add_l = t.pi(root, PrimOp::Add, &[c1, pv[0]])?;
    let add_2 = t.pi(root, PrimOp::Add, &[pv[0], c2])?;
    let sub_1 = t.pi(root, PrimOp::Sub, &[pv[0], c1])?;
    let (other_r, opv) = t.reg(RegionKind::ThetaBody, &[f_int()])?;
    t.b.set_region_results(other_r, &[cb, opv[0]])?;
    t.b.set_region_results(root, &[add_r])?;
    let m = t.b.finish();

    let oob_v = ValueId(9999);
    assert_eq!(const_int_i64(&m, oob_v), None);
    assert_eq!(const_int_i64(&m, pv[0]), None);
    assert_eq!(const_int_i64(&m, add_r), None);
    assert_eq!(const_int_i64(&m, cb), None);
    assert_eq!(const_int_i64(&m, cbig), None);
    assert_eq!(const_int_i64(&m, cn7), Some(-7));
    assert_eq!(value_bounds_i128(&m, cn7), Some((-7, -7)));
    assert_eq!(value_bounds_i128(&m, pv[0]), Some((2, 8)));
    assert_eq!(value_bounds_i128(&m, pv[1]), None);
    assert_eq!(value_bounds_i128(&m, oob_v), None);
    assert_eq!(peel_load_param(&m, lp0), pv[0]);
    assert_eq!(peel_load_param(&m, add_r), add_r);
    assert_eq!(peel_load_param(&m, oob_v), oob_v);

    assert!(is_unit_increment_of(&m, root, pv[0], add_r));
    assert!(is_unit_increment_of(&m, root, pv[0], add_l));
    assert!(!is_unit_increment_of(&m, root, pv[0], add_2));
    assert!(!is_unit_increment_of(&m, root, pv[0], sub_1));
    assert!(!is_unit_increment_of(&m, other_r, pv[0], add_r));
    assert!(!is_unit_increment_of(&m, root, pv[0], pv[1]));
    assert!(!is_unit_increment_of(&m, root, pv[0], oob_v));
    assert!(is_trivial_slot(&m, pv[2], pv[2]));
    assert!(is_trivial_slot(&m, pv[0], c1));
    assert!(!is_trivial_slot(&m, pv[0], pv[1]));
    assert!(!is_trivial_slot(&m, pv[0], add_r));
    check_carrier_type_helpers();
    Ok(())
}

fn check_carrier_type_helpers() {
    let u_ia = ZirType::Union(vec![ZirType::Int, ZirType::Atom(None)]);
    let u_a = ZirType::Union(vec![ZirType::Atom(None)]);
    let u_if64 = ZirType::Union(vec![ZirType::Int, ZirType::F64]);
    let u_af32 = ZirType::Union(vec![ZirType::Atom(None), ZirType::F32]);
    let u_arr = ZirType::Union(vec![
        ZirType::Atom(None),
        ZirType::Array(Box::new(ZirType::F64)),
    ]);
    assert!(is_exact_int_carrier(&ZirType::Int) && !is_exact_int_carrier(&u_ia));
    assert!(is_int_or_atom_carrier(&ZirType::Int) && is_int_or_atom_carrier(&u_ia));
    assert!(!is_int_or_atom_carrier(&u_a) && !is_int_or_atom_carrier(&u_if64));
    assert!(!is_int_or_atom_carrier(&ZirType::Bool));
    assert!(is_float_carrier(&ZirType::F64) && is_float_carrier(&ZirType::F32));
    assert!(is_float_carrier(&u_if64) && is_float_carrier(&u_af32));
    assert!(!is_float_carrier(&u_ia) && !is_float_carrier(&ZirType::Int));
    assert_eq!(elem_kind_of_type(&ZirType::F64), SimdElemKind::F64);
    assert_eq!(elem_kind_of_type(&ZirType::F32), SimdElemKind::F32);
    assert_eq!(elem_kind_of_type(&u_if64), SimdElemKind::F64);
    assert_eq!(elem_kind_of_type(&u_af32), SimdElemKind::F32);
    assert_eq!(elem_kind_of_type(&u_ia), SimdElemKind::I64);
    assert_eq!(array_elem_type(&u_arr), Some(&ZirType::F64));
    assert_eq!(array_elem_type(&u_ia), None);
    let closed = int_interval_fact(1, Some(5));
    let open = int_interval_fact(5, Some(1));
    assert!(
        closed
            .domain
            .and_then(|d| d.interval)
            .is_some_and(|i| i.hi.is_some())
    );
    assert!(
        open.domain
            .and_then(|d| d.interval)
            .is_some_and(|i| i.hi.is_none())
    );
}

#[test]
fn signs_propagation_and_alias_forwarding_exhaustive() -> Res {
    let mut t = Tb::new();
    let ge1 = EF::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::at_least(Int::from(1)),
    ));
    let le5 = EF::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::at_most(Int::from(5)),
    ));
    let empty_d = EF::typed(ZirType::Int).with_domain(DomainSummary::default());
    let (root, pv) = t.entry("sg", &[ge1, le5, empty_d, f_arr_i(), f_bool()])?;
    let (_, lp0) = t.b.emit_load_param(root, 0, f_int(), t.sp)?;
    let (cn2, c0, c1) = (t.ci(root, -2)?, t.ci(root, 0)?, t.ci(root, 1)?);
    let (_, cb) = t.b.emit_const(root, ConstVal::Bool(true), f_bool(), t.sp)?;
    let len_v = t.pi(root, PrimOp::ArrayLen, &[pv[3]])?;
    let abs_v = t.pi(root, PrimOp::Abs, &[pv[1]])?;
    let pos_add = t.pi(root, PrimOp::Add, &[len_v, lp0])?;
    let nn_add = t.pi(root, PrimOp::Add, &[len_v, abs_v])?;
    let flt_add = t.pf(root, PrimOp::Add, &[c0, c1], EF::typed(ZirType::F64))?;

    let not_b = t.pb(root, PrimOp::Not, &[pv[4]])?;
    let eq_vv = t.pb(root, PrimOp::Eq, &[pv[1], pv[2]])?;
    let ge_rhs = t.pb(root, PrimOp::Ge, &[pv[2], c1])?;
    let eq_rhs = t.pb(root, PrimOp::Eq, &[pv[1], c0])?;
    let le_lhs = t.pb(root, PrimOp::Le, &[c1, pv[2]])?;
    let mut g_pos_params = Vec::new();
    for sel in [pv[4], cb, not_b, eq_vv, ge_rhs, eq_rhs, le_lhs] {
        let (bf, p_f) = t.reg(RegionKind::GammaBranch, &[f_int()])?;
        t.b.set_region_results(bf, &p_f)?;
        let (bt, p_t) = t.reg(RegionKind::GammaBranch, &[f_int()])?;
        t.b.set_region_results(bt, &p_t)?;
        g_pos_params.push((p_f[0], p_t[0]));
        let _ = t.gm(root, sel, &[pv[2]], &[bf, bt], &[f_int()])?;
    }

    let tf = [f_int(), f_int(), f_int(), f_int(), f_int()];
    let (tb, tp) = t.reg(RegionKind::ThetaBody, &tf)?;
    let step_lhs = t.pi(tb, PrimOp::Add, &[len_v, tp[1]])?;
    let step_sub = t.pi(tb, PrimOp::Sub, &[tp[3], c1])?;
    let step_neg = t.pi(tb, PrimOp::Add, &[tp[4], cn2])?;
    t.b.set_region_results(tb, &[cb, tp[0], step_lhs, tp[1], step_sub, step_neg])?;
    let th_o = t.th(root, tb, &[pv[0], c0, c0, c0, c0], &tf)?;
    t.b.set_region_results(root, &[pos_add, nn_add, flt_add, th_o[0]])?;
    let m = t.b.finish();
    validate_module(&m)?;

    let s = prove_value_signs(&m);
    assert!(!s.is_non_neg(ValueId(9999)) && !s.is_pos_ge_one(ValueId(9999)));
    assert!(s.is_pos_ge_one(pv[0]) && s.is_pos_ge_one(lp0) && s.is_pos_ge_one(pos_add));
    assert!(s.is_non_neg(len_v) && s.is_non_neg(abs_v) && s.is_non_neg(nn_add));
    assert!(!s.is_non_neg(flt_add) && !s.is_non_neg(cn2));
    assert!(!s.is_non_neg(g_pos_params[4].0) && s.is_pos_ge_one(g_pos_params[4].1));
    assert!(!s.is_non_neg(g_pos_params[6].0) && s.is_pos_ge_one(g_pos_params[6].1));
    assert!(s.is_pos_ge_one(tp[0]) && s.is_pos_ge_one(th_o[0]));
    assert!(s.is_non_neg(tp[1]) && !s.is_non_neg(tp[2]) && !s.is_non_neg(tp[3]));
    assert!(!s.is_non_neg(tp[4]));
    check_alias_propagation_all_kinds()?;
    Ok(())
}

fn check_alias_propagation_all_kinds() -> Res {
    let mut t = Tb::new();
    let af = EF::typed(ZirType::Atom(Some(t.i.intern("oob"))));
    let any_af = EF::typed(ZirType::Atom(None));
    let (root, pv) = t.entry("ap", &[f_arr_i(), f_int(), f_bool()])?;
    let (gf, gfp) = t.reg(RegionKind::GammaBranch, &[f_arr_i(), f_int()])?;
    t.b.set_region_results(gf, &[gfp[0]])?;
    let (gt, gtp) = t.reg(RegionKind::GammaBranch, &[f_arr_i(), f_int()])?;
    t.b.set_region_results(gt, &[gtp[0]])?;
    let (gnid, _) =
        t.b.emit_gamma(root, pv[2], &[pv[0], pv[1]], &[gf, gt], &[f_arr_i()], t.sp)?;

    let (eb, ebp) = t.reg(RegionKind::ElseBody, &[f_arr_i(), f_int()])?;
    t.b.set_region_results(eb, &[ebp[0]])?;
    let (eh, ehp) = t.reg(RegionKind::ElseHandler, &[af, f_arr_i(), f_int()])?;
    t.b.set_region_results(eh, &[ehp[1]])?;
    let (dh, dhp) = t.reg(RegionKind::ElseHandler, &[any_af, f_arr_i(), f_int()])?;
    t.b.set_region_results(dh, &[dhp[1]])?;
    let arms = [ElseArm {
        atom: t.i.intern("oob"),
        handler: eh,
    }];
    let (enid, _) = t.b.emit_else_handle(
        root,
        eb,
        &arms,
        Some(dh),
        &[pv[0], pv[1]],
        &[f_arr_i()],
        t.sp,
    )?;

    let (tb, tp) = t.reg(RegionKind::ThetaBody, &[f_arr_i(), f_int()])?;
    let c1 = t.ci(tb, 1)?;
    let nxt = t.pi(tb, PrimOp::Add, &[tp[1], c1])?;
    t.b.set_region_results(tb, &[pv[2], tp[0], nxt])?;
    let (tnid, to) =
        t.b.emit_theta(root, tb, &[pv[0], pv[1]], &[f_arr_i(), f_int()], t.sp)?;
    let (anid, _) =
        t.b.emit_prim(root, PrimOp::Add, &[pv[1], to[1]], f_int(), t.sp)?;
    t.b.set_region_results(root, &[to[0]])?;
    let m = t.b.finish();
    validate_module(&m)?;

    let (mut arr_s, mut iv_s) = (FastHashSet::default(), FastHashSet::default());
    arr_s.insert(pv[0]);
    iv_s.insert(pv[1]);
    for nid in [gnid, enid, tnid, anid] {
        let k = m.nodes.get(nid).map_or(NodeKind::Return, |n| n.kind);
        propagate_aliases(&m, nid, k, &mut arr_s, &mut iv_s);
    }
    for a in [gfp[0], gtp[0], ebp[0], ehp[1], dhp[1], tp[0]] {
        assert!(arr_s.contains(&a));
    }
    for i in [gfp[1], gtp[1], ebp[1], ehp[2], dhp[2]] {
        assert!(iv_s.contains(&i));
    }
    assert!(!iv_s.contains(&tp[1]));
    Ok(())
}

#[test]
fn util_purity_trap_slots_and_materialization_exhaustive() -> Res {
    let mut t = Tb::new();
    let (hfid, hr, hpv) =
        t.b.begin_function(t.i.intern("h"), &[ps(f_int())], false, t.sp)?;
    t.b.set_region_results(hr, &hpv)?;

    let (root, pv) = t.entry("ut", &[f_int(), f_arr_i(), f_bool()])?;
    let (r_app, _) = t.reg(RegionKind::GammaBranch, &[])?;
    let (_, ao) =
        t.b.emit_apply(r_app, ApplyTarget::Direct(hfid), &[pv[0]], &[f_int()], t.sp)?;
    t.b.set_region_results(r_app, &ao)?;

    let (lb, lbp) = t.reg(RegionKind::Lambda, &[f_int()])?;
    t.b.set_region_results(lb, &lbp)?;
    let (r_lam, _) = t.reg(RegionKind::GammaBranch, &[])?;
    let (_, lo) = t.b.emit_lambda(r_lam, lb, 1, 1, &[], f_int(), t.sp)?;
    t.b.set_region_results(r_lam, &[lo])?;

    let (r_imp, _) = t.reg(RegionKind::GammaBranch, &[])?;
    let mut imp_f = f_int();
    imp_f.purity = Purity::Impure;
    let io = t.pf(r_imp, PrimOp::Add, &[pv[0], pv[0]], imp_f)?;
    t.b.set_region_results(r_imp, &[io])?;

    let (r_atom, _) = t.reg(RegionKind::GammaBranch, &[])?;
    let ao_v = t.pf(
        r_atom,
        PrimOp::Add,
        &[pv[0], pv[0]],
        EF::typed(ZirType::Atom(None)),
    )?;
    t.b.set_region_results(r_atom, &[ao_v])?;

    let (r_uatom, _) = t.reg(RegionKind::GammaBranch, &[])?;
    let uf = EF::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(None)]));
    let uo_v = t.pf(r_uatom, PrimOp::Add, &[pv[0], pv[0]], uf)?;
    t.b.set_region_results(r_uatom, &[uo_v])?;

    let (r_pure, _) = t.reg(RegionKind::GammaBranch, &[])?;
    let po_v = t.pi(r_pure, PrimOp::Mul, &[pv[0], pv[0]])?;
    t.b.set_region_results(r_pure, &[po_v])?;
    t.b.set_region_results(root, &[pv[0]])?;
    let m = t.b.finish();

    assert!(!region_subtree_is_pure(&m, RegionId(9999)));
    assert!(!region_subtree_is_pure(&m, r_app));
    assert!(!region_subtree_is_pure(&m, r_lam));
    assert!(!region_subtree_is_pure(&m, r_imp));
    assert!(region_subtree_is_pure(&m, r_pure));
    assert!(region_subtree_may_trap(&m, r_atom));
    assert!(region_subtree_may_trap(&m, r_uatom));
    assert!(!region_subtree_may_trap(&m, r_pure));

    let mut kids = Vec::new();
    push_owned_child_regions(
        &m,
        NodeKind::Lambda {
            body: lb,
            param_count: 1,
            result_count: 1,
        },
        &mut kids,
    );
    assert_eq!(kids, vec![lb]);
    Ok(())
}

#[test]
fn util_sole_slot_materialization_and_acc_exhaustive() -> Res {
    let mut t = Tb::new();
    let (root, pv) = t.entry("ut2", &[f_int(), f_bool()])?;
    let c3 = t.ci(root, 3)?;
    let unused_a = t.ci(root, 8)?;
    let unused_b = t.ci(root, 9)?;
    let mul_x = t.pi(root, PrimOp::Mul, &[pv[0], c3])?;
    let diam = t.pi(root, PrimOp::Add, &[mul_x, mul_x])?;
    let ao_v = t.pf(
        root,
        PrimOp::Add,
        &[pv[0], pv[0]],
        EF::typed(ZirType::Atom(None)),
    )?;
    let (gb0, _) = t.reg(RegionKind::GammaBranch, &[])?;
    t.b.set_region_results(gb0, &[c3, diam])?;
    let (gb1, _) = t.reg(RegionKind::GammaBranch, &[])?;
    t.b.set_region_results(gb1, &[diam, c3])?;
    let (gnid, g_two) =
        t.b.emit_gamma(root, pv[1], &[], &[gb0, gb1], &[f_int(), f_int()], t.sp)?;
    let _ = t.pi(root, PrimOp::Neg, &[g_two[1]])?;
    let (gb2, _) = t.reg(RegionKind::GammaBranch, &[])?;
    t.b.set_region_results(gb2, &[c3, diam])?;
    let (gb3, _) = t.reg(RegionKind::GammaBranch, &[])?;
    t.b.set_region_results(gb3, &[diam, c3])?;
    let g_both = t.gm(root, pv[1], &[], &[gb2, gb3], &[f_int(), f_int()])?;
    let both_sum = t.pi(root, PrimOp::Add, &[g_both[0], g_both[1]])?;
    t.b.set_region_results(root, &[diam, both_sum])?;
    let mut m = t.b.finish();

    let idx = ModuleIndex::build(&m);
    assert_eq!(sole_used_slot(&idx, &[c3]), Some(0));
    assert_eq!(sole_used_slot(&idx, &g_two), Some(1));
    assert_eq!(sole_used_slot(&idx, &g_both), None);
    assert_eq!(sole_used_slot(&idx, &[unused_a, unused_b]), None);

    check_mat_and_acc_helpers(&mut m, root, gnid, (pv[0], diam, ao_v, &g_two))
}

fn check_mat_and_acc_helpers(
    m: &mut ZirModule,
    root: RegionId,
    gnid: NodeId,
    (p0, diam, ao_v, g_two): (ValueId, ValueId, ValueId, &[ValueId]),
) -> Res {
    let sub = collect_subtree_regions(m, root);
    let _ = collect_external_values(m, root);
    let (mut map, fwd) = (FastHashMap::default(), FastHashMap::default());
    map.insert(p0, p0);
    let sc = MatScope {
        ctx: (root, gnid, root),
        site_region: root,
        subtree: &sub,
        fwd_map: &fwd,
        map: &map,
    };
    assert!(can_materialize_outer(m, &sc, diam));
    assert!(!can_materialize_outer(m, &sc, ValueId(9999)));
    assert!(!can_materialize_outer(m, &sc, ao_v));
    assert!(!can_materialize_outer(m, &sc, g_two[0]));
    assert!(!can_materialize_outer(m, &sc, g_two[1]));

    let mut batch = RewriteBatch::new(m, usize::MAX);
    let mut memo = FastHashMap::default();
    let _ = materialize_outer_val(m, &mut batch, &sc, &mut memo, diam);
    assert_eq!(
        materialize_outer_val(m, &mut batch, &sc, &mut memo, ValueId(9999)),
        ValueId(9999)
    );
    let sp = zed_span::Span::synthetic();
    for ty in [
        ZirType::Union(vec![ZirType::Atom(None), ZirType::F64]),
        ZirType::Union(vec![ZirType::Atom(None), ZirType::F32]),
        ZirType::Int,
    ] {
        let _ = emit_zero_const(m, &mut batch, (root, None), &ty, sp);
    }

    let mut t = Tb::new();
    let (er, ep) = t.entry("ac", &[f_int(), f_bool()])?;
    let (tb, tp) = t.reg(RegionKind::ThetaBody, &[f_int(), f_int()])?;
    let c1 = t.ci(tb, 1)?;
    let mul_a = t.pi(tb, PrimOp::Mul, &[tp[0], c1])?;
    let dbl_a = t.pi(tb, PrimOp::Add, &[tp[0], tp[0]])?;
    let two_a = t.pi(tb, PrimOp::Add, &[tp[1], c1])?;
    let _ = t.pi(tb, PrimOp::Neg, &[tp[1]])?;
    let (g0, _) = t.reg(RegionKind::GammaBranch, &[])?;
    t.b.set_region_results(g0, &[c1])?;
    let (g1, _) = t.reg(RegionKind::GammaBranch, &[])?;
    t.b.set_region_results(g1, &[c1])?;
    let gm0 = t.gm(tb, ep[1], &[], &[g0, g1], &[f_int()])?[0];
    let leak_add = t.pi(tb, PrimOp::Add, &[tp[0], c1])?;
    t.b.set_region_results(tb, &[ep[1], leak_add, tp[0]])?;
    t.b.set_region_results(er, &[ep[0]])?;
    let m2 = t.b.finish();

    assert!(!is_additive_acc(&m2, tb, tp[0], tp[1]));
    assert!(!is_additive_acc(&m2, tb, tp[0], mul_a));
    assert!(!is_additive_acc(&m2, tb, tp[0], dbl_a));
    assert!(!is_additive_acc(&m2, tb, tp[1], two_a));
    assert!(!is_wrap_rem_slot(&m2, tb, tp[0], tp[1]));
    assert!(!is_wrap_rem_slot(&m2, tb, tp[0], mul_a));
    assert!(!is_wrap_rem_slot(&m2, tb, tp[0], gm0));
    assert_eq!(check_inner_reduction(&m2, tb, 99, false), None);
    assert_eq!(check_inner_reduction(&m2, tb, 0, false), None);
    Ok(())
}

#[test]
fn iv_mod_sr_external_pos_divisor_lhs_iv_and_refusals() -> Res {
    let mut bad = ZirModule::new();
    bad.entry = Some(FuncId(77));
    assert!(strength_reduce_unit_stride_mods(&mut bad).is_err());

    let mut t = Tb::new();
    let (root, pv) = t.entry("sr_ext", &[dom_iv(1, 32), dom_iv(0, 15), dom_iv(1, 29)])?;
    let z0 = t.ci(root, 0)?;
    let out = t.loop1(root, 0, pv[0], z0, f_int(), |t, b, iv, acc| {
        let lhs = t.pi(b, PrimOp::Add, &[iv, pv[1]])?;
        let rem = t.pi(b, PrimOp::Mod, &[lhs, pv[2]])?;
        t.pi(b, PrimOp::Add, &[acc, rem])
    })?;
    t.b.set_region_results(root, &[out])?;
    let mut m = t.b.finish();
    assert_eq!(strength_reduce_unit_stride_mods(&mut m)?, 1);
    assert_eq!(n_inner_mods(&m), 0);

    let mut tr = Tb::new();
    let dz = tr.i.intern("divByZero");
    let dz_f = EF::typed(ZirType::Atom(Some(dz)));
    let u_union = EF::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(dz))]));
    let (rr, rpv) = tr.entry(
        "sr_ref",
        &[dom_iv(1, 16), dom_iv(1, 9), f_int(), u_union, f_arr_i()],
    )?;
    let rz0 = tr.ci(rr, 0)?;
    let r1 = tr.loop1(rr, 0, rpv[0], rz0, f_int(), |t, b, iv, acc| {
        let m1 = t.pi(b, PrimOp::Mod, &[iv, rpv[3]])?;
        let c1 = t.ci(b, 1)?;
        let var_u = t.pf(b, PrimOp::Add, &[iv, c1], dom_iv(1, 100))?;
        let m2 = t.pi(b, PrimOp::Mod, &[iv, var_u])?;
        let c2 = t.ci(b, 2)?;
        let mul_iv = t.pi(b, PrimOp::Mul, &[iv, c2])?;
        let m3 = t.pi(b, PrimOp::Mod, &[mul_iv, rpv[1]])?;
        let alen = t.pi(b, PrimOp::ArrayLen, &[rpv[4]])?;
        let var_b = t.pi(b, PrimOp::Add, &[iv, alen])?;
        let m4 = t.pi(b, PrimOp::Mod, &[var_b, rpv[1]])?;
        let (eb, _) = t.reg(RegionKind::ElseBody, &[])?;
        let ec1 = t.ci(eb, 1)?;
        let eu = t.pf(eb, PrimOp::Add, &[ec1, ec1], dom_iv(2, 2))?;
        let em1 = t.pi(eb, PrimOp::Mod, &[iv, rpv[2]])?;
        let em2 = t.pi(eb, PrimOp::Mod, &[iv, eu])?;
        let es = t.pi(eb, PrimOp::Add, &[em1, em2])?;
        t.b.set_region_results(eb, &[es])?;
        let (eh, _) = t.reg(RegionKind::ElseHandler, std::slice::from_ref(&dz_f))?;
        let ez = t.ci(eh, 0)?;
        t.b.set_region_results(eh, &[ez])?;
        let m5 = t.eh1(b, eb, "divByZero", eh, &[], f_int())?;
        let s12 = t.pi(b, PrimOp::Add, &[m1, m2])?;
        let s34 = t.pi(b, PrimOp::Add, &[m3, m4])?;
        let s14 = t.pi(b, PrimOp::Add, &[s12, s34])?;
        let s15 = t.pi(b, PrimOp::Add, &[s14, m5])?;
        t.pi(b, PrimOp::Add, &[acc, s15])
    })?;

    let pf = [dom_iv(0, 32), f_int(), f_int()];
    let (ib, ip) = tr.reg(RegionKind::ThetaBody, &pf)?;
    let bad_lhs1 = tr.pi(ib, PrimOp::Mod, &[ip[2], rpv[1]])?;
    let bad_add = tr.pi(ib, PrimOp::Add, &[ip[0], ip[2]])?;
    let bad_lhs2 = tr.pi(ib, PrimOp::Mod, &[bad_add, rpv[1]])?;
    let bs = tr.pi(ib, PrimOp::Add, &[bad_lhs1, bad_lhs2])?;
    let bacc = tr.pi(ib, PrimOp::Add, &[ip[1], bs])?;
    tr.close_iv(ib, ip[0], 1, rpv[0], &[bacc, ip[2]])?;
    let r2 = tr.th(rr, ib, &[rz0, rz0, rpv[2]], &pf)?[1];
    let tot = tr.pi(rr, PrimOp::Add, &[r1, r2])?;
    tr.b.set_region_results(rr, &[tot])?;
    let mut mr = tr.b.finish();
    assert_eq!(strength_reduce_unit_stride_mods(&mut mr)?, 0);
    Ok(())
}
