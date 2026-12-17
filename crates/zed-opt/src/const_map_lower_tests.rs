//! Unit tests for `const_map_lower` covering constant folding, dynamic-key
//! `Gamma` lowering, 0-arg helper resolution, `Gamma`/`Theta` forwarding,
//! auto-total maps, empty maps, duplicate keys, and `@cryptosafe` guards.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, ZirModule, ZirType,
};

use crate::const_map_lower::{ConstMapLowerReport, lower_const_maps};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_str() -> EdgeFact {
    EdgeFact::typed(ZirType::Str)
}
fn f_unk() -> EdgeFact {
    EdgeFact::unknown()
}
fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}

fn count_kind(m: &ZirModule, pred: impl Fn(NodeKind) -> bool) -> usize {
    m.regions
        .iter_enumerated()
        .flat_map(|(_, r)| r.nodes.iter())
        .filter(|&&nid| m.nodes.get(nid).is_some_and(|n| pred(n.kind)))
        .count()
}

#[test]
fn const_key_map_get_contains_len_and_dup_keys_last_wins() -> Res {
    let mut interner = Interner::new();
    let sym_a = interner.intern("a");
    let sym_b = interner.intern("b");
    let sym_c = interner.intern("c");
    let nf = interner.intern("notFound");
    let f_union = EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(nf))]));

    let mut b = ModuleBuilder::new();
    let (f_main, body, _) = b.begin_function(interner.intern("main"), &[], true, sp())?;
    let ka1 = b
        .emit_const(
            body,
            ConstVal::Atom(sym_a),
            EdgeFact::typed(ZirType::Atom(Some(sym_a))),
            sp(),
        )?
        .1;
    let v1 = b
        .emit_const(body, ConstVal::Int(Int::from(10)), f_int(), sp())?
        .1;
    let kb = b
        .emit_const(
            body,
            ConstVal::Atom(sym_b),
            EdgeFact::typed(ZirType::Atom(Some(sym_b))),
            sp(),
        )?
        .1;
    let v2 = b
        .emit_const(body, ConstVal::Int(Int::from(20)), f_int(), sp())?
        .1;
    let ka2 = b
        .emit_const(
            body,
            ConstVal::Atom(sym_a),
            EdgeFact::typed(ZirType::Atom(Some(sym_a))),
            sp(),
        )?
        .1;
    let v3 = b
        .emit_const(body, ConstVal::Int(Int::from(99)), f_int(), sp())?
        .1;
    let map_ty = ZirType::Map(Box::new(ZirType::Atom(None)), Box::new(ZirType::Int));
    let m = b
        .emit_prim(
            body,
            PrimOp::MapMake,
            &[ka1, v1, kb, v2, ka2, v3],
            EdgeFact::typed(map_ty),
            sp(),
        )?
        .1;

    let q_a = b
        .emit_const(
            body,
            ConstVal::Atom(sym_a),
            EdgeFact::typed(ZirType::Atom(Some(sym_a))),
            sp(),
        )?
        .1;
    let q_c = b
        .emit_const(
            body,
            ConstVal::Atom(sym_c),
            EdgeFact::typed(ZirType::Atom(Some(sym_c))),
            sp(),
        )?
        .1;
    let g_hit = b
        .emit_prim(body, PrimOp::MapGet, &[m, q_a], f_union.clone(), sp())?
        .1;
    let g_miss = b
        .emit_prim(body, PrimOp::MapGet, &[m, q_c], f_union, sp())?
        .1;
    let c_hit = b
        .emit_prim(body, PrimOp::MapContains, &[m, q_a], f_bool(), sp())?
        .1;
    let c_miss = b
        .emit_prim(body, PrimOp::MapContains, &[m, q_c], f_bool(), sp())?
        .1;
    let len = b.emit_prim(body, PrimOp::MapLen, &[m], f_int(), sp())?.1;
    b.set_region_results(body, &[g_hit, g_miss, c_hit, c_miss, len])?;
    b.set_entry(f_main);
    let mut module = b.finish();

    let rep = lower_const_maps(&mut module, &interner)?;
    assert_eq!(
        rep,
        ConstMapLowerReport {
            const_ops_folded: 5,
            dynamic_ops_lowered: 0,
            dead_maps_eliminated: 1,
        }
    );
    assert!(rep.changed());
    assert_eq!(
        count_kind(&module, |k| k == NodeKind::Prim(PrimOp::MapMake)),
        0
    );
    assert_eq!(
        count_kind(&module, |k| k == NodeKind::Prim(PrimOp::MapGet)),
        0
    );
    assert_eq!(
        count_kind(&module, |k| k == NodeKind::Prim(PrimOp::MapContains)),
        0
    );
    assert_eq!(
        count_kind(&module, |k| k == NodeKind::Prim(PrimOp::MapLen)),
        0
    );

    let reg = module.regions.get(body).ok_or("missing body")?;
    let const_at = |idx: usize| -> Option<&ConstVal> {
        let vid = reg.results[idx];
        let zed_zir::ValueOrigin::NodeOutput { node, .. } = module.values.get(vid)?.origin else {
            return None;
        };
        let NodeKind::Const(cid) = module.nodes.get(node)?.kind else {
            return None;
        };
        module.consts.get(cid)
    };
    assert_eq!(const_at(0), Some(&ConstVal::Int(Int::from(99))));
    assert_eq!(const_at(1), Some(&ConstVal::Atom(nf)));
    assert_eq!(const_at(2), Some(&ConstVal::Bool(true)));
    assert_eq!(const_at(3), Some(&ConstVal::Bool(false)));
    assert_eq!(const_at(4), Some(&ConstVal::Int(Int::from(2))));
    Ok(())
}

#[test]
fn dynamic_key_atom_and_int_and_bool_and_str_lower_to_gamma_chains() -> Res {
    let mut interner = Interner::new();
    let _ = interner.intern("notFound");
    let sym_x = interner.intern("x");
    let sym_y = interner.intern("y");

    let mut b = ModuleBuilder::new();
    let (f_helper, hbody, _) = b.begin_function(interner.intern("MAP_H"), &[], false, sp())?;
    let kx = b
        .emit_const(
            hbody,
            ConstVal::Atom(sym_x),
            EdgeFact::typed(ZirType::Atom(Some(sym_x))),
            sp(),
        )?
        .1;
    let vx = b
        .emit_const(hbody, ConstVal::Int(Int::from(1)), f_int(), sp())?
        .1;
    let ky = b
        .emit_const(
            hbody,
            ConstVal::Atom(sym_y),
            EdgeFact::typed(ZirType::Atom(Some(sym_y))),
            sp(),
        )?
        .1;
    let vy = b
        .emit_const(hbody, ConstVal::Int(Int::from(2)), f_int(), sp())?
        .1;
    let map_ty = ZirType::Map(Box::new(ZirType::Atom(None)), Box::new(ZirType::Int));
    let hm = b
        .emit_prim(
            hbody,
            PrimOp::MapMake,
            &[kx, vx, ky, vy],
            EdgeFact::typed(map_ty.clone()),
            sp(),
        )?
        .1;
    b.set_region_results(hbody, &[hm])?;

    let (f_main, body, params) = b.begin_function(
        interner.intern("main"),
        &[
            p(EdgeFact::typed(ZirType::Atom(None))),
            p(f_int()),
            p(f_bool()),
            p(f_str()),
        ],
        true,
        sp(),
    )?;
    let [p_atom, p_int, p_bool, p_str] = [params[0], params[1], params[2], params[3]];
    let m_atom = b
        .emit_apply(
            body,
            ApplyTarget::Direct(f_helper),
            &[],
            &[EdgeFact::typed(map_ty)],
            sp(),
        )?
        .1[0];
    let g_total = b
        .emit_prim(body, PrimOp::MapGet, &[m_atom, p_atom], f_int(), sp())?
        .1;
    let g_opt = b
        .emit_prim(body, PrimOp::MapGet, &[m_atom, p_atom], f_unk(), sp())?
        .1;
    let c_atom = b
        .emit_prim(body, PrimOp::MapContains, &[m_atom, p_atom], f_bool(), sp())?
        .1;

    let i1 = b
        .emit_const(body, ConstVal::Int(Int::from(10)), f_int(), sp())?
        .1;
    let i2 = b
        .emit_const(body, ConstVal::Int(Int::from(20)), f_int(), sp())?
        .1;
    let iv1 = b
        .emit_const(body, ConstVal::Int(Int::from(100)), f_int(), sp())?
        .1;
    let iv2 = b
        .emit_const(body, ConstVal::Int(Int::from(200)), f_int(), sp())?
        .1;
    let m_int = b
        .emit_prim(body, PrimOp::MapMake, &[i1, iv1, i2, iv2], f_unk(), sp())?
        .1;
    let g_int = b
        .emit_prim(body, PrimOp::MapGet, &[m_int, p_int], f_unk(), sp())?
        .1;

    let b1 = b.emit_const(body, ConstVal::Bool(true), f_bool(), sp())?.1;
    let bv1 = b
        .emit_const(body, ConstVal::Int(Int::from(7)), f_int(), sp())?
        .1;
    let m_bool = b
        .emit_prim(body, PrimOp::MapMake, &[b1, bv1], f_unk(), sp())?
        .1;
    let g_bool = b
        .emit_prim(body, PrimOp::MapGet, &[m_bool, p_bool], f_unk(), sp())?
        .1;

    let s1 = b
        .emit_const(body, ConstVal::Str("hi".into()), f_str(), sp())?
        .1;
    let sv1 = b
        .emit_const(body, ConstVal::Int(Int::from(42)), f_int(), sp())?
        .1;
    let m_str = b
        .emit_prim(body, PrimOp::MapMake, &[s1, sv1], f_unk(), sp())?
        .1;
    let g_str = b
        .emit_prim(body, PrimOp::MapGet, &[m_str, p_str], f_unk(), sp())?
        .1;

    b.set_region_results(body, &[g_total, g_opt, c_atom, g_int, g_bool, g_str])?;
    b.set_entry(f_main);
    let mut module = b.finish();

    let rep = lower_const_maps(&mut module, &interner)?;
    assert_eq!(rep.dynamic_ops_lowered, 6);
    assert_eq!(rep.dead_maps_eliminated, 4);
    assert_eq!(
        count_kind(&module, |k| k == NodeKind::Prim(PrimOp::MapGet)),
        0
    );
    assert_eq!(
        count_kind(&module, |k| k == NodeKind::Prim(PrimOp::MapContains)),
        0
    );
    assert!(count_kind(&module, |k| matches!(k, NodeKind::Prim(PrimOp::AtomIs(_)))) >= 4);
    assert!(count_kind(&module, |k| k == NodeKind::Prim(PrimOp::Eq)) >= 4);
    assert!(count_kind(&module, |k| matches!(k, NodeKind::Gamma { .. })) >= 6);
    Ok(())
}

mod o3_rec_fuse_analyze_rec_tests {
    use std::error::Error;
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType};
    type Res = Result<(), Box<dyn Error>>;
    fn sp() -> Span {
        Span::synthetic()
    }
    #[test]
    fn o3_cov_rec_fuse_analyze_rec_bailouts() -> Res {
        use crate::rec_fuse::analyze::AnalyzeIdx;
        use crate::rec_fuse::analyze_rec::{detect_fold_consumer, detect_trmc_list};
        let mut interner = Interner::new();
        let (nil_a, nil_b) = (interner.intern("nil"), interner.intern("other"));
        let mut b = ModuleBuilder::new();
        let fu = EdgeFact::unknown();
        let fb = EdgeFact::typed(ZirType::Bool);
        let fi = EdgeFact::typed(ZirType::Int);
        // Function whose Gamma checks `#other` while base branch returns `#nil` -> hits nil_tag mismatch!
        let (fid, rid, pv) = b.begin_function(
            interner.intern("mis_nil"),
            &[ParamSpec::new(fu.clone())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, c_oth) = b.emit_const(rid, ConstVal::Atom(nil_b), fu.clone(), sp())?;
        let (_, is_oth) = b.emit_prim(rid, PrimOp::Eq, &[pv[0], c_oth], fb, sp())?;
        let (br_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, hd) = b.emit_prim(br_rec, PrimOp::TupleGet(0), &[pv[0]], fi, sp())?;
        let (_, tl) = b.emit_prim(br_rec, PrimOp::TupleGet(1), &[pv[0]], fu.clone(), sp())?;
        let (_, rc) = b.emit_apply(
            br_rec,
            zed_zir::ApplyTarget::Direct(fid),
            &[tl],
            std::slice::from_ref(&fu),
            sp(),
        )?;
        let (_, cons) = b.emit_prim(br_rec, PrimOp::TupleMake, &[hd, rc[0]], fu.clone(), sp())?;
        b.set_region_results(br_rec, &[cons])?;
        let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c_nil) = b.emit_const(br_base, ConstVal::Atom(nil_a), fu.clone(), sp())?;
        b.set_region_results(br_base, &[c_nil])?;
        let (_, go) = b.emit_gamma(rid, is_oth, &[], &[br_rec, br_base], &[fu], sp())?;
        b.set_region_results(rid, &[go[0]])?;
        let m = b.finish();
        let idx = AnalyzeIdx::build(&m)?;
        assert!(detect_trmc_list(&m, &idx, fid).is_none());
        assert!(detect_fold_consumer(&m, &idx, fid).is_none());
        Ok(())
    }

    #[test]
    fn o3_cov_rec_fuse_analyze_rec_unforwarded_gammas() -> Res {
        use crate::rec_fuse::analyze::AnalyzeIdx;
        use crate::rec_fuse::analyze_rec::{
            detect_fold_consumer, detect_trmc_list, detect_trmc_stage2,
        };
        let mut interner = Interner::new();
        let nil_sym = interner.intern("nil");
        let mut b = ModuleBuilder::new();
        let fu = EdgeFact::unknown();
        let fb = EdgeFact::typed(ZirType::Bool);
        let fi = EdgeFact::typed(ZirType::Int);
        // 1. Unforwarded-Gamma TRMC stage2 fn: map_list(xs) = if xs == #nil { #nil } else { (hd(xs) + 1, map_list(tl(xs))) }
        let (f_map, r_map, p_map) = b.begin_function(
            interner.intern("map_u"),
            &[ParamSpec::new(fu.clone())],
            true,
            sp(),
        )?;
        let (_, c_nil) = b.emit_const(r_map, ConstVal::Atom(nil_sym), fu.clone(), sp())?;
        let (_, is_nil) = b.emit_prim(r_map, PrimOp::Eq, &[p_map[0], c_nil], fb.clone(), sp())?;
        let (mb_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, hd) = b.emit_prim(mb_rec, PrimOp::TupleGet(0), &[p_map[0]], fi.clone(), sp())?;
        let (_, tl) = b.emit_prim(mb_rec, PrimOp::TupleGet(1), &[p_map[0]], fu.clone(), sp())?;
        let (_, one) = b.emit_const(mb_rec, ConstVal::Int(Int::from(1)), fi.clone(), sp())?;
        let (_, hd1) = b.emit_prim(mb_rec, PrimOp::Add, &[hd, one], fi.clone(), sp())?;
        let (_, rec_c) = b.emit_apply(
            mb_rec,
            zed_zir::ApplyTarget::Direct(f_map),
            &[tl],
            std::slice::from_ref(&fu),
            sp(),
        )?;
        let (_, cons) = b.emit_prim(
            mb_rec,
            PrimOp::TupleMake,
            &[hd1, rec_c[0]],
            fu.clone(),
            sp(),
        )?;
        b.set_region_results(mb_rec, &[cons])?;
        let (mb_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, b_nil) = b.emit_const(mb_base, ConstVal::Atom(nil_sym), fu.clone(), sp())?;
        b.set_region_results(mb_base, &[b_nil])?;
        let (_, mg_out) = b.emit_gamma(
            r_map,
            is_nil,
            &[],
            &[mb_rec, mb_base],
            std::slice::from_ref(&fu),
            sp(),
        )?;
        b.set_region_results(r_map, &[mg_out[0]])?;

        // 2. Unforwarded-Gamma fold consumer: sum_u(xs, acc) = if xs == #nil { acc } else { sum_u(tl(xs), acc + hd(xs)) }
        let (f_sum, r_sum, p_sum) = b.begin_function(
            interner.intern("sum_u"),
            &[ParamSpec::new(fu.clone()), ParamSpec::new(fi.clone())],
            true,
            sp(),
        )?;
        b.set_entry(f_sum);
        let (_, s_nil) = b.emit_const(r_sum, ConstVal::Atom(nil_sym), fu.clone(), sp())?;
        let (_, s_eq) = b.emit_prim(r_sum, PrimOp::Eq, &[p_sum[0], s_nil], fb, sp())?;
        let (sb_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, s_hd) = b.emit_prim(sb_rec, PrimOp::TupleGet(0), &[p_sum[0]], fi.clone(), sp())?;
        let (_, s_tl) = b.emit_prim(sb_rec, PrimOp::TupleGet(1), &[p_sum[0]], fu, sp())?;
        let (_, s_add) = b.emit_prim(sb_rec, PrimOp::Add, &[p_sum[1], s_hd], fi.clone(), sp())?;
        let (_, s_call) = b.emit_apply(
            sb_rec,
            zed_zir::ApplyTarget::Direct(f_sum),
            &[s_tl, s_add],
            std::slice::from_ref(&fi),
            sp(),
        )?;
        b.set_region_results(sb_rec, &[s_call[0]])?;
        let (sb_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(sb_base, &[p_sum[1]])?;
        let (_, sg_out) = b.emit_gamma(r_sum, s_eq, &[], &[sb_rec, sb_base], &[fi], sp())?;
        b.set_region_results(r_sum, &[sg_out[0]])?;

        let m = b.finish();
        let idx = AnalyzeIdx::build(&m)?;
        let trmc = detect_trmc_list(&m, &idx, f_map).expect("trmc_u");
        assert!(detect_trmc_stage2(&m, &idx, trmc).is_some());
        assert!(detect_fold_consumer(&m, &idx, f_sum).is_some());
        Ok(())
    }
}

#[test]
fn fold_plan_lower_three_slot_theta_skips_rewrite() -> Res {
    use crate::fold_plan::Determinism;
    use crate::fold_plan_lower::apply_fold_plans;
    use zed_intern::SymId;
    use zed_zir::RegionKind;
    let (fi, fb) = (f_int(), EdgeFact::typed(ZirType::Bool));
    let ps = |i| ParamSpec {
        name: Some(SymId(i)),
        fact: fi.clone(),
    };
    let mut b = ModuleBuilder::new();
    let (root, pv) = b.create_region(RegionKind::Function, &[ps(1), ps(2), ps(3)])?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ps(4), ps(5), ps(6)])?;
    let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), fi.clone(), sp())?;
    let (_, c10) = b.emit_const(tb, ConstVal::Int(Int::from(10)), fi.clone(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], fi.clone(), sp())?;
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], tp[2]], fi.clone(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, c10], fb, sp())?;
    b.set_region_results(tb, &[cont, ni, na, tp[2]])?;
    let (_, tout) = b.emit_theta(
        root,
        tb,
        &[pv[0], pv[1], pv[2]],
        &[fi.clone(), fi.clone(), fi],
        sp(),
    )?;
    b.set_region_results(root, &[tout[1]])?;
    b.add_function(SymId(10), root, true, sp())?;
    let mut m = b.finish();
    assert_eq!(
        apply_fold_plans(&mut m, Determinism::BitIdentical)?.rewritten_thetas,
        0
    );
    Ok(())
}
