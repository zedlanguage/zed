//! Targeted edge-case tests for DNF algebra, arrow disjunctions, overloaded
//! arrows, collections/morphisms, tuples, subtyping APIs, and canonical printing.

use zed_domains::Interval;
use zed_intern::Interner;
use zed_num::Int;
use zed_types::dnf::{Dnf, normalize_dnf};
use zed_types::dnf_atom::{AtomSet, PayloadExpr};
use zed_types::dnf_compound::{CompoundClause, CompoundDnf};
use zed_types::empty::EmptyEngine;
use zed_types::{
    Carrier, CarrierMask, SubtypeChecker, TypeArena, TypeId, TypeRefusalKind, build_ty_doc,
    format_type, is_disjoint,
};

#[test]
fn dnf_boolean_algebra_payload_exprs_and_compound_cross_products() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let e = interner.intern("e");
    let f = interner.intern("f");

    assert_eq!(PayloadExpr::Empty.complement(), PayloadExpr::Any);
    assert_eq!(
        PayloadExpr::Pos(arena.int_ty).complement().complement(),
        PayloadExpr::Pos(arena.int_ty)
    );
    let p_int = PayloadExpr::Pos(arena.int_ty);
    let p_bool = PayloadExpr::Pos(arena.bool_ty);
    let p_str = PayloadExpr::Pos(arena.str_ty);
    assert_eq!(PayloadExpr::Any.union(p_int.clone()), PayloadExpr::Any);
    assert_eq!(PayloadExpr::Empty.union(p_int.clone()), p_int);
    assert_eq!(p_int.clone().union(p_int.clone()), p_int);
    let or1 = p_int.clone().union(p_bool.clone());
    let or2 = or1.clone().union(p_str.clone());
    let _ = p_str.clone().union(or1.clone());
    let _ = or1.union(or2);
    let and1 = p_int.clone().inter(p_bool.clone());
    let _ = and1.clone().inter(and1.clone());
    let _ = p_str.inter(and1);
    assert_eq!(p_int.clone().inter(p_int.clone()), p_int);

    assert!(AtomSet::empty().is_syntactically_empty());
    let d1 = normalize_dnf(&arena, arena.f16_ty).unwrap();
    let d2 = normalize_dnf(&arena, arena.bf16_ty).unwrap();
    let d3 = normalize_dnf(&arena, arena.f32_ty).unwrap();
    let merged = d1.union(d2).union(d3);
    assert!(merged.active_carriers().contains(Carrier::F16));
    assert!(merged.active_carriers().contains(Carrier::Bf16));
    assert!(merged.active_carriers().contains(Carrier::F32));
    assert_eq!(
        normalize_dnf(&arena, arena.never)
            .unwrap()
            .active_carriers(),
        CarrierMask::EMPTY
    );
    assert_eq!(
        normalize_dnf(&arena, TypeId(u32::MAX))
            .unwrap()
            .active_carriers(),
        CarrierMask::EMPTY
    );
    assert!(
        zed_types::dnf::normalize_conj_diff_dnf(&arena, &[], &[arena.int_ty])
            .unwrap()
            .active_carriers()
            .contains(Carrier::Bool)
    );

    let ep_int = arena.atom_payload(e, arena.int_ty);
    let ep_bool = arena.atom_payload(e, arena.bool_ty);
    let u_ib = arena.union([arena.int_ty, arena.bool_ty]);
    let ep_both = arena.atom_payload(e, u_ib);
    let ep_any = arena.atom_any_payload(e);
    let fp_int = arena.atom_payload(f, arena.int_ty);
    let u_ep = arena.union([ep_int, ep_bool]);
    assert!(arena.try_is_equiv(u_ep, ep_both).unwrap());
    let not_ep_int = arena.neg(ep_int);
    let not_fp_int = arena.neg(fp_int);
    let i_ep = arena.inter([not_ep_int, ep_any]);
    assert!(arena.try_is_subtype(i_ep, not_ep_int).unwrap());
    let i_two_neg = arena.inter([not_ep_int, not_fp_int]);
    assert!(!arena.try_is_empty(i_two_neg).unwrap());

    assert!(CompoundDnf::Empty.is_empty());
    let t1 = arena.tuple([arena.int_ty, arena.bool_true]);
    let t2 = arena.tuple([arena.int_ty, arena.bool_false]);
    let t3 = arena.tuple([arena.bool_ty, arena.bool_true]);
    let t4 = arena.tuple([arena.bool_ty, arena.bool_false]);
    let u_a = arena.union([t1, t2]);
    let u_b = arena.union([t3, t4]);
    let cross = arena.inter([u_a, u_b]);
    let err = arena.try_is_empty(cross).unwrap_err();
    assert_eq!(err.kind, TypeRefusalKind::CompoundDnfCrossProduct);

    let dist = arena.inter([u_a, t1]);
    assert!(!arena.try_is_empty(dist).unwrap());
    // Put `u_a` BEFORE a newly created tuple so `(false, true)` arm of `intersect_clause_pair` runs!
    let t_late = arena.tuple([arena.int_ty, arena.bool_ty]);
    let dist_rev = arena.inter([u_a, t_late]);
    assert!(!arena.try_is_empty(dist_rev).unwrap());
    // Disjoint-clause union where both sides have multi-element `pos_conj` (`(f1 & f2) | (f3 & f4)`).
    let f1 = arena.func([arena.int_ty], arena.int_ty);
    let f2 = arena.func([arena.bool_ty], arena.bool_ty);
    let f3 = arena.func([arena.str_ty], arena.str_ty);
    let f4 = arena.func([arena.bytes_ty], arena.bytes_ty);
    let f12 = arena.inter([f1, f2]);
    let f34 = arena.inter([f3, f4]);
    let u_conj = arena.union([f12, f34]);
    assert!(!arena.try_is_empty(u_conj).unwrap());
    let neg_conj = arena.neg(f12);
    assert!(!arena.try_is_empty(neg_conj).unwrap());
    let arr_bool = arena.array(arena.bool_ty);
    let arr_int_tmp = arena.array(arena.int_ty);
    let neg_arr1 = arena.neg(arr_int_tmp);
    let neg_arr2 = arena.neg(arr_bool);
    let u_neg_arr = arena.union([neg_arr1, neg_arr2]);
    assert!(!arena.try_is_empty(u_neg_arr).unwrap());
    let not_u_a = arena.neg(u_a);
    let double_neg_u_a = arena.diff(arena.any, not_u_a);
    assert!(arena.try_is_equiv(double_neg_u_a, u_a).unwrap());
    let disj_minus = arena.diff(u_a, t3);
    let neg_disj_minus = arena.neg(disj_minus);
    assert!(!arena.try_is_empty(neg_disj_minus).unwrap());
    let neg_t3 = arena.neg(t3);
    let disj_and_neg = arena.inter([u_a, neg_t3]);
    assert!(!arena.try_is_empty(disj_and_neg).unwrap());

    let arr_any = arena.array(arena.any);
    let set_any = arena.set(arena.any);
    let map_any = arena.morphism(arena.any, arena.any, true);
    let not_arr_any = arena.neg(arr_any);
    let not_set_any = arena.neg(set_any);
    let not_map_any = arena.neg(map_any);
    let arr_int = arena.array(arena.int_ty);
    let set_int = arena.set(arena.int_ty);
    let map_int = arena.morphism(arena.int_ty, arena.bool_ty, true);
    let c_arr = arena.inter([not_arr_any, arr_int]);
    let c_set = arena.inter([not_set_any, set_int]);
    let c_map = arena.inter([not_map_any, map_int]);
    assert!(arena.try_is_empty(c_arr).unwrap());
    assert!(arena.try_is_empty(c_set).unwrap());
    assert!(arena.try_is_empty(c_map).unwrap());
    let neg_t1 = arena.neg(t1);
    let neg_f1 = arena.neg(f1);
    let neg_ai = arena.neg(arr_int);
    let neg_si = arena.neg(set_int);
    let neg_mi = arena.neg(map_int);
    assert!(!arena.try_is_empty(neg_t1).unwrap());
    assert!(!arena.try_is_empty(neg_f1).unwrap());
    assert!(!arena.try_is_empty(neg_ai).unwrap());
    assert!(!arena.try_is_empty(neg_si).unwrap());
    assert!(!arena.try_is_empty(neg_mi).unwrap());
}

#[test]
fn arrow_disjunctions_overloads_collections_tuples_and_subtype_apis() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let r0_5 = arena.int_interval(Interval::from_i64(0, 5));
    let r0_10 = arena.int_interval(Interval::from_i64(0, 10));
    let r6_10 = arena.int_interval(Interval::from_i64(6, 10));

    let f_int_narrow = arena.func([arena.int_ty], r0_5);
    let f_int_wide = arena.func([arena.int_ty], r0_10);
    let f_int_other = arena.func([arena.int_ty], r6_10);
    let f_sub_dom = arena.func([r0_5], r0_10);
    let f_bool = arena.func([arena.bool_ty], arena.bool_ty);
    let f_empty = arena.func([arena.str_ty], arena.never);

    let sub_u = arena.union([f_int_narrow, f_bool, f_empty]);
    let sup_u = arena.union([f_int_other, f_int_wide, f_bool]);
    assert!(arena.try_is_subtype(sub_u, sup_u).unwrap());
    // Self-empty single arrow with empty neg list (`is_empty(str -> never)`).
    assert!(arena.try_is_empty(f_empty).unwrap());
    let mp1 = arena.morphism(r0_5, arena.bool_true, true);
    let mp2 = arena.morphism(r6_10, arena.bool_false, true);
    let mp_all = arena.morphism(r0_10, arena.bool_ty, true);
    let map_u_same = arena.union([mp1, mp2]);
    let map_sup_same = arena.union([mp1, mp_all]);
    assert!(arena.try_is_subtype(map_u_same, map_sup_same).unwrap());
    let u_nb = arena.union([f_int_narrow, f_bool]);
    let u_wb = arena.union([f_int_wide, f_bool]);
    let sup_fallback = arena.union([f_sub_dom, f_bool]);
    assert!(arena.try_is_subtype(u_nb, sup_fallback).unwrap());
    assert!(!arena.try_is_subtype(u_wb, u_nb).unwrap());
    assert!(!arena.try_is_empty(u_nb).unwrap());

    let f_a = arena.func([r0_5], arena.bool_ty);
    let f_b = arena.func([r6_10], arena.bool_ty);
    let f_c = arena.func([arena.bool_ty], arena.bool_ty);
    let f_3way = arena.inter([f_a, f_b, f_c]);
    let all_dom = arena.union([r0_10, arena.bool_ty]);
    let f_target_false = arena.func([all_dom], arena.bool_true);
    assert!(!arena.try_is_subtype(f_3way, f_target_false).unwrap());
    let f_never_dom = arena.func([arena.never], arena.bool_true);
    assert!(!arena.try_is_subtype(f_3way, f_never_dom).unwrap());
    let f_single_active = arena.func([r0_5], arena.bool_true);
    assert!(!arena.try_is_subtype(f_3way, f_single_active).unwrap());

    let arr_1 = arena.array(r0_5);
    let arr_2 = arena.array(r6_10);
    let arr_all = arena.array(r0_10);
    let u_arr12 = arena.union([arr_1, arr_2]);
    let u_arr1a = arena.union([arr_1, arr_all]);
    assert!(arena.try_is_subtype(u_arr12, arr_all).unwrap());
    assert!(arena.try_is_subtype(u_arr12, u_arr1a).unwrap());
    let set_1 = arena.set(r0_5);
    let set_2 = arena.set(r6_10);
    let set_all = arena.set(r0_10);
    let u_set12 = arena.union([set_1, set_2]);
    assert!(arena.try_is_subtype(u_set12, set_all).unwrap());
    let map_1 = arena.morphism(r0_5, arena.bool_true, true);
    let map_2 = arena.morphism(r6_10, arena.bool_false, true);
    let map_all = arena.morphism(r0_10, arena.bool_ty, true);
    let u_map12 = arena.union([map_1, map_2]);
    assert!(arena.try_is_subtype(u_map12, map_all).unwrap());
    let map_tot = arena.morphism(r0_5, arena.bool_true, false);
    assert!(arena.try_is_subtype(map_tot, map_1).unwrap());
    assert!(!arena.try_is_subtype(map_1, map_tot).unwrap());
    let map_tot_sub = arena.morphism(r0_10, arena.bool_true, false);
    let map_tot_wide = arena.morphism(r0_10, arena.bool_ty, false);
    assert!(arena.try_is_subtype(map_tot_sub, map_tot_wide).unwrap());

    let t_a = arena.tuple([r0_5, arena.bool_true]);
    let t_b = arena.tuple([r6_10, arena.bool_false]);
    let t_wide = arena.tuple([r0_10, arena.bool_ty]);
    let t_disj = arena.tuple([arena.str_ty, arena.bool_ty]);
    let u_tab = arena.union([t_a, t_b]);
    let u_tdb = arena.union([t_disj, t_b]);
    assert!(arena.try_is_subtype(u_tab, t_wide).unwrap());
    assert!(!arena.try_is_subtype(t_a, u_tdb).unwrap());

    let mut checker = SubtypeChecker::new(&arena);
    assert!(checker.is_empty(arena.never).unwrap());
    assert!(!checker.is_empty(arena.int_ty).unwrap());
    assert!(arena.try_is_disjoint(arena.never, arena.int_ty).unwrap());
    assert!(is_disjoint(&arena, arena.int_ty, arena.bool_ty).unwrap());
    let tag = interner.intern("err");
    let bare = arena.atom(tag);
    let pay = arena.atom_payload(tag, arena.int_ty);
    assert!(!arena.try_is_subtype(pay, bare).unwrap());
    assert!(!arena.try_is_subtype(bare, pay).unwrap());
}

#[test]
fn canonical_printing_covers_every_rank_and_invalid_type_id() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let tag = interner.intern("err");

    assert_eq!(
        format_type(&arena, &interner, TypeId(u32::MAX)),
        "<invalid-type>"
    );
    assert_eq!(
        build_ty_doc(&arena, &interner, TypeId(u32::MAX)).render(),
        "<invalid-type>"
    );

    let i0 = arena.int_singleton(Int::from(0i64));
    let i1 = arena.int_singleton(Int::from(1i64));
    let i2 = arena.int_singleton(Int::from(2i64));
    let i99 = arena.int_singleton(Int::from(99i64));
    let neg_i = arena.neg(arena.int_ty);
    let neg_b = arena.neg(arena.bool_ty);
    let parts = vec![
        arena.unit,
        arena.bool_true,
        arena.bool_false,
        i1,
        i2,
        arena.rat_ty,
        arena.f16_ty,
        arena.bf16_ty,
        arena.f32_ty,
        arena.f64_ty,
        arena.str_ty,
        arena.bytes_ty,
        arena.tuple([arena.int_ty, arena.bool_ty]),
        arena.array(arena.int_ty),
        arena.set(arena.int_ty),
        arena.morphism(arena.int_ty, arena.bool_ty, false),
        arena.morphism(arena.int_ty, arena.bool_ty, true),
        arena.func([arena.int_ty], arena.bool_ty),
        arena.inter([neg_i, neg_b]),
        arena.diff(arena.int_ty, i0),
        arena.neg(i99),
        arena.atom(tag),
        arena.atom_payload(tag, arena.bool_ty),
        arena.atom_payload(tag, arena.int_ty),
    ];
    let big_u = arena.union(parts);
    let rendered = arena.format_type(big_u, &interner);
    let doc = arena.ty_doc(big_u, &interner);
    assert_eq!(doc.render(), rendered);
    assert_eq!(doc.rendered_len(), rendered.len());
    for expected in [
        "()",
        "rat",
        "f16",
        "bf16",
        "f32",
        "f64",
        "Bytes",
        "Set(int)",
        "#err",
        "#err(bool)",
        "#err(int)",
    ] {
        assert!(
            rendered.contains(expected),
            "missing {expected} in {rendered}"
        );
    }
    let with_any_atom = arena.union([arena.unit, arena.any_atom]);
    assert_eq!(arena.format_type(with_any_atom, &interner), "() | #_");
}

#[test]
fn universe_minus_and_error_propagation_paths_hold() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let arr_any = arena.array(arena.any);
    let arr_int = arena.array(arena.int_ty);
    let arr_bool = arena.array(arena.bool_ty);
    let set_any = arena.set(arena.any);
    let set_int = arena.set(arena.int_ty);
    let set_bool = arena.set(arena.bool_ty);
    let map_any = arena.morphism(arena.any, arena.any, true);
    let map_tot = arena.morphism(arena.any, arena.any, false);
    let map_ib = arena.morphism(arena.int_ty, arena.bool_ty, true);
    let map_bi = arena.morphism(arena.bool_ty, arena.int_ty, true);
    let tup = arena.tuple([arena.int_ty, arena.bool_ty]);
    let func = arena.func([arena.int_ty], arena.int_ty);

    // UniverseMinus checks for all 5 compound carriers via `EmptyEngine::is_dnf_empty`.
    let check_dnf = |f: fn(&mut Dnf, Vec<TypeId>), neg: Vec<TypeId>| {
        let mut d = Dnf::empty();
        f(&mut d, neg);
        EmptyEngine::new(&arena).is_dnf_empty(d)
    };
    assert_eq!(
        check_dnf(
            |d, n| d.arrays = CompoundDnf::UniverseMinus(n),
            vec![arr_any]
        ),
        Ok(true)
    );
    assert_eq!(
        check_dnf(
            |d, n| d.arrays = CompoundDnf::UniverseMinus(n),
            vec![arr_int]
        ),
        Ok(false)
    );
    assert_eq!(
        check_dnf(|d, n| d.sets = CompoundDnf::UniverseMinus(n), vec![set_any]),
        Ok(true)
    );
    assert_eq!(
        check_dnf(|d, n| d.sets = CompoundDnf::UniverseMinus(n), vec![set_int]),
        Ok(false)
    );
    assert_eq!(
        check_dnf(|d, n| d.maps = CompoundDnf::UniverseMinus(n), vec![map_any]),
        Ok(true)
    );
    assert_eq!(
        check_dnf(|d, n| d.maps = CompoundDnf::UniverseMinus(n), vec![map_tot]),
        Ok(false)
    );
    assert_eq!(
        check_dnf(|d, n| d.tuples = CompoundDnf::UniverseMinus(n), vec![tup]),
        Ok(false)
    );
    assert_eq!(
        check_dnf(|d, n| d.fns = CompoundDnf::UniverseMinus(n), vec![func]),
        Ok(false)
    );

    let mut d_fn_empty_pos = Dnf::empty();
    d_fn_empty_pos.fns = CompoundDnf::Clauses(vec![CompoundClause {
        pos_conj: Vec::new(),
        pos_disj: Vec::new(),
        neg: vec![func],
    }]);
    assert_eq!(
        EmptyEngine::new(&arena).is_dnf_empty(d_fn_empty_pos),
        Ok(false)
    );

    // Direct CompoundDnf::UniverseMinus(len > 1).neg() and empty-conj distribute_conj_over_disj.
    let um = CompoundDnf::UniverseMinus(vec![arr_int, arr_bool]);
    assert!(um.neg(Carrier::Array).is_ok());
    let c_disj = CompoundDnf::Clauses(vec![CompoundClause {
        pos_conj: Vec::new(),
        pos_disj: vec![arr_int, arr_bool],
        neg: Vec::new(),
    }]);
    let c_neg = CompoundDnf::Clauses(vec![CompoundClause {
        pos_conj: Vec::new(),
        pos_disj: Vec::new(),
        neg: vec![arr_any],
    }]);
    assert!(c_disj.inter(c_neg, Carrier::Array).is_ok());

    // Partial/total map intersection checks & ConjDiff direct match.
    let pm2 = arena.morphism(arena.int_ty, arena.bool_true, true);
    let tm = arena.morphism(arena.int_ty, arena.bool_ty, false);
    let pm_inter = arena.inter([map_ib, pm2]);
    assert_eq!(arena.try_is_subtype(pm_inter, tm), Ok(false));
    let tm_inter = arena.inter([tm, pm2]);
    assert_eq!(arena.try_is_subtype(tm_inter, map_ib), Ok(true));
    assert_eq!(
        EmptyEngine::new(&arena).is_conj_diff_empty(vec![func], vec![func]),
        Ok(true)
    );

    // Cross-product refusal propagation through every carrier in Dnf & EmptyEngine (`?` paths).
    let a1 = arena.array(arena.int_ty);
    let a2 = arena.array(arena.bool_ty);
    let a3 = arena.array(arena.str_ty);
    let a4 = arena.array(arena.bytes_ty);
    let ua12 = arena.union([a1, a2]);
    let ua34 = arena.union([a3, a4]);
    let arr_cross = arena.inter([ua12, ua34]);
    assert!(arena.try_is_empty(arr_cross).is_err());

    let set_str = arena.set(arena.str_ty);
    let set_bytes = arena.set(arena.bytes_ty);
    let us12 = arena.union([set_int, set_bool]);
    let us34 = arena.union([set_str, set_bytes]);
    let set_cross = arena.inter([us12, us34]);
    assert!(arena.try_is_empty(set_cross).is_err());

    let map_sb = arena.morphism(arena.str_ty, arena.bool_ty, true);
    let map_bb = arena.morphism(arena.bytes_ty, arena.bool_ty, true);
    let um12 = arena.union([map_ib, map_bi]);
    let um34 = arena.union([map_sb, map_bb]);
    let map_cross = arena.inter([um12, um34]);
    assert!(arena.try_is_empty(map_cross).is_err());

    // Multi-clause negation cross-product across Tuple, Fn, Array, Set, Map + Payload + Diff + ConjDiff.
    let f1 = arena.func([arena.int_ty], arena.int_ty);
    let f2 = arena.func([arena.bool_ty], arena.bool_ty);
    let f3 = arena.func([arena.str_ty], arena.str_ty);
    let f4 = arena.func([arena.bytes_ty], arena.bytes_ty);
    let if12 = arena.inter([f1, f2]);
    let if34 = arena.inter([f3, f4]);
    let uf_mc = arena.union([if12, if34]);
    let neg_fn_mc = arena.neg(uf_mc);
    assert!(arena.try_is_empty(neg_fn_mc).is_err());

    let ia12 = arena.inter([a1, a2]);
    let ia34 = arena.inter([a3, a4]);
    let ua_mc = arena.union([ia12, ia34]);
    let neg_arr_mc = arena.neg(ua_mc);
    assert!(arena.try_is_empty(neg_arr_mc).is_err());

    let is12 = arena.inter([set_int, set_bool]);
    let is34 = arena.inter([set_str, set_bytes]);
    let us_mc = arena.union([is12, is34]);
    let neg_set_mc = arena.neg(us_mc);
    assert!(arena.try_is_empty(neg_set_mc).is_err());

    let im12 = arena.inter([map_ib, map_bi]);
    let im34 = arena.inter([map_sb, map_bb]);
    let um_mc = arena.union([im12, im34]);
    let neg_map_mc = arena.neg(um_mc);
    assert!(arena.try_is_empty(neg_map_mc).is_err());

    let t1 = arena.tuple([arena.int_ty, arena.bool_ty]);
    let t2 = arena.tuple([arena.bool_ty, arena.int_ty]);
    let t3 = arena.tuple([arena.str_ty, arena.bytes_ty]);
    let t4 = arena.tuple([arena.bytes_ty, arena.str_ty]);
    let it12 = arena.inter([t1, t2]);
    let it34 = arena.inter([t3, t4]);
    let ut_mc = arena.union([it12, it34]);
    let neg_tup_mc = arena.neg(ut_mc);
    assert!(arena.try_is_empty(neg_tup_mc).is_err());

    let diff_err = arena.diff(arr_any, arr_cross);
    assert!(arena.try_is_empty(diff_err).is_err());
    assert!(arena.try_is_subtype(arr_cross, arr_int).is_err());
    let e_tag = interner.intern("err");
    let pay_err = arena.atom_payload(e_tag, arr_cross);
    assert!(arena.try_is_empty(pay_err).is_err());
    let tup_err = arena.tuple([arr_cross, arena.int_ty]);
    assert!(arena.try_is_empty(tup_err).is_err());
    assert_eq!(arena.try_is_empty(TypeId(u32::MAX)), Ok(true));
    assert_eq!(
        arena.try_is_subtype(TypeId(u32::MAX), arena.int_ty),
        Ok(false)
    );
    assert_eq!(
        arena.try_is_subtype(arena.int_ty, TypeId(u32::MAX)),
        Ok(false)
    );
}
