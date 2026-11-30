//! Edge-case coverage tests for R3-01 collection rules (`is_valid_key_type`,
//! `is_finite_type`, `is_finite_collection`, `classify_lookup`), emptiness
//! (`empty_coll`, `empty_map`), and canonical `TyDoc` printing (`print_doc`).

use std::error::Error;

use zed_domains::{Congruence, IntDomain, Interval};
use zed_intern::Interner;
use zed_num::Int;
use zed_types::{
    CompoundDnf, Dnf, EmptyEngine, FloatKind, KeyValidity, LookupOutcome, MissAtomKind, TypeArena,
    classify_lookup, format_type, is_empty, is_finite_collection, is_finite_type,
    is_valid_key_type,
};

type TestRes = Result<(), Box<dyn Error>>;

fn dom(lo: i64, hi: i64) -> IntDomain {
    IntDomain::reduce(Interval::from_i64(lo, hi), Congruence::top(), None)
        .unwrap_or_else(IntDomain::top)
}

#[test]
fn collection_rules_emptiness_and_printing_edges() -> TestRes {
    let mut a = TypeArena::new();
    let mut interner = Interner::new();
    let tag_ok = interner.intern("ok");
    let tag_err = interner.intern("err");
    let f_x = interner.intern("x");
    let i0_2 = a.int_interval(Interval::from_i64(0, 2));
    let i0_5 = a.int_interval(Interval::from_i64(0, 5));
    let i3_8 = a.int_interval(Interval::from_i64(3, 8));

    // Key validity across AtomPayload, Array, Set, Range, Morphism, Diff/Inter float & PayloadExpr.
    let ap_ok = a.atom_payload(tag_ok, a.int_ty);
    let ap_f64 = a.atom_payload(tag_ok, a.f64_ty);
    let ap_any = a.atom_payload(tag_ok, a.any);
    let arr_ok = a.array(a.int_ty);
    let set_ok = a.set(a.int_ty);
    let rng_ok = a.range(a.int_ty);
    let map_ok = a.map(a.int_ty, a.str_ty);
    for k in [ap_ok, arr_ok, set_ok, rng_ok, map_ok] {
        assert_eq!(is_valid_key_type(&a, k), KeyValidity::Valid);
    }
    let f64_pos = a.diff(a.f64_ty, a.int_ty);
    assert_eq!(
        is_valid_key_type(&a, f64_pos),
        KeyValidity::MayContainNan(FloatKind::F64)
    );
    let err_atom = a.atom(tag_err);
    let ap_any_diff = a.diff(ap_any, err_atom);
    assert_eq!(
        is_valid_key_type(&a, ap_any_diff),
        KeyValidity::ContainsFunction
    );
    let ap_or = a.union([ap_ok, ap_f64]);
    let ap_or_diff = a.diff(ap_or, err_atom);
    assert_eq!(
        is_valid_key_type(&a, ap_or_diff),
        KeyValidity::MayContainNan(FloatKind::F64)
    );
    let ap_inter = a.inter([ap_f64, ap_any]);
    assert_eq!(
        is_valid_key_type(&a, ap_inter),
        KeyValidity::MayContainNan(FloatKind::F64)
    );

    // is_finite_type & is_finite_collection across AtomPayload, Tuple, Record, Diff, Inter.
    let fin_ap = a.atom_payload(tag_ok, i0_2);
    let fin_tup = a.tuple([a.bool_ty, i0_2]);
    let fin_rec = a.closed_record([(f_x, i0_2)]);
    let open_rec = a.record([(f_x, i0_2)]);
    let fin_diff = a.diff(i0_5, i0_2);
    let fin_inter = a.inter([a.int_ty, i0_5]);
    let inf_inter = a.inter([a.int_ty, a.any]);
    for t in [fin_ap, fin_tup, fin_rec, fin_diff, fin_inter] {
        assert!(is_finite_type(&a, t));
    }
    assert!(!is_finite_type(&a, open_rec));
    assert!(!is_finite_type(&a, inf_inter));

    let r_open = a.range(a.int_ty);
    let rec_inf = a.record([(f_x, r_open)]);
    let ap_inf = a.atom_payload(tag_ok, r_open);
    let inter_inf = a.inter([r_open, a.any]);
    let r_fin_0_5 = a.finite_range(i0_5);
    let inter_fin = a.inter([r_open, r_fin_0_5]);
    assert!(!is_finite_collection(&a, rec_inf));
    assert!(!is_finite_collection(&a, ap_inf));
    assert!(!is_finite_collection(&a, inter_inf));
    assert!(is_finite_collection(&a, inter_fin));

    // is_provably_infinite_domain via finite-bounded-morphism emptiness on Rat/Str/Bytes/AnyAtom/Union/AtomPayload.
    let u_inf = a.union([i0_2, a.str_ty]);
    let ap_str = a.atom_payload(tag_ok, a.str_ty);
    for inf_dom in [
        a.rat_ty, a.str_ty, a.bytes_ty, a.any_atom, a.any, u_inf, ap_str,
    ] {
        let m = a.bounded_morphism(inf_dom, inf_dom, a.bool_ty, true);
        assert!(is_empty(&a, m)?);
    }

    // Lookup edges: `any[k]` and `Bytes["bad"]`.
    let any_ty = a.any;
    let bytes_ty = a.bytes_ty;
    let str_ty = a.str_ty;
    let int_ty = a.int_ty;
    assert_eq!(
        classify_lookup(&mut a, any_ty, int_ty),
        LookupOutcome::Fallible {
            val: any_ty,
            miss: MissAtomKind::OutOfBounds,
        }
    );
    assert_eq!(
        classify_lookup(&mut a, bytes_ty, str_ty),
        LookupOutcome::AlwaysMiss
    );

    // Emptiness edges in empty_coll.rs & empty_map.rs: UniverseMinus & multi-clause Range/Set/Array/Map.
    let rng_any = a.range(a.any);
    let not_rng = a.neg(rng_any);
    let rng_and_not = a.inter([r_open, not_rng]);
    assert!(is_empty(&a, rng_and_not)?);
    let r_f1 = a.finite_range(i0_5);
    let r_f2 = a.finite_range(i3_8);
    let r_u = a.union([r_f1, r_f2]);
    let r_u_diff = a.diff(r_u, r_open);
    assert!(is_empty(&a, r_u_diff)?);
    let set_any = a.set(a.any);
    let not_set = a.neg(set_any);
    let set_and_not = a.inter([set_ok, not_set]);
    assert!(is_empty(&a, set_and_not)?);
    let morph_any = a.morphism(a.any, a.any, true);
    let not_map = a.neg(morph_any);
    let map_and_not = a.inter([map_ok, not_map]);
    assert!(is_empty(&a, map_and_not)?);
    let map_ib = a.map(int_ty, a.bool_ty);
    let tot_ib = a.morphism(int_ty, a.bool_ty, false);
    let m_fin_inf = a.inter([map_ib, tot_ib]);
    assert!(is_empty(&a, m_fin_inf)?);
    let p1 = a.morphism(int_ty, a.bool_ty, true);
    let p2 = a.morphism(int_ty, a.bool_true, true);
    let p_inter = a.inter([p1, p2]);
    let p_inter_diff = a.diff(p_inter, map_ib);
    assert!(!is_empty(&a, p_inter_diff)?);

    // Printing edges: array non-singleton length, finite bounded Map(L..U, V), Range in union, +/-inf int.
    let arr_len_rng = a.array_len(int_ty, dom(1, 4));
    assert_eq!(format_type(&a, &interner, arr_len_rng), "[int; len 1..=4]");
    let bm_fin = a.bounded_morphism(i0_2, i0_5, a.bool_ty, true);
    assert_eq!(
        format_type(&a, &interner, bm_fin),
        "Map(int[0..=2] .. int[0..=5], bool)"
    );
    let u_rng = a.union([r_open, a.bool_ty]);
    assert!(format_type(&a, &interner, u_rng).contains("Range(int)"));
    let pos_inf = a.int_interval(Interval::at_least(Int::zero()));
    let neg_inf = a.int_interval(Interval::at_most(Int::zero()));
    assert!(format_type(&a, &interner, pos_inf).contains(".."));
    assert!(format_type(&a, &interner, neg_inf).contains(".."));

    // Additional coverage: coll_rules.rs (contiguous int morphism -> OutOfBounds, real Inter nodes,
    // shared DAG visited, f64 diff leaving NaN, unconstrained array lookup) and empty_coll.rs
    // (UniverseMinus on Range/Set/Array and Range pos_disj neg_set + uncovered arm).
    let f64_unit = a.float(zed_types::FloatDomain::F64(
        zed_domains::FloatInterval64::closed(
            zed_num::CanonF64::new(0.0),
            zed_num::CanonF64::new(1.0),
            false,
        ),
    ));
    let f64_still_nan = a.diff(a.f64_ty, f64_unit);
    assert_eq!(
        is_valid_key_type(&a, f64_still_nan),
        KeyValidity::MayContainNan(FloatKind::F64)
    );
    let shared_dup = a.tuple([a.int_ty, a.int_ty]);
    assert_eq!(is_valid_key_type(&a, shared_dup), KeyValidity::Valid);
    assert_eq!(is_valid_key_type(&a, a.never), KeyValidity::Valid);

    let tup_int = a.tuple([a.int_ty]);
    let tup_any = a.tuple([a.any]);
    let real_inter_inf = a.inter([tup_int, tup_any]);
    assert!(!is_finite_type(&a, real_inter_inf));
    let not_bool = a.neg(a.bool_ty);
    let real_inter_rng = a.inter([r_open, not_bool]);
    assert!(!is_finite_collection(&a, real_inter_rng));

    // Contiguous integer interval morphism indexed by `int` yields `#outOfBounds`.
    let tot_iv_m = a.morphism(i0_5, a.str_ty, false);
    assert_eq!(
        classify_lookup(&mut a, tot_iv_m, int_ty),
        LookupOutcome::Fallible {
            val: str_ty,
            miss: MissAtomKind::OutOfBounds,
        }
    );
    assert_eq!(
        classify_lookup(&mut a, arr_ok, int_ty),
        LookupOutcome::Fallible {
            val: int_ty,
            miss: MissAtomKind::OutOfBounds,
        }
    );

    // Range pos_disj edges: exact neg_set hit and uncovered branch.
    let r_u_exact = a.diff(r_u, r_f1);
    assert!(!is_empty(&a, r_u_exact)?);
    let r_u_open = a.union([r_f1, r_open]);
    let r_u_uncov = a.diff(r_u_open, r_f1);
    assert!(!is_empty(&a, r_u_uncov)?);

    // Exact carrier-isolated UniverseMinus checks via `EmptyEngine::is_dnf_empty`.
    let arr_any = a.array(a.any);
    let arr_any_0 = a.array_exact_len(a.any, 0);
    let r_fin_any = a.finite_range(a.any);
    let mut eng = EmptyEngine::new(&a);

    let mut d = Dnf::empty();
    d.ranges = CompoundDnf::UniverseMinus(vec![rng_any]);
    assert!(eng.is_dnf_empty(d)?);
    let mut d = Dnf::empty();
    d.ranges = CompoundDnf::UniverseMinus(vec![r_fin_any]);
    assert!(!eng.is_dnf_empty(d)?);
    let mut d = Dnf::empty();
    d.ranges = CompoundDnf::UniverseMinus(vec![]);
    assert!(!eng.is_dnf_empty(d)?);

    let mut d = Dnf::empty();
    d.sets = CompoundDnf::UniverseMinus(vec![set_any]);
    assert!(eng.is_dnf_empty(d)?);
    let mut d = Dnf::empty();
    d.sets = CompoundDnf::UniverseMinus(vec![set_ok]);
    assert!(!eng.is_dnf_empty(d)?);
    let mut d = Dnf::empty();
    d.sets = CompoundDnf::UniverseMinus(vec![]);
    assert!(!eng.is_dnf_empty(d)?);

    let mut d = Dnf::empty();
    d.arrays = CompoundDnf::UniverseMinus(vec![arr_any]);
    assert!(eng.is_dnf_empty(d)?);
    let mut d = Dnf::empty();
    d.arrays = CompoundDnf::UniverseMinus(vec![arr_any_0]);
    assert!(!eng.is_dnf_empty(d)?);
    let mut d = Dnf::empty();
    d.arrays = CompoundDnf::UniverseMinus(vec![]);
    assert!(!eng.is_dnf_empty(d)?);

    let mut d = Dnf::empty();
    d.maps = CompoundDnf::UniverseMinus(vec![morph_any]);
    assert!(eng.is_dnf_empty(d)?);
    let mut d = Dnf::empty();
    d.maps = CompoundDnf::UniverseMinus(vec![map_ok]);
    assert!(!eng.is_dnf_empty(d)?);

    // Final edge hits: disjoint array lengths, zero-len array diff, Set pos_disj neg_set,
    // PayloadExpr::Empty, finite Inter true branch, and empty-array AlwaysMiss lookup.
    drop(eng);
    let arr1 = a.array_exact_len(int_ty, 1);
    let arr2 = a.array_exact_len(int_ty, 2);
    let arr_disj = a.inter([arr1, arr2]);
    assert!(is_empty(&a, arr_disj)?);
    let arr0_i = a.array_exact_len(int_ty, 0);
    let arr0_b = a.array_exact_len(a.bool_ty, 0);
    let arr0_diff = a.diff(arr0_i, arr0_b);
    assert!(is_empty(&a, arr0_diff)?);
    assert_eq!(
        classify_lookup(&mut a, arr0_i, int_ty),
        LookupOutcome::AlwaysMiss
    );
    let s1 = a.set(i0_5);
    let s2 = a.set(i3_8);
    let su = a.union([s1, s2]);
    let su_diff = a.diff(su, s1);
    assert!(!is_empty(&a, su_diff)?);
    let ap_empty = a.diff(ap_ok, ap_ok);
    assert_eq!(is_valid_key_type(&a, ap_empty), KeyValidity::Valid);
    let tup_fin = a.tuple([i0_2]);
    let real_inter_fin = a.inter([tup_fin, tup_any]);
    assert!(is_finite_type(&a, real_inter_fin));

    // Finding 3: `#_` and cofinite `#_ \ #ok` MUST be rejected as Map/Set keys.
    assert_eq!(
        is_valid_key_type(&a, a.any_atom),
        KeyValidity::ContainsFunction
    );
    let ok_atom = a.atom(tag_ok);
    let cofinite_atom = a.diff(a.any_atom, ok_atom);
    assert_eq!(
        is_valid_key_type(&a, cofinite_atom),
        KeyValidity::ContainsFunction
    );

    // Finding 2 (types): Range indexing uses 0-based non-negative ordinals, NOT elem values.
    let i10_20 = a.int_interval(Interval::from_i64(10, 20));
    let r_10_20 = a.finite_range(i10_20);
    let k0 = a.int_singleton(Int::zero());
    let k_neg = a.int_singleton(Int::from(-1));
    assert_eq!(
        classify_lookup(&mut a, r_10_20, k0),
        LookupOutcome::Fallible {
            val: i10_20,
            miss: MissAtomKind::OutOfBounds,
        }
    );
    assert_eq!(
        classify_lookup(&mut a, r_10_20, k_neg),
        LookupOutcome::AlwaysMiss
    );

    // Finding 4: 60-level shared diamond DAG must finish in O(|V|) without stack recursion.
    let mut fin_dag = a.bool_ty;
    let mut inf_dag = a.int_ty;
    let mut inter_dag = a.bool_ty;
    for _ in 0..60 {
        fin_dag = a.tuple([fin_dag, fin_dag]);
        inf_dag = a.union([inf_dag, inf_dag]);
        let wid = a.union([inter_dag, a.int_ty]);
        inter_dag = a.inter([inter_dag, wid]);
    }
    assert!(is_finite_type(&a, fin_dag));
    assert!(is_finite_type(&a, inter_dag));
    assert!(is_finite_collection(&a, fin_dag));
    assert!(is_finite_collection(&a, inter_dag));
    let rng_fin_dag = a.range(fin_dag);
    assert!(is_finite_collection(&a, rng_fin_dag));
    let inf_fin_m = a.bounded_morphism(inf_dag, inf_dag, a.bool_ty, true);
    assert!(is_empty(&a, inf_fin_m)?);
    Ok(())
}
