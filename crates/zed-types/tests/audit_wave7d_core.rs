//! Wave 7d Part 1 core soundness, callable-bridge, and optimizer regression
//! tests for `zed-types` (`A3-02`, `A3-03`/`C3-05`, `A3-08`, `A3-09`, `A3-10`,
//! `A3-14`, `A3-30`, `C3-18`).

use std::error::Error;

use zed_domains::{Congruence, FiniteSet, IntDomain, Interval};
use zed_intern::Interner;
use zed_num::Int;
use zed_types::{
    EmptyEngine, TypeArena, is_disjoint, is_empty, is_subtype, normalize_dnf, project_atom_payload,
    project_record_field, project_tuple_elem,
};

type TestRes = Result<(), Box<dyn Error>>;

fn dom(lo: i64, hi: i64) -> IntDomain {
    IntDomain::reduce(Interval::from_i64(lo, hi), Congruence::top(), None)
        .unwrap_or_else(IntDomain::top)
}

#[test]
fn a3_02_exact_len1_array_cover_and_negation_refusal() -> TestRes {
    let mut a = TypeArena::new();
    let arr_b1 = a.array_exact_len(a.bool_ty, 1);
    let arr_t1 = a.array_exact_len(a.bool_true, 1);
    let arr_f1 = a.array_exact_len(a.bool_false, 1);
    let u_tf1 = a.union([arr_t1, arr_f1]);
    assert!(is_subtype(&a, arr_b1, u_tf1)?);
    let m_len1 = a.bounded_morphism(arr_b1, u_tf1, a.unit, false);
    assert!(!is_empty(&a, m_len1)?);

    let arr_b0 = a.array_exact_len(a.bool_ty, 0);
    let arr_b01 = a.array_len(a.bool_ty, dom(0, 1));
    let u_0tf1 = a.union([arr_b0, arr_t1, arr_f1]);
    assert!(is_subtype(&a, arr_b01, u_0tf1)?);

    let arr_b2 = a.array_exact_len(a.bool_ty, 2);
    let arr_t2 = a.array_exact_len(a.bool_true, 2);
    let arr_f2 = a.array_exact_len(a.bool_false, 2);
    let u_tf2 = a.union([arr_t2, arr_f2]);
    assert!(!is_subtype(&a, arr_b2, u_tf2)?);
    let m_len2_empty = a.bounded_morphism(arr_b2, u_tf2, a.unit, false);
    assert!(is_empty(&a, m_len2_empty)?);

    let s012 = a.int_set(FiniteSet::from_vec(vec![
        Int::from(0),
        Int::from(1),
        Int::from(2),
    ]));
    let s01 = a.int_set(FiniteSet::from_vec(vec![Int::from(0), Int::from(1)]));
    let s02 = a.int_set(FiniteSet::from_vec(vec![Int::from(0), Int::from(2)]));
    let s12 = a.int_set(FiniteSet::from_vec(vec![Int::from(1), Int::from(2)]));
    let g_ram = a.array_exact_len(s012, 2);
    let (a01, a02, a12) = (
        a.array_exact_len(s01, 2),
        a.array_exact_len(s02, 2),
        a.array_exact_len(s12, 2),
    );
    let u_ram = a.union([a01, a02, a12]);
    let m_ram = a.bounded_morphism(g_ram, u_ram, a.unit, false);
    let mut eng = EmptyEngine::new(&a);
    assert!(!eng.is_subtype(g_ram, u_ram)?);
    assert!(eng.is_empty(m_ram).is_err());

    let r_02 = a.finite_range(s02);
    let i0 = a.int_singleton(Int::from(0));
    let i2 = a.int_singleton(Int::from(2));
    let (r_0, r_2) = (a.finite_range(i0), a.finite_range(i2));
    let u_r = a.union([r_0, r_2]);
    let m_rng = a.bounded_morphism(r_02, u_r, a.unit, false);
    assert!(is_empty(&a, m_rng).is_err());

    let mb = a.morphism(i0, a.bool_ty, false);
    let mt = a.morphism(i0, a.bool_true, false);
    let mf = a.morphism(i0, a.bool_false, false);
    let u_m = a.union([mt, mf]);
    let m_nested = a.bounded_morphism(mb, u_m, a.unit, false);
    assert!(is_empty(&a, m_nested).is_err());
    Ok(())
}

#[test]
fn a3_03_c3_05_collection_to_callable_and_set_bridges() -> TestRes {
    let mut a = TypeArena::new();
    let z = a.int_singleton(Int::zero());
    let i0_2 = a.int_interval(Interval::from_i64(0, 2));
    let i0_3 = a.int_interval(Interval::from_i64(0, 3));
    let i0_5 = a.int_interval(Interval::from_i64(0, 5));
    let i0_10 = a.int_interval(Interval::from_i64(0, 10));
    let nonneg = a.int_interval(Interval::at_least(Int::zero()));

    let m_exact = a.morphism(z, a.bool_ty, false);
    let f_z_bool = a.func([z], a.bool_ty);
    assert!(is_subtype(&a, m_exact, f_z_bool)?);
    assert!(!is_subtype(&a, f_z_bool, m_exact)?);
    assert!(!is_disjoint(&a, m_exact, f_z_bool)?);
    let mf_inter = a.inter([m_exact, f_z_bool]);
    assert!(!is_empty(&a, mf_inter)?);

    let m_part_0_5 = a.morphism(i0_5, a.int_ty, true);
    let f_0_2 = a.func([i0_2], i0_10);
    let f_0_2_int = a.func([i0_2], a.int_ty);
    assert!(!is_subtype(&a, m_part_0_5, f_0_2)?);
    let part_inter = a.inter([m_part_0_5, f_0_2]);
    assert!(!is_empty(&a, part_inter)?);
    assert!(is_subtype(&a, part_inter, f_0_2_int)?);

    let m_part_0_2 = a.morphism(i0_2, a.int_ty, true);
    let f_0_5 = a.func([i0_5], a.int_ty);
    assert!(is_disjoint(&a, m_part_0_2, f_0_5)?);
    let map_int = a.map(a.int_ty, a.int_ty);
    let f_int = a.func([a.int_ty], a.int_ty);
    assert!(is_disjoint(&a, map_int, f_int)?);
    assert!(!is_disjoint(&a, map_int, f_0_2_int)?);

    let arr3 = a.array_exact_len(a.int_ty, 3);
    let arr1p = a.array_len(a.int_ty, dom(1, 10));
    let arr_any = a.array(a.int_ty);
    let arr0 = a.array_exact_len(a.int_ty, 0);
    let f_0_3 = a.func([i0_3], a.int_ty);
    let f_z_int = a.func([z], a.int_ty);
    let f_never_bool = a.func([a.never], a.bool_ty);
    let f_nonneg = a.func([nonneg], a.int_ty);
    assert!(is_subtype(&a, arr3, f_0_2_int)?);
    assert!(!is_subtype(&a, arr3, f_0_3)?);
    assert!(!is_subtype(&a, f_0_2_int, arr3)?);
    assert!(is_subtype(&a, arr1p, f_z_int)?);
    assert!(!is_subtype(&a, arr_any, f_z_int)?);
    assert!(is_subtype(&a, arr0, f_never_bool)?);
    assert!(!is_disjoint(&a, arr_any, f_0_2_int)?);
    assert!(is_disjoint(&a, arr_any, f_nonneg)?);
    assert!(is_disjoint(&a, arr3, f_0_3)?);

    let set_int = a.set(a.int_ty);
    let set_0_5 = a.set(i0_5);
    let part_int = a.morphism(a.int_ty, a.int_ty, true);
    let map_0_5 = a.map(i0_5, i0_5);
    let f_int_bool = a.func([a.int_ty], a.bool_ty);
    let f_never_int = a.func([a.never], a.int_ty);
    assert!(is_subtype(&a, set_int, part_int)?);
    assert!(is_subtype(&a, set_0_5, map_0_5)?);
    assert!(!is_subtype(&a, set_int, f_int)?);
    assert!(is_subtype(&a, set_int, f_never_int)?);
    let exact_set = a.inter([set_int, f_int]);
    assert!(!is_empty(&a, exact_set)?);
    assert!(is_subtype(&a, exact_set, f_int)?);
    assert!(is_subtype(&a, exact_set, set_int)?);
    assert!(is_disjoint(&a, set_int, f_int_bool)?);
    let finite_inf_set = a.inter([set_int, map_int, f_int]);
    assert!(is_empty(&a, finite_inf_set)?);

    let f_univ = a.func([a.never], a.any);
    let not_f_univ = a.neg(f_univ);
    let (im, ia, is_) = (
        a.inter([map_int, not_f_univ]),
        a.inter([arr3, not_f_univ]),
        a.inter([set_int, not_f_univ]),
    );
    assert!(is_empty(&a, im)? && is_empty(&a, ia)? && is_empty(&a, is_)?);
    Ok(())
}

#[test]
fn a3_08_a3_09_a3_10_a3_14_core_soundness_and_dag() -> TestRes {
    let mut a = TypeArena::new();

    let mut wide_mod = Int::one();
    for _ in 0..4100 {
        wide_mod = wide_mod.add(&wide_mod);
    }
    let wide_dom = IntDomain::reduce(
        Interval::top(),
        Congruence::new(wide_mod, Int::zero()),
        None,
    )
    .ok_or("wide congruence domain should be inhabited")?;
    let arr_wide = a.array_len(a.int_ty, wide_dom);
    assert_ne!(arr_wide, a.never);
    assert!(!is_empty(&a, arr_wide)?);

    let f_ib_i = a.func([a.int_ty, a.bool_ty], a.int_ty);
    let f_ns_b = a.func([a.never, a.str_ty], a.bool_ty);
    let f_ns_i = a.func([a.never, a.str_ty], a.int_ty);
    assert!(!is_subtype(&a, f_ib_i, f_ns_b)?);
    assert!(is_subtype(&a, f_ib_i, f_ns_i)?);

    let f_ii = a.func([a.int_ty], a.int_ty);
    let f_sb = a.func([a.str_ty], a.bool_ty);
    let ov_disj = a.inter([f_ii, f_sb]);
    let f_nf = a.func([a.never], a.f64_ty);
    let f_ni = a.func([a.never], a.int_ty);
    assert!(!is_subtype(&a, ov_disj, f_nf)?);
    assert!(is_subtype(&a, ov_disj, f_ni)?);

    let r0_10 = a.int_interval(Interval::from_i64(0, 10));
    let r5_20 = a.int_interval(Interval::from_i64(5, 20));
    let r5_10 = a.int_interval(Interval::from_i64(5, 10));
    let f0_10 = a.func([a.int_ty], r0_10);
    let f5_20 = a.func([a.int_ty], r5_20);
    let ov_same = a.inter([f0_10, f5_20]);
    let f_n510 = a.func([a.never], r5_10);
    assert!(is_subtype(&a, ov_same, f_n510)?);

    let mut interner = Interner::new();
    let tag_ok = interner.intern("ok");
    let field_x = interner.intern("x");
    let not_int = a.neg(a.int_ty);
    let not_bool = a.neg(a.bool_ty);
    let not_atom = a.neg(a.any_atom);
    let not_struct = a.neg(a.any_struct);
    let not_int_bool = a.inter([not_int, not_bool]);
    assert_eq!(project_tuple_elem(&mut a, not_int, 2, 0), a.any);
    assert_eq!(project_atom_payload(&mut a, not_int, tag_ok), a.any);
    assert_eq!(project_record_field(&mut a, not_int, field_x), a.any);
    assert_eq!(project_atom_payload(&mut a, not_atom, tag_ok), a.never);
    assert_eq!(project_record_field(&mut a, not_struct, field_x), a.never);
    assert_eq!(project_tuple_elem(&mut a, not_int_bool, 2, 0), a.any);

    let mut cur_a = a.int_interval(Interval::from_i64(0, 10));
    let mut cur_b = a.int_interval(Interval::from_i64(5, 15));
    for _ in 0..200 {
        let next_a = a.diff(cur_a, cur_b);
        let next_b = a.diff(cur_b, cur_a);
        cur_a = next_a;
        cur_b = next_b;
    }
    let dnf = normalize_dnf(&a, cur_a)?;
    assert!(!is_empty(&a, cur_a)? && !dnf.int.is_syntactically_empty());
    Ok(())
}

#[test]
fn a3_30_c3_18_balanced_records_and_large_moduli_int_set() -> TestRes {
    let mut interner = Interner::new();
    let mut a = TypeArena::new();
    let syms: Vec<_> = (0..128)
        .map(|i| interner.intern(&format!("f_{i}")))
        .collect();
    let int_ty = a.int_ty;
    let single_recs: Vec<_> = syms.iter().map(|&s| a.record([(s, int_ty)])).collect();
    let inter_all = a.inter(single_recs);
    let expected = a.record(syms.iter().map(|&s| (s, int_ty)));
    assert_eq!(inter_all, expected);

    let vals: Vec<i64> = (0i64..128).map(|i| i * 3 + (i & 1)).collect();
    let elems: Vec<Int> = vals.iter().copied().map(Int::from).collect();
    let pos = a.int_set(FiniteSet::from_vec(elems));
    let mut negs = Vec::with_capacity(128);
    for (i, &v) in vals.iter().enumerate() {
        let c = Congruence::new(Int::from(1000 + i as i64), Int::from(v));
        let dom = IntDomain::reduce(Interval::top(), c, None).ok_or("inhabited")?;
        negs.push(a.int_domain(dom));
    }
    let neg_all = a.union(negs.clone());
    assert!(is_subtype(&a, pos, neg_all)?);
    let neg_missing_one = a.union(negs[..127].to_vec());
    assert!(!is_subtype(&a, pos, neg_missing_one)?);
    Ok(())
}

#[test]
fn round2_verifier_array_partition_pos_fn_and_finiteness_soundness() -> TestRes {
    let mut a = TypeArena::new();
    let (int_ty, bool_ty, str_ty, unit_ty, never_ty) =
        (a.int_ty, a.bool_ty, a.str_ty, a.unit, a.never);
    let dom = |lo: i64, hi: i64| -> Result<IntDomain, Box<dyn Error>> {
        Ok(IntDomain::reduce(Interval::from_i64(lo, hi), Congruence::top(), None).ok_or("dom")?)
    };
    let dom_ge = |lo: i64| -> Result<IntDomain, Box<dyn Error>> {
        Ok(
            IntDomain::reduce(Interval::at_least(Int::from(lo)), Congruence::top(), None)
                .ok_or("dom")?,
        )
    };

    // Bug 1: filtered array length-partition cover preserves union monotonicity & inhabited Morphism.
    let g1 = a.array_len(bool_ty, dom(3, 4)?);
    let b3 = a.array_exact_len(bool_ty, 3);
    let b4 = a.array_exact_len(bool_ty, 4);
    let i3 = a.array_exact_len(int_ty, 3);
    let u1 = a.union([b3, b4, i3]);
    let m1 = a.bounded_morphism(g1, u1, unit_ty, false);
    assert!(is_subtype(&a, g1, u1)?);
    assert!(!is_empty(&a, m1)?);
    let u1_bad = a.union([b3, i3]);
    let m1_bad = a.bounded_morphism(g1, u1_bad, unit_ty, false);
    assert!(!is_subtype(&a, g1, u1_bad)?);
    assert!(is_empty(&a, m1_bad)?);

    // Bug 2: mixed neg_arrs + neg_fns length partition cover & pigeonhole / inexact soundness.
    let g2 = a.array_len(bool_ty, dom(2, 3)?);
    let b2 = a.array_exact_len(bool_ty, 2);
    let i0_2 = a.int_interval(Interval::from_i64(0, 2));
    let i0_3 = a.int_interval(Interval::from_i64(0, 3));
    let f_02_b = a.func([i0_2], bool_ty);
    let f_03_b = a.func([i0_3], bool_ty);
    let u2 = a.union([b2, f_02_b]);
    let m2 = a.bounded_morphism(g2, u2, unit_ty, false);
    assert!(is_subtype(&a, g2, u2)?);
    assert!(!is_empty(&a, m2)?);
    let u2_bad = a.union([b2, f_03_b]);
    let m2_bad = a.bounded_morphism(g2, u2_bad, unit_ty, false);
    assert!(!is_subtype(&a, g2, u2_bad)?);
    assert!(is_empty(&a, m2_bad)?);
    let f_never_b = a.func([never_ty], bool_ty);
    let f_bool_b = a.func([bool_ty], bool_ty);
    assert!(is_subtype(&a, g2, f_never_b)?);
    assert!(!is_subtype(&a, g2, f_bool_b)?);
    let even = a.int_congruence(Congruence::new(Int::from(2), Int::zero()));
    let even_0_2 = a.inter([even, i0_2]);
    let f_even_02 = a.func([even_0_2], bool_ty);
    let u2_inex = a.union([b2, f_even_02]);
    let m2_inex = a.bounded_morphism(g2, u2_inex, unit_ty, false);
    assert!(is_empty(&a, m2_inex).is_err());

    // Bug 3: pos_fns length lower-bound tightening & impossible/inexact pos_fn handling.
    let a_i_23 = a.array_len(int_ty, dom(2, 3)?);
    let a_i_any = a.array(int_ty);
    let f_02_i = a.func([i0_2], int_ty);
    let g3a = a.inter([a_i_23, f_02_i]);
    let g3b = a.inter([a_i_any, f_02_i]);
    let u3a = a.array_exact_len(int_ty, 3);
    let u3b = a.array_len(int_ty, dom_ge(3)?);
    let m3a = a.bounded_morphism(g3a, u3a, unit_ty, false);
    let m3b = a.bounded_morphism(g3b, u3b, unit_ty, false);
    assert!(is_subtype(&a, g3a, u3a)?);
    assert!(!is_empty(&a, m3a)?);
    assert!(is_subtype(&a, g3b, u3b)?);
    assert!(!is_empty(&a, m3b)?);
    let a_i_02 = a.array_len(int_ty, dom(0, 2)?);
    let g3_empty_len = a.inter([a_i_02, f_02_i]);
    assert!(is_empty(&a, g3_empty_len)?);
    let ineg_2 = a.int_interval(Interval::from_i64(-1, 2));
    let f_neg_i = a.func([ineg_2], int_ty);
    let g3_neg_idx = a.inter([a_i_any, f_neg_i]);
    assert!(is_empty(&a, g3_neg_idx)?);
    let f_bool_i = a.func([bool_ty], int_ty);
    let g3_nonint = a.inter([a_i_any, f_bool_i]);
    assert!(is_empty(&a, g3_nonint)?);
    let f_never_i = a.func([never_ty], int_ty);
    let g3_empty_pf = a.inter([a_i_23, f_never_i]);
    assert!(is_subtype(&a, g3_empty_pf, a_i_23)?);
    let i0_4 = a.int_interval(Interval::from_i64(0, 4));
    let even_0_4 = a.inter([even, i0_4]);
    let f_even_04 = a.func([even_0_4], int_ty);
    let a_i_25 = a.array_len(int_ty, dom(2, 5)?);
    let g3_inex = a.inter([a_i_25, f_even_04]);
    let u3_5 = a.array_exact_len(int_ty, 5);
    let m3_inex = a.bounded_morphism(g3_inex, u3_5, unit_ty, false);
    assert!(is_empty(&a, m3_inex).is_err());

    // Bug 4: finiteness of intersected upper bounds across Set, Morphism, and Range.
    let ge0 = a.int_interval(Interval::at_least(Int::zero()));
    let le5 = a.int_interval(Interval::at_most(Int::from(5)));
    let ge5 = a.int_interval(Interval::at_least(Int::from(5)));
    let map_ii = a.map(int_ty, int_ty);
    let rng_fin = a.finite_range(int_ty);

    let (s_ge0, s_le5, s_ge5) = (a.set(ge0), a.set(le5), a.set(ge5));
    let g4_set = a.inter([s_ge0, s_le5]);
    let m4_set = a.bounded_morphism(g4_set, map_ii, unit_ty, false);
    assert!(is_subtype(&a, g4_set, map_ii)?);
    assert!(!is_empty(&a, m4_set)?);
    let g4_set_inf = a.inter([s_ge0, s_ge5]);
    let m4_set_inf = a.bounded_morphism(g4_set_inf, map_ii, unit_ty, false);
    assert!(!is_subtype(&a, g4_set_inf, map_ii)?);
    assert!(is_empty(&a, m4_set_inf)?);

    let (p_ge0, p_le5) = (a.morphism(ge0, int_ty, true), a.morphism(le5, int_ty, true));
    let g4_map = a.inter([p_ge0, p_le5]);
    let m4_map = a.bounded_morphism(g4_map, map_ii, unit_ty, false);
    assert!(is_subtype(&a, g4_map, map_ii)?);
    assert!(!is_empty(&a, m4_map)?);

    let (r_ge0, r_le5) = (a.range(ge0), a.range(le5));
    let g4_rng = a.inter([r_ge0, r_le5]);
    let m4_rng = a.bounded_morphism(g4_rng, rng_fin, unit_ty, false);
    assert!(is_subtype(&a, g4_rng, rng_fin)?);
    assert!(!is_empty(&a, m4_rng)?);

    // General-int & Unknown compound-intersection finiteness guard under Negate.
    let even_ge0 = a.inter([even, ge0]);
    let s_ege0 = a.set(even_ge0);
    let g4_e_fin = a.inter([s_ege0, s_le5]);
    assert!(is_subtype(&a, g4_e_fin, map_ii)?);
    let m4_e_inf = a.bounded_morphism(s_ege0, map_ii, unit_ty, false);
    assert!(!is_subtype(&a, s_ege0, map_ii)?);
    assert!(is_empty(&a, m4_e_inf)?);
    let even_diff = a.diff(even, i0_2);
    let s_ediff = a.set(even_diff);
    let m4_ediff = a.bounded_morphism(s_ediff, map_ii, unit_ty, false);
    assert!(is_empty(&a, m4_ediff)?);
    let m4_cong = a.int_congruence(Congruence::new(Int::from(4), Int::zero()));
    let even_no_m4 = a.diff(even, m4_cong);
    let s_enm4 = a.set(even_no_m4);
    let m4_enm4 = a.bounded_morphism(s_enm4, map_ii, unit_ty, false);
    assert!(is_empty(&a, m4_enm4).is_err());

    let (t_ge0, t_le5, t_ib) = (
        a.tuple([ge0, bool_ty]),
        a.tuple([le5, bool_ty]),
        a.tuple([int_ty, bool_ty]),
    );
    let (st_ge0, st_le5) = (a.set(t_ge0), a.set(t_le5));
    let g4_st = a.inter([st_ge0, st_le5]);
    let map_t = a.map(t_ib, t_ib);
    let map_ss = a.map(str_ty, str_ty);
    let m_st_t = a.bounded_morphism(g4_st, map_t, unit_ty, false);
    let m_st_ss = a.bounded_morphism(g4_st, map_ss, unit_ty, false);
    assert!(is_empty(&a, m_st_t).is_err());
    assert!(is_empty(&a, m_st_ss)?);
    let (mt_ge0, mt_le5) = (
        a.morphism(t_ge0, int_ty, true),
        a.morphism(t_le5, int_ty, true),
    );
    let g4_mt = a.inter([mt_ge0, mt_le5]);
    let map_ti = a.map(t_ib, int_ty);
    let m_mt_conj = a.bounded_morphism(g4_mt, map_ti, unit_ty, false);
    let m_mt_single = a.bounded_morphism(mt_ge0, map_ti, unit_ty, false);
    assert!(is_empty(&a, m_mt_conj).is_err());
    assert!(is_empty(&a, m_mt_single).is_err());
    let (rt_ge0, rt_le5) = (a.range(t_ge0), a.range(t_le5));
    let g4_rt = a.inter([rt_ge0, rt_le5]);
    let rng_t_fin = a.finite_range(t_ib);
    let m_rt = a.bounded_morphism(g4_rt, rng_t_fin, unit_ty, false);
    assert!(is_empty(&a, m_rt).is_err());

    // Map split with non-empty guarantee negative refuses under Negate instead of collapsing.
    let m_03 = a.map(i0_3, bool_ty);
    let m_02 = a.map(i0_2, bool_ty);
    let k3 = a.int_singleton(Int::from(3));
    let m_req3 = a.bounded_morphism(k3, i0_3, bool_ty, true);
    let u_split = a.union([m_02, m_req3]);
    let m_split = a.bounded_morphism(m_03, u_split, unit_ty, false);
    assert!(is_empty(&a, m_split).is_err());

    // Coverage of remaining empty_fast finiteness & FnParamLen::Inexact edges.
    let mut interner = Interner::new();
    let ok_sym = interner.intern("ok");
    let u_s_ge0 = a.union([str_ty, ge0]);
    let u_s_le5 = a.union([str_ty, le5]);
    let (su_s_ge0, su_s_le5) = (a.set(u_s_ge0), a.set(u_s_le5));
    let g_str_inf = a.inter([su_s_ge0, su_s_le5]);
    let u_si = a.union([str_ty, int_ty]);
    let m_si = a.map(u_si, u_si);
    assert!(!is_subtype(&a, g_str_inf, m_si)?);
    let ap_02 = a.atom_payload(ok_sym, i0_2);
    let u_ap_ge0 = a.union([ap_02, ge0]);
    let u_ap_le5 = a.union([ap_02, le5]);
    let (su_ap_ge0, su_ap_le5) = (a.set(u_ap_ge0), a.set(u_ap_le5));
    let g_ap_fin = a.inter([su_ap_ge0, su_ap_le5]);
    let u_ap_i = a.union([ap_02, int_ty]);
    let m_ap_i = a.map(u_ap_i, u_ap_i);
    assert!(is_subtype(&a, g_ap_fin, m_ap_i)?);
    let ap_ge0 = a.atom_payload(ok_sym, ge0);
    let ap_le5 = a.atom_payload(ok_sym, le5);
    let (sap_ge0, sap_le5) = (a.set(ap_ge0), a.set(ap_le5));
    let g_ap_unk = a.inter([sap_ge0, sap_le5]);
    let ap_int = a.atom_payload(ok_sym, int_ty);
    let m_ap_all = a.map(ap_int, ap_int);
    let m_ap_unk = a.bounded_morphism(g_ap_unk, m_ap_all, unit_ty, false);
    assert!(is_empty(&a, m_ap_unk).is_err());
    let f_tup_only = a.func([t_ib], int_ty);
    let u_02_tup = a.union([i0_2, t_ib]);
    let f_02_or_tup = a.func([u_02_tup], int_ty);
    let arr_f_tup = a.inter([a_i_any, f_tup_only]);
    let arr_f_02_tup = a.inter([a_i_any, f_02_or_tup]);
    assert!(is_empty(&a, arr_f_tup)?);
    assert!(is_empty(&a, arr_f_02_tup)?);
    Ok(())
}
