//! Edge-branch coverage tests for Wave 7d Part 1 `zed-types` modules
//! (`coll_lookup`, `coll_rules`, `empty_fast`, `empty_set`, `record`,
//! `dnf_eval`, `int_set_index`, `union_project`, `union_tracker`,
//! `union_tracker_spans`, `union_witness_{scalar,synth}`).

use std::error::Error;

use zed_domains::{Congruence, FiniteSet, IntDomain, Interval};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_types::{
    KeyValidity, LookupOutcome, MatchTracker, MissAtomKind, PatArena, PatNode, TypeArena, TypeId,
    TypeWitness, classify_lookup, find_witness, is_empty, is_finite_collection, is_subtype,
    is_valid_key_type, normalize_dnf, project_atom_payload, project_tuple_elem,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn coll_lookup_and_rules_complete_branches() -> TestRes {
    let mut interner = Interner::new();
    let mut a = TypeArena::new();
    let (int_ty, str_ty, bool_ty) = (a.int_ty, a.str_ty, a.bool_ty);
    let i0_1 = a.int_interval(Interval::from_i64(0, 1));
    let i0_2 = a.int_interval(Interval::from_i64(0, 2));
    let i2_3 = a.int_interval(Interval::from_i64(2, 3));
    let k0 = a.int_singleton(Int::zero());
    let k3 = a.int_singleton(Int::from(3));
    let k9 = a.int_singleton(Int::from(9));

    assert_eq!(
        classify_lookup(&mut a, TypeId(9999), k0),
        LookupOutcome::InvalidReceiver
    );
    let f_02 = a.func([i0_2], int_ty);
    assert_eq!(
        classify_lookup(&mut a, f_02, int_ty),
        LookupOutcome::InvalidReceiver
    );
    let arr_i = a.array(int_ty);
    let arr_s = a.array(str_ty);
    let arr0 = a.array_exact_len(int_ty, 0);
    let map_02 = a.map(i0_2, str_ty);
    let set_02 = a.set(i0_2);
    let u_bad = a.union([arr_i, bool_ty]);
    assert_eq!(
        classify_lookup(&mut a, u_bad, k0),
        LookupOutcome::InvalidReceiver
    );
    let u_miss = a.union([arr0, map_02]);
    assert_eq!(
        classify_lookup(&mut a, u_miss, k9),
        LookupOutcome::AlwaysMiss
    );
    let u_fall = a.union([arr_i, arr_s]);
    let u_is = a.union([int_ty, str_ty]);
    assert_eq!(
        classify_lookup(&mut a, u_fall, k0),
        LookupOutcome::Fallible {
            val: u_is,
            miss: MissAtomKind::OutOfBounds,
        }
    );
    let u_mixed = a.union([arr_i, map_02]);
    assert_eq!(
        classify_lookup(&mut a, u_mixed, k0),
        LookupOutcome::Fallible {
            val: u_is,
            miss: MissAtomKind::NotFound,
        }
    );
    let m_02_i = a.morphism(i0_2, i0_2, false);
    let m_02_s = a.morphism(i0_2, str_ty, false);
    let u_set_miss = a.union([set_02, m_02_i]);
    let u_set_hit = a.union([set_02, m_02_s]);
    assert_eq!(
        classify_lookup(&mut a, u_set_miss, k9),
        LookupOutcome::AlwaysMiss
    );
    assert_eq!(
        classify_lookup(&mut a, u_set_hit, k9),
        LookupOutcome::AlwaysMiss
    );

    let dom02 =
        IntDomain::reduce(Interval::from_i64(0, 2), Congruence::top(), None).ok_or("dom")?;
    let dom25 =
        IntDomain::reduce(Interval::from_i64(2, 5), Congruence::top(), None).ok_or("dom")?;
    let a0_2 = a.array_len(int_ty, dom02);
    let a2_5 = a.array_len(int_ty, dom25);
    let inter_arr = a.inter([a0_2, a2_5]);
    assert_eq!(
        classify_lookup(&mut a, inter_arr, k3),
        LookupOutcome::AlwaysMiss
    );
    assert_eq!(
        classify_lookup(&mut a, inter_arr, int_ty),
        LookupOutcome::Fallible {
            val: int_ty,
            miss: MissAtomKind::OutOfBounds,
        }
    );
    let not_int = a.neg(int_ty);
    let not_bool = a.neg(bool_ty);
    let inter_neg = a.inter([not_int, not_bool]);
    assert_eq!(
        classify_lookup(&mut a, inter_neg, k0),
        LookupOutcome::InvalidReceiver
    );
    let u_cont = a.union([i0_1, i2_3]);
    let m_ucont = a.bounded_morphism(u_cont, u_cont, str_ty, false);
    assert_eq!(
        classify_lookup(&mut a, m_ucont, int_ty),
        LookupOutcome::Fallible {
            val: str_ty,
            miss: MissAtomKind::OutOfBounds,
        }
    );
    let u_ib = a.union([i0_1, bool_ty]);
    let m_uib = a.bounded_morphism(u_ib, u_ib, str_ty, false);
    assert_eq!(
        classify_lookup(&mut a, m_uib, int_ty),
        LookupOutcome::Fallible {
            val: str_ty,
            miss: MissAtomKind::NotFound,
        }
    );

    let ok_sym = interner.intern("ok");
    let err_sym = interner.intern("err");
    let r_open = a.range(int_ty);
    let ap_int = a.atom_payload(ok_sym, int_ty);
    let ap_inf = a.atom_payload(ok_sym, r_open);
    let a_err = a.atom(err_sym);
    let not_err = a.neg(a_err);
    let u_ir = a.union([int_ty, r_open]);
    let d_ir = a.diff(u_ir, r_open);
    assert!(is_finite_collection(&a, d_ir));
    let u_ap_r = a.union([ap_int, r_open]);
    let d_ap_r = a.diff(u_ap_r, r_open);
    assert!(is_finite_collection(&a, d_ap_r));
    let u_ap_inf_e = a.union([ap_inf, a_err]);
    let i_ap_inf = a.inter([u_ap_inf_e, not_err]);
    assert!(!is_finite_collection(&a, i_ap_inf));
    let a_ok = a.atom(ok_sym);
    let not_ok = a.neg(a_ok);
    assert!(!is_finite_collection(&a, not_ok));
    let not_arr = a.neg(arr_i);
    assert!(!is_finite_collection(&a, not_arr));
    let arr_r = a.array(r_open);
    let u_arr_fin = a.union([arr_i, arr_s]);
    let u_arr_inf = a.union([arr_r, arr_s]);
    let arr_b = a.array(bool_ty);
    let not_bool_arr = a.neg(arr_b);
    let i_arr_fin = a.inter([u_arr_fin, not_bool_arr]);
    let i_arr_inf = a.inter([u_arr_inf, not_bool_arr]);
    assert!(is_finite_collection(&a, i_arr_fin));
    assert!(!is_finite_collection(&a, i_arr_inf));

    let t1 = a.tuple([r_open, a.bool_true]);
    let t2 = a.tuple([bool_ty, int_ty]);
    let t3 = a.tuple([r_open, a.bool_false]);
    let t4 = a.tuple([str_ty, int_ty]);
    let (u12, u34) = (a.union([t1, t2]), a.union([t3, t4]));
    let cross = a.inter([u12, u34]);
    assert!(!is_finite_collection(&a, cross));
    let cross_diff = a.diff(cross, t1);
    assert_eq!(
        is_valid_key_type(&a, cross_diff),
        KeyValidity::ContainsFunction
    );
    let cross_neg = a.neg(cross);
    assert_eq!(
        is_valid_key_type(&a, cross_neg),
        KeyValidity::ContainsFunction
    );
    Ok(())
}

#[test]
fn empty_fast_set_record_dnf_and_int_set_branches() -> TestRes {
    let mut interner = Interner::new();
    let mut a = TypeArena::new();
    let (int_ty, bool_ty) = (a.int_ty, a.bool_ty);

    let even = a.int_congruence(Congruence::new(Int::from(2), Int::zero()));
    let i0_10 = a.int_interval(Interval::from_i64(0, 10));
    let even_0_10 = a.inter([even, i0_10]);
    let arr_any = a.array(int_ty);
    let f_even = a.func([even], int_ty);
    let f_even_0_10 = a.func([even_0_10], int_ty);
    let arr_f_even = a.inter([arr_any, f_even]);
    let arr_f_even_0_10 = a.inter([arr_any, f_even_0_10]);
    assert!(is_empty(&a, arr_f_even)?);
    assert!(!is_empty(&a, arr_f_even_0_10)?);
    let mut set_subs = Vec::new();
    let mut set_sups = Vec::new();
    for i in 0i64..6 {
        let lo = i * 10;
        let ks = a.int_interval(Interval::from_i64(lo, lo + 2));
        let kw = a.int_interval(Interval::from_i64(lo, lo + 5));
        set_subs.push(a.set(ks));
        set_sups.push(a.set(kw));
    }
    let su_sub = a.union(set_subs);
    let su_sup = a.union(set_sups);
    assert!(is_subtype(&a, su_sub, su_sup)?);

    let i0_5 = a.int_interval(Interval::from_i64(0, 5));
    let i3_5 = a.int_interval(Interval::from_i64(3, 5));
    let i0_2 = a.int_interval(Interval::from_i64(0, 2));
    let s0_2 = a.set(i0_2);
    let s3_5 = a.set(i3_5);
    let u_s05 = a.union([s0_2, s3_5]);
    let part_0_5 = a.morphism(i0_5, i0_5, true);
    assert!(is_subtype(&a, u_s05, part_0_5)?);
    let m_univ = a.morphism(a.any, a.any, true);
    let not_m_univ = a.neg(m_univ);
    let s_minus_m = a.inter([s0_2, not_m_univ]);
    assert!(is_empty(&a, s_minus_m)?);
    let set_i = a.set(int_ty);
    let map_i = a.map(int_ty, int_ty);
    assert!(!is_subtype(&a, set_i, map_i)?);
    let s_bool = a.set(bool_ty);
    let f_t = a.func([a.bool_true], a.bool_true);
    let s_f = a.set(a.bool_false);
    let u_sf_ft = a.union([f_t, s_f]);
    assert!(!is_subtype(&a, s_bool, u_sf_ft)?);

    let (fa, fb, fc) = (
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("c"),
    );
    let c_ab = a.closed_record([(fa, int_ty), (fb, int_ty)]);
    let o_a = a.record([(fa, i0_5)]);
    let o_b = a.record([(fb, i0_5)]);
    let o_c = a.record([(fc, int_ty)]);
    let c_a = a.closed_record([(fa, int_ty)]);
    let inter_ok = a.inter([c_ab, o_a, o_b]);
    let exp_ab = a.closed_record([(fa, i0_5), (fb, i0_5)]);
    assert_eq!(inter_ok, exp_ab);
    assert_eq!(a.inter([c_ab, o_a, c_a]), a.never);
    assert_eq!(a.inter([c_ab, o_a, o_c]), a.never);
    let c_empty = a.closed_record([]);
    let any_struct = a.any_struct;
    assert_eq!(a.inter([c_empty, any_struct, c_empty]), c_empty);

    let sh = a.diff(i0_10, i0_5);
    let sh_d1 = a.diff(sh, i3_5);
    let sh_d2 = a.diff(i0_10, sh);
    let sh_i3 = a.inter([sh, i0_10]);
    let u3 = a.union([sh_d1, sh_d2, sh_i3]);
    assert!(!normalize_dnf(&a, u3)?.int.is_syntactically_empty());

    let m3_2 = a.int_congruence(Congruence::new(Int::from(3), Int::from(2)));
    let i2 = a.int_interval(Interval::from_i64(2, 2));
    let sing_prog = a.inter([m3_2, i2]);
    assert!(is_subtype(&a, sing_prog, even)?);
    let fs_even = a.int_set(FiniteSet::from_vec(vec![
        Int::from(0),
        Int::from(4),
        Int::from(6),
    ]));
    let odd = a.int_congruence(Congruence::new(Int::from(2), Int::one()));
    let even_or_odd = a.union([even, odd]);
    assert!(is_subtype(&a, fs_even, even_or_odd)?);
    Ok(())
}

#[test]
fn projection_tracker_and_witness_edge_branches() -> TestRes {
    let mut interner = Interner::new();
    let mut a = TypeArena::new();
    let (int_ty, bool_ty, str_ty, rat_ty) = (a.int_ty, a.bool_ty, a.str_ty, a.rat_ty);
    let ok = interner.intern("ok");

    let t_ib = a.tuple([int_ty, bool_ty]);
    let i0_5 = a.int_interval(Interval::from_i64(0, 5));
    let t_05b = a.tuple([i0_5, bool_ty]);
    let t_inter = a.inter([t_ib, t_05b]);
    assert_eq!(project_tuple_elem(&mut a, t_inter, 2, 0), i0_5);
    let z = a.int_singleton(Int::zero());
    let t_zb = a.tuple([z, bool_ty]);
    let t_diff = a.diff(t_ib, t_zb);
    assert_eq!(project_tuple_elem(&mut a, t_diff, 2, 0), int_ty);
    let not_atom = a.neg(a.any_atom);
    let not_int = a.neg(int_ty);
    let neg_no_atom = a.inter([not_atom, not_int]);
    assert_eq!(project_atom_payload(&mut a, neg_no_atom, ok), a.never);

    let s_x = interner.intern("hello");
    let mut pats = PatArena::new();
    let p_sx = pats.alloc(PatNode::StrLit(s_x));
    let p_r0 = pats.alloc(PatNode::RatLit(Rat::from_int(Int::zero())));
    let p_int = pats.alloc(PatNode::Exact(int_ty));
    let p_wild = pats.alloc(PatNode::Wild);
    let p_mix_s = pats.alloc(PatNode::Or(vec![p_sx, p_int]));
    let p_mix_r = pats.alloc(PatNode::Or(vec![p_r0, p_int]));
    let u_si = a.union([str_ty, int_ty]);
    let mut tr_si = MatchTracker::new(&mut a, u_si)?;
    assert!(tr_si.check_arm(&mut a, &pats, 0, p_mix_s, false)?.reachable);
    assert!(!tr_si.check_arm(&mut a, &pats, 1, p_sx, false)?.reachable);
    let u_ri = a.union([rat_ty, int_ty]);
    let mut tr_ri = MatchTracker::new(&mut a, u_ri)?;
    assert!(tr_ri.check_arm(&mut a, &pats, 0, p_mix_r, false)?.reachable);
    assert!(!tr_ri.check_arm(&mut a, &pats, 1, p_r0, false)?.reachable);

    let mut tr_inf = MatchTracker::new(&mut a, int_ty)?;
    let five_ty = a.int_singleton(Int::from(5));
    let p0 = pats.alloc(PatNode::Exact(z));
    let p5 = pats.alloc(PatNode::Exact(five_ty));
    assert!(tr_inf.check_arm(&mut a, &pats, 0, p0, false)?.reachable);
    assert!(tr_inf.check_arm(&mut a, &pats, 1, p5, false)?.reachable);
    assert!(tr_inf.check_arm(&mut a, &pats, 2, p_wild, false)?.reachable);
    let i10_20 = a.int_interval(Interval::from_i64(10, 20));
    let i0_2 = a.int_interval(Interval::from_i64(0, 2));
    let u_gap = a.union([i0_2, i10_20]);
    let mut tr_gap = MatchTracker::new(&mut a, u_gap)?;
    assert!(tr_gap.check_arm(&mut a, &pats, 0, p0, false)?.reachable);
    assert!(tr_gap.check_arm(&mut a, &pats, 1, p_wild, false)?.reachable);

    let even = a.int_congruence(Congruence::new(Int::from(2), Int::zero()));
    let neg_bc = a.int_domain(
        IntDomain::reduce(
            Interval::from_i64(0, 4),
            Congruence::new(Int::from(2), Int::zero()),
            None,
        )
        .ok_or("dom")?,
    );
    let even_le0 = a.int_domain(
        IntDomain::reduce(
            Interval::at_most(Int::zero()),
            Congruence::new(Int::from(2), Int::zero()),
            None,
        )
        .ok_or("dom")?,
    );
    let d_bc = a.diff(even, neg_bc);
    let w_bc = find_witness(&mut a, &interner, d_bc)?;
    assert!(matches!(w_bc, Some(TypeWitness::Int(_))));
    let d_down = a.diff(even_le0, neg_bc);
    let w_down = find_witness(&mut a, &interner, d_down)?;
    assert_eq!(w_down, Some(TypeWitness::Int(Int::from(-2))));

    let d = 10usize;
    let base_cube = a.tuple(vec![bool_ty; d]);
    let mut ob = Vec::new();
    for i in 0..d {
        let mut c = vec![bool_ty; d];
        c[i] = a.bool_false;
        c[(i + 1) % d] = a.bool_true;
        ob.push(a.tuple(c));
    }
    let all_f = a.tuple(vec![a.bool_false; d]);
    let all_t = a.tuple(vec![a.bool_true; d]);
    ob.push(all_f);
    ob.push(all_t);
    let ob_u = a.union(ob);
    let covered_cube = a.diff(base_cube, ob_u);
    let _ = find_witness(&mut a, &interner, covered_cube);
    Ok(())
}
