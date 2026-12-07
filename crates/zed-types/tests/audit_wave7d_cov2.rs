//! Additional edge-branch coverage tests for Wave 7d Part 1 `zed-types` modules.

use std::error::Error;

use zed_domains::{Congruence, FiniteSet, IntDomain, Interval};
use zed_intern::Interner;
use zed_num::Int;
use zed_types::{
    KeyValidity, LookupOutcome, MatchTracker, MissAtomKind, PatArena, PatNode, TypeArena,
    TypeRefusalKind, TypeWitness, classify_lookup, find_witness, is_empty, is_finite_collection,
    is_subtype, is_valid_key_type, normalize_dnf,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn final_edge_coverage_polish() -> TestRes {
    let mut interner = Interner::new();
    let mut a = TypeArena::new();
    let (int_ty, bool_ty, str_ty, never_ty) = (a.int_ty, a.bool_ty, a.str_ty, a.never);
    let ok = interner.intern("ok");
    let red = interner.intern("red");
    let blue = interner.intern("blue");
    let fx = interner.intern("x");
    let i0_2 = a.int_interval(Interval::from_i64(0, 2));
    let i0_5 = a.int_interval(Interval::from_i64(0, 5));
    let i3_5 = a.int_interval(Interval::from_i64(3, 5));
    let i10_20 = a.int_interval(Interval::from_i64(10, 20));
    let k0 = a.int_singleton(Int::zero());

    // coll_lookup: Inter skipping InvalidReceiver, Diff non-array, contiguous Diff key, str exact key.
    let arr_i = a.array(int_ty);
    let u_ai = a.union([arr_i, int_ty]);
    let inter_mix = a.inter([u_ai, arr_i]);
    assert_eq!(
        classify_lookup(&mut a, inter_mix, k0),
        LookupOutcome::Fallible {
            val: int_ty,
            miss: MissAtomKind::OutOfBounds,
        }
    );
    let m05 = a.map(i0_5, str_ty);
    let m02 = a.map(i0_2, str_ty);
    let d_map = a.diff(m05, m02);
    assert_eq!(
        classify_lookup(&mut a, d_map, k0),
        LookupOutcome::Fallible {
            val: str_ty,
            miss: MissAtomKind::NotFound,
        }
    );
    let d_iv = a.diff(i0_5, i3_5);
    let m_div = a.bounded_morphism(d_iv, d_iv, str_ty, false);
    assert_eq!(
        classify_lookup(&mut a, m_div, int_ty),
        LookupOutcome::Fallible {
            val: str_ty,
            miss: MissAtomKind::OutOfBounds,
        }
    );
    let m_str = a.bounded_morphism(str_ty, str_ty, int_ty, false);
    assert_eq!(
        classify_lookup(&mut a, m_str, str_ty),
        LookupOutcome::Total(int_ty)
    );
    let m_str_k = a.bounded_morphism(str_ty, str_ty, int_ty, false);
    let u_si = a.union([str_ty, int_ty]);
    assert_eq!(
        classify_lookup(&mut a, m_str_k, u_si),
        LookupOutcome::Fallible {
            val: int_ty,
            miss: MissAtomKind::NotFound,
        }
    );

    // coll_rules: UniverseMinus structs in key validity & finiteness, PayloadExpr::And/Not.
    let open_rec = a.record([(fx, int_ty)]);
    let d_struct = a.diff(a.any_struct, open_rec);
    assert_eq!(
        is_valid_key_type(&a, d_struct),
        KeyValidity::ContainsFunction
    );
    assert!(!is_finite_collection(&a, d_struct));
    let ap_any = a.atom_payload(ok, a.any);
    let ap_int = a.atom_payload(ok, int_ty);
    let not_ap_int = a.neg(ap_int);
    let ap_and_not = a.inter([ap_any, not_ap_int]);
    assert!(!is_finite_collection(&a, ap_and_not));

    // empty_fast: positive lo cutoff in General IntSubBound + PureIntCoverIndex empty/upper==0.
    let even = a.int_congruence(Congruence::new(Int::from(2), Int::zero()));
    let ge10 = a.int_interval(Interval::at_least(Int::from(10)));
    let even_ge10 = a.inter([even, ge10]);
    let f_e10 = a.func([even_ge10], int_ty);
    let inter_e10 = a.inter([arr_i, f_e10]);
    assert!(is_empty(&a, inter_e10)?);
    let m_02 = a.map(i0_2, bool_ty);
    let m_35 = a.map(i3_5, bool_ty);
    let m_1020 = a.map(i10_20, bool_ty);
    let m_s = a.map(str_ty, bool_ty);
    let u_m = a.union([m_02, m_35]);
    assert!(!is_subtype(&a, u_m, m_1020)?);
    assert!(!is_subtype(&a, u_m, m_s)?);

    // int_set_index: contains_elem on unbounded cong via reduced singleton + empty uncovered +
    // early rem.is_empty + element-driven wide span.
    let i0_4 = a.int_interval(Interval::from_i64(0, 4));
    let even_0_4 = a.inter([even, i0_4]);
    let m4_0 = a.int_congruence(Congruence::new(Int::from(4), Int::zero()));
    let u_02_m4 = a.union([i0_2, m4_0]);
    assert!(is_subtype(&a, even_0_4, u_02_m4)?);
    let fs_046 = a.int_set(FiniteSet::from_vec(vec![
        Int::from(0),
        Int::from(4),
        Int::from(6),
    ]));
    let i0_6 = a.int_interval(Interval::from_i64(0, 6));
    let u_06_m4 = a.union([i0_6, m4_0]);
    assert!(is_subtype(&a, fs_046, u_06_m4)?);
    let m3_0 = a.int_congruence(Congruence::new(Int::from(3), Int::zero()));
    let u_e_m3 = a.union([even, m3_0]);
    assert!(is_subtype(&a, fs_046, u_e_m3)?);
    let fs_wide = a.int_set(FiniteSet::from_vec(vec![
        Int::from(0),
        Int::from(10_000),
        Int::from(20_000),
    ]));
    assert!(is_subtype(&a, fs_wide, even)?);

    // dnf_eval: 3-way shared compound boolean node (`*rem > 1` branch).
    let t_ii = a.tuple([int_ty, int_ty]);
    let t_zz = a.tuple([k0, k0]);
    let t_05 = a.tuple([i0_5, i0_5]);
    let t_02 = a.tuple([i0_2, i0_2]);
    let t_35 = a.tuple([i3_5, i3_5]);
    let sh_t = a.diff(t_ii, t_zz);
    let d1 = a.diff(sh_t, t_05);
    let d2 = a.diff(sh_t, t_02);
    let d3 = a.diff(sh_t, t_35);
    let u_sh3 = a.union([d1, d2, d3]);
    assert!(!normalize_dnf(&a, u_sh3)?.tuples.is_empty());

    // union_witness_scalar: downward search (`down = seed - offset`) on unbounded neg cong.
    let even_le0 = a.int_domain(
        IntDomain::reduce(
            Interval::at_most(Int::zero()),
            Congruence::new(Int::from(2), Int::zero()),
            None,
        )
        .ok_or("dom")?,
    );
    let d_e_m4 = a.diff(even_le0, m4_0);
    assert_eq!(
        find_witness(&mut a, &interner, d_e_m4)?,
        Some(TypeWitness::Int(Int::from(-2)))
    );

    // union_witness_compound: intersecting positive tuples of same & mismatched arities.
    let t_2a = a.tuple([int_ty, bool_ty]);
    let t_2b = a.tuple([i0_5, bool_ty]);
    let t_3 = a.tuple([int_ty, bool_ty, str_ty]);
    let ti_same = a.inter([t_2a, t_2b]);
    let ti_mis = a.inter([t_2a, t_3]);
    assert!(find_witness(&mut a, &interner, ti_same)?.is_some());
    assert!(find_witness(&mut a, &interner, ti_mis)?.is_none());

    // union_witness_synth: force `*branch_budget == 0` with 10-coord cube covered at last coord.
    let d = 10usize;
    let cube = a.tuple(vec![bool_ty; d]);
    let mut cov = Vec::new();
    for i in 0..(d - 1) {
        let mut bf = vec![bool_ty; d];
        bf[i] = a.bool_false;
        bf[d - 1] = a.bool_false;
        cov.push(a.tuple(bf));
        let mut bt = vec![bool_ty; d];
        bt[i] = a.bool_true;
        bt[d - 1] = a.bool_true;
        cov.push(a.tuple(bt));
    }
    // Couple the last two coordinates inconsistently (all boxes constrain 2 coords; 0 unit boxes).
    let mut opp_ft = vec![bool_ty; d];
    opp_ft[d - 2] = a.bool_false;
    opp_ft[d - 1] = a.bool_true;
    let mut opp_tf = vec![bool_ty; d];
    opp_tf[d - 2] = a.bool_true;
    opp_tf[d - 1] = a.bool_false;
    cov.push(a.tuple(opp_ft));
    cov.push(a.tuple(opp_tf));
    let cov_u = a.union(cov);
    let d_budget = a.diff(cube, cov_u);
    let budget_err = find_witness(&mut a, &interner, d_budget)
        .expect_err("exhausted coord branch budget must return deterministic TypeRefusal");
    assert_eq!(budget_err.kind, TypeRefusalKind::CoupledTupleCover);

    // union_tracker_fast & union_tracker_spans: never scrutinee, FastAtoms Wild, FastInt
    // exhausted Wild, FastInt negative probe, FastInt unbounded is_exhaustive, congruence cover.
    let tr_never = MatchTracker::new(&mut a, never_ty)?;
    assert!(tr_never.is_exhaustive(&mut a)?);
    let mut pats = PatArena::new();
    let p_wild = pats.alloc(PatNode::Wild);
    let p_neg5 = pats.alloc(PatNode::Exact(a.int_singleton(Int::from(-5))));
    let p_even = pats.alloc(PatNode::Exact(even));
    let p_op_int = pats.alloc(PatNode::Opaque(int_ty));
    let p_or_even = pats.alloc(PatNode::Or(vec![p_op_int, p_even]));
    let a_red = a.atom(red);
    let a_blue = a.atom(blue);
    let rb = a.union([a_red, a_blue]);
    let mut tr_rb = MatchTracker::new(&mut a, rb)?;
    assert!(tr_rb.check_arm(&mut a, &pats, 0, p_wild, false)?.reachable);
    assert!(tr_rb.is_exhaustive(&mut a)?);

    let mut tr_05 = MatchTracker::new(&mut a, i0_5)?;
    assert!(!tr_05.check_arm(&mut a, &pats, 0, p_neg5, false)?.reachable);
    assert!(tr_05.check_arm(&mut a, &pats, 1, p_wild, false)?.reachable);
    assert!(!tr_05.check_arm(&mut a, &pats, 2, p_wild, false)?.reachable);

    let mut tr_int_c = MatchTracker::new(&mut a, int_ty)?;
    let p_zero = pats.alloc(PatNode::Exact(k0));
    assert!(
        tr_int_c
            .check_arm(&mut a, &pats, 0, p_zero, false)?
            .reachable
    );
    assert!(!tr_int_c.is_exhaustive(&mut a)?);
    assert!(
        tr_int_c
            .check_arm(&mut a, &pats, 1, p_or_even, false)?
            .reachable
    );
    Ok(())
}

#[test]
fn remaining_tracker_witness_fast_and_union_branches() -> TestRes {
    let mut interner = Interner::new();
    let mut a = TypeArena::new();
    let (int_ty, bool_ty, str_ty, f64_ty) = (a.int_ty, a.bool_ty, a.str_ty, a.f64_ty);
    let (ok, red, blue) = (
        interner.intern("ok"),
        interner.intern("red"),
        interner.intern("blue"),
    );
    let (tag_f, val_f) = (interner.intern("tag"), interner.intern("val"));

    // union_witness_synth: >=2 bare atoms and >=2 payload atoms hit both sort closures (100% F).
    let (a_red, a_blue) = (a.atom(red), a.atom(blue));
    let u_bare2 = a.union([a_blue, a_red]);
    assert_eq!(
        find_witness(&mut a, &interner, u_bare2)?,
        Some(TypeWitness::Atom {
            name: blue,
            payload: None,
        })
    );
    let (ap_red, ap_blue) = (a.atom_payload(red, int_ty), a.atom_payload(blue, int_ty));
    let u_pay2 = a.union([ap_red, ap_blue]);
    assert!(matches!(
        find_witness(&mut a, &interner, u_pay2)?,
        Some(TypeWitness::Atom {
            name,
            payload: Some(_),
        }) if name == blue
    ));

    // empty_fast: pure_int_bounds congruence rejection + collect_covering left-only tree lookup.
    let even = a.int_congruence(Congruence::new(Int::from(2), Int::zero()));
    let mut sub_maps = Vec::new();
    let mut sup_maps = Vec::new();
    for i in 0i64..6 {
        let lo = i * 10;
        let iv_sub = a.int_interval(Interval::from_i64(lo, lo + 2));
        let iv_sup = a.int_interval(Interval::from_i64(lo, lo + 5));
        sub_maps.push(a.map(iv_sub, bool_ty));
        sup_maps.push(a.map(iv_sup, bool_ty));
    }
    let m_even = a.map(even, bool_ty);
    sub_maps.push(m_even);
    let u_m_sub = a.union(sub_maps);
    let u_m_sup = a.union(sup_maps);
    assert!(!is_subtype(&a, u_m_sub, u_m_sup)?);

    // union_tracker_fast + union: guarded FastAtoms (bare + PayloadExpr::Or), FastInt non-int +
    // guarded Pure + Pure accept with General cover, guarded FastFloat, FastRecords partial-cover
    // any_struct + guarded record + PatNode::Record with struct_ty + nested PatNode::Or.
    let mut pats = PatArena::new();
    let p_red = pats.alloc(PatNode::Atom {
        name: red,
        payload: None,
    });
    let p_bool = pats.alloc(PatNode::Exact(bool_ty));
    let p_int = pats.alloc(PatNode::Exact(int_ty));
    let p_str = pats.alloc(PatNode::Exact(str_ty));
    let p_ok_int = pats.alloc(PatNode::Atom {
        name: ok,
        payload: Some(p_int),
    });
    let p_ok_str = pats.alloc(PatNode::Atom {
        name: ok,
        payload: Some(p_str),
    });
    let p_ok_or = pats.alloc(PatNode::Or(vec![p_ok_int, p_ok_str]));
    let p_nested_or = pats.alloc(PatNode::Or(vec![p_ok_or, p_red]));

    let ap_ok_i = a.atom_payload(ok, int_ty);
    let u_atoms = a.union([a_red, a_blue, ap_ok_i]);
    let mut tr_atoms = MatchTracker::new(&mut a, u_atoms)?;
    assert!(
        tr_atoms
            .check_arm(&mut a, &pats, 0, p_nested_or, true)?
            .reachable
    );
    assert!(
        tr_atoms
            .check_arm(&mut a, &pats, 1, p_ok_or, false)?
            .reachable
    );

    let i0_10 = a.int_interval(Interval::from_i64(0, 10));
    let i0_2 = a.int_interval(Interval::from_i64(0, 2));
    let i4_6 = a.int_interval(Interval::from_i64(4, 6));
    let even_0_10 = a.inter([even, i0_10]);
    let u_02_46 = a.union([i0_2, i4_6]);
    let p_u0246 = pats.alloc(PatNode::Exact(u_02_46));
    let p_op_0_10 = pats.alloc(PatNode::Opaque(i0_10));
    let p_even_0_10 = pats.alloc(PatNode::Exact(even_0_10));
    let p_pure_acc_gen_cov = pats.alloc(PatNode::Or(vec![p_op_0_10, p_even_0_10]));
    let mut tr_int = MatchTracker::new(&mut a, i0_10)?;
    assert!(!tr_int.check_arm(&mut a, &pats, 0, p_bool, false)?.reachable);
    assert!(tr_int.check_arm(&mut a, &pats, 1, p_u0246, true)?.reachable);
    assert!(
        tr_int
            .check_arm(&mut a, &pats, 2, p_pure_acc_gen_cov, false)?
            .reachable
    );

    let mut tr_f64 = MatchTracker::new(&mut a, f64_ty)?;
    let (flo, fhi) = zed_types::FloatDomain::top(zed_types::FloatKind::F64)
        .key_range()
        .ok_or("f64 key range")?;
    let fmid = flo + (fhi - flo) / 2;
    let f1 = a.float(zed_types::FloatDomain::from_key_range(
        zed_types::FloatKind::F64,
        Some((fmid, fmid + 10)),
        false,
    ));
    let f2 = a.float(zed_types::FloatDomain::from_key_range(
        zed_types::FloatKind::F64,
        Some((fmid + 100, fmid + 110)),
        false,
    ));
    let u_f12 = a.union([f1, f2]);
    let p_uf12 = pats.alloc(PatNode::Exact(u_f12));
    assert!(tr_f64.check_arm(&mut a, &pats, 0, p_uf12, true)?.reachable);

    let green = interner.intern("green");
    let yellow = interner.intern("yellow");
    let (a_green, a_yellow) = (a.atom(green), a.atom(yellow));
    let r_red = a.record([(tag_f, a_red), (val_f, int_ty)]);
    let r_blue = a.record([(tag_f, a_blue), (val_f, bool_ty)]);
    let r_green = a.record([(tag_f, a_green), (val_f, str_ty)]);
    let r_yellow = a.record([(tag_f, a_yellow), (val_f, f64_ty)]);
    let u_recs = a.union([r_red, r_blue, r_green, r_yellow]);
    let p_rec_red = pats.alloc(PatNode::Record {
        struct_ty: Some(r_red),
        fields: vec![(val_f, p_int)],
    });
    let p_op_any = pats.alloc(PatNode::Opaque(a.any));
    let p_part_struct = pats.alloc(PatNode::Or(vec![p_op_any, p_rec_red]));
    let mut tr_rec = MatchTracker::new(&mut a, u_recs)?;
    assert!(
        tr_rec
            .check_arm(&mut a, &pats, 0, p_rec_red, true)?
            .reachable
    );
    assert!(
        tr_rec
            .check_arm(&mut a, &pats, 1, p_part_struct, false)?
            .reachable
    );
    Ok(())
}

#[test]
fn deep_nested_tuple_witness_exceeds_depth_32() -> Result<(), Box<dyn std::error::Error>> {
    let mut a = TypeArena::new();
    let interner = Interner::new();
    let mut deep_full = a.int_interval(Interval::from_i64(0, 1));
    let mut deep_cov = a.int_singleton(Int::zero());
    for _ in 0..40 {
        deep_full = a.tuple([deep_full]);
        deep_cov = a.tuple([deep_cov]);
    }
    let deep_rem = a.diff(deep_full, deep_cov);
    let deep_w = find_witness(&mut a, &interner, deep_rem)?
        .ok_or("40-deep nested tuple residual must yield concrete witness")?;
    let mut cur_w = &deep_w;
    for _ in 0..40 {
        match cur_w {
            TypeWitness::Tuple(elems) if elems.len() == 1 => cur_w = &elems[0],
            other => return Err(format!("expected concrete Tuple at depth, got {other:?}").into()),
        }
    }
    assert_eq!(*cur_w, TypeWitness::Int(Int::from(1)));
    Ok(())
}
