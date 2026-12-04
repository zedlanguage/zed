//! Wave 7d Part 1 collection rules, printing, `MatchTracker`, and witness
//! synthesis regression tests for `zed-types` (`A3-01`, `A3-11`/`C3-04`,
//! `A3-18`, `C3-15`, `A3-23`/`C3-11`, `C3-09`, `C3-12`, `A3-19`/`C3-14`,
//! `A3-20`, `A3-21`).

use std::error::Error;

use zed_domains::{Congruence, FiniteSet, IntDomain, Interval};
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_types::{
    FloatKind, KeyValidity, LookupOutcome, MatchTracker, MissAtomKind, PatArena, PatNode,
    TypeArena, TypeWitness, WitnessHints, classify_lookup, find_witness, find_witnesses_with_hints,
    format_type, format_witness, is_finite_collection, is_subtype, is_valid_key_type,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn a3_01_opaque_arm_does_not_clear_fast_trackers() -> TestRes {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let (red, blue, tag_f) = (
        interner.intern("red"),
        interner.intern("blue"),
        interner.intern("tag"),
    );
    let (a_red, a_blue) = (arena.atom(red), arena.atom(blue));
    let rb = arena.union([a_red, a_blue]);

    let mut pats = PatArena::new();
    let p_opaque = pats.alloc(PatNode::Opaque(arena.any));
    let p_red = pats.alloc(PatNode::Atom {
        name: red,
        payload: None,
    });
    let p_blue = pats.alloc(PatNode::Atom {
        name: blue,
        payload: None,
    });
    let mut tr_atoms = MatchTracker::new(&mut arena, rb)?;
    assert!(
        tr_atoms
            .check_arm(&mut arena, &pats, 0, p_opaque, false)?
            .reachable
    );
    assert!(!tr_atoms.is_exhaustive(&mut arena)?);
    assert!(
        tr_atoms
            .check_arm(&mut arena, &pats, 1, p_blue, false)?
            .reachable
    );
    assert!(!tr_atoms.is_exhaustive(&mut arena)?);
    let p_or_atom = pats.alloc(PatNode::Or(vec![p_opaque, p_red]));
    assert!(
        tr_atoms
            .check_arm(&mut arena, &pats, 2, p_or_atom, false)?
            .reachable
    );
    assert!(tr_atoms.is_exhaustive(&mut arena)?);

    let i0_10 = arena.int_interval(Interval::from_i64(0, 10));
    let five_ty = arena.int_singleton(Int::from(5));
    let mut tr_int = MatchTracker::new(&mut arena, i0_10)?;
    let p_five = pats.alloc(PatNode::Exact(five_ty));
    let p_or_int = pats.alloc(PatNode::Or(vec![p_opaque, p_five]));
    assert!(
        tr_int
            .check_arm(&mut arena, &pats, 0, p_opaque, false)?
            .reachable
    );
    assert!(!tr_int.is_exhaustive(&mut arena)?);
    assert!(
        tr_int
            .check_arm(&mut arena, &pats, 1, p_or_int, false)?
            .reachable
    );
    assert!(!tr_int.is_exhaustive(&mut arena)?);
    assert!(
        !tr_int
            .check_arm(&mut arena, &pats, 2, p_five, false)?
            .reachable
    );

    let (r_red, r_blue) = (
        arena.record([(tag_f, a_red)]),
        arena.record([(tag_f, a_blue)]),
    );
    let rec_u = arena.union([r_red, r_blue]);
    let mut tr_rec = MatchTracker::new(&mut arena, rec_u)?;
    let p_r_red = pats.alloc(PatNode::Record {
        struct_ty: None,
        fields: vec![(tag_f, p_red)],
    });
    let p_r_blue = pats.alloc(PatNode::Record {
        struct_ty: None,
        fields: vec![(tag_f, p_blue)],
    });
    let p_or_rec = pats.alloc(PatNode::Or(vec![p_opaque, p_r_red]));
    assert!(
        tr_rec
            .check_arm(&mut arena, &pats, 0, p_opaque, false)?
            .reachable
    );
    assert!(!tr_rec.is_exhaustive(&mut arena)?);
    assert!(
        tr_rec
            .check_arm(&mut arena, &pats, 1, p_or_rec, false)?
            .reachable
    );
    assert!(!tr_rec.is_exhaustive(&mut arena)?);
    assert!(
        tr_rec
            .check_arm(&mut arena, &pats, 2, p_r_blue, false)?
            .reachable
    );
    assert!(tr_rec.is_exhaustive(&mut arena)?);
    Ok(())
}

#[test]
fn a3_11_c3_04_a3_18_c3_15_a3_23_coll_rules_and_printing() -> TestRes {
    let mut interner = Interner::new();
    let mut a = TypeArena::new();
    let x = interner.intern("x");
    let (int_ty, str_ty, bool_ty) = (a.int_ty, a.str_ty, a.bool_ty);

    // Open records `{ x: T, .. }` admit arbitrary extra fields (including `Fn`,
    // `NaN`, infinite `Range`), so `is_valid_key_type` and `is_finite_collection`
    // MUST reject open records while accepting closed records (`!rec.open`).
    let open_rec = a.record([(x, int_ty)]);
    let closed_rec = a.closed_record([(x, int_ty)]);
    assert_eq!(
        is_valid_key_type(&a, open_rec),
        KeyValidity::ContainsFunction
    );
    assert_eq!(is_valid_key_type(&a, closed_rec), KeyValidity::Valid);
    assert!(!is_finite_collection(&a, open_rec) && is_finite_collection(&a, closed_rec));
    let f_ii = a.func([int_ty], int_ty);
    let (closed_fn_rec, closed_f64_rec) = (
        a.closed_record([(x, f_ii)]),
        a.closed_record([(x, a.f64_ty)]),
    );
    assert_eq!(
        is_valid_key_type(&a, closed_fn_rec),
        KeyValidity::ContainsFunction
    );
    assert_eq!(
        is_valid_key_type(&a, closed_f64_rec),
        KeyValidity::MayContainNan(zed_types::FloatKind::F64)
    );
    assert!(!is_finite_collection(&a, closed_fn_rec));
    assert_eq!(
        is_valid_key_type(&a, a.any_struct),
        KeyValidity::ContainsFunction
    );
    assert!(!is_finite_collection(&a, a.any_struct));
    let set_open = a.set(open_rec);
    let set_closed = a.set(closed_rec);
    assert!(!is_finite_collection(&a, set_open));
    assert!(is_finite_collection(&a, set_closed));
    let (open_f64_rec, open_fn_rec) = (a.record([(x, a.f64_ty)]), a.record([(x, f_ii)]));
    assert_eq!(
        zed_types::coll_rules::is_valid_key_type_declared_fields(&a, open_rec),
        KeyValidity::Valid
    );
    assert_eq!(
        zed_types::coll_rules::is_valid_key_type_declared_fields(&a, open_f64_rec),
        KeyValidity::MayContainNan(zed_types::FloatKind::F64)
    );
    assert_eq!(
        zed_types::coll_rules::is_valid_key_type_declared_fields(&a, open_fn_rec),
        KeyValidity::ContainsFunction
    );
    let not_int = a.neg(int_ty);
    assert!(!is_finite_collection(&a, a.any));
    assert!(!is_finite_collection(&a, a.any_atom));
    assert!(!is_finite_collection(&a, not_int));

    let r_open = a.range(int_ty);
    let r_fin = a.finite_range(int_ty);
    let not_r_fin = a.neg(r_fin);
    let r_inf_narrow = a.inter([r_open, not_r_fin]);
    assert!(!is_finite_collection(&a, r_inf_narrow));
    let f_ii = a.func([int_ty], int_ty);
    let u_if = a.union([int_ty, f_ii]);
    let narrowed_int = a.inter([u_if, int_ty]);
    assert!(is_finite_collection(&a, narrowed_int));
    let set_i = a.set(int_ty);
    let exact_set = a.inter([set_i, f_ii]);
    assert_eq!(is_valid_key_type(&a, exact_set), KeyValidity::Valid);

    let t1 = a.tuple([int_ty, a.bool_true]);
    let t2 = a.tuple([bool_ty, int_ty]);
    let t3 = a.tuple([int_ty, a.bool_false]);
    let t4 = a.tuple([str_ty, int_ty]);
    let tf = a.tuple([a.f32_ty, a.bool_true]);
    let (u12, u34, uf2) = (a.union([t1, t2]), a.union([t3, t4]), a.union([tf, t2]));
    let cross_no_float = a.inter([u12, u34]);
    let cross_f32 = a.inter([uf2, u34]);
    assert_eq!(
        is_valid_key_type(&a, cross_no_float),
        KeyValidity::ContainsFunction
    );
    assert_eq!(
        is_valid_key_type(&a, cross_f32),
        KeyValidity::MayContainNan(FloatKind::F32)
    );

    let set_01 = a.int_set(FiniteSet::from_vec(vec![Int::from(0), Int::from(1)]));
    let iv_01 = a.int_interval(Interval::from_i64(0, 1));
    let bm_equiv = a.bounded_morphism(set_01, iv_01, str_ty, false);
    assert_eq!(
        classify_lookup(&mut a, bm_equiv, int_ty),
        LookupOutcome::Fallible {
            val: str_ty,
            miss: MissAtomKind::OutOfBounds,
        }
    );

    let arr = a.array(int_ty);
    let arr0 = a.array_exact_len(int_ty, 0);
    let arr3 = a.array_exact_len(int_ty, 3);
    let arr5 = a.array_exact_len(int_ty, 5);
    let not_arr0 = a.neg(arr0);
    let arr_ne_diff = a.diff(arr, arr0);
    let arr_ne_inter = a.inter([arr, not_arr0]);
    let k0 = a.int_singleton(Int::zero());
    assert_eq!(
        classify_lookup(&mut a, arr_ne_diff, k0),
        LookupOutcome::Total(int_ty)
    );
    assert_eq!(
        classify_lookup(&mut a, arr_ne_inter, k0),
        LookupOutcome::Total(int_ty)
    );
    assert_eq!(
        classify_lookup(&mut a, exact_set, int_ty),
        LookupOutcome::Total(int_ty)
    );
    let (u_arr30, u_arr35) = (a.union([arr3, arr0]), a.union([arr3, arr5]));
    assert_eq!(
        classify_lookup(&mut a, u_arr30, k0),
        LookupOutcome::Fallible {
            val: int_ty,
            miss: MissAtomKind::OutOfBounds,
        }
    );
    assert_eq!(
        classify_lookup(&mut a, u_arr35, k0),
        LookupOutcome::Total(int_ty)
    );

    let u_is = a.union([int_ty, str_ty]);
    let part_u = a.morphism(u_is, bool_ty, true);
    let exact_u = a.morphism(u_is, bool_ty, false);
    assert_eq!(
        format_type(&a, &interner, part_u),
        "(int | Utf8String) ->? bool"
    );
    assert_eq!(
        format_type(&a, &interner, exact_u),
        "(int | Utf8String) .. (int | Utf8String) -> bool"
    );
    Ok(())
}

#[test]
fn c3_09_c3_12_a3_19_a3_20_a3_21_tracker_and_witnesses() -> TestRes {
    let mut interner = Interner::new();
    let mut a = TypeArena::new();
    let (str_ty, rat_ty) = (a.str_ty, a.rat_ty);

    let (s_a, s_b, s_empty, tag) = (
        interner.intern("a"),
        interner.intern("b"),
        interner.intern(""),
        interner.intern("tag"),
    );
    let mut pats = PatArena::new();
    let (p_sa, p_sb, p_se) = (
        pats.alloc(PatNode::StrLit(s_a)),
        pats.alloc(PatNode::StrLit(s_b)),
        pats.alloc(PatNode::StrLit(s_empty)),
    );
    let p_or_ab = pats.alloc(PatNode::Or(vec![p_sa, p_sb]));
    let p_or_ex = pats.alloc(PatNode::Or(vec![p_se, p_sa]));
    let mut tr_s = MatchTracker::new(&mut a, str_ty)?;
    assert!(tr_s.check_arm(&mut a, &pats, 0, p_or_ab, false)?.reachable);
    let dup_a = tr_s.check_arm(&mut a, &pats, 1, p_sa, false)?;
    assert!(!dup_a.reachable && dup_a.covering_arms == vec![0]);
    assert!(tr_s.check_arm(&mut a, &pats, 2, p_or_ex, false)?.reachable);
    let ws = tr_s.missing_witnesses(&mut a, &interner, 1)?;
    assert_eq!(ws.len(), 1);
    let w_txt = format_witness(&a, &interner, &ws[0]);
    assert!(w_txt != "\"\"" && w_txt != "\"a\"");

    let (p_r0, p_r1) = (
        pats.alloc(PatNode::RatLit(Rat::from_int(Int::zero()))),
        pats.alloc(PatNode::RatLit(Rat::from_int(Int::one()))),
    );
    let p_or_r = pats.alloc(PatNode::Or(vec![p_r0, p_r1]));
    let mut tr_r = MatchTracker::new(&mut a, rat_ty)?;
    assert!(tr_r.check_arm(&mut a, &pats, 0, p_or_r, false)?.reachable);
    let dup_r = tr_r.check_arm(&mut a, &pats, 1, p_r0, false)?;
    assert!(!dup_r.reachable && dup_r.covering_arms == vec![0]);

    let ap_ty = a.atom_payload(tag, str_ty);
    let p_dup_or = pats.alloc(PatNode::Or(vec![p_sa, p_sa]));
    let p_tag_or = pats.alloc(PatNode::Atom {
        name: tag,
        payload: Some(p_dup_or),
    });
    let tr_ap = MatchTracker::new(&mut a, ap_ty)?;
    let snap = tr_ap.snapshot(&mut a);
    assert!(MatchTracker::check_or_alt_reachable(
        &mut a, &pats, &snap, p_tag_or, p_dup_or, 0, str_ty
    )?);
    assert!(!MatchTracker::check_or_alt_reachable(
        &mut a, &pats, &snap, p_tag_or, p_dup_or, 1, str_ty
    )?);

    let i0_30 = a.int_interval(Interval::from_i64(0, 30));
    let mut tr_holes = MatchTracker::new(&mut a, i0_30)?;
    for k in 0i64..20 {
        let tk = a.int_singleton(Int::from(k));
        let pk = pats.alloc(PatNode::Exact(tk));
        assert!(
            tr_holes
                .check_arm(&mut a, &pats, k as usize, pk, false)?
                .reachable
        );
    }
    let p_wild = pats.alloc(PatNode::Wild);
    let catch = tr_holes.check_arm(&mut a, &pats, 20, p_wild, false)?;
    let i20_30 = a.int_interval(Interval::from_i64(20, 30));
    assert!(is_subtype(&a, catch.matched_ty, i20_30)? && is_subtype(&a, i20_30, catch.matched_ty)?);

    let even_le_neg = IntDomain::reduce(
        Interval::at_most(Int::from(-8192)),
        Congruence::new(Int::from(2), Int::zero()),
        None,
    )
    .ok_or("inhabited")?;
    let t_neg_even = a.int_domain(even_le_neg);
    assert_eq!(
        find_witness(&mut a, &interner, t_neg_even)?,
        Some(TypeWitness::Int(Int::from(-8192)))
    );

    let even_all = a.int_congruence(Congruence::new(Int::from(2), Int::zero()));
    let big_hole = a.int_interval(Interval::from_i64(-100_000, 100_000));
    let even_minus_big = a.diff(even_all, big_hole);
    let w_big = find_witness(&mut a, &interner, even_minus_big)?.ok_or("witness")?;
    assert!(matches!(
        w_big,
        TypeWitness::Int(ref n)
            if (n == &Int::from(-100_002) || n == &Int::from(100_002))
    ));

    let mut excl_strs = FastHashSet::default();
    for s in ["", "a", "b", "c", "x", "other"] {
        excl_strs.insert(interner.intern(s));
    }
    for i in 0..1026 {
        excl_strs.insert(interner.intern(&format!("s{i}")));
    }
    let excl_rats: Vec<Rat> = (0..1026).map(|k| Rat::from_int(Int::from(k))).collect();
    let hints = WitnessHints {
        excluded_strs: &excl_strs,
        excluded_rats: &excl_rats,
    };
    assert_eq!(
        find_witnesses_with_hints(&mut a, &interner, str_ty, &hints, 1)?,
        vec![TypeWitness::Str("s1026".to_owned())]
    );
    assert_eq!(
        find_witnesses_with_hints(&mut a, &interner, rat_ty, &hints, 1)?,
        vec![TypeWitness::Rat(Rat::from_int(Int::from(1026)))]
    );

    let fx = interner.intern("x");
    let z = a.int_singleton(Int::zero());
    let (open_x0, closed_x0, open_xint) = (
        a.record([(fx, z)]),
        a.closed_record([(fx, z)]),
        a.record([(fx, a.int_ty)]),
    );
    let diff_oc = a.diff(open_x0, closed_x0);
    assert!(matches!(
        find_witness(&mut a, &interner, diff_oc)?,
        Some(TypeWitness::TypedWild(_))
    ));
    let diff_xi = a.diff(open_xint, closed_x0);
    let w_xi = find_witness(&mut a, &interner, diff_xi)?.ok_or("witness")?;
    assert!(matches!(
        w_xi,
        TypeWitness::Record(ref fs) if fs.len() == 1 && fs[0].1 != TypeWitness::Int(Int::zero())
    ));

    let d = 14usize;
    let base_tup = a.tuple(vec![a.bool_ty; d]);
    let mut neg_boxes = Vec::with_capacity(d);
    for i in 0..d {
        let mut coords = vec![a.bool_ty; d];
        coords[i] = a.bool_false;
        neg_boxes.push(a.tuple(coords));
    }
    let neg_u = a.union(neg_boxes);
    let deep_diff = a.diff(base_tup, neg_u);
    assert!(find_witness(&mut a, &interner, deep_diff)?.is_some());
    Ok(())
}
