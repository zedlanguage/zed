//! Targeted edge-case tests for `zed-types` witness synthesis & formatting
//! covering every carrier, congruence search, record/tuple `KeepSame`, and
//! depth-cap fallback (`R2-02` `union-narrow`).

#![forbid(unsafe_code)]

use zed_domains::{Bound, Congruence, FiniteSet, IntDomain, Interval};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_types::{
    MatchTracker, PatArena, PatNode, TypeArena, TypeWitness, find_witness, find_witnesses,
    format_witness,
};

#[test]
fn witness_synthesis_and_formatting_cover_all_carriers_and_edge_shapes() {
    let mut interner = Interner::new();
    let a = interner.intern("a");
    let x = interner.intern("x");
    let y = interner.intern("y");
    let z = interner.intern("z");

    let mut arena = TypeArena::new();
    let int_ty = arena.int_ty;
    let bool_ty = arena.bool_ty;
    let str_ty = arena.str_ty;

    assert!(
        find_witnesses(&mut arena, &interner, bool_ty, 0)
            .unwrap()
            .is_empty()
    );
    assert_eq!(
        find_witnesses(&mut arena, &interner, bool_ty, 5)
            .unwrap()
            .len(),
        2
    );

    assert_eq!(format_witness(&arena, &interner, &TypeWitness::Unit), "()");
    assert_eq!(
        format_witness(
            &arena,
            &interner,
            &TypeWitness::Rat(Rat::from_int(Int::from(2)))
        ),
        "2r"
    );
    assert_eq!(
        format_witness(&arena, &interner, &TypeWitness::AnyRecord),
        "{}"
    );
    assert_eq!(
        format_witness(&arena, &interner, &TypeWitness::Tuple(Vec::new())),
        "()"
    );
    assert_eq!(
        format_witness(
            &arena,
            &interner,
            &TypeWitness::Tuple(vec![TypeWitness::Bool(true)])
        ),
        "(true,)"
    );
    let atom_tup = TypeWitness::Atom {
        name: a,
        payload: Some(Box::new(TypeWitness::Tuple(vec![
            TypeWitness::Int(Int::from(1)),
            TypeWitness::Bool(false),
        ]))),
    };
    assert_eq!(format_witness(&arena, &interner, &atom_tup), "#a(1, false)");

    let arr_ty = arena.array(int_ty);
    assert!(matches!(
        find_witness(&mut arena, &interner, arr_ty).unwrap(),
        Some(TypeWitness::TypedWild(_))
    ));
    let bytes_ty = arena.bytes_ty;
    assert_eq!(
        find_witness(&mut arena, &interner, bytes_ty).unwrap(),
        Some(TypeWitness::Bytes)
    );
    let fn_ty = arena.func([int_ty], bool_ty);
    assert!(matches!(
        find_witness(&mut arena, &interner, fn_ty).unwrap(),
        Some(TypeWitness::TypedWild(_))
    ));

    let t_ii = arena.tuple([int_ty, int_ty]);
    let all_scalars = arena.union([
        arena.unit,
        arena.bool_ty,
        arena.int_ty,
        arena.rat_ty,
        arena.f16_ty,
        arena.bf16_ty,
        arena.f32_ty,
        arena.f64_ty,
        arena.str_ty,
        arena.bytes_ty,
        arena.any_atom,
    ]);
    let non_scalar = arena.diff(arena.any, all_scalars);
    let tuples_minus = arena.diff(non_scalar, t_ii);
    let tw = find_witness(&mut arena, &interner, tuples_minus)
        .unwrap()
        .unwrap();
    assert!(matches!(tw, TypeWitness::Tuple(ref es) if es.len() >= 2));
    assert_ne!(format_witness(&arena, &interner, &tw), "()");
    let rec_x = arena.record([(x, int_ty)]);
    let any_rec_minus = arena.diff(arena.any_struct, rec_x);
    assert!(
        find_witness(&mut arena, &interner, any_rec_minus)
            .unwrap()
            .is_some()
    );

    let zero_ty2 = arena.int_singleton(Int::zero());
    let t_bi = arena.tuple([bool_ty, int_ty]);
    let t_b0 = arena.tuple([bool_ty, zero_ty2]);
    let t_keep = arena.diff(t_bi, t_b0);
    assert!(
        find_witness(&mut arena, &interner, t_keep)
            .unwrap()
            .is_some()
    );
    let t_ib = arena.tuple([int_ty, bool_ty]);
    let u_tup = arena.union([t_bi, t_ib]);
    let u_tup_diff = arena.diff(u_tup, t_b0);
    assert!(
        find_witness(&mut arena, &interner, u_tup_diff)
            .unwrap()
            .is_some()
    );

    let finite_12 = arena.int_set(FiniteSet::from_vec(vec![Int::from(1), Int::from(2)]));
    let one_ty = arena.int_singleton(Int::from(1));
    let even_dom2 = IntDomain::reduce(
        Interval::top(),
        Congruence::new(Int::from(2), Int::zero()),
        None,
    )
    .unwrap();
    let even_ty2 = arena.int_domain(even_dom2);
    let f_diff = arena.diff(finite_12, one_ty);
    assert_eq!(
        find_witness(&mut arena, &interner, f_diff).unwrap(),
        Some(TypeWitness::Int(Int::from(2)))
    );
    let finite_diff_even = arena.diff(finite_12, even_ty2);
    assert_eq!(
        find_witness(&mut arena, &interner, finite_diff_even).unwrap(),
        Some(TypeWitness::Int(Int::from(1)))
    );
    let ge5_mod3 = IntDomain::reduce(
        Interval::closed(Bound::Finite(Int::from(5)), Bound::PosInf),
        Congruence::new(Int::from(3), Int::from(1)),
        None,
    )
    .unwrap();
    let ge5_ty = arena.int_domain(ge5_mod3);
    assert_eq!(
        find_witness(&mut arena, &interner, ge5_ty).unwrap(),
        Some(TypeWitness::Int(Int::from(7)))
    );
    let neg_even_dom = IntDomain::reduce(
        Interval::closed(Bound::NegInf, Bound::Finite(Int::from(-1))),
        Congruence::new(Int::from(2), Int::zero()),
        None,
    )
    .unwrap();
    let neg_even_ty = arena.int_domain(neg_even_dom);
    let neg2_ty = arena.int_singleton(Int::from(-2));
    let neg_even_diff = arena.diff(neg_even_ty, neg2_ty);
    assert_eq!(
        find_witness(&mut arena, &interner, neg_even_diff).unwrap(),
        Some(TypeWitness::Int(Int::from(-4)))
    );
    let le_neg5 = arena.int_interval(Interval::closed(
        Bound::NegInf,
        Bound::Finite(Int::from(-5)),
    ));
    assert!(matches!(
        find_witness(&mut arena, &interner, le_neg5).unwrap(),
        Some(TypeWitness::Int(ref n)) if *n <= Int::from(-5)
    ));

    let rec_xy = arena.record([(x, int_ty), (y, bool_ty)]);
    let rec_xz = arena.record([(x, int_ty), (z, int_ty)]);
    let rec_x0 = arena.record([(x, zero_ty2)]);
    let rec_z0 = arena.record([(z, zero_ty2)]);
    let rec_y0 = arena.record([(y, arena.bool_true)]);
    let u_rec = arena.union([rec_xy, rec_xz]);
    let u_rec_diff = arena.diff(u_rec, rec_x0);
    assert!(
        find_witness(&mut arena, &interner, u_rec_diff)
            .unwrap()
            .is_some()
    );
    let rec_closed_xz = arena.closed_record([(x, int_ty), (z, int_ty)]);
    let diff_gt = arena.diff(rec_closed_xz, rec_z0);
    assert!(
        find_witness(&mut arena, &interner, diff_gt)
            .unwrap()
            .is_some()
    );
    let diff_lt = arena.diff(rec_closed_xz, rec_y0);
    assert!(
        find_witness(&mut arena, &interner, diff_lt)
            .unwrap()
            .is_some()
    );
    let closed_xz0 = arena.closed_record([(x, zero_ty2), (z, zero_ty2)]);
    let diff_closed = arena.diff(rec_closed_xz, closed_xz0);
    assert!(
        find_witness(&mut arena, &interner, diff_closed)
            .unwrap()
            .is_some()
    );

    let empty_closed = arena.closed_record(std::iter::empty());
    assert_eq!(
        find_witness(&mut arena, &interner, empty_closed).unwrap(),
        Some(TypeWitness::Record(Vec::new()))
    );

    // KeepSame on coordinate 0 (no single falsifying axis!).
    let t_bbb = arena.tuple([bool_ty, bool_ty, bool_ty]);
    let b_tt = arena.tuple([bool_ty, arena.bool_true, arena.bool_true]);
    let b_ff = arena.tuple([bool_ty, arena.bool_false, arena.bool_false]);
    let neg_pair = arena.union([b_tt, b_ff]);
    let t_keep_same = arena.diff(t_bbb, neg_pair);
    assert!(
        find_witness(&mut arena, &interner, t_keep_same)
            .unwrap()
            .is_some()
    );

    // FilterByWitness with opaque Array coordinate (`w_ty == None`) + exhausted backtrack.
    let arr_bool = arena.array(bool_ty);
    let t_ab = arena.tuple([arr_ty, bool_ty]);
    let b_a1 = arena.tuple([arr_ty, arena.bool_true]);
    let b_a2 = arena.tuple([arr_bool, arena.bool_false]);
    let neg_ab = arena.union([b_a1, b_a2]);
    let t_opaque_coord = arena.diff(t_ab, neg_ab);
    assert!(
        find_witness(&mut arena, &interner, t_opaque_coord)
            .unwrap()
            .is_some()
    );

    let t_bb2 = arena.tuple([bool_ty, bool_ty]);
    let b00 = arena.tuple([arena.bool_false, arena.bool_false]);
    let b01 = arena.tuple([arena.bool_false, arena.bool_true]);
    let b10 = arena.tuple([arena.bool_true, arena.bool_false]);
    let b11 = arena.tuple([arena.bool_true, arena.bool_true]);
    let all_bb = arena.union([b00, b01, b10, b11]);
    let empty_bb = arena.diff(t_bb2, all_bb);
    assert_eq!(find_witness(&mut arena, &interner, empty_bb).unwrap(), None);

    let mut deep_ty = int_ty;
    for _ in 0..70 {
        deep_ty = arena.tuple([deep_ty]);
    }
    assert!(
        find_witness(&mut arena, &interner, deep_ty)
            .unwrap()
            .is_some()
    );

    let odd_dom = IntDomain::reduce(
        Interval::top(),
        Congruence::new(Int::from(2), Int::one()),
        None,
    )
    .unwrap();
    let odd_ty = arena.int_domain(odd_dom);
    let finite_plus_even = arena.union([finite_12, even_ty2]);
    let gen_fin_diff = arena.diff(finite_plus_even, even_ty2);
    assert!(
        find_witness(&mut arena, &interner, gen_fin_diff)
            .unwrap()
            .is_some()
    );
    let iv_0_2 = arena.int_interval(Interval::closed(
        Bound::Finite(Int::zero()),
        Bound::Finite(Int::from(2)),
    ));
    let even_0_2 = arena.inter([even_ty2, iv_0_2]);
    let set_0_2 = arena.int_set(FiniteSet::from_vec(vec![Int::zero(), Int::from(2)]));
    let empty_gen_int = arena.diff(even_0_2, set_0_2);
    assert_eq!(
        find_witness(&mut arena, &interner, empty_gen_int).unwrap(),
        None
    );
    let empty_plus_odd = arena.union([empty_gen_int, odd_ty]);
    assert!(
        find_witness(&mut arena, &interner, empty_plus_odd)
            .unwrap()
            .is_some()
    );

    let mod4_0 = arena.int_domain(
        IntDomain::reduce(
            Interval::top(),
            Congruence::new(Int::from(4), Int::zero()),
            None,
        )
        .unwrap(),
    );
    let mod4_2 = arena.int_domain(
        IntDomain::reduce(
            Interval::top(),
            Congruence::new(Int::from(4), Int::from(2)),
            None,
        )
        .unwrap(),
    );
    let mod4_even = arena.union([mod4_0, mod4_2]);
    let empty_inf_even = arena.diff(even_ty2, mod4_even);
    assert_eq!(
        find_witness(&mut arena, &interner, empty_inf_even).unwrap(),
        None
    );
    let iv_0_10_w = arena.int_interval(Interval::closed(
        Bound::Finite(Int::zero()),
        Bound::Finite(Int::from(10)),
    ));
    let odd_in_0_10 = arena.diff(iv_0_10_w, even_ty2);
    assert_eq!(
        find_witness(&mut arena, &interner, odd_in_0_10).unwrap(),
        Some(TypeWitness::Int(Int::one()))
    );
    // Negative-direction congruence witness search (`down` branch in `search_int_clause_witness`):
    // `int[..=0] & (x mod 2 == 0) \ {0}` has seed `0` (excluded) and upper bound `0`, so only `-2` works!
    let even_le_zero = arena.int_domain(
        IntDomain::reduce(
            Interval::at_most(Int::zero()),
            Congruence::new(Int::from(2), Int::zero()),
            None,
        )
        .unwrap(),
    );
    let zero_iv = arena.int_singleton(Int::zero());
    let neg_even = arena.diff(even_le_zero, zero_iv);
    assert_eq!(
        find_witness(&mut arena, &interner, neg_even).unwrap(),
        Some(TypeWitness::Int(Int::from(-2)))
    );

    let mut tr_str = MatchTracker::new(&mut arena, str_ty).unwrap();
    let mut pats = PatArena::new();
    for (i, s) in ["", "a", "b", "c", "x", "other", "foo", "bar"]
        .into_iter()
        .enumerate()
    {
        let sym = interner.intern(s);
        let p = pats.alloc(PatNode::StrLit(sym));
        let _ = tr_str.check_arm(&mut arena, &pats, i, p, false).unwrap();
    }
    let sw = tr_str.missing_witnesses(&mut arena, &interner, 1).unwrap();
    assert_eq!(sw.len(), 1);
    assert!(matches!(&sw[0], TypeWitness::Str(s) if !s.is_empty()));
}

#[test]
fn numeric_witness_patterns_preserve_precision_and_exact_value() {
    let arena = TypeArena::new();
    let interner = Interner::new();
    for (kind, pattern) in [
        (zed_types::FloatKind::F16, "0.0f16"),
        (zed_types::FloatKind::Bf16, "0.0bf16"),
        (zed_types::FloatKind::F32, "0.0f32"),
        (zed_types::FloatKind::F64, "0.0"),
    ] {
        let w = TypeWitness::Float {
            kind,
            text: "0.0".into(),
        };
        assert_eq!(format_witness(&arena, &interner, &w), pattern);
    }
    for (n, d, pattern) in [
        (1, 2, "0.5r"),
        (-1, 40, "-0.025r"),
        (23, 20, "1.15r"),
        (7, 3, "(is rat)"),
    ] {
        let w = TypeWitness::Rat(Rat::new(Int::from(n), Int::from(d)).unwrap());
        assert_eq!(format_witness(&arena, &interner, &w), pattern);
    }
}
