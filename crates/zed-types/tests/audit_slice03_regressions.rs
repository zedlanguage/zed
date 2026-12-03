//! Regression tests for Slice 03 `zed-types` audit findings (`S3-09`, `S3-10`,
//! `S3-16`, `S3-19`, `S3-20`, `S3-21`, `S3-23`, `S3-24`, `S3-25`, `S3-26`,
//! plus `#448` `atoms` hash-table migration).

use zed_domains::{Bound, Congruence, FiniteSet, IntDomain, Interval, RefusalKind};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_types::int_set::int_diff_is_empty;
use zed_types::{
    FloatKind, LookupOutcome, MatchTracker, MissAtomKind, PatArena, PatNode, PayloadExpr, TyDoc,
    TypeArena, TypeId, TypeNode, TypeRefusalKind, TypeWitness, atom_tags, build_ty_doc,
    classify_lookup, format_type, format_witness, is_empty, is_subtype, without_atoms,
};

fn dom_iv_cong(lo: i64, hi: i64, m: i64, r: i64) -> IntDomain {
    let dom = IntDomain::reduce(
        Interval::from_i64(lo, hi),
        Congruence::new(Int::from(m), Int::from(r)),
        None,
    );
    assert!(dom.is_some());
    dom.unwrap_or_else(IntDomain::top)
}

fn dom_cong(m: i64, r: i64) -> IntDomain {
    let dom = IntDomain::reduce(
        Interval::top(),
        Congruence::new(Int::from(m), Int::from(r)),
        None,
    );
    assert!(dom.is_some());
    dom.unwrap_or_else(IntDomain::top)
}

fn dom_set(vals: &[i64]) -> IntDomain {
    let dom = IntDomain::reduce(
        Interval::top(),
        Congruence::top(),
        Some(FiniteSet::from_elements(
            vals.iter().copied().map(Int::from),
        )),
    );
    assert!(dom.is_some());
    dom.unwrap_or_else(IntDomain::top)
}

#[test]
fn s3_09_partial_negative_congruence_endpoint_splitting() {
    // Partially overlapping negative congruence leaves uncovered elements -> Ok(false), not Err.
    let pos = dom_iv_cong(0, 100, 2, 0);
    let partial = dom_iv_cong(0, 48, 4, 0);
    assert!(!int_diff_is_empty(std::slice::from_ref(&pos), &[partial]).unwrap());

    // Exact split cover across two partial ranges with empty odd gap [49..=49] -> Ok(true).
    let cover_parts = [
        dom_iv_cong(0, 48, 4, 0),
        dom_iv_cong(0, 48, 4, 2),
        dom_iv_cong(50, 100, 4, 0),
        dom_iv_cong(50, 100, 4, 2),
    ];
    assert!(int_diff_is_empty(std::slice::from_ref(&pos), &cover_parts).unwrap());

    // Mid-interval partial negative + singleton boundary segment covered by finite literal.
    let pos_small = dom_iv_cong(0, 8, 2, 0);
    let mid_neg = dom_iv_cong(2, 6, 4, 2);
    assert!(int_diff_is_empty(&[pos_small], &[mid_neg, dom_set(&[0, 4, 8])]).unwrap());

    // Coprime partial segment followed by an uncovered tail -> provably Ok(false), not Err.
    let iv_100 = IntDomain::reduce(Interval::from_i64(0, 100), Congruence::top(), None).unwrap();
    let coprime_prefix = [
        dom_iv_cong(0, 50, 2, 0),
        dom_iv_cong(0, 50, 3, 0),
        dom_iv_cong(0, 50, 3, 1),
    ];
    assert!(!int_diff_is_empty(std::slice::from_ref(&iv_100), &coprime_prefix).unwrap());

    // Coprime partial segment where remaining tail IS covered -> Err(CoprimeCongruenceCover).
    let tail_cover =
        IntDomain::reduce(Interval::from_i64(51, 100), Congruence::top(), None).unwrap();
    let mut with_tail = coprime_prefix.to_vec();
    with_tail.push(tail_cover);
    let err = int_diff_is_empty(&[iv_100], &with_tail).unwrap_err();
    assert_eq!(err.kind, TypeRefusalKind::CoprimeCongruenceCover);

    // Coarser bounded negative subtracts cleanly from finer positive progression.
    let pos_m4 = dom_iv_cong(0, 100, 4, 0);
    let neg_m2_mid = dom_iv_cong(20, 60, 2, 0);
    assert!(
        !int_diff_is_empty(
            std::slice::from_ref(&pos_m4),
            std::slice::from_ref(&neg_m2_mid)
        )
        .unwrap()
    );
    assert!(
        int_diff_is_empty(
            std::slice::from_ref(&pos_m4),
            &[
                dom_iv_cong(0, 19, 4, 0),
                neg_m2_mid,
                dom_iv_cong(61, 100, 4, 0)
            ]
        )
        .unwrap()
    );
    // Unbounded coarser negative covers bounded finer positive directly.
    assert!(int_diff_is_empty(&[pos_m4], &[dom_cong(2, 0)]).unwrap());

    // Finite positive elements against bounded + unbounded NegCongIndex (hit and miss).
    let pos_fin = dom_set(&[4, 12, 50]);
    let b_neg = dom_iv_cong(10, 20, 4, 0);
    let u_neg = dom_cong(5, 0);
    assert!(
        !int_diff_is_empty(
            std::slice::from_ref(&pos_fin),
            &[b_neg.clone(), u_neg.clone()]
        )
        .unwrap()
    );
    assert!(int_diff_is_empty(&[pos_fin], &[b_neg, u_neg, dom_set(&[4])]).unwrap());
}

#[test]
fn s3_10_finite_progression_decoupled_from_unrelated_literals() {
    let pos = IntDomain::reduce(Interval::from_i64(0, 5), Congruence::top(), None).unwrap();
    let m2 = dom_cong(2, 0);
    let m3 = dom_cong(3, 0);

    // Adding unrelated out-of-range literals {100..=105} must NOT flip Err to Ok(true).
    let base_res = int_diff_is_empty(
        std::slice::from_ref(&pos),
        &[m2.clone(), m3.clone(), dom_set(&[1, 5])],
    );
    let padded_res = int_diff_is_empty(
        std::slice::from_ref(&pos),
        &[
            m2.clone(),
            m3.clone(),
            dom_set(&[1, 5, 100, 101, 102, 103, 104, 105]),
        ],
    );
    assert_eq!(base_res, padded_res);
    assert_eq!(
        base_res.unwrap_err().kind,
        TypeRefusalKind::CoprimeCongruenceCover
    );

    // When in-range finite literals alone cover [0..=5], verdict is Ok(true) regardless of congs.
    assert!(
        int_diff_is_empty(
            std::slice::from_ref(&pos),
            &[m2.clone(), m3.clone(), dom_set(&[0, 1, 2, 3, 4, 5])]
        )
        .unwrap()
    );

    // Bounded union bound: [0..=100] has 101 ints, mod 2 (51) + mod 3 (34) = 85 < 101 -> Ok(false).
    let iv_100 = IntDomain::reduce(Interval::from_i64(0, 100), Congruence::top(), None).unwrap();
    assert!(!int_diff_is_empty(&[iv_100], &[m2, m3]).unwrap());

    // Divisor-chain + in-range finite literals work without dummy padding literals.
    let small_even = dom_iv_cong(2, 6, 2, 0);
    let mod3_cover = dom_iv_cong(0, 10, 3, 0);
    assert!(
        int_diff_is_empty(
            std::slice::from_ref(&small_even),
            &[dom_set(&[2, 4]), mod3_cover]
        )
        .unwrap()
    );
    assert!(!int_diff_is_empty(&[small_even], &[dom_set(&[2, 4, 100, 101, 102])]).unwrap());
}

#[test]
fn s3_21_contiguous_finite_and_singleton_key_miss_kind() {
    let mut arena = TypeArena::new();
    let int_ty = arena.int_ty;
    let str_ty = arena.str_ty;

    let check_miss = |a: &mut TypeArena, k: TypeId, expected: MissAtomKind| {
        let m = a.morphism(k, str_ty, false);
        assert_eq!(
            classify_lookup(a, m, int_ty),
            LookupOutcome::Fallible {
                val: str_ty,
                miss: expected
            }
        );
    };
    // 1-element interval `0..<1` (`int[0..=0]` reduces to finite singleton `{0}`) -> OutOfBounds.
    let k_single = arena.int_interval(Interval::from_i64(0, 0));
    check_miss(&mut arena, k_single, MissAtomKind::OutOfBounds);
    // Contiguous finite set `{0, 1, 2}` -> OutOfBounds.
    let k_contig = arena.int_set(FiniteSet::from_elements([
        Int::from(0),
        Int::from(1),
        Int::from(2),
    ]));
    check_miss(&mut arena, k_contig, MissAtomKind::OutOfBounds);
    // Gapped finite set `{0, 2}` -> NotFound.
    let k_gap = arena.int_set(FiniteSet::from_elements([Int::from(0), Int::from(2)]));
    check_miss(&mut arena, k_gap, MissAtomKind::NotFound);
    // Non-contiguous modular congruence -> NotFound.
    let k_even = arena.int_domain(dom_iv_cong(0, 10, 2, 0));
    check_miss(&mut arena, k_even, MissAtomKind::NotFound);
}

#[test]
fn s3_16_array_len_printing_preserves_finite_set_and_congruence() {
    let mut arena = TypeArena::new();
    let interner = Interner::new();
    let int_ty = arena.int_ty;

    let arr_set = arena.array_len(int_ty, dom_set(&[2, 4]));
    assert_eq!(format_type(&arena, &interner, arr_set), "[int; len {2, 4}]");

    let even_ge0 = IntDomain::reduce(
        Interval::at_least(Int::zero()),
        Congruence::new(Int::from(2), Int::zero()),
        None,
    )
    .unwrap();
    let arr_even = arena.array_len(int_ty, even_ge0);
    assert_eq!(
        format_type(&arena, &interner, arr_even),
        "[int; len 0.., x mod 2 == 0]"
    );

    let arr_exact = arena.array_exact_len(int_ty, 3);
    assert_eq!(format_type(&arena, &interner, arr_exact), "[int; 3]");
}

#[test]
fn s3_19_array_emptiness_propagates_domain_and_coprime_refusals() {
    let mut arena = TypeArena::new();
    let int_ty = arena.int_ty;

    // Build two huge coprime moduli whose LCM exceeds DEFAULT_CRT_MAX_BITS (4096).
    let mut pow2 = Int::one();
    for _ in 0..2050 {
        pow2 = pow2.add(&pow2);
    }
    let mut pow3 = Int::one();
    for _ in 0..1300 {
        let twice = pow3.add(&pow3);
        pow3 = twice.add(&pow3);
    }
    let dom_p2 = IntDomain::reduce(
        Interval::at_least(Int::zero()),
        Congruence::new(pow2, Int::one()),
        None,
    )
    .unwrap();
    let dom_p3 = IntDomain::reduce(
        Interval::at_least(Int::zero()),
        Congruence::new(pow3, Int::one()),
        None,
    )
    .unwrap();
    let a_p2 = arena.array_len(int_ty, dom_p2);
    let a_p3 = arena.array_len(int_ty, dom_p3);
    let a_both = arena.inter([a_p2, a_p3]);

    // meet_array_lens CRT overflow propagates Err instead of silently returning Ok(true).
    let err_meet = is_empty(&arena, a_both).unwrap_err();
    assert_eq!(
        err_meet.kind,
        TypeRefusalKind::Domain(RefusalKind::ModulusOverflow)
    );

    // overlapping meet CRT overflow propagates Err too.
    let err_sub = is_subtype(&arena, a_p2, a_p3).unwrap_err();
    assert_eq!(
        err_sub.kind,
        TypeRefusalKind::Domain(RefusalKind::ModulusOverflow)
    );

    // int_diff_is_empty CoprimeCongruenceCover propagates Err in length-partitioned cover.
    let len_ge1 = IntDomain::reduce(
        Interval::closed(Bound::Finite(Int::one()), Bound::PosInf),
        Congruence::top(),
        None,
    )
    .unwrap();
    let pos_arr = arena.array_len(int_ty, len_ge1.clone());
    let n2 = arena.array_len(int_ty, dom_cong(2, 0));
    let n3_0 = arena.array_len(int_ty, dom_cong(3, 0));
    let n3_1 = arena.array_len(int_ty, dom_cong(3, 1));
    let neg_u = arena.union([n2, n3_0, n3_1]);
    let err_cov = is_subtype(&arena, pos_arr, neg_u).unwrap_err();
    assert_eq!(err_cov.kind, TypeRefusalKind::CoprimeCongruenceCover);

    // `[never; len 1..]` is empty (elements required) even against coprime negative lengths.
    let never_arr = arena.array_len(arena.never, len_ge1);
    assert_eq!(is_subtype(&arena, never_arr, neg_u), Ok(true));
}

#[test]
fn s3_20_same_param_arrow_union_handles_empty_params() {
    let mut arena = TypeArena::new();
    let a = arena.func([arena.never], arena.int_ty);
    let b = arena.func([arena.never], arena.str_ty);
    let c = arena.func([arena.never], arena.bool_ty);
    let int_or_str = arena.union([arena.int_ty, arena.str_ty]);
    let d = arena.func([arena.never], int_or_str);
    let ab = arena.union([a, b]);
    // Per `design/04-01 §2.4` (`Fn([P], R) = P .. _ -> R`), open permission
    // `U = _` always enforces covariant codomain `R1 <: R2` even when `P2 = never`.
    assert_eq!(is_subtype(&arena, a, c), Ok(false));
    assert_eq!(is_subtype(&arena, b, c), Ok(false));
    assert_eq!(is_subtype(&arena, ab, c), Ok(false));
    assert_eq!(is_subtype(&arena, a, d), Ok(true));
    assert_eq!(is_subtype(&arena, ab, d), Ok(true));
    // Vacuous functions still inhabit `(never) -> T`.
    assert_eq!(is_empty(&arena, ab), Ok(false));

    // Non-empty identical params must still fall through cleanly to Ok(false).
    let fi = arena.func([arena.int_ty], arena.int_ty);
    let fs = arena.func([arena.int_ty], arena.str_ty);
    let fb = arena.func([arena.int_ty], arena.bool_ty);
    let fi_fs = arena.union([fi, fs]);
    assert_eq!(is_subtype(&arena, fi_fs, fb), Ok(false));
}

#[test]
fn s3_23_float_witness_formatting_uses_actual_precision() {
    let arena = TypeArena::new();
    let interner = Interner::new();
    for (kind, name) in [
        (FloatKind::F16, "f16"),
        (FloatKind::Bf16, "bf16"),
        (FloatKind::F32, "f32"),
        (FloatKind::F64, "f64"),
    ] {
        for special in ["NaN", "-inf", "+inf"] {
            let w = TypeWitness::Float {
                kind,
                text: special.to_owned(),
            };
            assert_eq!(
                format_witness(&arena, &interner, &w),
                format!("(_ is {name})")
            );
        }
    }
}

#[test]
fn s3_24_arena_overflow_refusal_and_iterative_drop_clone_eq() {
    let mut arena = TypeArena::with_max_nodes(18);
    assert!(!arena.has_overflowed());
    assert!(arena.check_capacity().is_ok());

    let mut interner = Interner::new();
    let t0 = interner.intern("a0");
    let t1 = interner.intern("a1");
    let t2 = interner.intern("a2");
    let id0 = arena.try_intern(TypeNode::Atom(t0)).unwrap();
    let _id1 = arena.try_intern(TypeNode::Atom(t1)).unwrap();

    // Next distinct node hits the cap and sets the overflow latch.
    let err = arena.try_intern(TypeNode::Atom(t2)).unwrap_err();
    assert_eq!(err.kind, TypeRefusalKind::CapacityOverflow);
    assert!(arena.has_overflowed());
    assert_eq!(
        arena.check_capacity().unwrap_err().kind,
        TypeRefusalKind::CapacityOverflow
    );
    // `try_intern(TypeNode::Neg(_))` also propagates CapacityOverflow.
    let err_neg = arena.try_intern(TypeNode::Neg(id0)).unwrap_err();
    assert_eq!(err_neg.kind, TypeRefusalKind::CapacityOverflow);
    // Semantic checks on an overflowed arena refuse rather than treating `never` as valid.
    assert_eq!(
        is_subtype(&arena, id0, arena.any).unwrap_err().kind,
        TypeRefusalKind::CapacityOverflow
    );

    // Deep iterative Drop / Clone / PartialEq on PayloadExpr, TypeWitness, and TyDoc
    // at depth 50_000 on a tiny 128 KiB stack thread (guarantees stack overflow if recursive).
    let handle = std::thread::Builder::new()
        .name("deep-iter-stack-check".to_owned())
        .stack_size(128 * 1024)
        .spawn(move || {
            const DEPTH: usize = 50_000;

            let mut pe = PayloadExpr::Pos(id0);
            for i in 0..DEPTH {
                pe = if i % 3 == 0 {
                    PayloadExpr::Not(Box::new(pe))
                } else if i % 3 == 1 {
                    PayloadExpr::Or(vec![pe, PayloadExpr::Empty])
                } else {
                    PayloadExpr::And(vec![pe, PayloadExpr::Any])
                };
            }
            let pe_clone = pe.clone();
            assert_eq!(pe, pe_clone);
            assert_ne!(pe, PayloadExpr::Empty);
            drop(pe_clone);
            drop(pe);

            let mut tw = TypeWitness::Float {
                kind: FloatKind::F32,
                text: "1.5".to_owned(),
            };
            for i in 0..DEPTH {
                tw = if i % 3 == 0 {
                    TypeWitness::Atom {
                        name: t0,
                        payload: Some(Box::new(tw)),
                    }
                } else if i % 3 == 1 {
                    TypeWitness::Tuple(vec![tw, TypeWitness::Bool(true)])
                } else {
                    TypeWitness::Record(vec![(t1, tw)])
                };
            }
            let tw_clone = tw.clone();
            assert_eq!(tw, tw_clone);
            assert_ne!(tw, TypeWitness::Unit);
            drop(tw_clone);
            drop(tw);

            let mut doc = TyDoc::Text("int".to_owned());
            for i in 0..DEPTH {
                doc = if i % 3 == 0 {
                    TyDoc::Paren(Box::new(doc))
                } else if i % 3 == 1 {
                    TyDoc::Seq(vec![doc, TyDoc::Text("".to_owned())])
                } else {
                    TyDoc::Group {
                        open: "(",
                        sep: ", ",
                        close: ")",
                        parts: vec![doc],
                    }
                };
            }
            let doc_clone = doc.clone();
            assert_eq!(doc, doc_clone);
            assert_ne!(doc, TyDoc::Text("bool".to_owned()));
            drop(doc_clone);
            drop(doc);
        })
        .unwrap();
    handle.join().unwrap();
}

#[test]
fn s3_25_s3_26_and_atoms_opt_paths_exactness() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();

    // S3-25 dnf_scalar sorted interval sweep (multi-interval A & multi-interval B with congruence).
    let a1 = arena.int_domain(dom_iv_cong(0, 10, 2, 0));
    let a2 = arena.int_domain(dom_iv_cong(20, 30, 2, 0));
    let b1 = arena.int_domain(dom_iv_cong(5, 15, 3, 0));
    let b2 = arena.int_domain(dom_iv_cong(22, 28, 3, 0));
    let u_a = arena.union([a1, a2]);
    let u_b = arena.union([b1, b2]);
    let inter_ab = arena.inter([u_a, u_b]);
    let expected = arena.int_set(FiniteSet::from_elements([Int::from(6), Int::from(24)]));
    assert_eq!(is_subtype(&arena, inter_ab, expected), Ok(true));
    assert_eq!(is_subtype(&arena, expected, inter_ab), Ok(true));

    // S3-25 empty_map filtered/deduped guarantee vs permission pairs.
    let k0_5 = arena.int_interval(Interval::from_i64(0, 5));
    let k0_10 = arena.int_interval(Interval::from_i64(0, 10));
    let m1 = arena.map(k0_5, arena.int_ty);
    let m2 = arena.map(k0_10, arena.int_ty);
    let m_inter = arena.inter([m1, m2]);
    assert_eq!(is_subtype(&arena, m_inter, m1), Ok(true));

    let bm1 = arena.bounded_morphism(k0_5, k0_10, arena.int_ty, false);
    let bm2 = arena.bounded_morphism(k0_10, k0_10, arena.int_ty, false);
    let bm_inter = arena.inter([bm1, bm2]);
    assert_eq!(is_empty(&arena, bm_inter), Ok(false));

    // S3-25 empty_fn_multi carrier-disjoint skip in pair conflict & active-disjoint checks.
    let f_int = arena.func([arena.int_ty], arena.bool_true);
    let f_str = arena.func([arena.str_ty], arena.bool_false);
    let f_bool = arena.func([arena.bool_ty], arena.unit);
    let f_all = arena.inter([f_int, f_str, f_bool]);
    assert_eq!(is_empty(&arena, f_all), Ok(false));
    let dom_u = arena.union([arena.int_ty, arena.str_ty, arena.bool_ty]);
    let f_bad = arena.func([dom_u], arena.bool_true);
    assert_eq!(is_subtype(&arena, f_all, f_bad), Ok(false));

    // S3-25 union_tracker FastHashMap Rat arms + 4-hit early stop on unreachable arms.
    let mut pats = PatArena::new();
    let rat_ty = arena.rat_ty;
    let mut tr = MatchTracker::new(&mut arena, rat_ty).unwrap();
    let r_half = Rat::new(Int::one(), Int::from(2)).unwrap();
    let p_half_a = pats.alloc(PatNode::RatLit(r_half.clone()));
    let p_half_b = pats.alloc(PatNode::RatLit(r_half));
    assert!(
        tr.check_arm(&mut arena, &pats, 0, p_half_a, false)
            .unwrap()
            .reachable
    );
    let dup = tr.check_arm(&mut arena, &pats, 1, p_half_b, false).unwrap();
    assert!(!dup.reachable);
    assert_eq!(dup.covering_arms, vec![0]);

    // S3-26 streaming cmp_doc_lex + flat left-leaning Diff Seq.
    let mut diff_chain = arena.any_atom;
    for i in 0..8 {
        let sym = interner.intern(&format!("d{i}"));
        let at = arena.atom(sym);
        diff_chain = arena.diff(diff_chain, at);
    }
    let rendered = build_ty_doc(&arena, &interner, diff_chain).render();
    assert!(rendered.starts_with("#_ \\ #d0 \\ #d1"));

    // #448 atoms FastHashSet/FastHashMap round-trip.
    let tag_e = interner.intern("err");
    let e_ty = arena.atom(tag_e);
    let mix = arena.union([arena.int_ty, e_ty]);
    assert_eq!(without_atoms(&mut arena, mix), arena.int_ty);
    assert_eq!(atom_tags(&arena, mix), vec![tag_e]);
}
