//! Focused functional, soundness, and edge-branch regression tests for
//! `zed-types` covering open-record multi-witness synthesis, `O(n log n)`
//! fast arrow disjointness, modulus-grouped integer set coverage, indexed
//! `MatchTracker` covering-arm reporting, and iterative `TyDoc` traits.

use std::error::Error;

use zed_domains::{
    Congruence, FiniteSet, FloatInterval16, FloatInterval32, FloatInterval64, FloatIntervalBf16,
    IntDomain, Interval,
};
use zed_intern::Interner;
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, Int};
use zed_types::int_set::int_diff_is_empty;
use zed_types::{
    MatchTracker, PatArena, PatNode, TyDoc, TypeArena, TypeWitness, find_witnesses, is_empty,
    is_subtype,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn open_record_multi_witness_uses_closed_subtraction() -> TestRes {
    let mut interner = Interner::new();
    let mut a = TypeArena::new();
    let fx = interner.intern("x");
    let z = a.int_singleton(Int::zero());
    let open_x0 = a.record([(fx, z)]);
    let closed_x0 = a.closed_record([(fx, z)]);
    let open_xint = a.record([(fx, a.int_ty)]);

    // Subtracting the 1st witness `{ x: 0 }` as a *closed* record leaves open
    // records with extra fields inhabited, so requesting 2 witnesses MUST yield 2
    // (reverting `closed_record` to open `record` yields only 1 witness).
    let ws_open = find_witnesses(&mut a, &interner, open_x0, 2)?;
    assert_eq!(ws_open.len(), 2);
    assert!(matches!(ws_open[0], TypeWitness::Record(ref fs) if fs.len() == 1));
    assert!(matches!(ws_open[1], TypeWitness::TypedWild(_)));

    // Open `{ x: int } \ closed {| x: 0 |}` must also yield 2 distinct witnesses.
    let diff_xi = a.diff(open_xint, closed_x0);
    let ws_xi = find_witnesses(&mut a, &interner, diff_xi, 2)?;
    assert_eq!(ws_xi.len(), 2);
    assert_ne!(ws_xi[0], ws_xi[1]);
    Ok(())
}

#[test]
fn empty_fn_fast_disjointness_and_fallbacks() -> TestRes {
    let mut interner = Interner::new();
    let mut a = TypeArena::new();

    // 1. Disjoint integer intervals, finite sets, bare/payload atoms, bools, and floats.
    let i0_2 = a.int_interval(Interval::from_i64(0, 2));
    let i5_7 = a.int_interval(Interval::from_i64(5, 7));
    let fset_9_11 = a.int_set(FiniteSet::from_vec(vec![Int::from(9), Int::from(11)]));
    let ta = interner.intern("a");
    let tb = interner.intern("b");
    let bare_a = a.atom(ta);
    let pay_a = a.atom_payload(ta, a.int_ty);
    let bare_b = a.atom(tb);
    let f16_lo = a.f16_interval(FloatInterval16::closed(
        CanonF16::from_f64(0.0),
        CanonF16::from_f64(1.0),
        false,
    ));
    let f16_hi = a.f16_interval(FloatInterval16::closed(
        CanonF16::from_f64(2.0),
        CanonF16::from_f64(3.0),
        false,
    ));
    let bf16_lo = a.bf16_interval(FloatIntervalBf16::closed(
        CanonBf16::from_f64(0.0),
        CanonBf16::from_f64(1.0),
        false,
    ));
    let f32_lo = a.f32_interval(FloatInterval32::closed(
        CanonF32::new(0.0),
        CanonF32::new(1.0),
        false,
    ));
    let f64_lo = a.f64_interval(FloatInterval64::closed(
        CanonF64::new(0.0),
        CanonF64::new(1.0),
        false,
    ));
    let f64_hi = a.f64_interval(FloatInterval64::closed(
        CanonF64::new(2.0),
        CanonF64::new(3.0),
        false,
    ));

    let disjoint_arrows = [
        a.func([a.never], a.int_ty),
        a.func([i0_2], a.bool_ty),
        a.func([i5_7], a.bool_ty),
        a.func([fset_9_11], a.bool_ty),
        a.func([bare_a], a.int_ty),
        a.func([pay_a], a.str_ty),
        a.func([bare_b], a.bool_ty),
        a.func([a.bool_true], a.int_ty),
        a.func([a.bool_false], a.str_ty),
        a.func([f16_lo], a.int_ty),
        a.func([f16_hi], a.str_ty),
        a.func([bf16_lo], a.int_ty),
        a.func([f32_lo], a.int_ty),
        a.func([f64_lo], a.int_ty),
        a.func([f64_hi], a.str_ty),
        a.func([a.str_ty], a.bool_ty),
        a.func([a.unit], a.int_ty),
    ];
    let inter_disjoint = a.inter(disjoint_arrows);
    assert_eq!(is_empty(&a, inter_disjoint), Ok(false));

    // 2-arity separated only on coordinate 1 is inhabited; mixed arity intersection is empty.
    let f2_a = a.func([a.int_ty, a.bool_true], a.int_ty);
    let f2_b = a.func([a.int_ty, a.bool_false], a.str_ty);
    let f1_c = a.func([a.int_ty], a.bool_ty);
    let inter_2arity = a.inter([f2_a, f2_b]);
    assert_eq!(is_empty(&a, inter_2arity), Ok(false));
    let inter_mixed = a.inter([f2_a, f2_b, f1_c]);
    assert_eq!(is_empty(&a, inter_mixed), Ok(true));

    // 0-arity overlapping arrows -> falls back to exact semantic conflict detection.
    let f0_a = a.func([], a.int_ty);
    let f0_b = a.func([], a.str_ty);
    let f0_inter = a.inter([f0_a, f0_b]);
    assert_eq!(is_empty(&a, f0_inter), Ok(true));

    // Fallback branches in CoordBuckets: AnyAtom + Atom, Bool + BoolLit, congruence + interval,
    // NaN float + range float, overlapping intervals, overlapping non-refined carriers.
    let even = a.int_congruence(Congruence::new(Int::from(2), Int::zero()));
    let odd = a.int_congruence(Congruence::new(Int::from(2), Int::one()));
    let f64_nan = a.f64_interval(FloatInterval64::nan_only());
    for (p1, p2, expect_empty) in [
        (a.any_atom, bare_a, true),
        (bare_a, a.any_atom, true),
        (a.bool_ty, a.bool_true, true),
        (a.bool_true, a.bool_ty, true),
        (even, i0_2, true),
        (i0_2, even, true),
        (even, odd, false),
        (f64_nan, f64_lo, false),
        (f64_lo, f64_nan, false),
        (f64_lo, f64_lo, true),
        (a.str_ty, a.str_ty, true),
        (a.any, a.int_ty, true),
    ] {
        let g1 = a.func([p1], a.int_ty);
        let g2 = a.func([p2], a.str_ty);
        let g = a.inter([g1, g2]);
        assert_eq!(is_empty(&a, g), Ok(expect_empty));
    }

    // Active-subset fast-disjoint path when `has_overlap == true` from unrelated arrows.
    let overlap_a = a.func([a.str_ty], a.bool_ty);
    let overlap_b = a.func([a.str_ty], a.any);
    let s0 = a.int_singleton(Int::from(0));
    let s1 = a.int_singleton(Int::from(1));
    let i0_1 = a.int_interval(Interval::from_i64(0, 1));
    let d0 = a.func([s0], a.bool_ty);
    let d1 = a.func([s1], a.bool_ty);
    let overloaded = a.inter([overlap_a, overlap_b, d0, d1]);
    let neg_target = a.func([i0_1], a.bool_true);
    assert_eq!(is_subtype(&a, overloaded, neg_target), Ok(false));

    // Active-subset non-disjoint fallback when `has_overlap == true` and active arrows overlap.
    let ov_target = a.func([a.str_ty], a.bool_true);
    assert_eq!(is_subtype(&a, overloaded, ov_target), Ok(false));

    // Three disjoint congruence active arrows under `has_overlap == true` force
    // `step_check_disjoint` to advance across `(0,1)`, `(0,2)`, `(1,2)` and finish disjoint.
    let c0 = a.int_congruence(Congruence::new(Int::from(4), Int::from(0)));
    let c1 = a.int_congruence(Congruence::new(Int::from(4), Int::from(1)));
    let c2 = a.int_congruence(Congruence::new(Int::from(4), Int::from(2)));
    let c3 = a.int_congruence(Congruence::new(Int::from(4), Int::from(3)));
    let fc0 = a.func([c0], a.bool_ty);
    let fc1 = a.func([c1], a.bool_ty);
    let fc2 = a.func([c2], a.bool_ty);
    let fc3 = a.func([c3], a.bool_ty);
    let cong_ov = a.inter([overlap_a, overlap_b, fc0, fc1, fc2, fc3]);
    let int_to_true = a.func([a.int_ty], a.bool_true);
    assert_eq!(is_subtype(&a, cong_ov, int_to_true), Ok(false));
    Ok(())
}

#[test]
fn int_set_cover_lcm_ap_general_and_bounded_sweep_edges() -> TestRes {
    let dom_cong = |m: i64, r: i64| {
        IntDomain::reduce(
            Interval::top(),
            Congruence::new(Int::from(m), Int::from(r)),
            None,
        )
        .unwrap()
    };
    let dom_bcong = |lo: i64, hi: i64, m: i64, r: i64| {
        IntDomain::reduce(
            Interval::from_i64(lo, hi),
            Congruence::new(Int::from(m), Int::from(r)),
            None,
        )
        .unwrap()
    };
    let dom_set = |xs: &[i64]| {
        IntDomain::reduce(
            Interval::top(),
            Congruence::top(),
            Some(FiniteSet::from_vec(
                xs.iter().copied().map(Int::from).collect(),
            )),
        )
        .unwrap()
    };

    // 1. Small-LCM prefix bitset covering wide arbitrary non-AP elements.
    let wide_non_ap = dom_set(&[0, 3, 1_000_000_002, 5_000_000_004, 9_999_999_999]);
    assert!(int_diff_is_empty(
        std::slice::from_ref(&wide_non_ap),
        &[dom_cong(2, 0), dom_cong(3, 0)]
    )?);
    assert!(!int_diff_is_empty(
        &[dom_set(&[0, 3, 7, 1_000_000_002, 5_000_000_004])],
        &[dom_cong(2, 0), dom_cong(3, 0)],
    )?);

    // 2. AP egcd stepping with non-dividing gcd skip (`step = 6`, `mod 4 == 1` skipped) +
    //    exact AP hit + small-modulus AP `else` branch.
    let ap = dom_set(&[0, 6, 12, 18, 24, 30, 36, 42, 48, 54]);
    assert!(!int_diff_is_empty(
        std::slice::from_ref(&ap),
        &[dom_cong(4, 1)]
    )?);
    assert!(int_diff_is_empty(
        std::slice::from_ref(&ap),
        &[dom_cong(4, 1), dom_cong(6, 0)]
    )?);
    assert!(int_diff_is_empty(
        &[dom_set(&[100, 107, 114, 121, 128, 135])],
        &[dom_cong(17, 15), dom_cong(7, 2)],
    )?);

    // 2b. Bigint AP (> i64::MAX step) exercises bigint `egcd` AP stepping + gcd skip.
    let big_step = Int::from(1u64 << 62).mul(&Int::from(4));
    let big_ap_elems: Vec<Int> = (0i64..8)
        .map(|k| big_step.mul(&Int::from(k)).add(&Int::one()))
        .collect();
    let big_ap = IntDomain::reduce(
        Interval::top(),
        Congruence::top(),
        Some(FiniteSet::from_vec(big_ap_elems.clone())),
    )
    .unwrap();
    let big_mod_skip = IntDomain::reduce(
        Interval::top(),
        Congruence::new(Int::from(12), Int::from(2)),
        None,
    )
    .unwrap();
    let big_mod_hit = IntDomain::reduce(
        Interval::top(),
        Congruence::new(big_step.add(&Int::from(7)), Int::one()),
        None,
    )
    .unwrap();
    let mut big_negs = vec![big_mod_skip, big_mod_hit];
    for (idx, x) in big_ap_elems.iter().enumerate().skip(1) {
        let m = Int::from(5003 + idx as i64 * 2);
        let r = x.rem_positive(&m).unwrap();
        big_negs.push(IntDomain::reduce(Interval::top(), Congruence::new(m, r), None).unwrap());
    }
    assert!(int_diff_is_empty(&[big_ap], &big_negs)?);

    // 2c. Small-LCM prefix overflow (`> 32`-bit LCM) & `mark_work > budget` break paths.
    assert!(!int_diff_is_empty(
        &[dom_set(&[1, 3, 10, 50])],
        &[dom_cong(1_048_583, 0), dom_cong(1_048_589, 0)],
    )?);
    let mut dense_negs = Vec::new();
    for (m, cnt) in [(15i64, 14), (16, 15), (17, 16)] {
        for r in 0..cnt {
            dense_negs.push(dom_cong(m, r));
        }
    }
    assert!(!int_diff_is_empty(
        &[dom_set(&[14, 15, 16, 4079])],
        &dense_negs
    )?);

    // 2d. Non-AP early `rem.is_empty()` in general modulus filtering.
    assert!(int_diff_is_empty(
        &[dom_set(&[0, 5003, 15009, 50030])],
        &[dom_cong(5003, 0), dom_cong(5009, 1)],
    )?);

    // 3. Non-AP wide-span early endpoint exit (`> 4` points, `> 4` large moduli, bounded empty).
    let non_ap_uncov = dom_set(&[1, 1_000_003, 4_000_009, 10_000_019, 25_000_033, 99_000_007]);
    let many_large = [
        dom_cong(5003, 0),
        dom_cong(5009, 0),
        dom_cong(5011, 0),
        dom_cong(5021, 0),
        dom_cong(5023, 0),
    ];
    assert!(!int_diff_is_empty(&[non_ap_uncov], &many_large)?);

    // 4. Non-AP general residue stepping & retain + bounded sweep expiration & miss.
    let non_ap_dense = dom_set(&[0, 1, 4, 9, 16, 25]);
    assert!(int_diff_is_empty(
        std::slice::from_ref(&non_ap_dense),
        &[
            dom_cong(5003, 0),
            dom_cong(5009, 1),
            dom_bcong(0, 10, 4, 0),
            dom_bcong(5, 20, 3, 0),
            dom_bcong(15, 20, 16, 0),
            dom_bcong(20, 30, 5, 0),
        ],
    )?);
    // Bounded sweep expiration: span [0..=5] expires before point 10 -> uncovered,
    // and sequential non-overlapping spans expire cleanly when subsequent span covers.
    assert!(!int_diff_is_empty(
        &[dom_set(&[2, 10])],
        &[dom_bcong(0, 5, 2, 0)],
    )?);
    assert!(int_diff_is_empty(
        &[dom_set(&[0, 2, 6, 8])],
        &[dom_bcong(0, 4, 2, 0), dom_bcong(6, 10, 2, 0)],
    )?);

    // 5. Heavy (`>= 4` residues, two moduli for sort tie-break) + light (`< 4` residues)
    //    bounded congruence `contains_elem` paths via pure-span-trimmed singletons.
    let pure_span = |lo: i64, hi: i64| {
        IntDomain::reduce(Interval::from_i64(lo, hi), Congruence::top(), None).unwrap()
    };
    let heavy_and_light = [
        dom_bcong(0, 30, 6, 0),
        dom_bcong(0, 30, 6, 1),
        dom_bcong(0, 30, 6, 2),
        dom_bcong(0, 30, 6, 3),
        dom_bcong(0, 30, 8, 0),
        dom_bcong(0, 30, 8, 1),
        dom_bcong(0, 30, 8, 2),
        dom_bcong(0, 30, 8, 3),
        dom_bcong(0, 30, 5, 4),
        dom_bcong(2, 28, 9, 5),
        dom_bcong(30, 50, 7, 1),
    ];
    let pos_prog = dom_bcong(0, 12, 4, 0);
    // Pure span [4..=12] trims `pos_prog` to singleton 0 -> hit in `bounded_heavy_by_mod`.
    let mut neg_hit_heavy = heavy_and_light.to_vec();
    neg_hit_heavy.push(pure_span(4, 12));
    assert!(int_diff_is_empty(
        std::slice::from_ref(&pos_prog),
        &neg_hit_heavy
    )?);
    // Pure spans [0..=3] & [5..=12] trim `pos_prog` to singleton 4 -> hit in `bounded_light_tree`.
    let mut neg_hit_light = heavy_and_light.to_vec();
    neg_hit_light.push(pure_span(0, 3));
    neg_hit_light.push(pure_span(5, 12));
    assert!(int_diff_is_empty(
        std::slice::from_ref(&pos_prog),
        &neg_hit_light
    )?);
    // Pure span [23..=30] trims `pos_miss` to singleton 22 -> miss in heavy & light tree leaves.
    let pos_miss = dom_bcong(22, 30, 4, 2);
    let mut neg_miss_light = heavy_and_light.to_vec();
    neg_miss_light.push(pure_span(23, 30));
    assert!(!int_diff_is_empty(&[pos_miss], &neg_miss_light)?);
    // Singleton -4 < all bounded spans -> `SpanCongTree::any_contains` early `upper == 0`.
    let pos_neg = dom_bcong(-4, 4, 4, 0);
    let mut neg_below = heavy_and_light.to_vec();
    neg_below.push(pure_span(0, 4));
    assert!(!int_diff_is_empty(&[pos_neg], &neg_below)?);
    Ok(())
}

#[test]
fn match_tracker_cover_index_exactness_all_buckets() -> TestRes {
    let mut interner = Interner::new();
    let mut a = TypeArena::new();
    let mut pats = PatArena::new();

    // 1. Exact non-truncated covering arms across 6 singletons (0..=5) covering `int[0..=5]`.
    let i0_5 = a.int_interval(Interval::from_i64(0, 5));
    let mut tr = MatchTracker::new(&mut a, i0_5)?;
    for k in 0i64..=5 {
        let tk = a.int_singleton(Int::from(k));
        let pk = pats.alloc(PatNode::Exact(tk));
        assert!(
            tr.check_arm(&mut a, &pats, k as usize, pk, false)?
                .reachable
        );
    }
    let p_all_05 = pats.alloc(PatNode::Exact(i0_5));
    let unreach_05 = tr.check_arm(&mut a, &pats, 6, p_all_05, false)?;
    assert!(!unreach_05.reachable);
    assert_eq!(unreach_05.covering_arms, vec![0, 1, 2, 3, 4, 5]);

    // 2. Disjoint & overlapping int spans + int points + unbounded/half-bounded/union/congruence queries.
    let int_ty = a.int_ty;
    let mut tr_sp = MatchTracker::new(&mut a, int_ty)?;
    let p_pt0 = pats.alloc(PatNode::Exact(a.int_singleton(Int::from(0))));
    let p_pt1 = pats.alloc(PatNode::Exact(a.int_singleton(Int::from(1))));
    let p_pt20 = pats.alloc(PatNode::Exact(a.int_singleton(Int::from(20))));
    let p_lo = pats.alloc(PatNode::Exact(
        a.int_interval(Interval::at_most(Int::from(-1))),
    ));
    let p_mid = pats.alloc(PatNode::Exact(a.int_interval(Interval::from_i64(2, 10))));
    let p_ov = pats.alloc(PatNode::Exact(a.int_interval(Interval::from_i64(5, 15))));
    let p_hi = pats.alloc(PatNode::Exact(
        a.int_interval(Interval::at_least(Int::from(16))),
    ));
    assert!(tr_sp.check_arm(&mut a, &pats, 0, p_pt0, false)?.reachable);
    assert!(tr_sp.check_arm(&mut a, &pats, 1, p_pt1, false)?.reachable);
    assert!(tr_sp.check_arm(&mut a, &pats, 2, p_pt20, false)?.reachable);
    assert!(tr_sp.check_arm(&mut a, &pats, 3, p_lo, false)?.reachable);
    assert!(tr_sp.check_arm(&mut a, &pats, 4, p_mid, false)?.reachable);
    assert!(tr_sp.check_arm(&mut a, &pats, 5, p_ov, false)?.reachable);
    assert!(tr_sp.check_arm(&mut a, &pats, 6, p_hi, false)?.reachable);
    let p_even = pats.alloc(PatNode::Exact(
        a.int_congruence(Congruence::new(Int::from(2), Int::zero())),
    ));
    let u_even = tr_sp.check_arm(&mut a, &pats, 7, p_even, false)?;
    assert!(!u_even.reachable);
    assert_eq!(u_even.covering_arms, vec![0, 2, 3, 4, 5, 6]);
    let p_ge12 = pats.alloc(PatNode::Exact(
        a.int_interval(Interval::at_least(Int::from(12))),
    ));
    let u_ge12 = tr_sp.check_arm(&mut a, &pats, 8, p_ge12, false)?;
    assert!(!u_ge12.reachable);
    assert_eq!(u_ge12.covering_arms, vec![2, 5, 6]);
    let p_le3 = pats.alloc(PatNode::Exact(
        a.int_interval(Interval::at_most(Int::from(3))),
    ));
    let u_le3 = tr_sp.check_arm(&mut a, &pats, 9, p_le3, false)?;
    assert!(!u_le3.reachable);
    assert_eq!(u_le3.covering_arms, vec![0, 1, 3, 4]);
    let p_any_int = pats.alloc(PatNode::Exact(int_ty));
    let u_any_int = tr_sp.check_arm(&mut a, &pats, 10, p_any_int, false)?;
    assert!(!u_any_int.reachable);
    assert_eq!(u_any_int.covering_arms, vec![0, 1, 2, 3, 4, 5, 6]);
    let p_pt5 = pats.alloc(PatNode::Exact(a.int_singleton(Int::from(5))));
    let u_pt5 = tr_sp.check_arm(&mut a, &pats, 11, p_pt5, false)?;
    assert!(!u_pt5.reachable);
    assert_eq!(u_pt5.covering_arms, vec![4, 5]);
    let u_two_spans = {
        let s_a = a.int_interval(Interval::from_i64(2, 3));
        let s_b = a.int_interval(Interval::from_i64(17, 18));
        let u = a.union([s_a, s_b]);
        pats.alloc(PatNode::Exact(u))
    };
    let u_union_sp = tr_sp.check_arm(&mut a, &pats, 12, u_two_spans, false)?;
    assert!(!u_union_sp.reachable);
    assert_eq!(u_union_sp.covering_arms, vec![4, 6]);

    // 3. Duplicate unreachable wildcards never accumulate into `covering_arms`.
    let bool_ty = a.bool_ty;
    let mut tr_w = MatchTracker::new(&mut a, bool_ty)?;
    let p_wild = pats.alloc(PatNode::Wild);
    assert!(tr_w.check_arm(&mut a, &pats, 0, p_wild, false)?.reachable);
    for idx in 1..=5 {
        let u = tr_w.check_arm(&mut a, &pats, idx, p_wild, false)?;
        assert!(!u.reachable);
        assert_eq!(u.covering_arms, vec![0]);
    }

    // 4. Unit, BoolLit, Atom, AtomPayload, AnyAtom, and FastDiscrimRecords buckets.
    let (ta, tb, ftag, fval) = (
        interner.intern("ta"),
        interner.intern("tb"),
        interner.intern("tag"),
        interner.intern("val"),
    );
    let a_ta = a.atom(ta);
    let a_tb_int = a.atom_payload(tb, int_ty);
    let u_mix = a.union([a.unit, bool_ty, a_ta, a_tb_int]);
    let mut tr_m = MatchTracker::new(&mut a, u_mix)?;
    let p_unit = pats.alloc(PatNode::Exact(a.unit));
    let p_bt = pats.alloc(PatNode::Exact(a.bool_true));
    let p_bf = pats.alloc(PatNode::Exact(a.bool_false));
    let p_ta = pats.alloc(PatNode::Atom {
        name: ta,
        payload: None,
    });
    let p_int_inner = pats.alloc(PatNode::Exact(int_ty));
    let p_tb = pats.alloc(PatNode::Atom {
        name: tb,
        payload: Some(p_int_inner),
    });
    for (i, p) in [p_unit, p_bt, p_bf, p_ta, p_tb].into_iter().enumerate() {
        assert!(tr_m.check_arm(&mut a, &pats, i, p, false)?.reachable);
    }
    let p_bool_ty = pats.alloc(PatNode::Exact(a.bool_ty));
    let p_any_atom = pats.alloc(PatNode::Exact(a.any_atom));
    let u_unit = tr_m.check_arm(&mut a, &pats, 5, p_unit, false)?;
    assert_eq!(u_unit.covering_arms, vec![0]);
    let u_bool = tr_m.check_arm(&mut a, &pats, 6, p_bool_ty, false)?;
    assert_eq!(u_bool.covering_arms, vec![1, 2]);
    let u_bt = tr_m.check_arm(&mut a, &pats, 7, p_bt, false)?;
    assert_eq!(u_bt.covering_arms, vec![1]);
    let u_ta = tr_m.check_arm(&mut a, &pats, 8, p_ta, false)?;
    assert_eq!(u_ta.covering_arms, vec![3]);
    let u_tb = tr_m.check_arm(&mut a, &pats, 9, p_tb, false)?;
    assert_eq!(u_tb.covering_arms, vec![4]);
    let u_any_atom = tr_m.check_arm(&mut a, &pats, 10, p_any_atom, false)?;
    assert_eq!(u_any_atom.covering_arms, vec![3, 4]);

    // Discriminated records (`>= 4` variants activates `FastDiscrimRecords`).
    let mut rec_variants = Vec::new();
    let mut rec_pats = Vec::new();
    for i in 0..4 {
        let sym = interner.intern(&format!("rv{i}"));
        let at = a.atom(sym);
        rec_variants.push(a.record([(ftag, at), (fval, a.int_ty)]));
        let pt = pats.alloc(PatNode::Atom {
            name: sym,
            payload: None,
        });
        rec_pats.push(pats.alloc(PatNode::Record {
            struct_ty: None,
            fields: vec![(ftag, pt), (fval, p_wild)],
        }));
    }
    let rec_scrut = a.union(rec_variants);
    let mut tr_r = MatchTracker::new(&mut a, rec_scrut)?;
    for (i, &rp) in rec_pats.iter().enumerate() {
        assert!(tr_r.check_arm(&mut a, &pats, i, rp, false)?.reachable);
    }
    let u_r2 = tr_r.check_arm(&mut a, &pats, 4, rec_pats[2], false)?;
    assert!(!u_r2.reachable);
    assert_eq!(u_r2.covering_arms, vec![2]);
    let u_rall = tr_r.check_arm(&mut a, &pats, 5, p_wild, false)?;
    assert!(!u_rall.reachable);
    assert_eq!(u_rall.covering_arms, vec![0, 1, 2, 3]);

    // 5. Direct single-carrier scrutinees hitting fast `BoolLit`, `Atom`, `AtomPayload`,
    //    cofinite `AnyAtom`, and non-discriminated record (`disc_records == None`) paths.
    let mut tr_bool = MatchTracker::new(&mut a, bool_ty)?;
    assert!(tr_bool.check_arm(&mut a, &pats, 0, p_bt, false)?.reachable);
    assert!(tr_bool.check_arm(&mut a, &pats, 1, p_bf, false)?.reachable);
    assert_eq!(
        tr_bool
            .check_arm(&mut a, &pats, 2, p_bt, false)?
            .covering_arms,
        vec![0]
    );

    let any_atom = a.any_atom;
    let tc = interner.intern("tc");
    let p_tc = pats.alloc(PatNode::Atom {
        name: tc,
        payload: None,
    });
    let p_tb_lo = {
        let lo = pats.alloc(PatNode::Exact(a.int_interval(Interval::from_i64(0, 5))));
        pats.alloc(PatNode::Atom {
            name: tb,
            payload: Some(lo),
        })
    };
    let p_tb_hi = {
        let hi = pats.alloc(PatNode::Exact(a.int_interval(Interval::from_i64(6, 10))));
        pats.alloc(PatNode::Atom {
            name: tb,
            payload: Some(hi),
        })
    };
    let mut tr_at = MatchTracker::new(&mut a, any_atom)?;
    assert!(tr_at.check_arm(&mut a, &pats, 0, p_ta, false)?.reachable);
    assert!(tr_at.check_arm(&mut a, &pats, 1, p_tb_lo, false)?.reachable);
    assert!(tr_at.check_arm(&mut a, &pats, 2, p_tb_hi, false)?.reachable);
    assert!(tr_at.check_arm(&mut a, &pats, 3, p_wild, false)?.reachable);
    assert_eq!(
        tr_at
            .check_arm(&mut a, &pats, 4, p_ta, false)?
            .covering_arms,
        vec![0, 3]
    );
    assert_eq!(
        tr_at
            .check_arm(&mut a, &pats, 5, p_tc, false)?
            .covering_arms,
        vec![3]
    );
    assert_eq!(
        tr_at
            .check_arm(&mut a, &pats, 6, p_tb_lo, false)?
            .covering_arms,
        vec![1, 3]
    );
    let p_not_ta = pats.alloc(PatNode::Exact(a.diff(any_atom, a_ta)));
    assert_eq!(
        tr_at
            .check_arm(&mut a, &pats, 7, p_not_ta, false)?
            .covering_arms,
        vec![1, 2, 3]
    );
    assert_eq!(
        tr_at
            .check_arm(&mut a, &pats, 8, p_any_atom, false)?
            .covering_arms,
        vec![0, 1, 2, 3]
    );

    let plain_rec = a.record([(fval, int_ty)]);
    let p_plain_rec = pats.alloc(PatNode::Record {
        struct_ty: None,
        fields: vec![(fval, p_wild)],
    });
    let mut tr_pr = MatchTracker::new(&mut a, plain_rec)?;
    assert!(
        tr_pr
            .check_arm(&mut a, &pats, 0, p_plain_rec, false)?
            .reachable
    );
    assert_eq!(
        tr_pr
            .check_arm(&mut a, &pats, 1, p_plain_rec, false)?
            .covering_arms,
        vec![0]
    );

    // 6. Over-approximated `Carrier::Unit` (`Diff(Unit | int, mu X. () | (X,))`) must not
    //    falsely blame the `()` arm when `base_hit ∩ () == never`.
    let unit_or_int = a.union([a.unit, int_ty]);
    let x0 = a.mu_var(0);
    let tx0 = a.tuple([x0]);
    let mu_body = a.union([a.unit, tx0]);
    let mu_unit = a.mu(None, mu_body)?;
    let int_only_diff = a.diff(unit_or_int, mu_unit);
    let mut tr_mu_unit = MatchTracker::new(&mut a, unit_or_int)?;
    let p_int = pats.alloc(PatNode::Exact(int_ty));
    let p_int_only_diff = pats.alloc(PatNode::Exact(int_only_diff));
    let p_unit_or_int = pats.alloc(PatNode::Exact(unit_or_int));
    assert!(
        tr_mu_unit
            .check_arm(&mut a, &pats, 0, p_unit, false)?
            .reachable
    );
    assert!(
        tr_mu_unit
            .check_arm(&mut a, &pats, 1, p_int, false)?
            .reachable
    );
    let u_no_unit = tr_mu_unit.check_arm(&mut a, &pats, 2, p_int_only_diff, false)?;
    assert!(!u_no_unit.reachable);
    assert_eq!(u_no_unit.covering_arms, vec![1]);
    let u_both_ui = tr_mu_unit.check_arm(&mut a, &pats, 3, p_unit_or_int, false)?;
    assert!(!u_both_ui.reachable);
    assert_eq!(u_both_ui.covering_arms, vec![0, 1]);
    Ok(())
}

#[test]
fn tydoc_iterative_clone_eq_and_render_edges() {
    let g_empty = TyDoc::Group {
        open: "[",
        sep: ", ",
        close: "]",
        parts: Vec::new(),
    };
    let g_one = TyDoc::Group {
        open: "[",
        sep: ", ",
        close: "]",
        parts: vec![TyDoc::Text("int".to_owned())],
    };
    let g_two = TyDoc::Group {
        open: "[",
        sep: ", ",
        close: "]",
        parts: vec![
            TyDoc::Text("int".to_owned()),
            TyDoc::Text("bool".to_owned()),
        ],
    };
    let g_diff_sep = TyDoc::Group {
        open: "[",
        sep: " | ",
        close: "]",
        parts: vec![
            TyDoc::Text("int".to_owned()),
            TyDoc::Text("bool".to_owned()),
        ],
    };
    let seq = TyDoc::Seq(vec![g_empty.clone(), g_one.clone(), g_two.clone()]);
    let paren = TyDoc::Paren(Box::new(seq.clone()));

    assert_eq!(g_empty.render(), "[]");
    assert_eq!(g_one.render(), "[int]");
    assert_eq!(g_two.render(), "[int, bool]");
    assert_eq!(paren.render(), "([][int][int, bool])");
    assert_eq!(paren.rendered_len(), paren.render().len());
    assert_eq!(paren, paren.clone());
    assert_ne!(g_two, g_diff_sep);
    assert!(format!("{paren:?}").contains("Paren"));
    assert_ne!(g_one, g_two);
    assert_ne!(seq, g_one);
    assert_ne!(TyDoc::Text("a".to_owned()), TyDoc::Text("b".to_owned()));
}
