//! Targeted edge-case tests for `arena_ops`, `atoms`, `float_domain`, and `int_set`.

use std::cmp::Ordering;

use zed_domains::{
    Bound, Congruence, FiniteSet, FloatInterval16, FloatInterval32, FloatInterval64,
    FloatIntervalBf16, IntDomain, Interval,
};
use zed_intern::Interner;
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, Int};
use zed_types::float_domain::{
    FloatDomain, FloatKind, float_diff_is_empty, float_unions_intersect,
};
use zed_types::int_set::{IntSpan, cmp_int_domain, int_diff_is_empty, spans_covered_by};
use zed_types::{
    TypeArena, TypeRefusalKind, atom_tags, extract_atoms, without_atom_tag, without_atoms,
};

fn dom_iv(lo: i64, hi: i64) -> IntDomain {
    let dom = IntDomain::reduce(Interval::from_i64(lo, hi), Congruence::top(), None);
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

fn dom_iv_cong(lo: i64, hi: i64, m: i64, r: i64) -> IntDomain {
    let dom = IntDomain::reduce(
        Interval::from_i64(lo, hi),
        Congruence::new(Int::from(m), Int::from(r)),
        None,
    );
    assert!(dom.is_some());
    dom.unwrap_or_else(IntDomain::top)
}

fn dom_set(vals: &[i64]) -> IntDomain {
    let fs = FiniteSet::from_elements(vals.iter().copied().map(Int::from));
    let dom = IntDomain::reduce(Interval::top(), Congruence::top(), Some(fs));
    assert!(dom.is_some());
    dom.unwrap_or_else(IntDomain::top)
}

#[test]
fn arena_ops_atoms_and_float_domains_cover_all_precision_paths() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();

    assert_eq!(arena.union([]), arena.never);
    assert_eq!(arena.inter([]), arena.any);
    assert_eq!(arena.union([arena.never, arena.int_ty]), arena.int_ty);
    assert_eq!(arena.union([arena.any, arena.int_ty]), arena.any);
    assert_eq!(arena.inter([arena.any, arena.int_ty]), arena.int_ty);
    let not_int = arena.neg(arena.int_ty);
    assert_eq!(arena.union([arena.int_ty, not_int]), arena.any);

    let s1 = interner.intern("k1");
    let s2 = interner.intern("k2");
    let s3 = interner.intern("k3");
    let a1 = arena.atom(s1);
    let a2 = arena.atom(s2);
    let a3 = arena.atom(s3);
    let u12 = arena.union([a1, a2]);
    assert_eq!(arena.union([u12, a3]), arena.union([a1, a2, a3]));
    let n1 = arena.neg(a1);
    let n2 = arena.neg(a2);
    let n3 = arena.neg(a3);
    let i12 = arena.inter([n1, n2]);
    assert_eq!(arena.inter([i12, n3]), arena.inter([n1, n2, n3]));

    let iv1_5 = arena.int_interval(Interval::from_i64(1, 5));
    let fs0_10 = arena.int_set(FiniteSet::from_elements([
        Int::from(0i64),
        Int::from(10i64),
    ]));
    let merged_u = arena.union([iv1_5, fs0_10]);
    let i0 = arena.int_singleton(Int::from(0i64));
    let i7 = arena.int_singleton(Int::from(7i64));
    let i10 = arena.int_singleton(Int::from(10i64));
    assert!(arena.try_is_subtype(i0, merged_u).unwrap());
    assert!(arena.try_is_subtype(i10, merged_u).unwrap());
    assert!(!arena.try_is_subtype(i7, merged_u).unwrap());

    assert_eq!(
        arena.inter([arena.bool_true, arena.bool_false]),
        arena.never
    );
    assert_eq!(
        arena.inter([arena.bool_ty, arena.bool_true]),
        arena.bool_true
    );
    assert_eq!(arena.inter([arena.bool_ty, arena.bool_ty]), arena.bool_ty);
    let r0_5 = arena.int_interval(Interval::from_i64(0, 5));
    let r6_9 = arena.int_interval(Interval::from_i64(6, 9));
    assert_eq!(arena.inter([r0_5, r6_9]), arena.never);
    assert_eq!(arena.diff(r0_5, arena.bool_ty), r0_5);
    assert_eq!(arena.diff(arena.int_ty, arena.never), arena.int_ty);

    let ap_t = arena.atom_payload(s1, arena.bool_true);
    let ap_f = arena.atom_payload(s1, arena.bool_false);
    assert_eq!(arena.inter([ap_t, ap_f]), arena.never);

    assert_eq!(FloatKind::F16.name(), "f16");
    assert_eq!(FloatKind::Bf16.name(), "bf16");
    assert_eq!(FloatKind::F32.name(), "f32");
    assert_eq!(FloatKind::F64.name(), "f64");

    let f16_a = FloatDomain::F16(FloatInterval16::closed(
        CanonF16::from_f64(0.0),
        CanonF16::from_f64(2.0),
        false,
    ));
    let f16_b = FloatDomain::F16(FloatInterval16::closed(
        CanonF16::from_f64(1.0),
        CanonF16::from_f64(3.0),
        true,
    ));
    let bf_a = FloatDomain::Bf16(FloatIntervalBf16::closed(
        CanonBf16::from_f64(0.0),
        CanonBf16::from_f64(2.0),
        false,
    ));
    let bf_b = FloatDomain::Bf16(FloatIntervalBf16::closed(
        CanonBf16::from_f64(1.0),
        CanonBf16::from_f64(3.0),
        true,
    ));
    let f32_a = FloatDomain::F32(FloatInterval32::closed(
        CanonF32::new(0.0),
        CanonF32::new(2.0),
        false,
    ));
    let f32_b = FloatDomain::F32(FloatInterval32::closed(
        CanonF32::new(1.0),
        CanonF32::new(3.0),
        true,
    ));
    let f64_a = FloatDomain::F64(FloatInterval64::closed(
        CanonF64::new(0.0),
        CanonF64::new(2.0),
        false,
    ));
    let f64_b = FloatDomain::F64(FloatInterval64::closed(
        CanonF64::new(3.0),
        CanonF64::new(4.0),
        false,
    ));
    let f64_empty = FloatDomain::F64(FloatInterval64::empty());

    assert!(f16_a.meet(f16_b).is_some());
    assert!(bf_a.meet(bf_b).is_some());
    assert!(f32_a.meet(f32_b).is_some());
    assert!(f64_a.meet(f64_b).is_none());
    assert!(f16_a.is_subset_of(FloatDomain::top(FloatKind::F16)));
    assert!(bf_a.is_subset_of(FloatDomain::top(FloatKind::Bf16)));
    assert!(f32_a.is_subset_of(FloatDomain::top(FloatKind::F32)));
    assert!(FloatDomain::from_key_range(FloatKind::Bf16, bf_a.key_range(), true).may_nan());
    assert_eq!(
        FloatDomain::from_key_range(FloatKind::F32, f32_a.key_range(), false).kind(),
        FloatKind::F32
    );
    let f64_nan_diff = FloatDomain::F64(FloatInterval64::closed(
        CanonF64::new(0.0),
        CanonF64::new(2.0),
        true,
    ));
    assert_eq!(f64_a.cmp_canonical(f64_nan_diff), Ordering::Less);

    let tf16a = arena.float(f16_a);
    let tf16b = arena.float(f16_b);
    let tbfa = arena.float(bf_a);
    let tbfb = arena.float(bf_b);
    let tf32a = arena.float(f32_a);
    let tf32b = arena.float(f32_b);
    let tf64a = arena.float(f64_a);
    let tf64b = arena.float(f64_b);
    let _ = arena.union([tf16a, tf16b, tbfa, tbfb, tf32a, tf32b, tf64a, tf64b]);
    assert_eq!(arena.inter([tf64a, tf64b]), arena.never);
    assert_ne!(arena.inter([tf32a, tf32b]), arena.never);

    assert!(float_diff_is_empty(&[f64_empty], &[f64_a, f64_empty]));
    assert!(!float_diff_is_empty(&[f64_a], &[]));
    assert!(!float_diff_is_empty(&[f64_a, f64_b], &[f64_a]));
    assert!(float_unions_intersect(FloatKind::F64, &[f64_a], &[f64_b]).is_empty());
    assert!(!float_unions_intersect(FloatKind::F64, &[f64_b], &[f64_a, f64_b]).is_empty());
    assert!(float_unions_intersect(FloatKind::F64, &[f64_a], &[f32_a]).is_empty());

    let int_ty = arena.int_ty;
    assert_eq!(without_atoms(&mut arena, int_ty), int_ty);
    assert_eq!(without_atom_tag(&mut arena, int_ty, s1), int_ty);
    let u_mix = arena.union([int_ty, a1]);
    let inter_mix = arena.inter([u_mix, n2]);
    let dag_ty = arena.union([inter_mix, u_mix]);
    assert_eq!(without_atoms(&mut arena, dag_ty), int_ty);
    let extracted = extract_atoms(&mut arena, inter_mix);
    assert!(arena.try_is_equiv(extracted, a1).unwrap());
    let u_a12 = arena.union([a1, a2]);
    let diff_atoms = arena.diff(u_a12, a3);
    assert_eq!(atom_tags(&arena, diff_atoms), vec![s1, s2]);
    assert_eq!(extract_atoms(&mut arena, a1), a1);
    assert!(atom_tags(&arena, arena.any_atom).is_empty());
}

#[test]
fn int_set_progressions_congruences_and_direct_helpers() {
    let sp = IntSpan::from_interval(&Interval::from_i64(2, 5)).unwrap();
    assert!(IntSpan::from_interval(&Interval::Empty).is_none());
    assert!(sp.contains(&Int::from(3i64)));
    assert!(!sp.contains(&Int::from(10i64)));
    let inf_sp = IntSpan {
        lo: Bound::NegInf,
        hi: Bound::PosInf,
    };
    assert!(inf_sp.contains(&Int::from(0i64)));
    let bad_sp = IntSpan {
        lo: Bound::PosInf,
        hi: Bound::NegInf,
    };
    assert!(!bad_sp.contains(&Int::from(0i64)));

    assert!(spans_covered_by(
        &[IntSpan::from_interval(&Interval::from_i64(5, 6)).unwrap()],
        &[
            IntSpan::from_interval(&Interval::from_i64(0, 2)).unwrap(),
            IntSpan::from_interval(&Interval::from_i64(4, 8)).unwrap(),
        ],
    ));
    assert!(!spans_covered_by(
        &[IntSpan::from_interval(&Interval::from_i64(0, 10)).unwrap()],
        &[IntSpan::from_interval(&Interval::from_i64(0, 5)).unwrap()],
    ));

    let d_fin = dom_set(&[1, 3]);
    let d_iv = dom_iv(0, 5);
    assert!(int_diff_is_empty(&[], std::slice::from_ref(&d_iv)).unwrap());
    assert!(!int_diff_is_empty(std::slice::from_ref(&d_iv), &[]).unwrap());
    assert!(int_diff_is_empty(std::slice::from_ref(&d_fin), std::slice::from_ref(&d_iv)).unwrap());
    assert!(!int_diff_is_empty(&[d_iv], &[d_fin]).unwrap());

    let d_a = dom_iv(0, 5);
    let d_b = dom_iv(0, 8);
    assert_eq!(cmp_int_domain(&d_a, &d_b), Ordering::Less);
    let c2_0 = dom_cong(2, 0);
    let c2_1 = dom_cong(2, 1);
    let c4_0 = dom_cong(4, 0);
    assert_eq!(cmp_int_domain(&c2_0, &c4_0), Ordering::Less);
    assert_eq!(cmp_int_domain(&c2_0, &c2_1), Ordering::Less);

    let pos_fin_prog = dom_iv_cong(2, 6, 2, 0);
    let neg_246 = dom_set(&[2, 4, 6]);
    assert!(int_diff_is_empty(std::slice::from_ref(&pos_fin_prog), &[neg_246]).unwrap());
    let neg_24 = dom_set(&[2, 4]);
    assert!(!int_diff_is_empty(std::slice::from_ref(&pos_fin_prog), &[neg_24]).unwrap());

    let neg_4_6 = dom_iv(4, 6);
    assert!(
        !int_diff_is_empty(
            std::slice::from_ref(&pos_fin_prog),
            std::slice::from_ref(&neg_4_6)
        )
        .unwrap()
    );
    assert!(
        int_diff_is_empty(
            &[pos_fin_prog],
            &[neg_4_6, IntDomain::singleton(Int::from(2i64))]
        )
        .unwrap()
    );

    let partial_neg = dom_iv_cong(0, 100, 4, 0);
    let err = int_diff_is_empty(std::slice::from_ref(&c2_0), &[partial_neg]).unwrap_err();
    assert_eq!(err.kind, TypeRefusalKind::CoprimeCongruenceCover);

    let c4_2 = dom_cong(4, 2);
    assert!(int_diff_is_empty(std::slice::from_ref(&c2_0), &[c2_0.clone(), c4_0.clone()]).unwrap());
    assert!(int_diff_is_empty(std::slice::from_ref(&c2_0), &[c4_0, c4_2]).unwrap());
    assert!(!int_diff_is_empty(std::slice::from_ref(&c2_0), &[c2_1]).unwrap());

    let fin_odd = dom_set(&[3]);
    assert!(!int_diff_is_empty(&[fin_odd], std::slice::from_ref(&c2_0)).unwrap());

    // Extra int_set branches: bounds_adjacent_or_overlap edge cases, subtract_spans skip/break,
    // finite_set tie-break in cmp_int_domain, disjoint neg_cong interval, finite progression miss.
    assert!(!zed_types::int_set::bounds_adjacent_or_overlap(
        &Bound::NegInf,
        &Bound::Finite(Int::from(0i64)),
    ));
    assert!(!zed_types::int_set::bounds_adjacent_or_overlap(
        &Bound::Finite(Int::from(0i64)),
        &Bound::PosInf,
    ));
    let sub_rem = zed_types::int_set::subtract_spans(
        &IntSpan::from_interval(&Interval::from_i64(10, 20)).unwrap(),
        &[
            IntSpan::from_interval(&Interval::from_i64(0, 5)).unwrap(),
            IntSpan::from_interval(&Interval::from_i64(12, 15)).unwrap(),
            IntSpan::from_interval(&Interval::from_i64(30, 40)).unwrap(),
        ],
    );
    assert_eq!(sub_rem.len(), 2);
    let sub_neg_inf = zed_types::int_set::subtract_spans(
        &IntSpan {
            lo: Bound::NegInf,
            hi: Bound::Finite(Int::from(10i64)),
        },
        &[IntSpan {
            lo: Bound::NegInf,
            hi: Bound::Finite(Int::from(0i64)),
        }],
    );
    assert_eq!(sub_neg_inf.len(), 1);
    assert_eq!(
        cmp_int_domain(&dom_set(&[1, 2, 4, 6]), &dom_set(&[1, 3, 4, 6])),
        Ordering::Less
    );
    let disj_neg_cong = dom_iv_cong(100, 200, 2, 0);
    let small_prog = dom_iv_cong(2, 6, 2, 0);
    assert!(!int_diff_is_empty(std::slice::from_ref(&small_prog), &[disj_neg_cong]).unwrap());
    let miss_finite = dom_set(&[2, 10, 20, 30]);
    let mod3_cover = dom_iv_cong(0, 10, 3, 0);
    assert!(
        !int_diff_is_empty(
            std::slice::from_ref(&small_prog),
            &[miss_finite, mod3_cover.clone()]
        )
        .unwrap()
    );
    let fin_24 = dom_set(&[2, 4, 10]);
    assert!(int_diff_is_empty(&[small_prog], &[fin_24, mod3_cover]).unwrap());
}
