//! Exhaustive unit-coverage suite for `zed-types::interval_set`.

#![forbid(unsafe_code)]

use zed_domains::{Bound, Interval};
use zed_num::Int;
use zed_types::{
    CanonicalIntervalSet, ClosedInterval, TypeArena, extract_i64_interval_set, interval_set_to_type,
};

#[test]
fn closed_interval_and_canonical_set_operations_cover_all_edges() {
    assert_eq!(ClosedInterval::new(5, 4), None);
    assert_eq!(ClosedInterval::from_half_open(0, i64::MIN), None);
    assert_eq!(ClosedInterval::from_half_open(5, 5), None);
    let a = ClosedInterval::from_half_open(-10, 6).unwrap_or(ClosedInterval::singleton(0));
    let b = ClosedInterval::singleton(6);
    assert!(a.contains(-10) && a.contains(5) && !a.contains(6));
    assert!(a.touches_or_overlaps(b));
    assert_eq!(a.width_u128(), 16);

    let full = ClosedInterval::new(i64::MIN, i64::MAX).unwrap_or(ClosedInterval::singleton(0));
    assert!(full.is_universal());
    assert!(full.touches_or_overlaps(ClosedInterval::singleton(0)));
    assert_eq!(full.width_u128(), 1u128 << 64);

    let empty = CanonicalIntervalSet::empty();
    assert!(empty.is_empty() && !empty.is_universal());
    assert_eq!(empty.interval_count(), 0);
    assert_eq!(empty.total_len(), 0);
    assert_eq!(empty.span(), None);
    assert!(!empty.contains(0));

    let univ = CanonicalIntervalSet::universal();
    assert!(univ.is_universal() && !univ.is_empty());
    assert!(univ.contains(i64::MIN) && univ.contains(i64::MAX));
    assert_eq!(univ.span(), Some((i64::MIN, 1u128 << 64)));

    assert_eq!(CanonicalIntervalSet::from_singleton(42).total_len(), 1);
    assert_eq!(CanonicalIntervalSet::from_closed(5, 4).interval_count(), 0);
    assert_eq!(CanonicalIntervalSet::from_closed(1, 5).total_len(), 5);
    assert_eq!(CanonicalIntervalSet::from_half_open(1, 5).total_len(), 4);
    assert_eq!(
        CanonicalIntervalSet::from_half_open(5, 5).interval_count(),
        0
    );
    assert_eq!(
        CanonicalIntervalSet::from_raw_pairs(&[(10, 20), (5, 9), (50, 10)]).intervals(),
        &[ClosedInterval { lo: 5, hi: 20 }]
    );
}

#[test]
fn canonical_set_algebra_and_dense_prefix_split() {
    let empty = CanonicalIntervalSet::empty();
    let s1 = CanonicalIntervalSet::from_intervals(vec![
        ClosedInterval { lo: 20, hi: 30 },
        ClosedInterval { lo: 0, hi: 10 },
        ClosedInterval { lo: 11, hi: 15 },
    ]);
    assert_eq!(s1.interval_count(), 2);
    assert_eq!(s1.total_len(), 27);
    assert!(s1.contains(12) && !s1.contains(17));

    let s2 =
        CanonicalIntervalSet::from_raw_pairs(&[(5, 25), (40, 50), (60, 70), (80, 90), (100, 110)]);
    assert!(s2.contains(85) && !s2.contains(75));
    let u = s1.union(&s2);
    let inter = s1.intersect(&s2);
    let diff = s1.diff(&s2);
    assert_eq!(diff.union(&inter), s1);
    assert_eq!(u.diff(&s2), diff);
    assert_eq!(s1.diff(&empty), s1);
    assert_eq!(empty.diff(&s1), empty);
    assert_eq!(s2.diff(&CanonicalIntervalSet::from_closed(-10, -5)), s2);

    // Dense-prefix split (Luke's text_escape_needed vs non-splittable).
    let escape = CanonicalIntervalSet::from_raw_pairs(&[
        (0, 31),
        (92, 92),
        (127, 127),
        (128, 159),
        (8234, 8238),
        (8294, 8297),
        (64976, 65007),
    ]);
    let split = escape.split_dense_prefix();
    assert!(split.is_some());
    if let Some((pre, tail)) = split {
        assert_eq!(pre.union(&tail), escape);
    }
    assert!(s1.split_dense_prefix().is_none());
    let wide = CanonicalIntervalSet::from_raw_pairs(&[
        (0, 1),
        (100_000, 100_001),
        (200_000, 200_001),
        (300_000, 300_001),
        (400_000, 400_001),
    ]);
    assert!(wide.split_dense_prefix().is_none());
    assert!(empty.split_dense_prefix().is_none());
}

#[test]
fn extract_and_reify_i64_interval_sets() {
    let mut arena = TypeArena::new();
    let t_empty = interval_set_to_type(&mut arena, &CanonicalIntervalSet::empty());
    assert_eq!(t_empty, arena.never);
    assert_eq!(
        extract_i64_interval_set(&arena, t_empty),
        Some(CanonicalIntervalSet::empty())
    );

    let s_one = CanonicalIntervalSet::from_closed(0, 31);
    let t_one = interval_set_to_type(&mut arena, &s_one);
    assert_eq!(extract_i64_interval_set(&arena, t_one), Some(s_one));

    let s_multi = CanonicalIntervalSet::from_raw_pairs(&[(0, 31), (92, 92), (128, 159)]);
    let t_multi = interval_set_to_type(&mut arena, &s_multi);
    assert_eq!(extract_i64_interval_set(&arena, t_multi), Some(s_multi));

    let t_emp_iv = arena.int_interval(Interval::Empty);
    let t_union_with_never = arena.union([t_one, arena.never, t_emp_iv]);
    assert_eq!(
        extract_i64_interval_set(&arena, t_union_with_never),
        Some(CanonicalIntervalSet::from_closed(0, 31))
    );
    let t_bad_union = arena.union([t_one, arena.bool_ty]);
    assert_eq!(extract_i64_interval_set(&arena, t_bad_union), None);
    let t_huge = arena.int_interval(Interval::closed(
        Bound::Finite(Int::from(i128::from(i64::MAX) + 1)),
        Bound::Finite(Int::from(i128::from(i64::MAX) + 10)),
    ));
    assert_eq!(extract_i64_interval_set(&arena, t_huge), None);

    assert_eq!(extract_i64_interval_set(&arena, arena.int_ty), None);
    let big = arena.int_interval(Interval::at_least(Int::from(0)));
    assert_eq!(extract_i64_interval_set(&arena, big), None);
    assert_eq!(extract_i64_interval_set(&arena, arena.bool_ty), None);
}
