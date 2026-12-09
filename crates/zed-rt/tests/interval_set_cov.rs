//! Exhaustive unit-coverage suite for `zed-rt::interval_set` and all runtime
//! `ObjTag::IntervalSet` integrations (RC drop, comparison, hashing, cloning).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_rt::{ObjTag, OwnedWord, RtContext, RtError, RtInterval};

type Res = Result<(), Box<dyn Error>>;

#[test]
fn rt_interval_set_queries_and_range_conversions() -> Res {
    assert_eq!(RtInterval::new(5, 4), None);
    let iv = RtInterval::new(-5, 5).unwrap_or(RtInterval::singleton(0));
    assert!(iv.contains(-5) && iv.contains(5) && !iv.contains(6));
    assert_eq!(iv.width_u128(), 11);

    let mut rt = RtContext::default();
    let empty = rt.heap.alloc_interval_set_owned(&[])?;
    let s1 = rt
        .heap
        .alloc_interval_set_owned(&[(20, 30), (0, 15), (5, 10), (11, 15), (9, 4)])?;
    let s2 = rt.heap.alloc_interval_set_owned(&[
        (5, 25),
        (100, 110),
        (200, 210),
        (300, 310),
        (400, 410),
    ])?;

    let other = zed_rt::RtHeap::new();
    assert!(
        other
            .interval_set_contains_ref(s1.as_ref(&rt.heap)?, 5)
            .is_err()
    );
    let w_empty = empty.as_ref(&rt.heap)?;
    let w1 = s1.as_ref(&rt.heap)?;
    let w2 = s2.as_ref(&rt.heap)?;
    assert_eq!(
        rt.heap.inspect_obj_tag(s1.as_ref(&rt.heap)?)?,
        ObjTag::IntervalSet
    );
    assert_eq!(rt.heap.inspect_interval_set(s1.as_ref(&rt.heap)?)?.len(), 2);
    assert_eq!(rt.heap.interval_set_count_ref(w_empty)?, 0);
    assert_eq!(rt.heap.interval_set_count_ref(w1)?, 2);
    assert_eq!(rt.heap.interval_set_total_len_ref(w1)?, 27);
    assert!(
        rt.heap.interval_set_contains_ref(w1, 12)? && !rt.heap.interval_set_contains_ref(w1, 18)?
    );
    assert!(
        rt.heap.interval_set_contains_ref(w2, 305)?
            && !rt.heap.interval_set_contains_ref(w2, 250)?
    );
    assert!(
        rt.heap.interval_set_contains_ct_ref(w2, 405)?
            && !rt.heap.interval_set_contains_ct_ref(w2, 999)?
    );

    let rng = rt.heap.alloc_range_owned(0, 10, 1, false)?;
    let w_rng = rng.as_ref(&rt.heap)?;
    assert!(matches!(
        rt.heap.inspect_interval_set(w_rng),
        Err(RtError::TagMismatch { .. })
    ));
    for ow in [empty, s1, s2, rng] {
        rt.heap.release(ow)?;
    }
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn rt_interval_set_range_conversions_and_error_edges() -> Res {
    let mut rt = RtContext::default();
    let rng = rt.heap.alloc_range_owned(0, 10, 1, false)?;
    let rng_rev = rt.heap.alloc_range_owned(10, 0, -1, false)?;
    let rng_rev_inc = rt.heap.alloc_range_owned(10, 0, -1, true)?;
    let rng_rev_emp = rt.heap.alloc_range_owned(0, 10, -1, true)?;
    let rng_rev_max = rt.heap.alloc_range_owned(10, i64::MAX, -1, false)?;
    let rng_open = rt.heap.alloc_range_open_owned(0, 1)?;
    let rng_step2 = rt.heap.alloc_range_owned(0, 10, 2, true)?;
    let rng_empty = rt.heap.alloc_range_owned(5, i64::MIN, 1, false)?;
    let w_from_rng = rt.heap.interval_set_from_range_owned(&rng)?;
    let w_from_rev = rt.heap.interval_set_from_range_owned(&rng_rev)?;
    let w_from_rev_inc = rt.heap.interval_set_from_range_owned(&rng_rev_inc)?;
    let w_from_rev_emp = rt.heap.interval_set_from_range_owned(&rng_rev_emp)?;
    let w_from_rev_max = rt.heap.interval_set_from_range_owned(&rng_rev_max)?;
    let w_from_emp = rt.heap.interval_set_from_range_owned(&rng_empty)?;
    assert_eq!(
        rt.heap
            .interval_set_total_len_ref(w_from_rng.as_ref(&rt.heap)?)?,
        10
    );
    assert_eq!(
        rt.heap
            .interval_set_total_len_ref(w_from_rev.as_ref(&rt.heap)?)?,
        10
    );
    assert_eq!(
        rt.heap
            .interval_set_total_len_ref(w_from_rev_inc.as_ref(&rt.heap)?)?,
        11
    );
    assert_eq!(
        rt.heap
            .interval_set_count_ref(w_from_rev_emp.as_ref(&rt.heap)?)?,
        0
    );
    assert_eq!(
        rt.heap
            .interval_set_count_ref(w_from_rev_max.as_ref(&rt.heap)?)?,
        0
    );
    assert_eq!(
        rt.heap
            .interval_set_count_ref(w_from_emp.as_ref(&rt.heap)?)?,
        0
    );
    assert!(
        rt.heap
            .interval_set_contains_ref(OwnedWord::int(0).as_ref(&rt.heap)?, 0)
            .is_err()
    );
    assert!(
        rt.heap
            .interval_set_contains_ct_ref(OwnedWord::int(0).as_ref(&rt.heap)?, 0)
            .is_err()
    );
    assert!(
        rt.heap
            .interval_set_count_ref(OwnedWord::int(0).as_ref(&rt.heap)?)
            .is_err()
    );
    assert!(
        rt.heap
            .interval_set_total_len_ref(OwnedWord::int(0).as_ref(&rt.heap)?)
            .is_err()
    );
    assert!(rt.heap.interval_set_from_range_owned(&rng_open).is_err());
    assert!(rt.heap.interval_set_from_range_owned(&rng_step2).is_err());
    for ow in [
        rng,
        rng_rev,
        rng_rev_inc,
        rng_rev_emp,
        rng_rev_max,
        rng_open,
        rng_step2,
        rng_empty,
        w_from_rng,
        w_from_rev,
        w_from_rev_inc,
        w_from_rev_emp,
        w_from_rev_max,
        w_from_emp,
    ] {
        rt.heap.release(ow)?;
    }
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn rt_interval_set_words_algebra_hashing_and_cmp() -> Res {
    let mut rt = RtContext::default();
    let empty = rt.heap.alloc_interval_set_owned(&[])?;
    let s1 = rt
        .heap
        .alloc_interval_set_owned(&[(20, 30), (0, 10), (11, 15)])?;
    let s2 = rt.heap.alloc_interval_set_owned(&[(5, 25), (300, 310)])?;
    let rng = rt.heap.alloc_range_owned(0, 10, 1, false)?;
    let rope = rt.heap.alloc_rope_str_owned("not_an_interval_set")?;
    let w_emp = &empty;
    let w1 = &s1;
    let w2 = &s2;
    let w_rng = &rng;
    let w_rope = &rope;

    let rng_emp = rt.heap.alloc_range_owned(5, 5, 1, false)?;
    let arr = rt.heap.alloc_array_owned(&[&rng, &rng_emp, &s1])?;
    let pv = rt.heap.alloc_pvec_owned(&[&s2])?;
    let from_w = rt.heap.interval_set_from_words_owned(&[
        &OwnedWord::unit(),
        &OwnedWord::int(999),
        &arr,
        &pv,
    ])?;
    assert!(
        rt.heap
            .interval_set_contains_ref(from_w.as_ref(&rt.heap)?, 999)?
            && rt
                .heap
                .interval_set_contains_ref(from_w.as_ref(&rt.heap)?, 305)?
    );
    assert!(
        rt.heap
            .interval_set_from_words_owned(&[&OwnedWord::bool(true)])
            .is_err()
    );
    assert!(rt.heap.interval_set_from_words_owned(&[w_rope]).is_err());

    let u = rt.heap.interval_set_union_owned(w1, w_rng)?;
    let i = rt.heap.interval_set_intersect_owned(w1, w2)?;
    let d = rt.heap.interval_set_diff_owned(w1, &OwnedWord::int(10))?;
    let d_emp = rt.heap.interval_set_diff_owned(w1, w_emp)?;
    assert_eq!(rt.heap.interval_set_count_ref(u.as_ref(&rt.heap)?)?, 2);
    assert_eq!(rt.heap.interval_set_count_ref(i.as_ref(&rt.heap)?)?, 2);
    assert_eq!(rt.heap.interval_set_count_ref(d_emp.as_ref(&rt.heap)?)?, 2);
    assert!(!rt.heap.interval_set_contains_ref(d.as_ref(&rt.heap)?, 10)?);
    assert!(
        rt.heap
            .interval_set_union_owned(w1, &OwnedWord::bool(false))
            .is_err()
    );
    assert!(
        rt.heap
            .interval_set_union_owned(&OwnedWord::bool(false), w1)
            .is_err()
    );
    assert!(rt.heap.interval_set_union_owned(w1, w_rope).is_err());
    assert!(
        rt.heap
            .interval_set_intersect_owned(w1, &OwnedWord::bool(false))
            .is_err()
    );
    assert!(
        rt.heap
            .interval_set_intersect_owned(&OwnedWord::bool(false), w1)
            .is_err()
    );
    assert!(
        rt.heap
            .interval_set_diff_owned(w1, &OwnedWord::bool(false))
            .is_err()
    );
    assert!(
        rt.heap
            .interval_set_diff_owned(&OwnedWord::bool(false), w1)
            .is_err()
    );

    let pset = rt.heap.alloc_pset_owned(&[&s1, &s2, &empty])?;
    assert_eq!(rt.heap.inspect_pset_items(pset.as_ref(&rt.heap)?)?.len(), 3);
    for ow in [
        empty, s1, s2, rng, rng_emp, rope, arr, pv, pset, u, i, d, d_emp, from_w,
    ] {
        rt.heap.release(ow)?;
    }
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn p4_interval_set_safe_uaf() -> Res {
    let mut heap = zed_rt::RtHeap::new();
    let first = heap.alloc_interval_set_owned(&[(0, 10)])?;
    let raw = first.as_raw_word();
    assert!(heap.interval_set_contains_ref(first.as_ref(&heap)?, 5)?);
    assert!(zed_rt::WordRef::from_scalar(&heap, raw).is_err());
    assert_eq!(heap.live_objects(), 1);
    heap.release(first)?;
    assert_eq!(heap.live_objects(), 0);
    assert!(zed_rt::WordRef::from_scalar(&heap, raw).is_err());
    let replacement = heap.alloc_interval_set_owned(&[(100, 200)])?;
    assert!(zed_rt::WordRef::from_scalar(&heap, raw).is_err());
    assert!(heap.interval_set_contains_ref(replacement.as_ref(&heap)?, 150)?);
    heap.release(replacement)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn interval_operations_check_each_operands_heap() -> Res {
    let mut heap = zed_rt::RtHeap::new();
    let mut other = zed_rt::RtHeap::new();
    let local = heap.alloc_interval_set_owned(&[(0, 2)])?;
    let foreign = other.alloc_interval_set_owned(&[(1, 3)])?;
    let borrowed = foreign.as_ref(&other)?;
    assert!(heap.interval_set_count_ref(borrowed).is_err());
    assert!(heap.interval_set_contains_ct_ref(borrowed, 1).is_err());
    assert!(heap.interval_set_total_len_ref(borrowed).is_err());
    assert!(heap.inspect_interval_set(borrowed).is_err());
    assert!(
        heap.interval_set_from_words_owned(&[&local, &foreign])
            .is_err()
    );
    assert!(heap.interval_set_from_range_owned(&foreign).is_err());
    for (a, b) in [(&local, &foreign), (&foreign, &local)] {
        assert!(heap.interval_set_union_owned(a, b).is_err());
        assert!(heap.interval_set_intersect_owned(a, b).is_err());
        assert!(heap.interval_set_diff_owned(a, b).is_err());
    }
    heap.release(local)?;
    other.release(foreign)?;
    Ok(())
}

#[test]
fn interval_queries_reject_nonsets_and_union_extends_the_tail() -> Res {
    let mut heap = zed_rt::RtHeap::new();
    let scalar = OwnedWord::int(2);
    let w = scalar.as_ref(&heap)?;
    assert!(heap.inspect_interval_set(w).is_err());
    assert!(heap.interval_set_contains_ref(w, 2).is_err());
    assert!(heap.interval_set_contains_ct_ref(w, 2).is_err());
    assert!(heap.interval_set_count_ref(w).is_err());
    assert!(heap.interval_set_total_len_ref(w).is_err());
    let a = heap.alloc_interval_set_owned(&[(0, 4), (20, 22)])?;
    let b = heap.alloc_interval_set_owned(&[(3, 10), (15, 18)])?;
    let union = heap.interval_set_union_owned(&a, &b)?;
    assert_eq!(
        heap.inspect_interval_set(union.as_ref(&heap)?)?,
        &[
            RtInterval { lo: 0, hi: 10 },
            RtInterval { lo: 15, hi: 18 },
            RtInterval { lo: 20, hi: 22 }
        ]
    );
    let bad_range = heap.alloc_range_owned(0, 10, 2, true)?;
    assert!(heap.interval_set_union_owned(&a, &bad_range).is_err());
    assert!(
        heap.interval_set_from_words_owned(&[&a, &bad_range])
            .is_err()
    );
    for word in [a, b, union, bad_range] {
        heap.release(word)?;
    }
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn interval_creation_errors_preserve_heap_ownership() {
    let mut heap = zed_rt::RtHeap::with_memory_limit(0);
    assert!(
        heap.alloc_interval_set_owned(&[(i64::MIN, i64::MAX)])
            .is_err()
    );
    assert!(
        heap.interval_set_from_range_owned(&OwnedWord::int(1))
            .is_err()
    );
    assert!(
        heap.interval_set_from_words_owned(&[&OwnedWord::int(1)])
            .is_err()
    );
    assert_eq!(heap.live_objects(), 0);
}

#[test]
fn closure_retains_a_checked_interval_capture() -> Res {
    let mut heap = zed_rt::RtHeap::new();
    let other = zed_rt::RtHeap::new();
    let set = heap.alloc_interval_set_owned(&[(3, 5)])?;
    let closure = heap.alloc_closure_owned(17, 1, &[&set])?;
    assert!(heap.inspect_closure_parts(set.as_ref(&heap)?).is_err());
    assert!(other.inspect_closure_parts(closure.as_ref(&heap)?).is_err());
    heap.release(set)?;
    let (entry, arity, captures) = heap.inspect_closure_parts(closure.as_ref(&heap)?)?;
    assert_eq!((entry, arity, captures.len()), (17, 1, 1));
    assert!(heap.interval_set_contains_ref(captures[0], 4)?);
    heap.release(closure)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}
