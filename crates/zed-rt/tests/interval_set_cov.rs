//! Exhaustive unit-coverage suite for `zed-rt::interval_set` and all runtime
//! `ObjTag::IntervalSet` integrations (RC drop, comparison, hashing, cloning).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_rt::{ObjTag, RtContext, RtError, RtInterval, Word};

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

    let w_empty = empty.as_ref(&rt.heap)?.as_word();
    let w1 = s1.as_ref(&rt.heap)?.as_word();
    let w2 = s2.as_ref(&rt.heap)?.as_word();
    assert_eq!(
        rt.heap.inspect_obj_tag(s1.as_ref(&rt.heap)?)?,
        ObjTag::IntervalSet
    );
    assert_eq!(rt.heap.inspect_interval_set(s1.as_ref(&rt.heap)?)?.len(), 2);
    assert_eq!(rt.heap.interval_set_count(w_empty)?, 0);
    assert_eq!(rt.heap.interval_set_count(w1)?, 2);
    assert_eq!(rt.heap.interval_set_total_len(w1)?, 27);
    assert!(rt.heap.interval_set_contains(w1, 12)? && !rt.heap.interval_set_contains(w1, 18)?);
    assert!(rt.heap.interval_set_contains(w2, 305)? && !rt.heap.interval_set_contains(w2, 250)?);
    assert!(
        rt.heap.interval_set_contains_ct(w2, 405)? && !rt.heap.interval_set_contains_ct(w2, 999)?
    );

    let rng = rt.heap.alloc_range_owned(0, 10, 1, false)?;
    let w_rng = rng.as_ref(&rt.heap)?.as_word();
    assert!(matches!(
        rt.heap.interval_set_slice(w_rng),
        Err(RtError::TagMismatch { .. })
    ));
    for ow in [empty, s1, s2, rng] {
        rt.heap.release(ow)?;
    }
    Ok(())
}

#[test]
fn rt_interval_set_range_conversions_and_error_edges() -> Res {
    let mut rt = RtContext::default();
    let rng = rt.heap.alloc_range_owned(0, 10, 1, false)?;
    let w_rng = rng.as_ref(&rt.heap)?.as_word();
    let rng_rev = rt.heap.alloc_range_owned(10, 0, -1, false)?;
    let rng_rev_inc = rt.heap.alloc_range_owned(10, 0, -1, true)?;
    let rng_rev_emp = rt.heap.alloc_range_owned(0, 10, -1, true)?;
    let rng_rev_max = rt.heap.alloc_range_owned(10, i64::MAX, -1, false)?;
    let rng_open = rt.heap.alloc_range_open_owned(0, 1)?;
    let rng_step2 = rt.heap.alloc_range_owned(0, 10, 2, true)?;
    let rng_empty = rt.heap.alloc_range_owned(5, i64::MIN, 1, false)?;
    let w_from_rng = rt.heap.interval_set_from_range(w_rng)?;
    let w_from_rev = rt
        .heap
        .interval_set_from_range(rng_rev.as_ref(&rt.heap)?.as_word())?;
    let w_from_rev_inc = rt
        .heap
        .interval_set_from_range(rng_rev_inc.as_ref(&rt.heap)?.as_word())?;
    let w_from_rev_emp = rt
        .heap
        .interval_set_from_range(rng_rev_emp.as_ref(&rt.heap)?.as_word())?;
    let w_from_rev_max = rt
        .heap
        .interval_set_from_range(rng_rev_max.as_ref(&rt.heap)?.as_word())?;
    let w_from_emp = rt
        .heap
        .interval_set_from_range(rng_empty.as_ref(&rt.heap)?.as_word())?;
    assert_eq!(rt.heap.interval_set_total_len(w_from_rng)?, 10);
    assert_eq!(rt.heap.interval_set_total_len(w_from_rev)?, 10);
    assert_eq!(rt.heap.interval_set_total_len(w_from_rev_inc)?, 11);
    assert_eq!(rt.heap.interval_set_count(w_from_rev_emp)?, 0);
    assert_eq!(rt.heap.interval_set_count(w_from_rev_max)?, 0);
    assert_eq!(rt.heap.interval_set_count(w_from_emp)?, 0);
    assert!(rt.heap.interval_set_contains(Word::int(0), 0).is_err());
    assert!(rt.heap.interval_set_contains_ct(Word::int(0), 0).is_err());
    assert!(rt.heap.interval_set_count(Word::int(0)).is_err());
    assert!(rt.heap.interval_set_total_len(Word::int(0)).is_err());
    assert!(
        rt.heap
            .interval_set_from_range(rng_open.as_ref(&rt.heap)?.as_word())
            .is_err()
    );
    assert!(
        rt.heap
            .interval_set_from_range(rng_step2.as_ref(&rt.heap)?.as_word())
            .is_err()
    );
    for ow in [
        rng,
        rng_rev,
        rng_rev_inc,
        rng_rev_emp,
        rng_rev_max,
        rng_open,
        rng_step2,
        rng_empty,
    ] {
        rt.heap.release(ow)?;
    }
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
    let w_emp = empty.as_ref(&rt.heap)?.as_word();
    let w1 = s1.as_ref(&rt.heap)?.as_word();
    let w2 = s2.as_ref(&rt.heap)?.as_word();
    let w_rng = rng.as_ref(&rt.heap)?.as_word();
    let w_rope = rope.as_ref(&rt.heap)?.as_word();

    let rng_emp = rt.heap.alloc_range_owned(5, 5, 1, false)?;
    let arr = rt.heap.alloc_array_owned(&[&rng, &rng_emp, &s1])?;
    let pv = rt.heap.alloc_pvec_owned(&[&s2])?;
    let pam = rt.heap.alloc_pam_seq_empty()?;
    let from_w = rt.heap.interval_set_from_words(&[
        Word::unit(),
        Word::int(999),
        arr.as_ref(&rt.heap)?.as_word(),
        pv.as_ref(&rt.heap)?.as_word(),
        pam,
    ])?;
    assert!(
        rt.heap.interval_set_contains(from_w, 999)?
            && rt.heap.interval_set_contains(from_w, 305)?
    );
    assert!(
        rt.heap
            .interval_set_from_words(&[Word::bool(true)])
            .is_err()
    );
    assert!(rt.heap.interval_set_from_words(&[w_rope]).is_err());

    let u = rt.heap.interval_set_union(w1, w_rng)?;
    let i = rt.heap.interval_set_intersect(w1, w2)?;
    let d = rt.heap.interval_set_diff(w1, Word::int(10))?;
    let d_emp = rt.heap.interval_set_diff(w1, w_emp)?;
    assert_eq!(rt.heap.interval_set_count(u)?, 2);
    assert_eq!(rt.heap.interval_set_count(i)?, 2);
    assert_eq!(rt.heap.interval_set_count(d_emp)?, 2);
    assert!(!rt.heap.interval_set_contains(d, 10)?);
    assert!(rt.heap.interval_set_union(w1, Word::bool(false)).is_err());
    assert!(rt.heap.interval_set_union(Word::bool(false), w1).is_err());
    assert!(rt.heap.interval_set_union(w1, w_rope).is_err());
    assert!(
        rt.heap
            .interval_set_intersect(w1, Word::bool(false))
            .is_err()
    );
    assert!(
        rt.heap
            .interval_set_intersect(Word::bool(false), w1)
            .is_err()
    );
    assert!(rt.heap.interval_set_diff(w1, Word::bool(false)).is_err());
    assert!(rt.heap.interval_set_diff(Word::bool(false), w1).is_err());

    let pset = rt.heap.alloc_pset_owned(&[&s1, &s2, &empty])?;
    assert_eq!(rt.heap.inspect_pset_items(pset.as_ref(&rt.heap)?)?.len(), 3);
    for ow in [empty, s1, s2, rng, rng_emp, rope, arr, pv, pset] {
        rt.heap.release(ow)?;
    }
    Ok(())
}
