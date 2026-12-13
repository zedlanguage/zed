//! Unit tests for `reactive_dag::slots` error-handling paths.

#![forbid(unsafe_code)]

use std::error::Error;

use crate::heap::RtHeap;

use super::validate::{
    check_rel_err, estimate_owned_word_bytes, release_into, release_opt, retain_into,
    store_slot_pair, words_eq,
};

#[test]
fn reactive_dag_slots_error_branches() -> Result<(), Box<dyn Error>> {
    let mut h1 = RtHeap::new();
    let mut h2 = RtHeap::new();
    let w1 = h1.alloc_rope_str_owned("reactive-heap-word-1")?;
    let w2 = h2.alloc_rope_str_owned("reactive-heap-word-2")?;
    assert!(words_eq(&h2, &w1, &w2).is_err());
    assert!(words_eq(&h1, &w1, &w2).is_err());
    assert!(estimate_owned_word_bytes(&h2, &w1).is_err());

    let mut err = None;
    assert!(retain_into(&mut h2, &w1, &mut err).is_none());
    assert!(check_rel_err(err).is_err());

    let w_pair = h1.alloc_rope_str_owned("reactive-heap-pair-val")?;
    let (mut p, mut c, mut perr) = (None, None, None);
    assert!(store_slot_pair(&mut h2, &mut p, &mut c, w_pair, &mut perr).is_err());

    let mut err2 = None;
    release_into(&mut h2, w1, &mut err2);
    assert!(check_rel_err(err2).is_err());
    h2.release(w2)?;
    assert_eq!(h2.live_objects(), 0);
    Ok(())
}

#[test]
fn reactive_dag_slots_tuple_array_shared_and_eq() -> Result<(), Box<dyn Error>> {
    let mut h = RtHeap::new();
    let i7 = crate::owned::OwnedWord::int(7);
    assert_eq!(estimate_owned_word_bytes(&h, &i7)?, 0);
    let s1 = h.alloc_rope_str_owned("shared-heap-rope-payload")?;
    let s2 = h.alloc_rope_str_owned("shared-heap-rope-payload")?;
    let s3 = h.alloc_rope_str_owned("other-heap-rope-payload")?;
    assert!(words_eq(&h, &s1, &s2)?);
    assert!(!words_eq(&h, &s1, &s3)?);
    assert!(check_rel_err(None).is_ok());

    let dup_ref = h.retain_owned(&s1)?;
    let tup = h.alloc_tuple_owned(&[&i7, &s1, &dup_ref])?;
    let arr = h.alloc_array_owned(&[&s1, &i7])?;
    let s_bytes = estimate_owned_word_bytes(&h, &s1)?;
    let tup_bytes = estimate_owned_word_bytes(&h, &tup)?;
    let arr_bytes = estimate_owned_word_bytes(&h, &arr)?;
    assert!(s_bytes > 0);
    assert!(tup_bytes > s_bytes);
    assert!(arr_bytes > s_bytes);

    for w in [tup, arr, dup_ref, s1, s2, s3] {
        h.release(w)?;
    }
    let w_ok = h.alloc_rope_str_owned("ok")?;
    let (mut p, mut c, mut perr) = (None, None, None);
    store_slot_pair(&mut h, &mut p, &mut c, w_ok, &mut perr)?;
    let w_rep = h.alloc_rope_str_owned("rep")?;
    store_slot_pair(&mut h, &mut p, &mut c, w_rep, &mut perr)?;
    let retained = retain_into(&mut h, p.as_ref().ok_or("p")?, &mut perr).ok_or("ret")?;
    release_into(&mut h, retained, &mut perr);
    release_opt(&mut h, p, &mut perr);
    release_opt(&mut h, c, &mut perr);
    release_opt(&mut h, None, &mut perr);
    check_rel_err(perr)?;
    assert_eq!(h.live_objects(), 0);
    Ok(())
}
