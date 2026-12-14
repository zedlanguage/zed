//! Integration coverage tests for Wave O15-B shallow 2-tuple fast drop and recycling.

use zed_rt::{OwnedWord, RtError, RtHeap, Word};

#[test]
fn shallow_tuple2_fast_drop_covers_scalar_shared_same_and_unique_children()
-> Result<(), Box<dyn std::error::Error>> {
    let mut h = RtHeap::new();
    let t_sc = h.alloc_tuple_owned(&[&OwnedWord::int(1), &OwnedWord::int(2)])?;
    h.release(t_sc)?;
    let a = h.alloc_tuple_owned(&[&OwnedWord::int(3)])?;
    let b = h.alloc_tuple_owned(&[&OwnedWord::int(4)])?;
    let t_sh = h.alloc_tuple_owned(&[&a, &b])?;
    h.release(t_sh)?;
    let t_same = h.alloc_tuple_owned(&[&a, &a])?;
    h.release(t_same)?;
    h.release(b)?;
    let t_u = h.alloc_tuple_owned(&[&a, &OwnedWord::int(9)])?;
    h.release(a)?;
    h.release(t_u)?;
    assert_eq!(h.live_objects(), 0);
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercises shallow 2-tuple fast drop fallbacks across shared, same, and atomic children"
)]
fn shallow_tuple2_fast_drop_covers_all_fallback_and_atomic_branches() -> Result<(), RtError> {
    let mut heap = RtHeap::new();
    // SAFETY: All Words belong to `heap` and every reference count operation is balanced.
    unsafe {
        let arr = heap.alloc_array(&[Word::int(1), Word::int(2)])?;
        let t1 = heap.alloc_tuple(&[Word::int(1)])?;
        let t3 = heap.alloc_tuple(&[Word::int(1), Word::int(2), Word::int(3)])?;
        heap.dec_rc(arr)?;
        heap.dec_rc(t1)?;
        heap.dec_rc(t3)?;

        let t_shared = heap.alloc_tuple(&[Word::int(10), Word::int(20)])?;
        heap.inc_rc(t_shared)?;
        heap.dec_rc(t_shared)?;
        heap.dec_rc(t_shared)?;

        let a = heap.alloc_tuple(&[Word::int(3)])?;
        let b = heap.alloc_tuple(&[Word::int(4)])?;
        let t_l = heap.alloc_tuple(&[a, Word::int(0)])?;
        let t_r = heap.alloc_tuple(&[Word::int(0), b])?;
        heap.dec_rc(t_l)?;
        heap.dec_rc(t_r)?;
        let u1 = heap.alloc_tuple(&[Word::int(5)])?;
        let t_u1 = heap.alloc_tuple(&[Word::int(0), u1])?;
        heap.dec_rc(u1)?;
        heap.dec_rc(t_u1)?;

        let dup_c = heap.alloc_tuple(&[Word::int(6)])?;
        let t_same2 = heap.alloc_tuple(&[dup_c, dup_c])?;
        heap.dec_rc(dup_c)?;
        heap.dec_rc(t_same2)?;

        let at0 = heap.alloc_tuple(&[Word::int(7)])?;
        let at1 = heap.alloc_tuple(&[Word::int(8)])?;
        heap.promote_rc_atomic(at0)?;
        heap.promote_rc_atomic(at1)?;
        let t_at0 = heap.alloc_tuple(&[at0, Word::int(0)])?;
        let t_at1 = heap.alloc_tuple(&[Word::int(0), at1])?;
        heap.dec_rc(t_at0)?;
        heap.dec_rc(t_at1)?;
        heap.dec_rc(at0)?;
        heap.dec_rc(at1)?;
        heap.dec_rc(a)?;
        heap.dec_rc(b)?;
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}
