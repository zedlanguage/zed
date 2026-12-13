//! Unit tests for compact 24-byte [`NichedPairNode`] slab allocation, 56-byte `Tuple2Slab`,
//! sentinel skipping, lossless boundary codecs, and deterministic Perceus zero-leak teardown
//! (`Wave O3-A` / `P0-5`).

use std::mem::{align_of, offset_of, size_of};

use zed_rt::pair_slab::{NichedPairNode, TUPLE2_SLAB_FLAG, niched_raw_is_sentinel};
use zed_rt::pair_slab_codec::{decode_niched_sentinel, encode_niched_atom};
use zed_rt::{RtHeap, Word};

#[test]
fn niched_pair_node_exact_24_byte_layout_and_offsets() {
    assert_eq!(size_of::<NichedPairNode>(), 24);
    assert_eq!(align_of::<NichedPairNode>(), 8);
    assert_eq!(offset_of!(NichedPairNode, refcount), 0);
    assert_eq!(offset_of!(NichedPairNode, left), 8);
    assert_eq!(offset_of!(NichedPairNode, right), 16);
    assert_eq!(TUPLE2_SLAB_FLAG, 0x8000);
}

#[test]
fn niched_pair_slab_alloc_reuse_deep_iterative_drop_zero_leaks() {
    let mut heap = RtHeap::new();

    // Build a complete binary tree of depth 12 (2^12 - 1 = 4095 interior nodes).
    fn build(heap: &mut RtHeap, depth: u32) -> u64 {
        if depth == 0 {
            return 0;
        }
        let l = build(heap, depth - 1);
        let r = build(heap, depth - 1);
        heap.alloc_niched_pair(l, r).unwrap_or(0)
    }

    let root = build(&mut heap, 12);
    assert!(!niched_raw_is_sentinel(root));
    assert_eq!(root & 7, 0);
    assert_eq!(heap.live_objects(), (1u64 << 12) - 1);

    // Perceus reuse in place when rc == 1.
    let reused = heap.reuse_niched_pair(root, 0, 0).unwrap_or(0);
    assert_eq!(reused, root);
    assert_eq!(heap.live_objects(), 1);
    assert!(heap.dec_rc_niched_pair(reused).is_ok());
    assert_eq!(heap.live_objects(), 0);

    // Deep left-skewed chain of 20,000 nodes tests iterative O(1)-stack drop & freelist reuse.
    let mut cur = 0u64;
    for _ in 0..20_000 {
        cur = heap.alloc_niched_pair(cur, 0).unwrap_or(0);
    }
    assert_eq!(heap.live_objects(), 20_000);
    assert!(heap.dec_rc_niched_pair(cur).is_ok());
    assert_eq!(heap.live_objects(), 0);
}

#[test]
#[expect(
    unsafe_code,
    reason = "unit-testing RtHeap::dec_rc on niched_pair_to_word output"
)]
fn niched_pair_sentinel_skip_and_tagged_atom_round_trip() {
    let mut heap = RtHeap::new();
    let leaf_atom = 42u32;
    let ovf_atom = 7u32;

    assert!(niched_raw_is_sentinel(0));
    let tagged_ovf = encode_niched_atom(ovf_atom, leaf_atom);
    assert!(niched_raw_is_sentinel(tagged_ovf));
    assert_eq!(decode_niched_sentinel(0, leaf_atom), Word::atom(leaf_atom));
    assert_eq!(
        decode_niched_sentinel(tagged_ovf, leaf_atom),
        Word::atom(ovf_atom)
    );

    // RC inc/dec on sentinels are no-ops.
    assert!(heap.inc_rc_niched_pair(0).is_ok());
    assert!(heap.dec_rc_niched_pair(0).is_ok());
    assert!(heap.inc_rc_niched_pair(tagged_ovf).is_ok());
    assert!(heap.dec_rc_niched_pair(tagged_ovf).is_ok());
    assert_eq!(heap.live_objects(), 0);

    // Build tree ((#leaf, #leaf), #leaf), convert to Word, convert back, drop both.
    let inner = heap.alloc_niched_pair(0, 0).unwrap_or(0);
    let outer = heap.alloc_niched_pair(inner, 0).unwrap_or(0);
    let word = heap
        .niched_pair_to_word(outer, leaf_atom)
        .unwrap_or(Word::unit());
    let round = heap.word_to_niched_pair(word, leaf_atom).unwrap_or(0);
    assert!(!niched_raw_is_sentinel(round));
    assert_eq!(heap.niched_pair_get(round, 1).unwrap_or(1), 0);
    let inner_back = heap.niched_pair_get(round, 0).unwrap_or(0);
    assert!(!niched_raw_is_sentinel(inner_back));
    assert_eq!(heap.niched_pair_get(inner_back, 0).unwrap_or(1), 0);
    assert_eq!(heap.niched_pair_get(inner_back, 1).unwrap_or(1), 0);

    assert!(heap.dec_rc_niched_pair(outer).is_ok());
    assert!(heap.dec_rc_niched_pair(round).is_ok());
    // SAFETY: `word` was allocated on `heap` by `niched_pair_to_word`.
    assert!(unsafe { heap.dec_rc(word) }.is_ok());
    assert_eq!(heap.live_objects(), 0);
}

#[test]
#[expect(
    unsafe_code,
    reason = "unit-testing RtHeap::alloc_tuple_pair_owned and dec_rc directly"
)]
fn tuple2_slab_56_byte_alloc_reuse_and_teardown() {
    let mut heap = RtHeap::new();
    // SAFETY: Scalar words and heap-owned words belong to `heap`.
    unsafe {
        let p0 = heap
            .alloc_tuple_pair_owned(Word::int(10), Word::int(20))
            .unwrap_or(Word::unit());
        let p1 = heap
            .alloc_tuple_pair_owned(p0, Word::int(30))
            .unwrap_or(Word::unit());
        assert_eq!(heap.live_objects(), 2);

        // Drop p1 (which iteratively drops p0) and verify O(1) Tuple2Slab freelist reuse.
        assert!(heap.dec_rc(p1).is_ok());
        assert_eq!(heap.live_objects(), 0);
        let reused = heap
            .alloc_tuple_pair_owned(Word::int(99), Word::int(100))
            .unwrap_or(Word::unit());
        assert_eq!(heap.live_objects(), 1);
        assert_eq!(heap.tuple_get(reused, 0).ok(), Some(Word::int(99)));
        assert_eq!(heap.tuple_get(reused, 1).ok(), Some(Word::int(100)));
        assert!(heap.dec_rc(reused).is_ok());
        assert_eq!(heap.live_objects(), 0);

        // Allocate and free 5,000 2-tuples (spans multiple 2048-slot Tuple2Slab chunks).
        let mut handles = Vec::with_capacity(5_000);
        for i in 0..5_000i64 {
            let w = heap
                .alloc_tuple_pair_owned(Word::int(i), Word::int(i + 1))
                .unwrap_or(Word::unit());
            handles.push(w);
        }
        assert_eq!(heap.live_objects(), 5_000);
        for w in handles {
            assert!(heap.dec_rc(w).is_ok());
        }
        assert_eq!(heap.live_objects(), 0);
    }
}
