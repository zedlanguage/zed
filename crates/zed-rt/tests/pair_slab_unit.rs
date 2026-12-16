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
#[expect(
    unsafe_code,
    reason = "testing unsafe RtHeap niched-pair raw-pointer methods"
)]
fn niched_pair_slab_alloc_reuse_deep_iterative_drop_zero_leaks() {
    // SAFETY: All niched-pair pointers in this test are live nodes allocated on their respective `RtHeap`.
    unsafe {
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
    // SAFETY: All sentinels, niched pairs, and `word` belong exclusively to `heap`.
    unsafe {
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
        assert!(heap.dec_rc(word).is_ok());
    }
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

#[test]
#[expect(
    unsafe_code,
    reason = "unit-testing RtHeap::promote_rc_atomic, dec_rc_atomic, and dec_rc on slab tuples"
)]
fn pair_slab_atomic_recycle_drain_and_retire_paths() {
    let mut heap = RtHeap::new();
    // SAFETY: All tuples are allocated on `heap`.
    unsafe {
        // Fill the entire 2048-slot first chunk so `tuple2_free_head` becomes None.
        let mut chunk: Vec<Word> = Vec::with_capacity(2048);
        for i in 0..2048i64 {
            chunk.push(
                heap.alloc_tuple_pair_owned(Word::int(i), Word::int(i + 1))
                    .unwrap_or(Word::unit()),
            );
        }
        // Promote the last two slab 2-tuples to atomic RC and drop via `dec_rc_atomic`.
        let a = chunk.pop().unwrap_or(Word::unit());
        let b = chunk.pop().unwrap_or(Word::unit());
        assert!(heap.promote_rc_atomic(a).is_ok());
        assert!(heap.promote_rc_atomic(b).is_ok());
        assert!(heap.dec_rc_atomic(a).is_ok());
        assert!(heap.dec_rc_atomic(b).is_ok());

        // Next alloc finds `tuple2_free_head == None` and drains `atomic_tuple2_free`.
        let drained = heap
            .alloc_tuple_pair_owned(Word::int(777), Word::int(888))
            .unwrap_or(Word::unit());
        assert_eq!(heap.tuple_get(drained, 0).ok(), Some(Word::int(777)));
        assert_eq!(heap.tuple_get(drained, 1).ok(), Some(Word::int(888)));
        assert!(heap.dec_rc(drained).is_ok());
        for w in chunk {
            assert!(heap.dec_rc(w).is_ok());
        }
        assert_eq!(heap.live_objects(), 0);

        // Exercise deferred retire (`free_dead_node_mut`) on both slab 2-tuples and 3-tuples.
        let mut chain2 = Word::int(0);
        let mut chain3 = Word::int(0);
        for i in 0..300i64 {
            chain2 = heap
                .alloc_tuple_pair_owned(chain2, Word::int(i))
                .unwrap_or(Word::unit());
            chain3 = heap
                .alloc_tuple_moving(&[chain3, Word::int(i), Word::int(i + 1)])
                .unwrap_or(Word::unit());
        }
        assert!(heap.dec_rc(chain2).is_ok());
        assert!(heap.dec_rc(chain3).is_ok());
        // Force a small alloc to flush any retired nodes and verify zero leaks.
        let flush = heap
            .alloc_tuple_pair_owned(Word::int(1), Word::int(2))
            .unwrap_or(Word::unit());
        assert!(heap.dec_rc(flush).is_ok());
        assert_eq!(heap.live_objects(), 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "unit-testing RtHeap::dec_rc and alloc_tuple on codec edge and rollback paths"
)]
fn pair_slab_codec_sentinels_errors_and_oom_rollbacks() {
    let leaf = 42u32;
    let ovf = 9u32;
    // Non-1 low-bit sentinel fallback decodes to `sentinel_atom_id`.
    assert_eq!(decode_niched_sentinel(2, leaf), Word::atom(leaf));
    assert_eq!(encode_niched_atom(leaf, leaf), 0);

    let mut heap = RtHeap::new();
    let tagged = encode_niched_atom(ovf, leaf);
    // SAFETY: All sentinels and niched pairs belong exclusively to `heap`.
    unsafe {
        // Sentinel / atom top-level fast paths.
        assert_eq!(
            heap.niched_pair_to_word(0, leaf).ok(),
            Some(Word::atom(leaf))
        );
        assert_eq!(
            heap.niched_pair_to_word(tagged, leaf).ok(),
            Some(Word::atom(ovf))
        );
        assert_eq!(
            heap.word_to_niched_pair(Word::atom(leaf), leaf).ok(),
            Some(0)
        );
        assert_eq!(
            heap.word_to_niched_pair(Word::atom(ovf), leaf).ok(),
            Some(tagged)
        );

        // Non-unique & sentinel `reuse_niched_pair`, `inc_rc_niched_pair`, `niched_pair_get` errors.
        let n1 = heap.alloc_niched_pair(0, 0).unwrap_or(0);
        assert!(heap.inc_rc_niched_pair(n1).is_ok());
        let fresh = heap.reuse_niched_pair(n1, 0, tagged).unwrap_or(0);
        assert_ne!(fresh, n1);
        assert_eq!(heap.niched_pair_get(fresh, 1).ok(), Some(tagged));
        assert!(heap.niched_pair_get(0, 0).is_err());
        assert!(heap.niched_pair_get(fresh, 2).is_err());
        let from_sent = heap.reuse_niched_pair(0, 0, 0).unwrap_or(0);
        assert!(heap.dec_rc_niched_pair(n1).is_ok());
        assert!(heap.dec_rc_niched_pair(fresh).is_ok());
        assert!(heap.dec_rc_niched_pair(from_sent).is_ok());
    }
    assert_eq!(heap.live_objects(), 0);

    // `word_to_niched_pair` hitting len != 2 AFTER building a valid left subtree (rollback `vals`).
    // SAFETY: All tuples are allocated on `heap` and owned by `root`.
    unsafe {
        let good_left = heap
            .alloc_tuple_pair_owned(Word::atom(leaf), Word::atom(leaf))
            .unwrap_or(Word::unit());
        let bad_right = heap
            .alloc_tuple(&[Word::atom(leaf), Word::atom(leaf), Word::atom(leaf)])
            .unwrap_or(Word::unit());
        let root = heap
            .alloc_tuple_pair_owned(good_left, bad_right)
            .unwrap_or(Word::unit());
        assert!(heap.word_to_niched_pair(root, leaf).is_err());
        assert!(heap.dec_rc(root).is_ok());
        assert_eq!(heap.live_objects(), 0);
    }

    // `niched_pair_to_word` budget OOM mid-tree triggers rollback cleanup with zero leaks.
    let mut lim_a = RtHeap::with_memory_limit(180);
    let l_leaf = lim_a.alloc_niched_pair(0, 0).unwrap_or(0);
    let r_leaf = lim_a.alloc_niched_pair(0, 0).unwrap_or(0);
    let t_root = lim_a.alloc_niched_pair(l_leaf, r_leaf).unwrap_or(0);
    // SAFETY: `t_root` is a live niched-pair tree allocated on `lim_a`.
    unsafe {
        assert!(lim_a.niched_pair_to_word(t_root, leaf).is_err());
        assert!(lim_a.dec_rc_niched_pair(t_root).is_ok());
    }
    assert_eq!(lim_a.live_objects(), 0);

    // `word_to_niched_pair` budget OOM mid-tree triggers rollback cleanup with zero leaks.
    let mut lim_b = RtHeap::with_memory_limit(200);
    // SAFETY: All tuples are allocated on `lim_b` and owned by `wt`.
    unsafe {
        let wl = lim_b
            .alloc_tuple_pair_owned(Word::atom(leaf), Word::atom(leaf))
            .unwrap_or(Word::unit());
        let wr = lim_b
            .alloc_tuple_pair_owned(Word::atom(leaf), Word::atom(leaf))
            .unwrap_or(Word::unit());
        let wt = lim_b.alloc_tuple_pair_owned(wl, wr).unwrap_or(Word::unit());
        assert!(lim_b.word_to_niched_pair(wt, leaf).is_err());
        assert!(lim_b.dec_rc(wt).is_ok());
        assert_eq!(lim_b.live_objects(), 0);
    }

    // Cover `decode_niched_sentinel` fallback arm + direct `encode_niched_atom` + deep
    // iterative-retire `free_dead_node_mut` for both slab Tuple2 and non-slab Tuple3 nodes.
    assert_eq!(
        zed_rt::pair_slab_codec::decode_niched_sentinel(8, leaf),
        Word::atom(leaf)
    );
    assert_eq!(zed_rt::pair_slab_codec::encode_niched_atom(leaf, leaf), 0);
    assert_eq!(
        zed_rt::pair_slab_codec::encode_niched_atom(ovf, leaf),
        tagged
    );
    let mut deep_heap = RtHeap::new();
    // SAFETY: Each allocated tuple exclusively owns its child; dropping root drains retire queue.
    unsafe {
        let mut chain2 = Word::atom(leaf);
        let mut chain3 = Word::atom(leaf);
        for _ in 0..96 {
            chain2 = deep_heap
                .alloc_tuple_pair_owned(chain2, Word::atom(leaf))
                .unwrap_or(Word::unit());
            let next3 = deep_heap
                .alloc_tuple(&[chain3, Word::atom(leaf), Word::atom(leaf)])
                .unwrap_or(Word::unit());
            assert!(deep_heap.dec_rc(chain3).is_ok());
            chain3 = next3;
        }
        assert!(deep_heap.dec_rc(chain2).is_ok());
        assert!(deep_heap.dec_rc(chain3).is_ok());
        assert_eq!(deep_heap.live_objects(), 0);
    }
}

#[test]
fn owned_niched_pair_safe_wrapper_oom_and_cross_heap_guards() {
    use zed_rt::pair_slab_codec::OwnedNichedPair;
    let mut heap = RtHeap::new();
    let leaf = OwnedNichedPair::leaf();
    assert_eq!(leaf.raw(), 0);
    assert!(format!("{leaf:?}").contains("OwnedNichedPair"));
    assert_eq!(heap.release_niched_pair(leaf), Ok(()));

    let l = heap
        .alloc_niched_pair_owned(OwnedNichedPair::leaf(), OwnedNichedPair::leaf())
        .expect("left");
    let r = heap
        .alloc_niched_pair_owned(OwnedNichedPair::leaf(), OwnedNichedPair::leaf())
        .expect("right");
    let root = heap.alloc_niched_pair_owned(l, r).expect("root");
    assert_ne!(root.raw(), 0);
    assert_eq!(heap.live_objects(), 3);
    assert_eq!(heap.release_niched_pair(root), Ok(()));
    assert_eq!(heap.live_objects(), 0);

    // Cross-heap rejection on both `alloc_niched_pair_owned` (left and right) and `release_niched_pair`.
    let mut other = RtHeap::new();
    let fresh_uninit = RtHeap::new();
    let mut fresh_uninit = fresh_uninit;
    let foreign_a = other
        .alloc_niched_pair_owned(OwnedNichedPair::leaf(), OwnedNichedPair::leaf())
        .expect("foreign_a");
    assert!(fresh_uninit.release_niched_pair(foreign_a).is_err());
    let foreign_b = other
        .alloc_niched_pair_owned(OwnedNichedPair::leaf(), OwnedNichedPair::leaf())
        .expect("foreign_b");
    let local_ok = heap
        .alloc_niched_pair_owned(OwnedNichedPair::leaf(), OwnedNichedPair::leaf())
        .expect("local_ok");
    assert!(heap.alloc_niched_pair_owned(foreign_b, local_ok).is_err());
    assert_eq!(heap.live_objects(), 0);
    let local_ok2 = heap
        .alloc_niched_pair_owned(OwnedNichedPair::leaf(), OwnedNichedPair::leaf())
        .expect("local_ok2");
    let foreign_c = other
        .alloc_niched_pair_owned(OwnedNichedPair::leaf(), OwnedNichedPair::leaf())
        .expect("foreign_c");
    assert!(heap.alloc_niched_pair_owned(local_ok2, foreign_c).is_err());
    assert_eq!(heap.live_objects(), 0);

    // OOM rollback releases both `self`-owned children cleanly with zero leaks.
    let mut tight = RtHeap::with_memory_limit(2 * zed_rt::pair_slab::NICHED_PAIR_NODE_BYTES as u64);
    let tl = tight
        .alloc_niched_pair_owned(OwnedNichedPair::leaf(), OwnedNichedPair::leaf())
        .expect("tl");
    let tr = tight
        .alloc_niched_pair_owned(OwnedNichedPair::leaf(), OwnedNichedPair::leaf())
        .expect("tr");
    assert!(tight.alloc_niched_pair_owned(tl, tr).is_err());
    assert_eq!(tight.live_objects(), 0);
}
