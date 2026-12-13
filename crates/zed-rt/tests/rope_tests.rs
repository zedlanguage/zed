//! UTF-8 differential equivalence, AVL single/double rotation, OOM, and 50k append tests
//! for `zed-rt` ropes.

use zed_rt::{ObjTag, RtError, RtHeap, Word};

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn assert_rope_matches_string(
    heap: &mut RtHeap,
    rope: Word,
    expected: &str,
) -> Result<(), RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        assert_eq!(heap.rope_byte_len(rope)?, expected.len() as u64);
        assert_eq!(heap.rope_char_len(rope)?, expected.chars().count() as u64);
        assert_eq!(heap.rope_to_string(rope)?, expected);

        for (i, &b) in expected.as_bytes().iter().enumerate() {
            assert_eq!(heap.rope_byte_at(rope, i as u64)?, b);
        }
        for (ci, ch) in expected.chars().enumerate() {
            assert_eq!(heap.rope_char_at(rope, ci as u64)?, ch);
        }
        assert!(matches!(
            heap.rope_byte_at(rope, expected.len() as u64),
            Err(RtError::OutOfBounds { .. })
        ));
        assert!(matches!(
            heap.rope_char_at(rope, expected.chars().count() as u64),
            Err(RtError::OutOfBounds { .. })
        ));

        for idx in 0..=expected.len() {
            let res = heap.rope_split_byte(rope, idx as u64);
            if expected.is_char_boundary(idx) {
                let (l, r) = res?;
                assert_eq!(heap.rope_to_string(l)?, &expected[..idx]);
                assert_eq!(heap.rope_to_string(r)?, &expected[idx..]);
                heap.dec_rc(l)?;
                heap.dec_rc(r)?;
            } else {
                assert!(matches!(res, Err(RtError::InvalidUtf8 { offset }) if offset == idx));
            }
        }
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn rope_utf8_differential_equivalence_across_coalescing_and_splits() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let sample = "alpha·βγδ·中文·🦀🚀·omega";

        // Build via single leaf, 1-char appends (exercises coalescing), and empty-side concats.
        let single = heap.alloc_rope_str(sample).unwrap();
        let empty = heap.alloc_rope_str("").unwrap();
        let right_empty = heap.rope_concat(single, empty).unwrap();
        assert_eq!(heap.rope_to_string(right_empty).unwrap(), sample);
        heap.dec_rc(right_empty).unwrap();
        heap.dec_rc(empty).unwrap();
        assert_rope_matches_string(&mut heap, single, sample).unwrap();

        let mut by_char = heap.alloc_rope_str("").unwrap();
        for ch in sample.chars() {
            let mut buf = [0u8; 4];
            let piece = heap.alloc_rope_str(ch.encode_utf8(&mut buf)).unwrap();
            let next = heap.rope_concat(by_char, piece).unwrap();
            heap.dec_rc(by_char).unwrap();
            heap.dec_rc(piece).unwrap();
            by_char = next;
        }
        assert_rope_matches_string(&mut heap, by_char, sample).unwrap();

        // Multi-leaf RopeConcat (> 512 bytes): verify EVERY char_at & byte_at across subtrees.
        let long_expected = sample.repeat(20);
        let mut long_rope = heap.alloc_rope_str("").unwrap();
        for _ in 0..20 {
            let next = heap.rope_concat(long_rope, single).unwrap();
            heap.dec_rc(long_rope).unwrap();
            long_rope = next;
        }
        assert_eq!(heap.rope_to_string(long_rope).unwrap(), long_expected);
        assert!(heap.rope_height(long_rope).unwrap() >= 1);
        for (ci, ch) in long_expected.chars().enumerate() {
            assert_eq!(heap.rope_char_at(long_rope, ci as u64).unwrap(), ch);
        }

        // Slice every valid boundary pair and verify leak-free error on invalid UTF-8 end boundary.
        let boundaries: Vec<usize> = long_expected
            .char_indices()
            .map(|(i, _)| i)
            .chain(std::iter::once(long_expected.len()))
            .collect();
        for &start in boundaries.iter().step_by(7) {
            for &end in boundaries.iter().step_by(11) {
                if start <= end {
                    let sliced = heap
                        .rope_slice_bytes(long_rope, start as u64, end as u64)
                        .unwrap();
                    assert_eq!(
                        heap.rope_to_string(sliced).unwrap(),
                        &long_expected[start..end]
                    );
                    heap.dec_rc(sliced).unwrap();
                }
            }
        }
        assert!(matches!(
            heap.rope_slice_bytes(long_rope, 10, 5),
            Err(RtError::OutOfBounds { .. })
        ));
        // Byte offset inside the 2-byte `·` character (starts at byte 5 in "alpha·").
        assert!(matches!(
            heap.rope_slice_bytes(long_rope, 0, 6),
            Err(RtError::InvalidUtf8 { .. })
        ));
        assert!(matches!(
            heap.rope_split_byte(long_rope, long_expected.len() as u64 + 1),
            Err(RtError::OutOfBounds { .. })
        ));

        heap.dec_rc(single).unwrap();
        heap.dec_rc(by_char).unwrap();
        heap.dec_rc(long_rope).unwrap();
        assert_eq!(heap.live_objects(), 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn rope_avl_single_and_double_rotations_and_tail_flushes() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        // Large chunks (> 512 bytes) guarantee separate leaves and exercise LL, LR, RR, RL rotations.
        let a_str = "A".repeat(600);
        let b_str = "B".repeat(600);
        let c_str = "C".repeat(600);
        let d_str = "D".repeat(600);
        let a = heap.alloc_rope_str(&a_str).unwrap();
        let b = heap.alloc_rope_str(&b_str).unwrap();
        let c = heap.alloc_rope_str(&c_str).unwrap();
        let d = heap.alloc_rope_str(&d_str).unwrap();
        let expected_abcd = format!("{a_str}{b_str}{c_str}{d_str}");

        // Explicit LR double rotation: concat(a[0], concat(concat(b[0], c[0])[1], d[0])[2]).
        let bc = heap.rope_concat(b, c).unwrap();
        let bcd = heap.rope_concat(bc, d).unwrap();
        let lr_rot = heap.rope_concat(a, bcd).unwrap();
        assert_eq!(heap.rope_to_string(lr_rot).unwrap(), expected_abcd);
        assert_eq!(heap.rope_height(lr_rot).unwrap(), 2);

        // Explicit RL double rotation: concat(concat(a[0], concat(b[0], c[0])[1])[2], d[0]).
        let abc = heap.rope_concat(a, bc).unwrap();
        let rl_rot = heap.rope_concat(abc, d).unwrap();
        assert_eq!(heap.rope_to_string(rl_rot).unwrap(), expected_abcd);
        assert_eq!(heap.rope_height(rl_rot).unwrap(), 2);

        // Right-heavy (RR) and left-heavy (LL) sequential builds.
        let mut right_rope = heap.alloc_rope_str("").unwrap();
        let mut left_rope = heap.alloc_rope_str("").unwrap();
        for _ in 0..120 {
            let nr = heap.rope_concat(right_rope, a).unwrap();
            heap.dec_rc(right_rope).unwrap();
            right_rope = nr;
            let nl = heap.rope_concat(a, left_rope).unwrap();
            heap.dec_rc(left_rope).unwrap();
            left_rope = nl;
        }
        assert!(heap.rope_height(right_rope).unwrap() <= 11);
        assert!(heap.rope_height(left_rope).unwrap() <= 11);
        assert_eq!(
            heap.rope_to_string(right_rope).unwrap(),
            heap.rope_to_string(left_rope).unwrap()
        );

        // Prepending onto a rope that holds an un-flushed root tail leaf flushes right cleanly.
        let tiny = heap.alloc_rope_str("tail").unwrap();
        let with_tail = heap.rope_concat(right_rope, tiny).unwrap();
        let prepended = heap.rope_concat(b, with_tail).unwrap();
        assert_eq!(
            heap.rope_byte_len(prepended).unwrap(),
            heap.rope_byte_len(b).unwrap() + heap.rope_byte_len(with_tail).unwrap()
        );

        // Deep-split and rejoin unequal heights.
        let (s1, s2) = heap.rope_split_byte(prepended, 80).unwrap();
        let rejoined = heap.rope_concat(s1, s2).unwrap();
        assert_eq!(
            heap.rope_to_string(rejoined).unwrap(),
            heap.rope_to_string(prepended).unwrap()
        );

        for w in [
            a, b, c, d, bc, bcd, lr_rot, abc, rl_rot, right_rope, left_rope, tiny, with_tail,
            prepended, s1, s2, rejoined,
        ] {
            heap.dec_rc(w).unwrap();
        }
        assert_eq!(heap.live_objects(), 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn rope_50k_appends_error_paths_and_oom_cleanup() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let mut rope = heap.alloc_rope_str("").unwrap();
        for i in 0..50_000u32 {
            let piece = if i % 2 == 0 { "abcd" } else { "efgh" };
            let leaf = heap.alloc_rope_str(piece).unwrap();
            let next = heap.rope_concat(rope, leaf).unwrap();
            heap.dec_rc(rope).unwrap();
            heap.dec_rc(leaf).unwrap();
            rope = next;
        }
        assert_eq!(heap.rope_byte_len(rope).unwrap(), 200_000);
        assert_eq!(heap.rope_char_len(rope).unwrap(), 200_000);
        assert!(heap.rope_height(rope).unwrap() <= 18);
        assert_eq!(heap.rope_byte_at(rope, 0).unwrap(), b'a');
        assert_eq!(heap.rope_byte_at(rope, 199_999).unwrap(), b'h');

        // Non-rope tag & UTF-8 errors across all query operations.
        let tup = heap.alloc_tuple(&[]).unwrap();
        assert!(matches!(
            heap.rope_byte_len(tup),
            Err(RtError::TagMismatch {
                expected: ObjTag::RopeLeaf,
                actual: ObjTag::Tuple
            })
        ));
        assert!(matches!(
            heap.rope_height(tup),
            Err(RtError::TagMismatch { .. })
        ));
        assert!(matches!(
            heap.rope_to_string(tup),
            Err(RtError::TagMismatch { .. })
        ));
        assert!(matches!(
            heap.rope_concat(rope, tup),
            Err(RtError::TagMismatch { .. })
        ));
        assert!(matches!(
            heap.rope_slice_bytes(tup, 0, 0),
            Err(RtError::TagMismatch { .. })
        ));
        assert!(matches!(
            heap.rope_byte_at(tup, 0),
            Err(RtError::TagMismatch { .. })
        ));
        assert!(matches!(
            heap.rope_char_at(tup, 0),
            Err(RtError::TagMismatch { .. })
        ));
        assert!(matches!(
            heap.rope_for_each_chunk(tup, |_| {}),
            Err(RtError::TagMismatch { .. })
        ));
        assert!(matches!(
            heap.rope_split_byte(tup, 0),
            Err(RtError::TagMismatch { .. })
        ));
        assert!(matches!(
            heap.alloc_rope_utf8(&[0xc0, 0xaf]),
            Err(RtError::InvalidUtf8 { offset: 0 })
        ));

        // Invalid UTF-8 start offset on slice exercises first split failure cleanly.
        let mb = heap.alloc_rope_str("a🦀b").unwrap();
        assert!(matches!(
            heap.rope_slice_bytes(mb, 2, 5),
            Err(RtError::InvalidUtf8 { offset: 2 })
        ));
        heap.dec_rc(mb).unwrap();

        heap.dec_rc(tup).unwrap();
        heap.dec_rc(rope).unwrap();
        assert_eq!(heap.live_objects(), 0);

        // OOM during RopeConcat & leaf-split allocation cleans up without leaking.
        let mut tight = RtHeap::with_memory_limit(1_300);
        let big = "X".repeat(600);
        let l1 = tight.alloc_rope_str(&big).unwrap();
        let l2 = tight.alloc_rope_str(&big).unwrap();
        assert!(matches!(
            tight.rope_concat(l1, l2),
            Err(RtError::OutOfMemory { .. })
        ));
        assert_eq!(tight.refcount(l1).unwrap(), 1);
        assert_eq!(tight.refcount(l2).unwrap(), 1);
        tight.dec_rc(l1).unwrap();
        tight.dec_rc(l2).unwrap();
        assert_eq!(tight.live_objects(), 0);

        // OOM on second leaf of rope_split_byte releases first leaf cleanly.
        let mut split_tight = RtHeap::with_memory_limit(105);
        let thirty_two = split_tight
            .alloc_rope_str("0123456789abcdef0123456789abcdef")
            .unwrap();
        assert!(matches!(
            split_tight.rope_split_byte(thirty_two, 16),
            Err(RtError::OutOfMemory { .. })
        ));
        split_tight.dec_rc(thirty_two).unwrap();
        assert_eq!(split_tight.live_objects(), 0);

        // OOM inside tail-leaf coalescing (`try_append_tail_leaf`) leaves existing rope intact.
        let mut tail_tight = RtHeap::with_memory_limit(820);
        let big_l = tail_tight.alloc_rope_str(&big).unwrap(); // 624 B
        let tiny_t = tail_tight.alloc_rope_str("ab").unwrap(); // 26 B -> 650 B
        let with_t = tail_tight.rope_concat(big_l, tiny_t).unwrap(); // +88 B -> 738 B
        let pad = tail_tight.alloc_rope_str(&"z".repeat(40)).unwrap(); // +64 B -> 802 B
        assert!(matches!(
            tail_tight.rope_concat(with_t, pad),
            Err(RtError::OutOfMemory { .. })
        ));
        for w in [pad, with_t, tiny_t, big_l] {
            tail_tight.dec_rc(w).unwrap();
        }
        assert_eq!(tail_tight.live_objects(), 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn rope_coalesce_boundary_511_512_513_dag_overflow_and_rotation_split_oom() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();

        // 1. Exact LEAF_COALESCE_BYTES (512) boundary straddle: 511, 512, 513 bytes.
        let left_256 = "a".repeat(256);
        let l256 = heap.alloc_rope_str(&left_256).unwrap();
        let big_prefix_str = "P".repeat(600);
        let big_prefix = heap.alloc_rope_str(&big_prefix_str).unwrap();
        let with_tail_256 = heap.rope_concat(big_prefix, l256).unwrap();
        for (rhs_len, exp_leaf_h, exp_tail_h) in [(255usize, 0u8, 1u8), (256, 0, 1), (257, 1, 2)] {
            let rhs_str = "b".repeat(rhs_len);
            let rhs = heap.alloc_rope_str(&rhs_str).unwrap();
            let leaf_merged = heap.rope_concat(l256, rhs).unwrap();
            assert_eq!(heap.rope_height(leaf_merged).unwrap(), exp_leaf_h);
            assert_rope_matches_string(&mut heap, leaf_merged, &format!("{left_256}{rhs_str}"))
                .unwrap();

            let tail_merged = heap.rope_concat(with_tail_256, rhs).unwrap();
            assert_eq!(heap.rope_height(tail_merged).unwrap(), exp_tail_h);
            assert_eq!(
                heap.rope_to_string(tail_merged).unwrap(),
                format!("{big_prefix_str}{left_256}{rhs_str}")
            );
            heap.dec_rc(leaf_merged).unwrap();
            heap.dec_rc(tail_merged).unwrap();
            heap.dec_rc(rhs).unwrap();
        }
        for w in [with_tail_256, big_prefix, l256] {
            heap.dec_rc(w).unwrap();
        }
        assert_eq!(heap.live_objects(), 0);

        // 2. DAG-shared self-concatenation rejects u64 byte overflow cleanly (0 panics, 0 leaks).
        let mut dag = heap.alloc_rope_str("x").unwrap();
        let mut hit_oom = false;
        for _ in 0..70 {
            match heap.rope_concat(dag, dag) {
                Ok(next) => {
                    heap.dec_rc(dag).unwrap();
                    dag = next;
                }
                Err(err) => {
                    assert!(matches!(err, RtError::OutOfMemory { .. }));
                    hit_oom = true;
                    break;
                }
            }
        }
        assert!(hit_oom);
        let dag_len = heap.rope_byte_len(dag).unwrap();
        let (dl, dr) = heap.rope_split_byte(dag, 1).unwrap();
        assert_eq!(heap.rope_byte_len(dl).unwrap(), 1);
        assert_eq!(heap.rope_byte_len(dr).unwrap(), dag_len - 1);
        for w in [dl, dr, dag] {
            heap.dec_rc(w).unwrap();
        }
        assert_eq!(heap.live_objects(), 0);

        // 3. Exhaustive OOM step sweep across LR/RL double rotations, tail flushes, and deep splits.
        let chunk_a = "A".repeat(600);
        let chunk_b = "B".repeat(600);
        let chunk_c = "C".repeat(600);
        let chunk_d = "D".repeat(600);
        let (mut rot_oom, mut rot_ok, mut tail_oom, mut tail_ok, mut spl_oom, mut spl_ok) =
            (0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
        for extra in [0u64, 88, 176, 264, 352, 704] {
            // LR double rotation & RL double rotation under tight budgets.
            for is_rl in [false, true] {
                let mut h = RtHeap::new();
                let a = h.alloc_rope_str(&chunk_a).unwrap();
                let b = h.alloc_rope_str(&chunk_b).unwrap();
                let c = h.alloc_rope_str(&chunk_c).unwrap();
                let d = h.alloc_rope_str(&chunk_d).unwrap();
                let bc = h.rope_concat(b, c).unwrap();
                let mid = if is_rl {
                    h.rope_concat(a, bc).unwrap()
                } else {
                    h.rope_concat(bc, d).unwrap()
                };
                let base = h.stats().live_bytes;
                for w in [mid, bc, d, c, b, a] {
                    h.dec_rc(w).unwrap();
                }

                let mut cap_h = RtHeap::with_memory_limit(base + extra);
                let a = cap_h.alloc_rope_str(&chunk_a).unwrap();
                let b = cap_h.alloc_rope_str(&chunk_b).unwrap();
                let c = cap_h.alloc_rope_str(&chunk_c).unwrap();
                let d = cap_h.alloc_rope_str(&chunk_d).unwrap();
                let bc = cap_h.rope_concat(b, c).unwrap();
                let mid = if is_rl {
                    cap_h.rope_concat(a, bc).unwrap()
                } else {
                    cap_h.rope_concat(bc, d).unwrap()
                };
                let res = if is_rl {
                    cap_h.rope_concat(mid, d)
                } else {
                    cap_h.rope_concat(a, mid)
                };
                match res {
                    Ok(w) => {
                        rot_ok += 1;
                        cap_h.dec_rc(w).unwrap();
                    }
                    Err(err) => {
                        assert!(matches!(err, RtError::OutOfMemory { .. }));
                        rot_oom += 1;
                    }
                }
                for w in [mid, bc, d, c, b, a] {
                    cap_h.dec_rc(w).unwrap();
                }
                assert_eq!(cap_h.live_objects(), 0);
            }

            // Tail-flush OOM in `join_owned` (both left & right operands carrying root tail leaves).
            let mut probe = RtHeap::new();
            let mut tall = probe.alloc_rope_str(&chunk_a).unwrap();
            for _ in 0..7 {
                let n = probe.rope_concat(tall, tall).unwrap();
                probe.dec_rc(tall).unwrap();
                tall = n;
            }
            let tiny = probe.alloc_rope_str("t").unwrap();
            let tall_tail = probe.rope_concat(tall, tiny).unwrap();
            let base_tail = probe.stats().live_bytes;
            for w in [tall_tail, tiny, tall] {
                probe.dec_rc(w).unwrap();
            }
            let mut cap_t = RtHeap::with_memory_limit(base_tail + extra);
            let mut tall = cap_t.alloc_rope_str(&chunk_a).unwrap();
            for _ in 0..7 {
                let n = cap_t.rope_concat(tall, tall).unwrap();
                cap_t.dec_rc(tall).unwrap();
                tall = n;
            }
            let tiny = cap_t.alloc_rope_str("t").unwrap();
            let tall_tail = cap_t.rope_concat(tall, tiny).unwrap();
            for res in [
                cap_t.rope_concat(tall_tail, tall),
                cap_t.rope_concat(tall, tall_tail),
            ] {
                match res {
                    Ok(w) => {
                        tail_ok += 1;
                        cap_t.dec_rc(w).unwrap();
                    }
                    Err(err) => {
                        assert!(matches!(err, RtError::OutOfMemory { .. }));
                        tail_oom += 1;
                    }
                }
            }
            for w in [tall_tail, tiny, tall] {
                cap_t.dec_rc(w).unwrap();
            }
            assert_eq!(cap_t.live_objects(), 0);

            // Multi-level split OOM inside left-sibling and right-sibling rejoin loops.
            // Splitting a 600B leaf allocates 2x 324B = 648B before sibling joins begin.
            let mut cap_s = RtHeap::with_memory_limit(base_tail + 660 + extra);
            let mut tall = cap_s.alloc_rope_str(&chunk_a).unwrap();
            for _ in 0..7 {
                let n = cap_s.rope_concat(tall, tall).unwrap();
                cap_s.dec_rc(tall).unwrap();
                tall = n;
            }
            let total_len = cap_s.rope_byte_len(tall).unwrap();
            for split_pos in [300, total_len - 300] {
                match cap_s.rope_split_byte(tall, split_pos) {
                    Ok((l, r)) => {
                        spl_ok += 1;
                        cap_s.dec_rc(l).unwrap();
                        cap_s.dec_rc(r).unwrap();
                    }
                    Err(err) => {
                        assert!(matches!(err, RtError::OutOfMemory { .. }));
                        spl_oom += 1;
                    }
                }
            }
            cap_s.dec_rc(tall).unwrap();
            assert_eq!(cap_s.live_objects(), 0);
        }
        assert!(
            rot_oom > 0 && rot_ok > 0 && tail_oom > 0 && tail_ok > 0 && spl_oom > 0 && spl_ok > 0
        );
    }
}
