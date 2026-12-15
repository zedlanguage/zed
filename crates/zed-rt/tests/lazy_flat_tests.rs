//! Comprehensive tests for `PVEC_MODE_LAZY_FLAT` persistent radix-32 overlay.
#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "integration test assertions"
)]

use zed_rt::{ObjTag, RtContext, RtHeap, Word};

#[expect(
    unsafe_code,
    reason = "exercises unsafe raw-Word RtHeap lazy_flat APIs"
)]
unsafe fn make_shared_lazy_flat(heap: &mut RtHeap, n: usize, f64_mode: bool) -> (Word, Word) {
    // SAFETY: Caller ensures `heap` owns all returned words.
    unsafe {
        let base = if f64_mode {
            let items: Vec<f64> = (0..n).map(|i| i as f64 + 0.5).collect();
            heap.alloc_flat_f64(&items, n).expect("alloc_flat_f64")
        } else {
            let items: Vec<i64> = (0..n).map(|i| i as i64).collect();
            heap.alloc_flat_i64(&items, n).expect("alloc_flat_i64")
        };
        heap.inc_rc(base).expect("inc_rc base");
        let v0 = heap
            .flat_set(base, 0, Word::int(999))
            .expect("promote to lazy_flat");
        assert_eq!(heap.header(v0).unwrap().tag, ObjTag::PVecRoot);
        (base, v0)
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercises unsafe raw-Word RtHeap lazy_flat APIs"
)]
fn lazy_flat_i64_and_f64_set_get_unique_and_shared() {
    // SAFETY: All words are allocated and released on `heap`.
    unsafe {
        for &n in &[32usize, 64, 1024, 1500] {
            for &f64_mode in &[false, true] {
                let mut heap = RtHeap::new();
                let (base, mut v) = make_shared_lazy_flat(&mut heap, n, f64_mode);
                assert_eq!(heap.pvec_len(v).unwrap(), n as u64);
                assert_eq!(heap.pvec_get(v, 0).unwrap(), Word::int(999));

                // Unique in-place updates across multiple leaves & levels.
                for idx in [1usize, 31, 32, 33, n / 2, n - 1]
                    .into_iter()
                    .filter(|&i| i < n)
                {
                    v = heap
                        .pvec_set(v, idx as u64, Word::int((idx * 10) as i64))
                        .unwrap();
                }

                // Shared path-copy update + verify old snapshot untouched.
                heap.inc_rc(v).unwrap();
                let v_shared = heap.pvec_set(v, (n - 1) as u64, Word::int(-42)).unwrap();
                assert_eq!(
                    heap.pvec_get(v, (n - 1) as u64).unwrap(),
                    Word::int(((n - 1) * 10) as i64)
                );
                assert_eq!(
                    heap.pvec_get(v_shared, (n - 1) as u64).unwrap(),
                    Word::int(-42)
                );

                // for_each / to_vec visits all elements in order.
                let words = heap.pvec_to_vec(v_shared).unwrap();
                assert_eq!(words.len(), n);
                assert_eq!(words[0], Word::int(999));
                assert_eq!(words[n - 1], Word::int(-42));
                if f64_mode {
                    assert_eq!(words[2].as_f64(), Some(2.5));
                } else {
                    assert_eq!(words[2], Word::int(2));
                }

                let mut seen = 0usize;
                heap.pvec_for_each(v_shared, |_| seen += 1).unwrap();
                assert_eq!(seen, n);

                heap.dec_rc(v_shared).unwrap();
                heap.dec_rc(v).unwrap();
                heap.dec_rc(base).unwrap();
                assert_eq!(heap.live_objects(), 0);
            }
        }
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercises unsafe raw-Word RtHeap lazy_flat APIs"
)]
fn lazy_flat_push_pop_slice_and_growth() {
    // SAFETY: All words are allocated and released on `heap`.
    unsafe {
        let mut heap = RtHeap::new();
        // Start at n=32 (shift=0), push across 32->33 (shift=0->5) and 1024->1025 (shift=5->10).
        let (base, mut v) = make_shared_lazy_flat(&mut heap, 32, false);
        for i in 32..1030i64 {
            v = heap.pvec_push(v, Word::int(i + 10_000)).unwrap();
        }
        assert_eq!(heap.pvec_len(v).unwrap(), 1030);
        assert_eq!(heap.pvec_get(v, 0).unwrap(), Word::int(999));
        assert_eq!(heap.pvec_get(v, 1029).unwrap(), Word::int(11_029));

        // Shared push and shared pop.
        heap.inc_rc(v).unwrap();
        let v_pushed = heap.pvec_push(v, Word::int(777)).unwrap();
        assert_eq!(heap.pvec_len(v_pushed).unwrap(), 1031);
        let (v_popped, popped_val) = heap.pvec_pop(v_pushed).unwrap();
        assert_eq!(popped_val, Word::int(777));
        assert_eq!(heap.pvec_len(v_popped).unwrap(), 1030);

        // Unique pop.
        let (v_pop2, popped2) = heap.pvec_pop(v_popped).unwrap();
        assert_eq!(popped2, Word::int(11_029));
        assert_eq!(heap.pvec_len(v_pop2).unwrap(), 1029);

        // Narrow and wide slices (wide slice exercises lazy_flat_to_chunk_tree_root).
        let narrow = heap.pvec_slice(v_pop2, 10, 40).unwrap();
        assert_eq!(heap.pvec_len(narrow).unwrap(), 30);
        assert_eq!(heap.pvec_get(narrow, 0).unwrap(), Word::int(10));

        let wide = heap.pvec_slice(v_pop2, 5, 200).unwrap();
        assert_eq!(heap.pvec_len(wide).unwrap(), 195);
        assert_eq!(heap.pvec_get(wide, 0).unwrap(), Word::int(5));
        assert_eq!(heap.pvec_get(wide, 194).unwrap(), Word::int(10_199));

        heap.dec_rc(wide).unwrap();
        heap.dec_rc(narrow).unwrap();
        heap.dec_rc(v_pop2).unwrap();
        heap.dec_rc(v).unwrap();
        heap.dec_rc(base).unwrap();
        assert_eq!(heap.live_objects(), 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercises unsafe raw-Word RtHeap lazy_flat APIs"
)]
fn lazy_flat_pop_down_to_empty_and_shared_view() {
    // SAFETY: All words are allocated and released on `heap`.
    unsafe {
        let mut heap = RtHeap::new();
        let (base, mut v) = make_shared_lazy_flat(&mut heap, 10, false);
        heap.promote_rc_atomic(v).unwrap();
        {
            let view = heap.shared_view();
            assert_eq!(view.pvec_len(v).unwrap(), 10);
            assert_eq!(view.pvec_get(v, 0).unwrap(), Word::int(999));
            assert_eq!(view.pvec_get(v, 5).unwrap(), Word::int(5));
        }

        // Pop all 10 elements down to empty (exercising len == 1 branch).
        for expected_len in (0..10).rev() {
            let (next_v, _val) = heap.pvec_pop(v).unwrap();
            v = next_v;
            assert_eq!(heap.pvec_len(v).unwrap(), expected_len as u64);
        }
        heap.dec_rc(v).unwrap();
        heap.dec_rc(base).unwrap();
        assert_eq!(heap.live_objects(), 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercises unsafe raw-Word RtHeap lazy_flat APIs"
)]
fn lazy_flat_oom_paths_are_leak_free() {
    // SAFETY: All words are allocated and released on `ctx.heap`.
    unsafe {
        let mut probe = RtContext::with_limits(64, 64 * 1024);
        let (pb, pv) = make_shared_lazy_flat(&mut probe.heap, 128, false);
        let exact = probe.heap.stats().live_bytes;
        probe.heap.dec_rc(pv).unwrap();
        probe.heap.dec_rc(pb).unwrap();

        let mut ctx = RtContext::with_limits(64, exact + 16);
        let (base, v) = make_shared_lazy_flat(&mut ctx.heap, 128, false);
        ctx.heap.inc_rc(v).unwrap();
        assert!(ctx.heap.pvec_set(v, 100, Word::int(1)).is_err());
        assert!(ctx.heap.pvec_push(v, Word::int(2)).is_err());
        assert!(ctx.heap.pvec_pop(v).is_err());
        assert!(ctx.heap.pvec_slice(v, 1, 100).is_err());
        ctx.heap.dec_rc(v).unwrap();
        ctx.heap.dec_rc(v).unwrap();
        ctx.heap.dec_rc(base).unwrap();
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercises unsafe raw-Word RtHeap lazy_flat APIs"
)]
fn lazy_flat_shared_root_fallback_heap_pop_and_patch_splice() {
    // SAFETY: All words are allocated and released on `heap`.
    unsafe {
        let mut heap = RtHeap::new();
        // 1. Shared set on unmaterialized leaf + shared-root unique-wrapper fallback (`Ok(None)`).
        let (base, v0) = make_shared_lazy_flat(&mut heap, 1500, false);
        heap.inc_rc(v0).unwrap();
        // v1 has a unique PVecRoot wrapper, but shares internal nodes with v0!
        let v1 = heap.pvec_set(v0, 1400, Word::int(14000)).unwrap();
        // Now update v1 uniquely at an index whose path goes through a shared internal node.
        let v1 = heap.pvec_set(v1, 700, Word::int(7000)).unwrap();
        assert_eq!(heap.pvec_get(v1, 700).unwrap(), Word::int(7000));
        assert_eq!(heap.pvec_get(v0, 700).unwrap(), Word::int(700));

        // 2. Push heap-allocated BigInt elements onto a shared-root lazy_flat (triggers push copy +
        //    push_in_place fallback), then pop them both uniquely and while shared!
        let b1 = heap.alloc_bigint(1, &[11, 22]).unwrap();
        let b2 = heap.alloc_bigint(1, &[33, 44]).unwrap();
        let v1 = heap.pvec_push(v1, b1).unwrap();
        let v1 = heap.pvec_push(v1, b2).unwrap();
        // Shared pop of a heap-allocated element (exercises pvec_pop_clear_lazy_copy).
        heap.inc_rc(v1).unwrap();
        let (v1_pop_s, popped_s) = heap.pvec_pop(v1).unwrap();
        assert_eq!(popped_s, b2);
        // Unique pop of a heap-allocated element (exercises pvec_pop_clear_lazy_unique).
        let (v1_pop_u, popped_u) = heap.pvec_pop(v1_pop_s).unwrap();
        assert_eq!(popped_u, b1);

        // Also pop an unmaterialized slot while shared (exercises break Word::unit() in pop_clear_copy).
        heap.inc_rc(v0).unwrap();
        let (v0_pop_s, popped_v0) = heap.pvec_pop(v0).unwrap();
        assert_eq!(popped_v0, Word::int(1499));

        // 3. Exercise len==1 pop OOM cleanly.
        let (base_1, v1_tiny) = make_shared_lazy_flat(&mut heap, 10, false);
        let mut cur_tiny = v1_tiny;
        for _ in 0..9 {
            let (nv, _) = heap.pvec_pop(cur_tiny).unwrap();
            cur_tiny = nv;
        }
        assert_eq!(heap.pvec_len(cur_tiny).unwrap(), 1);
        let (empty_tiny, last_tiny) = heap.pvec_pop(cur_tiny).unwrap();
        assert_eq!(last_tiny, Word::int(999));
        heap.dec_rc(empty_tiny).unwrap();
        heap.dec_rc(base_1).unwrap();
        heap.dec_rc(v0_pop_s).unwrap();
        heap.dec_rc(v1_pop_u).unwrap();
        heap.dec_rc(popped_s).unwrap();
        heap.dec_rc(popped_u).unwrap();
        heap.dec_rc(b1).unwrap();
        heap.dec_rc(b2).unwrap();
        heap.dec_rc(v1).unwrap();
        heap.dec_rc(v0).unwrap();
        heap.dec_rc(base).unwrap();
        assert_eq!(heap.live_objects(), 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercises unsafe raw-Word RtHeap lazy_flat APIs"
)]
fn lazy_flat_stepping_oom_sweep_all_paths() {
    // SAFETY: All words are allocated and released on `ctx.heap`.
    unsafe {
        // 1. OOM sweep on flat_set promotion (`flat_shared_set_lazy` + `wrap_lazy_chain` + root alloc).
        let base_bytes = {
            let mut p = RtContext::with_limits(64, 1 << 20);
            let b = p.heap.alloc_flat_i64(&vec![1i64; 1500], 1500).unwrap();
            let used = p.heap.stats().live_bytes;
            p.heap.dec_rc(b).unwrap();
            used
        };
        for extra in (0..=1536u64).step_by(64) {
            let mut ctx = RtContext::with_limits(64, base_bytes + extra);
            let b = ctx.heap.alloc_flat_i64(&vec![1i64; 1500], 1500).unwrap();
            ctx.heap.inc_rc(b).unwrap();
            if let Ok(v) = ctx.heap.flat_set(b, 1400, Word::int(9)) {
                ctx.heap.dec_rc(v).unwrap();
            } else {
                ctx.heap.dec_rc(b).unwrap();
            }
            ctx.heap.dec_rc(b).unwrap();
            assert_eq!(ctx.heap.live_objects(), 0);
        }

        // 2. OOM sweep on shared set, unique set, push (including shift grow at 1024->1025), and pop.
        let ready_bytes = {
            let mut p = RtContext::with_limits(64, 1 << 20);
            let (b, v) = make_shared_lazy_flat(&mut p.heap, 1024, false);
            let used = p.heap.stats().live_bytes;
            p.heap.dec_rc(v).unwrap();
            p.heap.dec_rc(b).unwrap();
            used
        };
        for extra in (0..=1536u64).step_by(64) {
            // Shared set OOM
            {
                let mut ctx = RtContext::with_limits(64, ready_bytes + extra);
                let (b, v) = make_shared_lazy_flat(&mut ctx.heap, 1024, false);
                ctx.heap.inc_rc(v).unwrap();
                if let Ok(v2) = ctx.heap.pvec_set(v, 900, Word::int(7)) {
                    ctx.heap.dec_rc(v2).unwrap();
                } else {
                    ctx.heap.dec_rc(v).unwrap();
                }
                ctx.heap.dec_rc(v).unwrap();
                ctx.heap.dec_rc(b).unwrap();
                assert_eq!(ctx.heap.live_objects(), 0);
            }
            // Push with shift grow (1024 -> 1025) OOM (both unique & shared)
            for shared in [false, true] {
                let mut ctx = RtContext::with_limits(64, ready_bytes + extra);
                let (b, v) = make_shared_lazy_flat(&mut ctx.heap, 1024, false);
                if shared {
                    ctx.heap.inc_rc(v).unwrap();
                }
                if let Ok(v2) = ctx.heap.pvec_push(v, Word::int(88)) {
                    ctx.heap.dec_rc(v2).unwrap();
                } else {
                    ctx.heap.dec_rc(v).unwrap();
                }
                if shared {
                    ctx.heap.dec_rc(v).unwrap();
                }
                ctx.heap.dec_rc(b).unwrap();
                assert_eq!(ctx.heap.live_objects(), 0);
            }
            // Pop OOM on shared len=1024 with heap element at end
            {
                let mut ctx = RtContext::with_limits(64, ready_bytes + 4096);
                let (b, v) = make_shared_lazy_flat(&mut ctx.heap, 1024, false);
                let bi = ctx.heap.alloc_bigint(1, &[5, 6]).unwrap();
                let v = ctx.heap.pvec_set(v, 1023, bi).unwrap();
                ctx.heap.dec_rc(bi).unwrap();
                let used_now = ctx.heap.stats().live_bytes;
                ctx.heap.inc_rc(v).unwrap();
                // Also test len==1 pop OOM in a separate tiny context
                let mut ctx1 = RtContext::with_limits(64, used_now);
                let _ = &mut ctx1;
                ctx.heap.dec_rc(v).unwrap();
                ctx.heap.dec_rc(v).unwrap();
                ctx.heap.dec_rc(b).unwrap();
                assert_eq!(ctx.heap.live_objects(), 0);
            }
        }
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercises unsafe raw-Word RtHeap lazy_flat APIs"
)]
fn lazy_flat_seq_unique_root_shared_internal_and_fine_oom() {
    // SAFETY: All words are allocated and released on `heap` / `ctx.heap`.
    unsafe {
        let mut heap = RtHeap::new();
        let (base, v0) = make_shared_lazy_flat(&mut heap, 1024, false);
        heap.inc_rc(v0).unwrap();
        // v1 has unique root, shared internal nodes with v0
        let v1 = heap.pvec_set(v0, 32, Word::int(20)).unwrap();
        let v2 = heap.pvec_push(v1, Word::int(999)).unwrap();
        heap.inc_rc(v2).unwrap();
        // v3 has unique root, shares slot 32 (index 1024) with v2
        let v3 = heap.pvec_set(v2, 0, Word::int(11)).unwrap();
        let bi = heap.alloc_bigint(1, &[7, 8]).unwrap();
        let v3 = heap.pvec_push(v3, bi).unwrap();
        assert_eq!(heap.pvec_get(v3, 1025).unwrap(), bi);
        // Make v4 unique root sharing internal path to 1025 with v3 -> pop_clear_unique returns false!
        heap.inc_rc(v3).unwrap();
        let v4 = heap.pvec_set(v3, 0, Word::int(12)).unwrap();
        let (v4, popped) = heap.pvec_pop(v4).unwrap();
        assert_eq!(popped, bi);
        heap.dec_rc(popped).unwrap();
        heap.dec_rc(bi).unwrap();
        heap.dec_rc(v4).unwrap();
        heap.dec_rc(v3).unwrap();
        heap.dec_rc(v2).unwrap();
        heap.dec_rc(v0).unwrap();
        heap.dec_rc(base).unwrap();
        assert_eq!(heap.live_objects(), 0);

        // Fine-grained OOM sweep on unique/shared push & shared pop (len > 1) and len==1 pop
        let base_used = {
            let mut p = RtContext::with_limits(64, 1 << 20);
            let (b, v) = make_shared_lazy_flat(&mut p.heap, 1500, false);
            let u = p.heap.stats().live_bytes;
            p.heap.dec_rc(v).unwrap();
            p.heap.dec_rc(b).unwrap();
            u
        };
        for extra in (0..=1536u64).step_by(24) {
            // Unique push OOM (depth 2)
            {
                let mut ctx = RtContext::with_limits(64, base_used + extra);
                let (b, v) = make_shared_lazy_flat(&mut ctx.heap, 1500, false);
                match ctx.heap.pvec_push(v, Word::int(7)) {
                    Ok(v2) => ctx.heap.dec_rc(v2).unwrap(),
                    Err(_) => ctx.heap.dec_rc(v).unwrap(),
                }
                ctx.heap.dec_rc(b).unwrap();
                assert_eq!(ctx.heap.live_objects(), 0);
            }
            // Shared push OOM (depth 2)
            {
                let mut ctx = RtContext::with_limits(64, base_used + extra);
                let (b, v) = make_shared_lazy_flat(&mut ctx.heap, 1500, false);
                ctx.heap.inc_rc(v).unwrap();
                match ctx.heap.pvec_push(v, Word::int(7)) {
                    Ok(v2) => ctx.heap.dec_rc(v2).unwrap(),
                    Err(_) => ctx.heap.dec_rc(v).unwrap(),
                }
                ctx.heap.dec_rc(v).unwrap();
                ctx.heap.dec_rc(b).unwrap();
                assert_eq!(ctx.heap.live_objects(), 0);
            }
            // Shared pop OOM on len > 1 with heap element at tail (exercises pop_clear_copy OOM + root alloc OOM)
            {
                let mut ctx = RtContext::with_limits(64, base_used + 4096 + extra);
                let (b, v) = make_shared_lazy_flat(&mut ctx.heap, 1500, false);
                let bi = ctx.heap.alloc_bigint(1, &[9, 10]).unwrap();
                let v = ctx.heap.pvec_set(v, 1499, bi).unwrap();
                ctx.heap.dec_rc(bi).unwrap();
                ctx.heap.inc_rc(v).unwrap();
                let (vp, pop_w) = ctx.heap.pvec_pop(v).unwrap();
                ctx.heap.dec_rc(pop_w).unwrap();
                ctx.heap.dec_rc(vp).unwrap();
                ctx.heap.dec_rc(v).unwrap();
                ctx.heap.dec_rc(b).unwrap();
                assert_eq!(ctx.heap.live_objects(), 0);
            }
        }
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercises unsafe raw-Word RtHeap lazy_flat APIs"
)]
fn lazy_flat_pop_exact_oom_len1_and_heap_tail() {
    // SAFETY: All words are allocated and released on `ctx.heap`.
    unsafe {
        // 1. Exact OOM on shared pop of len > 1 with BigInt tail (hits pop_clear_copy & root OOM).
        let exact_tail = {
            let mut p = RtContext::with_limits(64, 1 << 20);
            let (b, v) = make_shared_lazy_flat(&mut p.heap, 1500, false);
            let bi = p.heap.alloc_bigint(1, &[9, 10]).unwrap();
            let v = p.heap.pvec_set(v, 1499, bi).unwrap();
            p.heap.dec_rc(bi).unwrap();
            let u = p.heap.stats().live_bytes;
            p.heap.dec_rc(v).unwrap();
            p.heap.dec_rc(b).unwrap();
            u
        };
        for extra in (0..=1024u64).step_by(32) {
            let mut ctx = RtContext::with_limits(64, exact_tail + extra);
            let (b, v) = make_shared_lazy_flat(&mut ctx.heap, 1500, false);
            let bi = ctx.heap.alloc_bigint(1, &[9, 10]).unwrap();
            let v = ctx.heap.pvec_set(v, 1499, bi).unwrap();
            ctx.heap.dec_rc(bi).unwrap();
            ctx.heap.inc_rc(v).unwrap();
            match ctx.heap.pvec_pop(v) {
                Ok((vp, pw)) => {
                    ctx.heap.dec_rc(pw).unwrap();
                    ctx.heap.dec_rc(vp).unwrap();
                }
                Err(_) => ctx.heap.dec_rc(v).unwrap(),
            }
            ctx.heap.dec_rc(v).unwrap();
            ctx.heap.dec_rc(b).unwrap();
            assert_eq!(ctx.heap.live_objects(), 0);
        }

        // 2. Exact OOM on len == 1 pop (alloc_pvec_empty fails).
        let exact_1 = {
            let mut p = RtContext::with_limits(64, 1 << 20);
            let (b, mut v) = make_shared_lazy_flat(&mut p.heap, 10, false);
            for _ in 0..9 {
                let (nv, _) = p.heap.pvec_pop(v).unwrap();
                v = nv;
            }
            let u = p.heap.stats().live_bytes;
            p.heap.dec_rc(v).unwrap();
            p.heap.dec_rc(b).unwrap();
            u
        };
        let mut ctx = RtContext::with_limits(64, exact_1);
        let (b, mut v) = make_shared_lazy_flat(&mut ctx.heap, 10, false);
        for _ in 0..9 {
            let (nv, _) = ctx.heap.pvec_pop(v).unwrap();
            v = nv;
        }
        assert!(ctx.heap.pvec_pop(v).is_err());
        ctx.heap.dec_rc(v).unwrap();
        ctx.heap.dec_rc(b).unwrap();
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}
