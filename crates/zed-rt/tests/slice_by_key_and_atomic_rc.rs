//! Persistent `O(log n)` AVL `pmap_slice_by_key` / `pset_slice_by_key` and
//! `RcHeader` atomic RC promotion + multi-thread `HeartbeatScheduler`
//! concurrent retain/release/reads unit, OOM-sweep, and PMU `1x -> 8x` scaling tests.

use std::cell::RefCell;
use std::error::Error;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling,
    check_scaling_allocating,
};
use zed_rt::abi::{
    zed_rt_ctx_free_checked, zed_rt_ctx_new, zed_rt_dec_rc_atomic, zed_rt_inc_rc_atomic,
    zed_rt_promote_rc_atomic,
};
use zed_rt::{
    HeartbeatConfig, HeartbeatScheduler, ObjTag, RC_ATOMIC_BIT, RcHeader, RtError, RtHeap, Word,
    rc_count_of, rc_is_atomic, tag,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const OLOGN_MAX_RATIO: f64 = 2.0;
const O1_MAX_RATIO: f64 = 1.5;

fn assert_ratio(
    rep: &ScalingReport,
    max_work: f64,
    expected_bytes: BytesExpectation,
    max_bytes: f64,
) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    assert!(
        rep.assert_bytes(expected_bytes).is_ok(),
        "{} failed bytes expectation {:?}: {rep:?}",
        rep.name,
        expected_bytes
    );
    assert!(
        rep.work_ratio <= max_work,
        "{} exceeded {:.2}x work ratio: {:.2}x",
        rep.name,
        max_work,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} exceeded {:.2}x bytes ratio: {:.2}x",
            rep.name,
            max_bytes,
            br
        );
    }
}

#[expect(unsafe_code, reason = "building PMap fixture inside RtHeap for tests")]
unsafe fn build_int_pmap(heap: &mut RtHeap, n: usize) -> Result<Word, RtError> {
    // SAFETY: All words inserted are inline integer scalars or owned by `heap`.
    unsafe {
        let mut m = heap.alloc_pmap_empty()?;
        for i in 0..n as i64 {
            let k = Word::int(i * 2);
            let v = Word::int(i * 10 + 1);
            m = heap.pmap_insert(m, k, v)?;
        }
        Ok(m)
    }
}

#[expect(unsafe_code, reason = "building PSet fixture inside RtHeap for tests")]
unsafe fn build_int_pset(heap: &mut RtHeap, n: usize) -> Result<Word, RtError> {
    // SAFETY: All elements inserted are inline integer scalars.
    unsafe {
        let mut s = heap.alloc_pset_empty()?;
        for i in 0..n as i64 {
            s = heap.pset_insert(s, Word::int(i * 2))?;
        }
        Ok(s)
    }
}

#[test]
#[expect(unsafe_code, reason = "testing raw-Word pmap/pset sliceByKey API")]
fn pmap_and_pset_slice_by_key_correctness_and_edge_cases() -> TestRes {
    // SAFETY: All heap words live in `heap` and are released before teardown.
    unsafe {
        let mut heap = RtHeap::new();
        let empty_m = heap.alloc_pmap_empty()?;
        let empty_sl = heap.pmap_slice_by_key(empty_m, Word::int(0), Some(Word::int(10)), true)?;
        assert_eq!(heap.pmap_len(empty_sl)?, 0);
        heap.dec_rc(empty_sl)?;
        heap.dec_rc(empty_m)?;

        let m = build_int_pmap(&mut heap, 64)?; // keys: 0, 2, 4, ..., 126
        // Below-min and above-max empty slices
        let lo_miss = heap.pmap_slice_by_key(m, Word::int(-20), Some(Word::int(-2)), true)?;
        assert_eq!(heap.pmap_len(lo_miss)?, 0);
        let hi_miss = heap.pmap_slice_by_key(m, Word::int(200), Some(Word::int(300)), true)?;
        assert_eq!(heap.pmap_len(hi_miss)?, 0);
        // Inverted bounds
        let inv = heap.pmap_slice_by_key(m, Word::int(50), Some(Word::int(10)), true)?;
        assert_eq!(heap.pmap_len(inv)?, 0);
        // Singleton hit [20, 20] inclusive vs exclusive
        let sing_hit = heap.pmap_slice_by_key(m, Word::int(20), Some(Word::int(20)), true)?;
        assert_eq!(
            heap.pmap_entries(sing_hit)?,
            vec![(Word::int(20), Word::int(101))]
        );
        let sing_excl = heap.pmap_slice_by_key(m, Word::int(20), Some(Word::int(20)), false)?;
        assert_eq!(heap.pmap_len(sing_excl)?, 0);
        // Singleton miss [21, 21]
        let sing_miss = heap.pmap_slice_by_key(m, Word::int(21), Some(Word::int(21)), true)?;
        assert_eq!(heap.pmap_len(sing_miss)?, 0);
        // Wide inclusive vs exclusive and open upper
        let wide_ex = heap.pmap_slice_by_key(m, Word::int(10), Some(Word::int(16)), false)?;
        assert_eq!(
            heap.pmap_entries(wide_ex)?,
            vec![
                (Word::int(10), Word::int(51)),
                (Word::int(12), Word::int(61)),
                (Word::int(14), Word::int(71)),
            ]
        );
        let wide_in = heap.pmap_slice_by_key(m, Word::int(10), Some(Word::int(16)), true)?;
        assert_eq!(heap.pmap_len(wide_in)?, 4);
        let open_hi = heap.pmap_slice_by_key(m, Word::int(122), None, false)?;
        assert_eq!(
            heap.pmap_entries(open_hi)?,
            vec![
                (Word::int(122), Word::int(611)),
                (Word::int(124), Word::int(621)),
                (Word::int(126), Word::int(631)),
            ]
        );
        // Wrong tag rejected cleanly
        let s = build_int_pset(&mut heap, 32)?;
        assert!(matches!(
            heap.pmap_slice_by_key(s, Word::int(0), Some(Word::int(10)), true),
            Err(RtError::TagMismatch {
                expected: ObjTag::PMap,
                actual: ObjTag::PSet
            })
        ));
        assert!(matches!(
            heap.pset_slice_by_key(m, Word::int(0), Some(Word::int(10)), true),
            Err(RtError::TagMismatch {
                expected: ObjTag::PSet,
                actual: ObjTag::PMap
            })
        ));
        // PSet singleton, open-upper, wide
        let s_sing = heap.pset_slice_by_key(s, Word::int(14), Some(Word::int(14)), true)?;
        assert_eq!(heap.pset_to_vec(s_sing)?, vec![Word::int(14)]);
        let s_wide = heap.pset_slice_by_key(s, Word::int(10), Some(Word::int(16)), false)?;
        assert_eq!(
            heap.pset_to_vec(s_wide)?,
            vec![Word::int(10), Word::int(12), Word::int(14)]
        );
        let s_open = heap.pset_slice_by_key(s, Word::int(60), None, false)?;
        assert_eq!(
            heap.pset_to_vec(s_open)?,
            vec![Word::int(60), Word::int(62)]
        );

        // Boxed string keys in PMap
        let mut sm = heap.alloc_pmap_empty()?;
        for key in ["alpha", "beta", "delta", "gamma", "omega"] {
            let ks = heap.alloc_rope_str(key)?;
            let vs = heap.alloc_rope_str(&key.to_ascii_uppercase())?;
            sm = heap.pmap_insert(sm, ks, vs)?;
            heap.dec_rc(ks)?;
            heap.dec_rc(vs)?;
        }
        let k_lo = heap.alloc_rope_str("beta")?;
        let k_hi = heap.alloc_rope_str("gamma")?;
        let sm_sl = heap.pmap_slice_by_key(sm, k_lo, Some(k_hi), true)?;
        assert_eq!(heap.pmap_len(sm_sl)?, 3);
        heap.dec_rc(k_lo)?;
        heap.dec_rc(k_hi)?;
        heap.dec_rc(sm_sl)?;
        heap.dec_rc(sm)?;

        for w in [
            lo_miss, hi_miss, inv, sing_hit, sing_excl, sing_miss, wide_ex, wide_in, open_hi, m,
            s_sing, s_wide, s_open, s,
        ] {
            heap.dec_rc(w)?;
        }
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "OOM sweep over pmap/pset sliceByKey verifying zero leaks"
)]
fn pmap_and_pset_slice_by_key_oom_sweep_zero_leaks() -> TestRes {
    // SAFETY: All words belong to each bounded `RtHeap` and are released cleanly.
    unsafe {
        let mut base = RtHeap::new();
        let m0 = build_int_pmap(&mut base, 64)?;
        let base_bytes = base.stats().live_bytes;
        base.dec_rc(m0)?;
        assert_eq!(base.live_objects(), 0);

        let mut saw_oom = false;
        let mut saw_ok = false;
        for extra in (0..=1536).step_by(32) {
            let mut h = RtHeap::with_memory_limit(base_bytes + extra);
            let m = build_int_pmap(&mut h, 64)?;
            for (lo, hi, inc) in [
                (Word::int(20), Some(Word::int(20)), true),
                (Word::int(20), Some(Word::int(90)), false),
                (Word::int(80), None, false),
            ] {
                match h.pmap_slice_by_key(m, lo, hi, inc) {
                    Ok(sl) => {
                        saw_ok = true;
                        h.dec_rc(sl)?;
                    }
                    Err(RtError::OutOfMemory { .. }) => {
                        saw_oom = true;
                    }
                    Err(other) => return Err(other.into()),
                }
            }
            h.dec_rc(m)?;
            assert_eq!(h.live_objects(), 0, "leak at OOM budget +{extra}");
        }
        assert!(saw_oom, "expected OOM under tight memory budget");
        assert!(saw_ok, "expected Ok under ample memory budget");

        // Same sweep for PSet
        let mut s_base = RtHeap::new();
        let s0 = build_int_pset(&mut s_base, 64)?;
        let s_base_bytes = s_base.stats().live_bytes;
        s_base.dec_rc(s0)?;
        assert_eq!(s_base.live_objects(), 0);
        let mut s_saw_oom = false;
        let mut s_saw_ok = false;
        for extra in (0..=4096).step_by(32) {
            let mut h = RtHeap::with_memory_limit(s_base_bytes + extra);
            let s = match build_int_pset(&mut h, 64) {
                Ok(s) => s,
                Err(RtError::OutOfMemory { .. }) => {
                    assert_eq!(h.live_objects(), 0);
                    continue;
                }
                Err(other) => return Err(other.into()),
            };
            match h.pset_slice_by_key(s, Word::int(16), Some(Word::int(96)), true) {
                Ok(sl) => {
                    s_saw_ok = true;
                    h.dec_rc(sl)?;
                }
                Err(RtError::OutOfMemory { .. }) => s_saw_oom = true,
                Err(other) => return Err(other.into()),
            }
            h.dec_rc(s)?;
            assert_eq!(h.live_objects(), 0, "pset leak at OOM budget +{extra}");
        }
        assert!(
            s_saw_oom && s_saw_ok,
            "expected both OOM and Ok for pset_slice_by_key: saw_oom={s_saw_oom}, saw_ok={s_saw_ok}"
        );
    }
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "multi-thread HeartbeatScheduler atomic RC stress test"
)]
fn atomic_rc_multiworker_shared_collections_and_c_abi() -> TestRes {
    // SAFETY: All heap words live in `heap`, promoted before worker sharing, and
    // every retain is paired with a matching release before teardown.
    unsafe {
        let mut heap = RtHeap::new();
        // Build nested PVec (with heap strings), PMap, and PamSeq
        let mut pv_items = Vec::with_capacity(512);
        for i in 0..512 {
            let s = heap.alloc_rope_str(&format!("v{i}"))?;
            let tup = heap.alloc_tuple(&[Word::int(i as i64), s])?;
            heap.dec_rc(s)?;
            pv_items.push(tup);
        }
        let pvec = heap.alloc_pvec(&pv_items)?;
        for w in pv_items {
            heap.dec_rc(w)?;
        }
        let pmap = build_int_pmap(&mut heap, 256)?;
        let seq_items: Vec<Word> = (0..512).map(Word::int).collect();
        let pam_seq = heap.alloc_pam_seq(&seq_items)?;

        assert!(!heap.is_atomic_rc(pvec)?);
        assert!(heap.is_unique(pvec));

        heap.promote_rc_atomic(pvec)?;
        heap.promote_rc_atomic(pmap)?;
        heap.promote_rc_atomic(pam_seq)?;
        // Idempotent re-promotion & Perceus uniqueness disabled once atomic
        heap.promote_rc_atomic(pvec)?;
        assert!(heap.is_atomic_rc(pvec)?);
        assert!(heap.is_atomic_rc(pmap)?);
        assert!(heap.is_atomic_rc(pam_seq)?);
        assert!(!heap.is_unique(pvec));
        assert_eq!(heap.refcount(pvec)?, 1);
        assert_ne!(
            heap.header(pvec)?
                .refcount
                .load(std::sync::atomic::Ordering::Relaxed)
                & RC_ATOMIC_BIT,
            0
        );

        // Concurrent 4-worker + 8-worker HeartbeatScheduler stress over SharedHeapView
        for workers in [4, 8] {
            let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 1))?;
            let view = heap.shared_view();
            let checksum = Arc::new(AtomicU64::new(0));
            let mut work: Vec<u64> = (0..1024).collect();
            sched.scope(|ctx| {
                ctx.par_for_each_mut(&mut work, &|slot| {
                    let idx = *slot;
                    view.inc_rc_atomic(pvec).unwrap();
                    view.inc_rc_atomic(pmap).unwrap();
                    view.inc_rc_atomic(pam_seq).unwrap();

                    let pv_len = view.pvec_len(pvec).unwrap();
                    let pm_len = view.pmap_len(pmap).unwrap();
                    let ps_len = view.pam_seq_len(pam_seq).unwrap();
                    assert_eq!(pv_len, 512);
                    assert_eq!(pm_len, 256);
                    assert_eq!(ps_len, 512);

                    let pv_elem = view.pvec_get(pvec, idx % pv_len).unwrap();
                    assert!(view.is_atomic_rc(pv_elem).unwrap());
                    let pm_val = view.pmap_get_int(pmap, ((idx % 256) * 2) as i64).unwrap();
                    assert_eq!(pm_val, Some(Word::int(((idx % 256) * 10 + 1) as i64)));
                    let ps_val = view.pam_seq_get(pam_seq, idx % 512).unwrap();
                    assert_eq!(ps_val, Word::int((idx % 512) as i64));

                    checksum.fetch_add(idx, Ordering::Relaxed);
                    view.dec_rc_atomic(pam_seq).unwrap();
                    view.dec_rc_atomic(pmap).unwrap();
                    view.dec_rc_atomic(pvec).unwrap();
                });
            });
            sched.shutdown();
            assert_eq!(heap.refcount(pvec)?, 1);
            assert_eq!(heap.refcount(pmap)?, 1);
            assert_eq!(heap.refcount(pam_seq)?, 1);
        }

        // Transfer FINAL references to worker threads inside HeartbeatScheduler::scope
        let sched_drop = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1))?;
        let view = heap.shared_view();
        sched_drop.scope(|ctx| {
            let ((), ()) = ctx.join(
                |_| {
                    view.dec_rc_atomic(pvec).unwrap();
                },
                |_| {
                    view.dec_rc_atomic(pmap).unwrap();
                    view.dec_rc_atomic(pam_seq).unwrap();
                },
            );
        });
        sched_drop.shutdown();
        assert_eq!(heap.live_objects(), 0);
        assert_eq!(heap.stats().live_bytes, 0);

        // C-ABI entrypoints + negative controls (null ctx, scalars, immortal, zero-RC)
        zed_rt_promote_rc_atomic(std::ptr::null_mut(), Word::int(1));
        zed_rt_inc_rc_atomic(std::ptr::null(), Word::int(1));
        zed_rt_dec_rc_atomic(std::ptr::null(), Word::int(1));
        let raw_ctx = zed_rt_ctx_new(64);
        let c_tup = (*raw_ctx).heap.alloc_tuple(&[Word::int(7), Word::int(9)])?;
        zed_rt_promote_rc_atomic(raw_ctx, c_tup);
        assert!((*raw_ctx).heap.is_atomic_rc(c_tup)?);
        zed_rt_inc_rc_atomic(raw_ctx, c_tup);
        assert_eq!((*raw_ctx).heap.refcount(c_tup)?, 2);
        // Mixing non-atomic inc_rc/dec_rc on a promoted object stays atomic-safe
        (*raw_ctx).heap.inc_rc(c_tup)?;
        assert_eq!((*raw_ctx).heap.refcount(c_tup)?, 3);
        zed_rt_dec_rc_atomic(raw_ctx, c_tup);
        (*raw_ctx).heap.dec_rc(c_tup)?;
        zed_rt_dec_rc_atomic(raw_ctx, c_tup);
        assert_eq!(zed_rt_ctx_free_checked(raw_ctx), 0);
    }
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "hardware-PMU 1x -> 8x scaling suite for sliceByKey and atomic RC"
)]
fn rt_slice_and_atomic_rc_pmu_scaling_benchmarks() -> TestRes {
    // SAFETY: All words belong to each per-benchmark `RtHeap` and are released on drop.
    unsafe {
        // 1. PMap sliceByKey: empty, singleton, and wide (all O(log n) <= 2.0x!)
        struct MapFixture {
            heap: RefCell<RtHeap>,
            map: Word,
            n: i64,
        }
        impl Drop for MapFixture {
            fn drop(&mut self) {
                // SAFETY: `self.map` is owned by `self.heap` and released once on drop.
                unsafe {
                    let h = self.heap.get_mut();
                    let _ = h.dec_rc(self.map);
                    assert_eq!(h.live_objects(), 0);
                }
            }
        }
        let make_map = |n: usize| {
            let mut heap = RtHeap::new();
            let map = build_int_pmap(&mut heap, n).unwrap();
            MapFixture {
                heap: RefCell::new(heap),
                map,
                n: n as i64,
            }
        };

        let r_pmap_empty = check_scaling(
            "rt_pmap_slice_by_key_empty_ologn",
            4_096,
            5,
            make_map,
            |f: &MapFixture| {
                let mut h = f.heap.borrow_mut();
                let mut acc = 0u64;
                for _ in 0..32 {
                    let sl = h
                        .pmap_slice_by_key(
                            f.map,
                            Word::int(f.n * 2 + 10),
                            Some(Word::int(f.n * 2 + 20)),
                            true,
                        )
                        .unwrap();
                    acc += h.pmap_len(sl).unwrap();
                    h.dec_rc(sl).unwrap();
                }
                acc
            },
        )?;
        assert_ratio(
            &r_pmap_empty,
            OLOGN_MAX_RATIO,
            BytesExpectation::MustAllocate,
            OLOGN_MAX_RATIO,
        );

        let r_pmap_sing = check_scaling(
            "rt_pmap_slice_by_key_singleton_ologn",
            4_096,
            5,
            make_map,
            |f: &MapFixture| {
                let mut h = f.heap.borrow_mut();
                let mut acc = 0u64;
                for i in 0..32 {
                    let k = Word::int(((f.n / 2) + i) * 2);
                    let sl = h.pmap_slice_by_key(f.map, k, Some(k), true).unwrap();
                    acc += h.pmap_len(sl).unwrap();
                    h.dec_rc(sl).unwrap();
                }
                acc
            },
        )?;
        assert_ratio(
            &r_pmap_sing,
            OLOGN_MAX_RATIO,
            BytesExpectation::MustAllocate,
            OLOGN_MAX_RATIO,
        );

        let r_pmap_wide = check_scaling(
            "rt_pmap_slice_by_key_wide_ologn",
            4_096,
            5,
            make_map,
            |f: &MapFixture| {
                let mut h = f.heap.borrow_mut();
                let mut acc = 0u64;
                for _ in 0..32 {
                    let lo = Word::int((f.n / 4) * 2);
                    let hi = Word::int(((3 * f.n) / 4) * 2);
                    let sl = h.pmap_slice_by_key(f.map, lo, Some(hi), false).unwrap();
                    acc += h.pmap_len(sl).unwrap();
                    h.dec_rc(sl).unwrap();
                }
                acc
            },
        )?;
        assert_ratio(
            &r_pmap_wide,
            OLOGN_MAX_RATIO,
            BytesExpectation::MustAllocate,
            OLOGN_MAX_RATIO,
        );

        // 2. PSet sliceByKey: empty, singleton, and wide (all O(log n) <= 2.0x!)
        struct SetFixture {
            heap: RefCell<RtHeap>,
            set: Word,
            n: i64,
        }
        impl Drop for SetFixture {
            fn drop(&mut self) {
                // SAFETY: `self.set` is owned by `self.heap` and released once on drop.
                unsafe {
                    let h = self.heap.get_mut();
                    let _ = h.dec_rc(self.set);
                    assert_eq!(h.live_objects(), 0);
                }
            }
        }
        let make_set = |n: usize| {
            let mut heap = RtHeap::new();
            let set = build_int_pset(&mut heap, n).unwrap();
            SetFixture {
                heap: RefCell::new(heap),
                set,
                n: n as i64,
            }
        };

        let r_pset_sing = check_scaling(
            "rt_pset_slice_by_key_singleton_ologn",
            4_096,
            5,
            make_set,
            |f: &SetFixture| {
                let mut h = f.heap.borrow_mut();
                let mut acc = 0u64;
                for i in 0..32 {
                    let k = Word::int(((f.n / 2) + i) * 2);
                    let sl = h.pset_slice_by_key(f.set, k, Some(k), true).unwrap();
                    acc += h.pset_len(sl).unwrap();
                    h.dec_rc(sl).unwrap();
                }
                acc
            },
        )?;
        assert_ratio(
            &r_pset_sing,
            OLOGN_MAX_RATIO,
            BytesExpectation::MustAllocate,
            OLOGN_MAX_RATIO,
        );

        let r_pset_wide = check_scaling(
            "rt_pset_slice_by_key_wide_ologn",
            4_096,
            5,
            make_set,
            |f: &SetFixture| {
                let mut h = f.heap.borrow_mut();
                let mut acc = 0u64;
                for _ in 0..32 {
                    let lo = Word::int((f.n / 4) * 2);
                    let hi = Word::int(((3 * f.n) / 4) * 2);
                    let sl = h.pset_slice_by_key(f.set, lo, Some(hi), false).unwrap();
                    acc += h.pset_len(sl).unwrap();
                    h.dec_rc(sl).unwrap();
                }
                acc
            },
        )?;
        assert_ratio(
            &r_pset_wide,
            OLOGN_MAX_RATIO,
            BytesExpectation::MustAllocate,
            OLOGN_MAX_RATIO,
        );

        // 3. Negative control: O(n) entry scan over PMap MUST exceed O(log n) 2.0x limit!
        let r_neg_scan = check_scaling_allocating(
            "rt_pmap_linear_scan_negative_control",
            2_048,
            3,
            make_map,
            |f: &MapFixture| {
                let h = f.heap.borrow();
                let entries = h.pmap_entries(f.map).unwrap();
                entries
                    .iter()
                    .filter(|&&(k, _)| k.as_int() == Some(f.n))
                    .count() as u64
            },
        )?;
        assert!(
            r_neg_scan.work_ratio > 4.0,
            "negative control failed: O(n) scan should exceed 4.0x, got {:.2}x",
            r_neg_scan.work_ratio
        );

        // 4. O(1) idempotent re-promotion (0 allocs, <= 1.5x work)
        let r_repromote = check_scaling(
            "rt_promote_rc_atomic_repromote_o1",
            4_096,
            5,
            |n| {
                let f = make_map(n);
                f.heap.borrow_mut().promote_rc_atomic(f.map).unwrap();
                f
            },
            |f: &MapFixture| {
                let mut h = f.heap.borrow_mut();
                for _ in 0..256 {
                    h.promote_rc_atomic(f.map).unwrap();
                }
                h.refcount(f.map).unwrap()
            },
        )?;
        assert_ratio(
            &r_repromote,
            O1_MAX_RATIO,
            BytesExpectation::ExpectZero,
            1.0,
        );

        // 5. O(n) atomic inc/dec retain-release loop (0 allocs, <= 9.0x work)
        struct AtomicFixture {
            heap: RtHeap,
            tup: Word,
            n: usize,
        }
        impl Drop for AtomicFixture {
            fn drop(&mut self) {
                // SAFETY: `self.tup` is owned by `self.heap` and released once on drop.
                unsafe {
                    let _ = self.heap.dec_rc(self.tup);
                    assert_eq!(self.heap.live_objects(), 0);
                }
            }
        }
        let r_atomic_rc = check_scaling(
            "rt_atomic_rc_retain_release_on",
            4_096,
            5,
            |n| {
                let mut heap = RtHeap::new();
                let tup = heap.alloc_tuple(&[Word::int(1), Word::int(2)]).unwrap();
                heap.promote_rc_atomic(tup).unwrap();
                AtomicFixture { heap, tup, n }
            },
            |f: &AtomicFixture| {
                for _ in 0..f.n {
                    f.heap.inc_rc_atomic(f.tup).unwrap();
                    f.heap.dec_rc_atomic(f.tup).unwrap();
                }
                f.heap.refcount(f.tup).unwrap()
            },
        )?;
        assert_ratio(
            &r_atomic_rc,
            PREFERRED_RATIO,
            BytesExpectation::ExpectZero,
            1.0,
        );
    }
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercising unsafe RtHeap and SharedHeapView edge cases"
)]
fn shared_heap_view_and_atomic_rc_edge_cases() -> TestRes {
    // SAFETY: Every allocated Word belongs to `heap` and is released before assertions.
    unsafe {
        let mut heap = RtHeap::new();
        // Scalar fast paths
        assert!(!heap.is_atomic_rc(Word::int(42))?);
        heap.promote_rc_atomic(Word::int(42))?;
        heap.inc_rc_atomic(Word::int(42))?;
        heap.dec_rc_atomic(Word::int(42))?;

        // Nested promotion where child is already promoted (hits child-already-atomic skip)
        let inner = heap.alloc_tuple(&[Word::int(1), Word::int(2)])?;
        heap.promote_rc_atomic(inner)?;
        let outer = heap.alloc_tuple(&[inner, Word::int(3)])?;
        heap.promote_rc_atomic(outer)?;
        assert!(heap.is_atomic_rc(outer)?);

        let empty_map = heap.alloc_pmap_empty()?;
        heap.promote_rc_atomic(empty_map)?;
        let empty_seq = heap.alloc_pam_seq_empty()?;
        heap.promote_rc_atomic(empty_seq)?;

        let str_k = heap.alloc_rope_str("k")?;
        let str_map = heap.alloc_pmap(&[(str_k, Word::int(9))])?;
        heap.dec_rc(str_k)?;
        heap.promote_rc_atomic(str_map)?;

        let pv0 = heap.alloc_pvec_empty()?;
        let pv1 = heap.pvec_push(pv0, Word::int(10))?;
        let pv = heap.pvec_push(pv1, Word::int(20))?;
        heap.promote_rc_atomic(pv)?;
        let int_map = heap.alloc_pmap(&[(Word::int(5), Word::int(50))])?;
        heap.promote_rc_atomic(int_map)?;
        let seq = heap.alloc_pam_seq(&[Word::int(7), Word::int(8)])?;
        heap.promote_rc_atomic(seq)?;

        let view = heap.shared_view();
        assert_eq!(view.refcount(Word::int(1))?, 0);
        assert_eq!(view.refcount(outer)?, 1);
        assert!(view.is_atomic_rc(outer)?);

        // Empty container lengths & lookup misses
        assert_eq!(view.pmap_len(empty_map)?, 0);
        assert_eq!(view.pmap_get_int(int_map, 999)?, None);
        assert_eq!(view.pam_seq_len(empty_seq)?, 0);

        // Checked error paths: OOB, TagMismatch, non-int key, and scalar NotHeapPtr
        assert!(matches!(
            view.pvec_get(pv, 99),
            Err(RtError::OutOfBounds { index: 99, len: 2 })
        ));
        assert!(matches!(
            view.pam_seq_get(seq, 99),
            Err(RtError::OutOfBounds { .. })
        ));
        assert!(matches!(
            view.pmap_get_int(str_map, 1),
            Err(RtError::NotHeapPtr { .. })
        ));
        assert!(matches!(
            view.pvec_len(int_map),
            Err(RtError::TagMismatch {
                expected: ObjTag::PVecRoot,
                actual: ObjTag::PMap
            })
        ));
        assert!(matches!(
            view.pvec_len(Word::int(0)),
            Err(RtError::NotHeapPtr { .. })
        ));
        assert!(matches!(
            view.pvec_get(Word::int(0), 0),
            Err(RtError::NotHeapPtr { .. })
        ));
        assert!(matches!(
            view.pmap_len(Word::int(0)),
            Err(RtError::NotHeapPtr { .. })
        ));
        assert!(matches!(
            view.pmap_get_int(Word::int(0), 0),
            Err(RtError::NotHeapPtr { .. })
        ));
        assert!(matches!(
            view.pam_seq_len(Word::int(0)),
            Err(RtError::NotHeapPtr { .. })
        ));
        assert!(matches!(
            view.pam_seq_get(Word::int(0), 0),
            Err(RtError::NotHeapPtr { .. })
        ));

        // Null heap pointer triggers NotHeapPtr across atomic RC & view entrypoints
        let null_ptr = Word::from_raw_parts(tag::HEAP_PTR, 0);
        assert!(matches!(
            view.refcount(null_ptr),
            Err(RtError::NotHeapPtr { .. })
        ));
        assert!(matches!(
            heap.is_atomic_rc(null_ptr),
            Err(RtError::NotHeapPtr { .. })
        ));
        assert!(matches!(
            heap.promote_rc_atomic(null_ptr),
            Err(RtError::NotHeapPtr { .. })
        ));
        assert!(matches!(
            heap.inc_rc_atomic(null_ptr),
            Err(RtError::NotHeapPtr { .. })
        ));
        assert!(matches!(
            heap.dec_rc_atomic(null_ptr),
            Err(RtError::NotHeapPtr { .. })
        ));

        // Immortal (`u64::MAX`) sentinel stays immortal (Ok(())) under promote/inc/dec
        // in both non-atomic and atomic paths, including through SharedHeapView.
        assert!(!rc_is_atomic(u64::MAX));
        assert_eq!(rc_count_of(u64::MAX), u64::MAX);
        let mut immortal = Box::new(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(u64::MAX),
            tag: ObjTag::Tuple,
            aux: 0,
            flags: 0,
            len: 0,
            cap: 0,
            reserved: 0,
        });
        let imm_word = Word::from_raw_parts(
            tag::HEAP_PTR,
            std::ptr::from_mut(immortal.as_mut()) as usize as u64,
        );
        assert!(!heap.is_atomic_rc(imm_word)?);
        assert!(!heap.is_unique(imm_word));
        assert_eq!(heap.refcount(imm_word)?, u64::MAX);
        heap.promote_rc_atomic(imm_word)?;
        heap.inc_rc(imm_word)?;
        heap.dec_rc(imm_word)?;
        heap.inc_rc_atomic(imm_word)?;
        heap.dec_rc_atomic(imm_word)?;
        let imm_view = heap.shared_view();
        imm_view.inc_rc_atomic(imm_word)?;
        imm_view.dec_rc_atomic(imm_word)?;
        assert_eq!(imm_view.refcount(imm_word)?, u64::MAX);
        assert_eq!(
            immortal.refcount.load(std::sync::atomic::Ordering::Relaxed),
            u64::MAX
        );

        // True overflow (non-atomic RC_COUNT_MASK and atomic RC_COUNT_MASK - 1) MUST still error.
        let mut local_ov = Box::new(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(zed_rt::RC_COUNT_MASK),
            tag: ObjTag::Tuple,
            aux: 0,
            flags: 0,
            len: 0,
            cap: 0,
            reserved: 0,
        });
        let local_ov_word = Word::from_raw_parts(
            tag::HEAP_PTR,
            std::ptr::from_mut(local_ov.as_mut()) as usize as u64,
        );
        assert!(matches!(
            heap.inc_rc(local_ov_word),
            Err(RtError::RefCount { .. })
        ));
        assert_eq!(
            local_ov.refcount.load(std::sync::atomic::Ordering::Relaxed),
            zed_rt::RC_COUNT_MASK
        );

        let mut atomic_ov = Box::new(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(
                RC_ATOMIC_BIT | (zed_rt::RC_COUNT_MASK - 1),
            ),
            tag: ObjTag::Tuple,
            aux: 0,
            flags: 0,
            len: 0,
            cap: 0,
            reserved: 0,
        });
        let atomic_ov_word = Word::from_raw_parts(
            tag::HEAP_PTR,
            std::ptr::from_mut(atomic_ov.as_mut()) as usize as u64,
        );
        assert!(matches!(
            heap.inc_rc_atomic(atomic_ov_word),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap.inc_rc(atomic_ov_word),
            Err(RtError::RefCount { .. })
        ));
        assert_eq!(
            atomic_ov
                .refcount
                .load(std::sync::atomic::Ordering::Relaxed),
            RC_ATOMIC_BIT | (zed_rt::RC_COUNT_MASK - 1)
        );
        assert!(!heap.is_unique(Word::int(7)));
        assert!(!heap.is_unique(null_ptr));
        assert_eq!(heap.refcount(Word::int(7))?, 0);
        assert!(matches!(
            heap.refcount(null_ptr),
            Err(RtError::NotHeapPtr { .. })
        ));

        // Zero-RC header triggers checked RefCount error
        let mut zero_hdr = Box::new(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(0),
            tag: ObjTag::Tuple,
            aux: 0,
            flags: 0,
            len: 0,
            cap: 0,
            reserved: 0,
        });
        let zero_word = Word::from_raw_parts(
            tag::HEAP_PTR,
            std::ptr::from_mut(zero_hdr.as_mut()) as usize as u64,
        );
        assert!(matches!(
            heap.is_atomic_rc(zero_word),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap.promote_rc_atomic(zero_word),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap.inc_rc_atomic(zero_word),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap.dec_rc_atomic(zero_word),
            Err(RtError::RefCount { .. })
        ));
        let view = heap.shared_view();
        assert!(matches!(
            view.refcount(zero_word),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            view.pvec_len(zero_word),
            Err(RtError::RefCount { .. })
        ));

        for w in [
            outer, inner, empty_map, empty_seq, str_map, pv, int_map, seq,
        ] {
            heap.dec_rc(w)?;
        }
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}
