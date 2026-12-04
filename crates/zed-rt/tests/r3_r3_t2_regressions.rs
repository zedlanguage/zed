//! Targeted regression tests for Ring-R3 Round-3 runtime remediations:
//! 1. `Set(K) == Map(K, K)` self-map canonical equality, ordering, deduplication, and `pmap_diff`.
//! 2. Wide dense `PVec` structural `O(log n)` slicing parity, nested ops, atomic RC, and OOM rollback.
//! 3. Lock-free CAS boundary guard in `inc_rc_atomic` near `RC_COUNT_MASK - 1` under concurrency.
//! 4. Leftmost down-sweep error precedence over later up-sweep panics in `try_par_scan_canonical`.

use std::cmp::Ordering;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::Barrier;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering as AtomOrd};

use zed_rt::{
    HeartbeatConfig, HeartbeatError, HeartbeatScheduler, ObjTag, PMapDiffAtoms, RC_ATOMIC_BIT,
    RC_COUNT_MASK, RtError, RtHeap, ScanKind, Word, try_par_scan_canonical,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

const IMMORTAL_SENTINEL: u64 = u64::MAX;
/// Repetitions of the contended CAS section (detection probability `1 - 0.87^200`).
const CAS_REPS: usize = 200;

fn make_sched(workers: usize) -> Result<HeartbeatScheduler, HeartbeatError> {
    HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 1))
}

#[test]
#[expect(
    unsafe_code,
    reason = "test exercises unsafe raw-Word RtHeap PSet/PMap comparison and diff APIs"
)]
fn r3r3_b1_pset_equals_identity_pmap_ordering_dedup_and_diff() -> TestRes {
    // SAFETY: All Words belong to this test's local `RtHeap` and are released before drop.
    unsafe {
        let mut heap = RtHeap::new();

        let empty_set = heap.alloc_pset(&[])?;
        let empty_map = heap.alloc_pmap_empty()?;
        assert_eq!(heap.cmp_words(empty_set, empty_map)?, Ordering::Equal);
        assert_eq!(heap.cmp_words(empty_map, empty_set)?, Ordering::Equal);

        let set_12 = heap.alloc_pset(&[Word::int(1), Word::int(2)])?;
        let id_map_12 =
            heap.alloc_pmap(&[(Word::int(1), Word::int(1)), (Word::int(2), Word::int(2))])?;
        let swapped_map_12 =
            heap.alloc_pmap(&[(Word::int(1), Word::int(2)), (Word::int(2), Word::int(1))])?;
        let smaller_val_map =
            heap.alloc_pmap(&[(Word::int(1), Word::int(1)), (Word::int(2), Word::int(0))])?;
        let larger_val_map =
            heap.alloc_pmap(&[(Word::int(1), Word::int(1)), (Word::int(2), Word::int(99))])?;
        let superset_map = heap.alloc_pmap(&[
            (Word::int(1), Word::int(1)),
            (Word::int(2), Word::int(2)),
            (Word::int(3), Word::int(3)),
        ])?;
        let set_1 = heap.alloc_pset(&[Word::int(1)])?;
        let set_2 = heap.alloc_pset(&[Word::int(2)])?;
        let map_2 = heap.alloc_pmap(&[(Word::int(2), Word::int(2))])?;

        // Direct self-map equality & antisymmetry in both directions.
        assert_eq!(heap.cmp_words(set_12, id_map_12)?, Ordering::Equal);
        assert_eq!(heap.cmp_words(id_map_12, set_12)?, Ordering::Equal);
        assert_eq!(heap.cmp_words(set_12, swapped_map_12)?, Ordering::Less);
        assert_eq!(heap.cmp_words(swapped_map_12, set_12)?, Ordering::Greater);
        assert_eq!(heap.cmp_words(smaller_val_map, set_12)?, Ordering::Less);
        assert_eq!(heap.cmp_words(set_12, smaller_val_map)?, Ordering::Greater);
        assert_eq!(heap.cmp_words(set_12, larger_val_map)?, Ordering::Less);
        assert_eq!(heap.cmp_words(larger_val_map, set_12)?, Ordering::Greater);
        assert_eq!(heap.cmp_words(set_12, superset_map)?, Ordering::Less);
        assert_eq!(heap.cmp_words(superset_map, set_12)?, Ordering::Greater);
        assert_eq!(heap.cmp_words(set_2, map_2)?, Ordering::Equal);
        assert_eq!(heap.cmp_words(set_1, map_2)?, Ordering::Less);

        // Total preorder axioms (reflexivity, antisymmetry, transitivity) across mixed matrix.
        let vals = [
            empty_set,
            empty_map,
            set_1,
            smaller_val_map,
            set_12,
            id_map_12,
            superset_map,
            larger_val_map,
            swapped_map_12,
            set_2,
            map_2,
        ];
        for &a in &vals {
            assert_eq!(heap.cmp_words(a, a)?, Ordering::Equal);
            for &b in &vals {
                let ab = heap.cmp_words(a, b)?;
                let ba = heap.cmp_words(b, a)?;
                assert_eq!(ab, ba.reverse(), "antisymmetry failed");
                for &c in &vals {
                    let bc = heap.cmp_words(b, c)?;
                    let ac = heap.cmp_words(a, c)?;
                    if ab != Ordering::Greater && bc != Ordering::Greater {
                        assert_ne!(ac, Ordering::Greater, "transitivity failed");
                    }
                    if ab == Ordering::Equal && bc == Ordering::Equal {
                        assert_eq!(ac, Ordering::Equal, "equivalence transitivity failed");
                    }
                }
            }
        }

        // Nested `Map.diff` (`pmap_struct_diff`): equal `Set(1, 2)` vs `Map((1, 1), (2, 2))`
        // produces empty diff, while differing value `Map((1, 1), (2, 99))` produces 1 `#changed`.
        let diff_atoms = PMapDiffAtoms {
            mode: 0,
            removed: 1,
            changed: 2,
            added: 3,
        };
        let outer_set = heap.alloc_pmap(&[(Word::int(9), set_12)])?;
        let outer_id = heap.alloc_pmap(&[(Word::int(9), id_map_12)])?;
        let outer_bad = heap.alloc_pmap(&[(Word::int(9), larger_val_map)])?;
        let diff_eq = heap.pmap_struct_diff(outer_set, outer_id, diff_atoms)?;
        let diff_eq_rev = heap.pmap_struct_diff(outer_id, outer_set, diff_atoms)?;
        let diff_ne = heap.pmap_struct_diff(outer_set, outer_bad, diff_atoms)?;
        assert_eq!(heap.pmap_len(diff_eq)?, 0);
        assert_eq!(heap.pmap_len(diff_eq_rev)?, 0);
        assert_eq!(heap.pmap_len(diff_ne)?, 1);

        // Domain `pmap_diff` with `Set(1, 2)` vs `Map((1, 1), (2, 2))` as map KEYS.
        let kmap_set = heap.alloc_pmap(&[(set_12, Word::int(10))])?;
        let kmap_id = heap.alloc_pmap(&[(id_map_12, Word::int(20))])?;
        let kmap_bad = heap.alloc_pmap(&[(larger_val_map, Word::int(30))])?;
        let kdiff_eq = heap.pmap_diff(kmap_set, kmap_id)?;
        let kdiff_ne = heap.pmap_diff(kmap_set, kmap_bad)?;
        assert_eq!(heap.pmap_len(kdiff_eq)?, 0);
        assert_eq!(heap.pmap_len(kdiff_ne)?, 1);
        for kw in [kmap_set, kmap_id, kmap_bad, kdiff_eq, kdiff_ne] {
            heap.dec_rc(kw)?;
        }

        // Set & Map key deduplication / lookup treat `Set(1, 2)` and `Map((1, 1), (2, 2))` as one key.
        let dedup_set = heap.alloc_pset(&[set_12, id_map_12])?;
        assert_eq!(heap.pset_len(dedup_set)?, 1);
        let key_map = heap.alloc_pmap(&[(set_12, Word::int(10)), (id_map_12, Word::int(20))])?;
        assert_eq!(heap.pmap_len(key_map)?, 1);
        assert_eq!(heap.pmap_get(key_map, set_12)?, Some(Word::int(20)));
        assert_eq!(heap.pmap_get(key_map, id_map_12)?, Some(Word::int(20)));

        // Closure value inside PMap still fails closed against PSet.
        let cl = heap.alloc_closure(0x100, 1, &[])?;
        let cl_map = heap.alloc_pmap(&[(Word::int(1), cl)])?;
        assert!(matches!(
            heap.cmp_words(set_1, cl_map),
            Err(RtError::TagMismatch {
                actual: ObjTag::Closure,
                ..
            })
        ));

        for w in [
            empty_set,
            empty_map,
            set_12,
            id_map_12,
            swapped_map_12,
            smaller_val_map,
            larger_val_map,
            superset_map,
            set_1,
            set_2,
            map_2,
            outer_set,
            outer_id,
            outer_bad,
            diff_eq,
            diff_eq_rev,
            diff_ne,
            dedup_set,
            key_map,
            cl,
            cl_map,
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
    reason = "test exercises unsafe raw-Word RtHeap wide dense PVec slice and OOM APIs"
)]
fn r3r3_wide_dense_pvec_slice_chunk_tree_parity_ops_atomic_and_oom() -> TestRes {
    // SAFETY: All Words belong to this test's local `RtHeap` and are released before drop.
    unsafe {
        let mut heap = RtHeap::new();
        for n in [65usize, 66, 96, 100, 1024, 1025, 1056, 1088, 4096, 4097] {
            let items: Vec<Word> = (0..n as i64).map(Word::int).collect();
            let base = heap.alloc_pvec(&items)?;
            let ranges = [
                (0usize, n - 1),
                (1, n),
                (1, (n / 2).max(2)),
                (3, n - 3),
                (0, 64),
                (0, 65),
            ];
            for (s, e) in ranges {
                let sl = heap.pvec_slice(base, s as u64, e as u64)?;
                let want = &items[s..e];
                assert_eq!(heap.pvec_len(sl)?, want.len() as u64);
                assert_eq!(heap.pvec_get(sl, 0)?, want[0]);
                assert_eq!(
                    heap.pvec_get(sl, (want.len() / 2) as u64)?,
                    want[want.len() / 2]
                );
                assert_eq!(
                    heap.pvec_get(sl, (want.len() - 1) as u64)?,
                    want[want.len() - 1]
                );
                assert_eq!(heap.pvec_to_vec(sl)?, want);

                // Canonical equality against freshly allocated dense PVec.
                let dense_ref = heap.alloc_pvec(want)?;
                assert_eq!(heap.cmp_words(sl, dense_ref)?, Ordering::Equal);
                heap.dec_rc(dense_ref)?;

                // Nested slice-of-slice, set, push, pop on wide chunk-tree slices.
                if want.len() > 70 {
                    let sub = heap.pvec_slice(sl, 3, (want.len() - 4) as u64)?;
                    assert_eq!(heap.pvec_to_vec(sub)?, &want[3..want.len() - 4]);
                    heap.dec_rc(sub)?;

                    heap.inc_rc(sl)?;
                    let updated = heap.pvec_set(sl, 5, Word::int(999_999))?;
                    assert_eq!(heap.pvec_get(updated, 5)?, Word::int(999_999));
                    assert_eq!(heap.pvec_get(sl, 5)?, want[5]);
                    let pushed = heap.pvec_push(updated, Word::int(-7))?;
                    assert_eq!(heap.pvec_len(pushed)?, want.len() as u64 + 1);
                    let (popped_vec, popped_val) = heap.pvec_pop(pushed)?;
                    assert_eq!(popped_val, Word::int(-7));
                    assert_eq!(heap.pvec_len(popped_vec)?, want.len() as u64);
                    heap.dec_rc(popped_vec)?;
                }
                heap.dec_rc(sl)?;
            }

            // Promote a wide slice to atomic RC and verify SharedHeapView reads.
            let wide = heap.pvec_slice(base, 1, (n - 1) as u64)?;
            heap.promote_rc_atomic(wide)?;
            {
                let view = heap.shared_view();
                assert_eq!(view.pvec_len(wide)?, (n - 2) as u64);
                assert_eq!(view.pvec_get(wide, 0)?, Word::int(1));
                assert_eq!(
                    view.pvec_get(wide, (n - 3) as u64)?,
                    Word::int((n - 2) as i64)
                );
            }
            heap.dec_rc_atomic(wide)?;
            heap.dec_rc(base)?;
        }
        assert_eq!(heap.live_objects(), 0);

        // OOM injection across every allocation step of wide dense `pvec_slice`: zero leaks!
        let big_items: Vec<Word> = (0..1088i64).map(Word::int).collect();
        let big = heap.alloc_pvec(&big_items)?;
        let base_bytes = heap.stats().live_bytes;
        heap.dec_rc(big)?;
        assert_eq!(heap.live_objects(), 0);

        let (mut slice_oom, mut slice_ok) = (0usize, 0usize);
        for extra in (0u64..=4096).step_by(48) {
            let mut h = RtHeap::with_memory_limit(base_bytes + extra);
            let b = h.alloc_pvec(&big_items)?;
            match h.pvec_slice(b, 17, 900) {
                Ok(sl) => {
                    slice_ok += 1;
                    assert_eq!(h.pvec_len(sl)?, 883);
                    h.dec_rc(sl)?;
                }
                Err(RtError::OutOfMemory { .. }) => slice_oom += 1,
                Err(other) => return Err(other.into()),
            }
            h.dec_rc(b)?;
            assert_eq!(h.live_objects(), 0);
        }
        assert!(slice_oom > 0 && slice_ok > 0);
    }
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "test directly verifies atomic CAS ceiling guard at RC_COUNT_MASK - 2"
)]
fn r3r3_inc_rc_atomic_cas_boundary_never_reaches_immortal() -> TestRes {
    // SAFETY: All Words belong to this test's local `RtHeap`; raw refcount is restored before drop.
    unsafe {
        let mut heap = RtHeap::new();
        let tup = heap.alloc_tuple(&[Word::int(42)])?;
        heap.promote_rc_atomic(tup)?;
        let rc_slot = tup.payload() as *mut u64;

        // 1. Sequential boundary: `u64::MAX - 2 -> u64::MAX - 1` succeeds once, second fails closed.
        let near_max = RC_ATOMIC_BIT | (RC_COUNT_MASK - 2);
        let at_max = RC_ATOMIC_BIT | (RC_COUNT_MASK - 1);
        AtomicU64::from_ptr(rc_slot).store(near_max, AtomOrd::Release);
        heap.inc_rc_atomic(tup)?;
        assert_eq!(AtomicU64::from_ptr(rc_slot).load(AtomOrd::Acquire), at_max);
        assert!(heap.is_atomic_rc(tup)?);
        assert!(matches!(
            heap.inc_rc_atomic(tup),
            Err(RtError::RefCount { .. })
        ));
        let raw_after = AtomicU64::from_ptr(rc_slot).load(AtomOrd::Acquire);
        assert_eq!(raw_after, at_max);
        assert_ne!(raw_after, IMMORTAL_SENTINEL);

        // 2. Concurrent boundary: 4 threads race at `u64::MAX - 2`; strictly 1 succeeds, 3 fail closed.
        AtomicU64::from_ptr(rc_slot).store(near_max, AtomOrd::Release);
        let view = heap.shared_view();
        let barrier = Barrier::new(4);
        let ok_count = AtomicUsize::new(0);
        let err_count = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..4 {
                let b = &barrier;
                let ok_c = &ok_count;
                let err_c = &err_count;
                scope.spawn(move || {
                    b.wait();
                    match view.inc_rc_atomic(tup) {
                        Ok(()) => {
                            ok_c.fetch_add(1, AtomOrd::Relaxed);
                        }
                        Err(RtError::RefCount { .. }) => {
                            err_c.fetch_add(1, AtomOrd::Relaxed);
                        }
                        Err(other) => {
                            assert!(
                                matches!(other, RtError::RefCount { .. }),
                                "unexpected atomic retain error: {other:?}"
                            );
                        }
                    }
                });
            }
        });
        assert_eq!(ok_count.load(AtomOrd::Acquire), 1);
        assert_eq!(err_count.load(AtomOrd::Acquire), 3);
        let raw_race = AtomicU64::from_ptr(rc_slot).load(AtomOrd::Acquire);
        assert_eq!(raw_race, at_max);
        assert_ne!(raw_race, IMMORTAL_SENTINEL);

        // 3. Contended multi-step CAS retries: 4 threads x 32 attempts with only 64 slots left,
        // repeated `CAS_REPS` times: one unguarded check-then-add race overshoots in only
        // ~13% of single runs, so one repetition alone does not detect a reverted CAS loop.
        for _ in 0..CAS_REPS {
            let cap_minus_64 = RC_ATOMIC_BIT | (RC_COUNT_MASK - 65);
            AtomicU64::from_ptr(rc_slot).store(cap_minus_64, AtomOrd::Release);
            let ok_64 = AtomicUsize::new(0);
            let err_64 = AtomicUsize::new(0);
            let barrier2 = Barrier::new(4);
            std::thread::scope(|scope| {
                for _ in 0..4 {
                    let b = &barrier2;
                    let ok_c = &ok_64;
                    let err_c = &err_64;
                    scope.spawn(move || {
                        b.wait();
                        for _ in 0..32 {
                            match view.inc_rc_atomic(tup) {
                                Ok(()) => {
                                    ok_c.fetch_add(1, AtomOrd::Relaxed);
                                }
                                Err(RtError::RefCount { .. }) => {
                                    err_c.fetch_add(1, AtomOrd::Relaxed);
                                }
                                Err(other) => {
                                    assert!(
                                        matches!(other, RtError::RefCount { .. }),
                                        "unexpected atomic retain error: {other:?}"
                                    );
                                }
                            }
                        }
                    });
                }
            });
            assert_eq!(ok_64.load(AtomOrd::Acquire), 64);
            assert_eq!(err_64.load(AtomOrd::Acquire), 64);
            assert_eq!(AtomicU64::from_ptr(rc_slot).load(AtomOrd::Acquire), at_max);
        }

        // Restore live refcount to 1 and drop cleanly with zero leaks.
        AtomicU64::from_ptr(rc_slot).store(RC_ATOMIC_BIT | 1, AtomOrd::Release);
        heap.dec_rc_atomic(tup)?;
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
fn r3r3_try_par_scan_earlier_downsweep_err_beats_later_upsweep_panic() -> TestRes {
    type MapFn = fn(&i64) -> Result<i64, &'static str>;
    type CombineFn = fn(i64, i64) -> Result<i64, &'static str>;
    type IdFn = fn() -> i64;

    fn zero_id() -> i64 {
        0
    }
    fn map_ok(&x: &i64) -> Result<i64, &'static str> {
        Ok(x)
    }
    fn map_panic_999(&x: &i64) -> Result<i64, &'static str> {
        if x == 999 {
            resume_unwind(Box::new("later_map_boom"))
        }
        Ok(x)
    }
    fn map_err_998(&x: &i64) -> Result<i64, &'static str> {
        if x == 998 { Err("map_err") } else { Ok(x) }
    }
    fn combine_ok(a: i64, b: i64) -> Result<i64, &'static str> {
        Ok(a + b)
    }
    fn combine_err_2_1(a: i64, b: i64) -> Result<i64, &'static str> {
        if a == 2 && b == 1 {
            Err("earlier")
        } else {
            Ok(a + b)
        }
    }
    fn combine_err_2_1_or_panic_2_2(a: i64, b: i64) -> Result<i64, &'static str> {
        if a == 2 && b == 1 {
            Err("earlier")
        } else if a == 2 && b == 2 {
            resume_unwind(Box::new("root_combine_boom"))
        } else {
            Ok(a + b)
        }
    }
    fn combine_panic_2_2(a: i64, b: i64) -> Result<i64, &'static str> {
        if a == 2 && b == 2 {
            resume_unwind(Box::new("root_combine_boom"))
        }
        Ok(a + b)
    }
    fn combine_err_2_2(a: i64, b: i64) -> Result<i64, &'static str> {
        if a == 2 && b == 2 {
            Err("root_combine_err")
        } else {
            Ok(a + b)
        }
    }

    let id_fn: IdFn = zero_id;
    let f_map_ok: MapFn = map_ok;
    let f_map_panic: MapFn = map_panic_999;
    let f_map_err: MapFn = map_err_998;
    let f_comb_ok: CombineFn = combine_ok;
    let f_comb_err21: CombineFn = combine_err_2_1;
    let f_comb_both: CombineFn = combine_err_2_1_or_panic_2_2;
    let f_comb_p22: CombineFn = combine_panic_2_2;
    let f_comb_e22: CombineFn = combine_err_2_2;

    for workers in [1usize, 2, 4, 8] {
        let sched = make_sched(workers)?;
        for kind in [ScanKind::Inclusive, ScanKind::Exclusive] {
            // 0. Baseline empty + Ok + map Err + combine Err on unified fn-pointer instantiation.
            assert_eq!(
                try_par_scan_canonical(&sched, &[], kind, &id_fn, &f_map_ok, &f_comb_ok),
                Ok((Vec::new(), 0))
            );
            let (out_ok, tot_ok) =
                try_par_scan_canonical(&sched, &[1, 1, 1, 1], kind, &id_fn, &f_map_ok, &f_comb_ok)
                    .expect("baseline scan succeeds");
            assert_eq!(tot_ok, 4);
            assert_eq!(out_ok.len(), 4);
            assert_eq!(
                try_par_scan_canonical(
                    &sched,
                    &[998, 1, 1, 1],
                    kind,
                    &id_fn,
                    &f_map_err,
                    &f_comb_ok
                ),
                Err("map_err")
            );
            assert_eq!(
                try_par_scan_canonical(
                    &sched,
                    &[1, 1, 1, 998],
                    kind,
                    &id_fn,
                    &f_map_err,
                    &f_comb_ok
                ),
                Err("map_err")
            );
            assert_eq!(
                try_par_scan_canonical(&sched, &[1, 1, 1, 1], kind, &id_fn, &f_map_ok, &f_comb_e22),
                Err("root_combine_err")
            );

            // 1. Canonical `[1, 1, 1, 999]` reproducer: down-sweep `combine(2, 1)` returns
            //    `Err("earlier")` at index 2, strictly before up-sweep `map(999)` panics at index 3.
            let res_4 = catch_unwind(AssertUnwindSafe(|| {
                try_par_scan_canonical(
                    &sched,
                    &[1i64, 1, 1, 999],
                    kind,
                    &id_fn,
                    &f_map_panic,
                    &f_comb_err21,
                )
            }));
            assert_eq!(
                res_4.ok(),
                Some(Err("earlier")),
                "expected Err(\"earlier\") over later panic (workers={workers}, kind={kind:?})"
            );

            // 2. Left-subtree panic inside larger `[1, 1, 1, 999, 1, 1, 1, 1]` still checks
            //    bounded down-sweep `[0..4)` and returns `Err("earlier")`.
            let res_8 = catch_unwind(AssertUnwindSafe(|| {
                try_par_scan_canonical(
                    &sched,
                    &[1i64, 1, 1, 999, 1, 1, 1, 1],
                    kind,
                    &id_fn,
                    &f_map_panic,
                    &f_comb_err21,
                )
            }));
            assert_eq!(res_8.ok(), Some(Err("earlier")));

            // 3. Up-sweep root `combine(2, 2)` panics at index 3, while down-sweep
            //    `combine(2, 1)` returns `Err("earlier")` at index 2.
            let res_combine = catch_unwind(AssertUnwindSafe(|| {
                try_par_scan_canonical(
                    &sched,
                    &[1i64, 1, 1, 1],
                    kind,
                    &id_fn,
                    &f_map_ok,
                    &f_comb_both,
                )
            }));
            assert_eq!(res_combine.ok(), Some(Err("earlier")));

            // 4. Positive controls: when NO earlier down-sweep `Err` exists, up-sweep panics
            //    (from `map` or `combine`) MUST still unwind with their exact payload!
            let map_panic = catch_unwind(AssertUnwindSafe(|| {
                try_par_scan_canonical(
                    &sched,
                    &[1i64, 1, 1, 999],
                    kind,
                    &id_fn,
                    &f_map_panic,
                    &f_comb_ok,
                )
            }));
            let payload = map_panic.expect_err("map panic with no earlier Err must unwind");
            assert_eq!(
                payload.downcast_ref::<&'static str>().copied(),
                Some("later_map_boom")
            );

            let combine_panic = catch_unwind(AssertUnwindSafe(|| {
                try_par_scan_canonical(
                    &sched,
                    &[1i64, 1, 1, 1],
                    kind,
                    &id_fn,
                    &f_map_ok,
                    &f_comb_p22,
                )
            }));
            let payload_c =
                combine_panic.expect_err("combine panic with no earlier Err must unwind");
            assert_eq!(
                payload_c.downcast_ref::<&'static str>().copied(),
                Some("root_combine_boom")
            );
        }
    }
    Ok(())
}
