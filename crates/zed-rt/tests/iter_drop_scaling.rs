//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for zero-allocation
//! intrusive teardown, bounded-quantum `RetireQueue`, and `O(1)` `EXIT-nofree`
//! (`design/05-01 §2.9`).
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test -p zed-rt --profile bench-test --all-features --test iter_drop_scaling -- --test-threads=1`

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling_fresh,
};
use zed_rt::{
    ExitReclaimPolicy, ResourceFinalizerRegistry, RetireQueue, RtError, RtHeap, Word,
    exit_reclaim_raw,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn print_report(report: &ScalingReport) {
    eprintln!(
        "[scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
    );
}

#[expect(
    unsafe_code,
    reason = "benchmark setup builds raw-Word chain on RtHeap"
)]
fn build_tuple_chain(n: usize) -> Result<(RtHeap, Word), RtError> {
    // SAFETY: All Words belong to local `heap` and intermediate refs are balanced.
    unsafe {
        let mut heap = RtHeap::new();
        let mut cur = Word::int(0);
        for i in 0..n as i64 {
            let next = heap.alloc_tuple(&[cur, Word::int(i)])?;
            heap.dec_rc(cur)?;
            cur = next;
        }
        Ok((heap, cur))
    }
}

#[expect(
    unsafe_code,
    reason = "benchmark setup builds raw-Word heterogeneous chain on RtHeap"
)]
fn build_heterogeneous_chain(n: usize) -> Result<(RtHeap, Word), RtError> {
    // SAFETY: All Words belong to local `heap` and intermediate refs are balanced.
    unsafe {
        let mut heap = RtHeap::new();
        let mut cur = Word::int(0);
        let rounds = n / 4;
        for i in 0..rounds as i64 {
            let arr = heap.alloc_array(&[cur])?;
            heap.dec_rc(cur)?;
            let atom = heap.alloc_atom_payload(5, arr)?;
            heap.dec_rc(arr)?;
            let rec = heap.alloc_record(&[(1, atom), (2, Word::int(i))])?;
            heap.dec_rc(atom)?;
            let tup = heap.alloc_tuple(&[rec, Word::int(i)])?;
            heap.dec_rc(rec)?;
            cur = tup;
        }
        Ok((heap, cur))
    }
}

/// Drops remaining retired nodes OUTSIDE the measured closure so benchmark repetitions
/// leak zero OS memory while `run` measures strictly one bounded quantum.
struct RetireCleanupGuard {
    heap: RtHeap,
    retire: RetireQueue,
}

impl Drop for RetireCleanupGuard {
    fn drop(&mut self) {
        let _ = self.retire.drain_all(&mut self.heap);
        assert_eq!(self.heap.live_objects(), 0);
    }
}

/// Drops skipped pure roots OUTSIDE the measured closure so `EXIT-nofree` benchmark
/// repetitions leak zero OS memory while `run` measures strictly `EXIT-nofree`.
struct NoFreeCleanupGuard {
    heap: RtHeap,
    retire: RetireQueue,
    resources: ResourceFinalizerRegistry<u64>,
    roots: Vec<Word>,
}

impl Drop for NoFreeCleanupGuard {
    #[expect(
        unsafe_code,
        reason = "post-measurement cleanup frees skipped raw-Word roots"
    )]
    fn drop(&mut self) {
        // SAFETY: All `roots` were allocated on `self.heap` and left untouched by `ExitNoFreePure`.
        unsafe {
            for &r in &self.roots {
                let _ = self.heap.dec_rc(r);
            }
        }
        let _ = self.retire.drain_all(&mut self.heap);
        assert_eq!(self.heap.live_objects(), 0);
    }
}

fn setup_nofree_fixture(n: usize) -> Result<NoFreeCleanupGuard, String> {
    #[expect(
        unsafe_code,
        reason = "benchmark setup allocates raw-Word pure heap objects"
    )]
    // SAFETY: All Words belong to local `heap`.
    let (heap, roots) = unsafe {
        let mut heap = RtHeap::new();
        let mut roots = Vec::with_capacity(n);
        for i in 0..n as i64 {
            roots.push(
                heap.alloc_tuple(&[Word::int(i), Word::int(i + 1)])
                    .map_err(|e| e.to_string())?,
            );
        }
        (heap, roots)
    };
    let mut resources: ResourceFinalizerRegistry<u64> = ResourceFinalizerRegistry::new();
    let db = resources
        .register("db", &[], |c| *c += 1)
        .map_err(|e| e.to_string())?;
    let tx = resources
        .register("tx", &[db], |c| *c += 10)
        .map_err(|e| e.to_string())?;
    let stmt = resources
        .register("stmt", &[tx], |c| *c += 100)
        .map_err(|e| e.to_string())?;
    let _cursor = resources
        .register("cursor", &[stmt], |c| *c += 1_000)
        .map_err(|e| e.to_string())?;
    for _ in 0..16 {
        resources
            .register("indep", &[], |c| *c += 10_000)
            .map_err(|e| e.to_string())?;
    }
    Ok(NoFreeCleanupGuard {
        heap,
        retire: RetireQueue::new(),
        resources,
        roots,
    })
}

#[test]
#[expect(
    unsafe_code,
    reason = "benchmark exercises unsafe raw-Word RtHeap teardown APIs"
)]
fn iter_drop_pmu_scaling_and_negative_controls() {
    // 1. Deep 10k -> 80k homogeneous intrusive drop: `0 -> 0` B (`ExpectZero`), `<= 9.0x` linear.
    let rep_deep = check_scaling_fresh(
        "iter_drop_deep_tuple_10k_to_80k",
        10_000,
        3,
        |n| build_tuple_chain(n).unwrap(),
        |(mut heap, root)| {
            // SAFETY: `root` belongs to `heap` with refcount 1.
            let tel = unsafe { heap.dec_rc_with_telemetry(root).unwrap() };
            assert_eq!(heap.live_objects(), 0);
            assert_eq!(tel.max_outer_depth, 1);
            tel.freed_objects
        },
    )
    .unwrap();
    print_report(&rep_deep);
    rep_deep.assert_bytes(BytesExpectation::ExpectZero).unwrap();
    rep_deep
        .assert_work(WorkExpectation::Linear { min_ratio: 5.0 })
        .unwrap();
    assert!(
        rep_deep.work_ratio <= PREFERRED_RATIO,
        "deep intrusive drop exceeded preferred {PREFERRED_RATIO}x: {:.2}x",
        rep_deep.work_ratio
    );

    // 2. Deep 10k -> 80k heterogeneous `DropQueue.outer` drop: `0 -> 0` B (`ExpectZero`), `<= 9.0x`.
    let rep_het = check_scaling_fresh(
        "iter_drop_heterogeneous_outer_10k_to_80k",
        10_000,
        3,
        |n| build_heterogeneous_chain(n).unwrap(),
        |(mut heap, root)| {
            // SAFETY: `root` belongs to `heap` with refcount 1.
            let tel = unsafe { heap.dec_rc_with_telemetry(root).unwrap() };
            assert_eq!(heap.live_objects(), 0);
            assert_eq!(tel.max_outer_depth, 4);
            tel.freed_objects
        },
    )
    .unwrap();
    print_report(&rep_het);
    rep_het.assert_bytes(BytesExpectation::ExpectZero).unwrap();
    rep_het
        .assert_work(WorkExpectation::Linear { min_ratio: 5.0 })
        .unwrap();
    assert!(
        rep_het.work_ratio <= PREFERRED_RATIO,
        "heterogeneous intrusive drop exceeded preferred {PREFERRED_RATIO}x: {:.2}x",
        rep_het.work_ratio
    );

    // 3. Deep 10k -> 80k atomic (`RC_ATOMIC_BIT`) intrusive drop: `0 -> 0` B (`ExpectZero`), `<= 9.0x`.
    let rep_atomic = check_scaling_fresh(
        "iter_drop_atomic_deep_10k_to_80k",
        10_000,
        3,
        |n| {
            let (mut heap, root) = build_tuple_chain(n).unwrap();
            // SAFETY: `root` is live in `heap`.
            unsafe { heap.promote_rc_atomic(root).unwrap() };
            (heap, root)
        },
        |(heap, root)| {
            // SAFETY: `root` is promoted in `heap` with refcount 1.
            let tel = unsafe { heap.dec_rc_atomic_with_telemetry(root).unwrap() };
            assert_eq!(heap.live_objects(), 0);
            tel.freed_objects
        },
    )
    .unwrap();
    print_report(&rep_atomic);
    rep_atomic
        .assert_bytes(BytesExpectation::ExpectZero)
        .unwrap();
    rep_atomic
        .assert_work(WorkExpectation::Linear { min_ratio: 5.0 })
        .unwrap();
    assert!(
        rep_atomic.work_ratio <= PREFERRED_RATIO,
        "atomic intrusive drop exceeded preferred {PREFERRED_RATIO}x: {:.2}x",
        rep_atomic.work_ratio
    );

    // 4. Bounded `RetireQueue::drain_quantum(64)` on 10k -> 80k retired chain: `O(1)` (`<= 1.5x`), `0 -> 0` B!
    let rep_quantum = check_scaling_fresh(
        "retire_queue_drain_quantum_o1_10k_to_80k",
        10_000,
        5,
        |n| {
            let (mut heap, root) = build_tuple_chain(n).unwrap();
            let mut retire = RetireQueue::new();
            // SAFETY: `root` belongs to `heap` with refcount 1.
            unsafe { retire.retire_word(&mut heap, root).unwrap() };
            RetireCleanupGuard { heap, retire }
        },
        |mut guard| {
            let stats = guard.retire.drain_quantum(&mut guard.heap, 64).unwrap();
            assert_eq!(stats.freed_objects, 64);
            (guard, stats.freed_objects)
        },
    )
    .unwrap();
    print_report(&rep_quantum);
    rep_quantum
        .assert_bytes(BytesExpectation::ExpectZero)
        .unwrap();
    rep_quantum
        .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
        .unwrap();

    // 5. `EXIT-nofree` on 1k -> 8k live pure heap objects + 20 DAG/independent resources
    //    (17 ready roots pushed into `ready_heap`, proving `0 -> 0` B past initial `cap = 4`):
    //    `O(1)` (`<= 1.5x`), `0 -> 0` B (`ExpectZero`)!
    let rep_nofree = check_scaling_fresh(
        "exit_nofree_pure_o1_1k_to_8k",
        1_000,
        5,
        |n| setup_nofree_fixture(n).unwrap(),
        |mut guard| {
            let mut sum = 0u64;
            // SAFETY: `guard.roots` live in `guard.heap`; `ExitNoFreePure` does not touch them.
            let report = unsafe {
                exit_reclaim_raw(
                    &mut guard.heap,
                    &mut guard.retire,
                    &mut guard.resources,
                    &mut sum,
                    &guard.roots,
                    ExitReclaimPolicy::ExitNoFreePure,
                )
                .unwrap()
            };
            assert_eq!(sum, 161_111);
            assert_eq!(report.finalizers_run, 20);
            assert_eq!(report.freed_objects, 0);
            (guard, report)
        },
    )
    .unwrap();
    print_report(&rep_nofree);
    rep_nofree
        .assert_bytes(BytesExpectation::ExpectZero)
        .unwrap();
    rep_nofree
        .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
        .unwrap();

    // 5b. `RetireQueue::drain_quantum(1)` on one wide Tuple of `4,096 -> 32,768` slots:
    //     strictly `O(1)` (`<= 1.5x` work) and `0 -> 0` B (`ExpectZero`)!
    let rep_wide = check_scaling_fresh(
        "retire_queue_wide_tuple_quantum_o1_4096_to_32768",
        4_096,
        5,
        |n| {
            // SAFETY: All Words belong to local `heap` and child refcounts are balanced.
            unsafe {
                let mut heap = RtHeap::new();
                let mut children = Vec::with_capacity(n);
                for i in 0..n as u64 {
                    children.push(heap.alloc_bigint(1, &[i + 1]).unwrap());
                }
                let wide = heap.alloc_tuple(&children).unwrap();
                for &c in &children {
                    heap.dec_rc(c).unwrap();
                }
                let mut retire = RetireQueue::new();
                retire.retire_word(&mut heap, wide).unwrap();
                RetireCleanupGuard { heap, retire }
            }
        },
        |mut guard| {
            let stats = guard.retire.drain_quantum(&mut guard.heap, 1).unwrap();
            assert_eq!(stats.acyclic_bypassed, 32);
            assert_eq!(stats.remaining_queued, 1);
            (guard, stats.freed_objects)
        },
    )
    .unwrap();
    print_report(&rep_wide);
    rep_wide.assert_bytes(BytesExpectation::ExpectZero).unwrap();
    rep_wide
        .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
        .unwrap();

    // 5c. `ResourceFinalizerRegistry::release_all` with 1 active handle
    //     after `4,096 -> 32,768` already-released handles: strictly `O(1)` (`<= 1.5x`), `0 -> 0` B!
    let rep_reg_stale = check_scaling_fresh(
        "resource_registry_release_all_stale_history_o1_4096_to_32768",
        4_096,
        5,
        |n| {
            let mut reg: ResourceFinalizerRegistry<u64> = ResourceFinalizerRegistry::new();
            let mut acc = 0u64;
            for _ in 0..n {
                let id = reg.register("stale", &[], |c| *c += 1).unwrap();
                reg.release_one(id, &mut acc).unwrap();
            }
            reg.register("live", &[], |c| *c += 10).unwrap();
            reg
        },
        |mut reg| {
            let mut acc = 0u64;
            let count = reg.release_all(&mut acc);
            assert_eq!(count, 1);
            assert_eq!(acc, 10);
            (reg, acc)
        },
    )
    .unwrap();
    print_report(&rep_reg_stale);
    rep_reg_stale
        .assert_bytes(BytesExpectation::ExpectZero)
        .unwrap();
    rep_reg_stale
        .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
        .unwrap();

    // 5d. Building a `512 -> 4,096` dependency chain via `add_dependency` is `O(N)`
    //     (`<= 9.0x` work, zero per-edge `O(N)` reachability scan)!
    let rep_reg_deps = check_scaling_fresh(
        "resource_registry_add_dependency_chain_512_to_4096",
        512,
        3,
        |n| {
            let mut reg: ResourceFinalizerRegistry<u64> = ResourceFinalizerRegistry::new();
            let mut ids = Vec::with_capacity(n);
            for _ in 0..n {
                ids.push(reg.register("node", &[], |c| *c += 1).unwrap());
            }
            (reg, ids)
        },
        |(mut reg, ids)| {
            for w in ids.windows(2) {
                reg.add_dependency(w[1], w[0]).unwrap();
            }
            assert_eq!(reg.active_count(), ids.len());
            (reg, ids)
        },
    )
    .unwrap();
    print_report(&rep_reg_deps);
    rep_reg_deps
        .assert_bytes(BytesExpectation::MustAllocate)
        .unwrap();
    rep_reg_deps
        .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
        .unwrap();
    assert!(
        rep_reg_deps.work_ratio <= PREFERRED_RATIO,
        "add_dependency chain exceeded preferred {PREFERRED_RATIO}x: {:.2}x",
        rep_reg_deps.work_ratio
    );

    // 6. Negative controls proving every scaling and zero-allocation check can fail:
    // (a) Full linear teardown (`FullTeardownVerify` on 1k -> 8k) MUST fail the `O(1) <= 1.5x` check!
    let neg_full_exit = check_scaling_fresh(
        "neg_full_teardown_not_o1",
        1_000,
        3,
        |n| setup_nofree_fixture(n).unwrap(),
        |mut guard| {
            let mut sum = 0u64;
            // SAFETY: `guard.roots` live in `guard.heap` and are freed cleanly by `FullTeardownVerify`.
            let report = unsafe {
                exit_reclaim_raw(
                    &mut guard.heap,
                    &mut guard.retire,
                    &mut guard.resources,
                    &mut sum,
                    &guard.roots,
                    ExitReclaimPolicy::FullTeardownVerify,
                )
                .unwrap()
            };
            guard.roots.clear();
            assert_eq!(guard.heap.live_objects(), 0);
            report.freed_objects
        },
    )
    .unwrap();
    assert!(
        neg_full_exit
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err(),
        "FullTeardownVerify on 1k -> 8k must fail O(1) <= 1.5x check: {:.2}x",
        neg_full_exit.work_ratio
    );

    // (b) Unbounded `drain_all` on 1k -> 8k MUST fail the `O(1) <= 1.5x` quantum check!
    let neg_drain_all = check_scaling_fresh(
        "neg_drain_all_not_o1",
        1_000,
        3,
        |n| {
            let (mut heap, root) = build_tuple_chain(n).unwrap();
            let mut retire = RetireQueue::new();
            // SAFETY: `root` belongs to `heap` with refcount 1.
            unsafe { retire.retire_word(&mut heap, root).unwrap() };
            (heap, retire)
        },
        |(mut heap, mut retire)| {
            let stats = retire.drain_all(&mut heap).unwrap();
            assert_eq!(heap.live_objects(), 0);
            stats.freed_objects
        },
    )
    .unwrap();
    assert!(
        neg_drain_all
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err(),
        "unbounded drain_all must fail O(1) <= 1.5x check: {:.2}x",
        neg_drain_all.work_ratio
    );

    // (c) Deliberately allocating teardown MUST fail `BytesExpectation::ExpectZero`!
    let neg_alloc = check_scaling_fresh(
        "neg_allocating_fails_expect_zero",
        64,
        2,
        |n| n,
        |n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v.iter().sum::<usize>())
        },
    )
    .unwrap();
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // (d) Quadratic O(n^2) work MUST fail `< 10.5x` hard limit!
    let neg_quad = check_scaling_fresh(
        "neg_quadratic_rejected",
        256,
        2,
        |n| n,
        |n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            acc
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
}
