//! Soundness & Core-0 Hardware-PMU `1x -> 8x` scaling suite for `zed-rt`
//! Slice R3 (`heap*`, `iter_drop*`, `region*`, `abi_str*`, `pmu*`, `rt_*`).
//!
//! Strictly `#![forbid(unsafe_code)]`; fixtures are constructed and torn down
//! outside measured closures so PMU and allocator counters observe only the
//! target operation.

#![forbid(unsafe_code)]

use std::borrow::Cow;
use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_rt::abi_str::unicode_norm::{NormForm, normalize_str};
use zed_rt::{OwnedWord, RetireEnqueueOutcome, RetireQueue, RtError, RtHeap, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const RUNS: usize = 5;

struct OwnedChainFixture {
    heap: RtHeap,
    root: Option<OwnedWord>,
}

impl Drop for OwnedChainFixture {
    fn drop(&mut self) {
        if let Some(root) = self.root.take() {
            assert!(self.heap.release(root).is_ok());
        }
        assert_eq!(self.heap.live_objects(), 0);
        assert_eq!(self.heap.unique_poison_trips(), 0);
    }
}

fn build_tuple_chain(heap: &mut RtHeap, depth: usize) -> Result<OwnedWord, RtError> {
    let mut cur = OwnedWord::int(0);
    for i in 0..depth {
        let tag = OwnedWord::int(i as i64);
        let next = heap.alloc_tuple_owned(&[&tag, &cur])?;
        heap.release(cur).map_err(|e| e.into_parts().1)?;
        cur = next;
    }
    Ok(cur)
}

fn log_and_assert_linear(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[audit_rt_slice_r3_pmu] {label} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    if !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!(
            "{label}: work ratio {:.2}x outside (0, {HARD_LIMIT_RATIO:.2})",
            rep.work_ratio
        )
        .into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[audit_rt_slice_r3_pmu] note: {label} {:.2}x > preferred {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
    }
    Ok(())
}

#[test]
fn soundness_poisoned_unique_oracle_and_fail_closed_drop() -> TestRes {
    let mut heap = RtHeap::new();
    heap.set_assert_unique_poison(true);
    assert!(heap.assert_unique_poison());

    let a = OwnedWord::int(11);
    let b = OwnedWord::int(22);
    let first = heap.alloc_tuple_owned(&[&a, &b])?;
    let second = heap.retain_owned(&first)?;
    assert_eq!(heap.live_objects(), 1);

    // Claiming uniqueness while rc == 2 must fail closed and trip the oracle.
    let raw = first.as_raw_word();
    assert!(matches!(
        heap.assert_unique_inner(raw),
        Err(RtError::RefCount { .. })
    ));
    assert_eq!(heap.unique_poison_trips(), 1);
    assert!(matches!(
        heap.drop_unique_inner(raw),
        Err(RtError::RefCount { .. })
    ));
    assert_eq!(heap.unique_poison_trips(), 2);
    assert_eq!(heap.live_objects(), 1);

    // Release one handle so rc == 1; oracle passes and drop_unique_inner frees cleanly.
    heap.release(second).map_err(|e| e.into_parts().1)?;
    assert_eq!(heap.assert_unique_inner(raw), Ok(true));
    assert_eq!(heap.unique_poison_trips(), 2);
    let raw_sole = first.into_raw_word();
    heap.drop_unique_inner(raw_sole)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn soundness_iter_drop_100k_deep_chain_eager_and_retire() -> TestRes {
    const DEPTH: usize = 100_000;

    // 1. Eager O(1)-stack iterative drop on 100k-deep chain.
    let mut eager_heap = RtHeap::new();
    let eager_root = build_tuple_chain(&mut eager_heap, DEPTH)?;
    assert_eq!(eager_heap.live_objects(), DEPTH as u64);
    eager_heap
        .release(eager_root)
        .map_err(|e| e.into_parts().1)?;
    assert_eq!(eager_heap.live_objects(), 0);
    assert_eq!(eager_heap.unique_poison_trips(), 0);

    // 2. Amortized RetireQueue quantum drain + drain_all on 100k-deep chain.
    let mut retire_heap = RtHeap::new();
    let retire_root = build_tuple_chain(&mut retire_heap, DEPTH)?;
    assert_eq!(retire_heap.live_objects(), DEPTH as u64);

    let mut queue = RetireQueue::new();
    let enq = queue
        .retire_owned(&mut retire_heap, retire_root)
        .map_err(|e| e.into_parts().1)?;
    assert!(matches!(enq, RetireEnqueueOutcome::Enqueued { .. }));

    let mut partial_freed = 0_u64;
    for _ in 0..10 {
        let stats = queue.drain_quantum(&mut retire_heap, 32)?;
        partial_freed += stats.freed_objects;
        assert!(stats.remaining_queued > 0);
    }
    assert!(partial_freed >= 320);

    let tail = queue.drain_all(&mut retire_heap)?;
    assert_eq!(tail.remaining_queued, 0);
    assert_eq!(partial_freed + tail.freed_objects, DEPTH as u64);
    assert_eq!(queue.into_empty(), Ok(()));
    assert_eq!(retire_heap.live_objects(), 0);
    assert_eq!(retire_heap.unique_poison_trips(), 0);
    Ok(())
}

#[test]
fn soundness_region_arena_nested_teardown_and_rc_isolation() -> TestRes {
    let mut heap = RtHeap::new();
    heap.set_arena_chunk_bytes(256 * 1024);

    let outer = heap.enter_region();
    let outer_tup = heap.alloc_arena_tuple(&[Word::int(1), Word::int(2)])?;
    assert_eq!(heap.live_objects(), 1);

    let inner = heap.enter_region();
    for i in 0..256_i64 {
        let _ = heap.alloc_arena_tuple(&[Word::int(i), Word::int(i + 1)])?;
    }
    assert_eq!(heap.live_objects(), 257);

    // Arena pointers must never be accepted by heap RC unique-drop teardown.
    assert!(matches!(
        heap.drop_unique_inner(outer_tup),
        Err(RtError::RefCount { .. })
    ));

    heap.leave_region(inner);
    assert_eq!(heap.live_objects(), 1);
    heap.leave_region(outer);
    assert_eq!(heap.live_objects(), 0);
    assert_eq!(heap.unique_poison_trips(), 1);
    Ok(())
}

#[test]
fn soundness_abi_str_uax15_norm_and_zero_copy() {
    let ascii = normalize_str("plain_ascii_identifier_123", NormForm::Nfc);
    assert!(matches!(ascii, Cow::Borrowed(_)));
    assert_eq!(ascii.as_ref(), "plain_ascii_identifier_123");

    let nfc_ready = "caf\u{00E9} \u{D55C}";
    assert_eq!(normalize_str(nfc_ready, NormForm::Nfc).as_ref(), nfc_ready);
    assert_eq!(
        normalize_str("cafe\u{0301}", NormForm::Nfc).as_ref(),
        "caf\u{00E9}"
    );
    assert_eq!(
        normalize_str("\u{D55C}", NormForm::Nfd).as_ref(),
        "\u{1112}\u{1161}\u{11AB}"
    );
    assert_eq!(
        normalize_str("\u{1112}\u{1161}\u{11AB}", NormForm::Nfc).as_ref(),
        "\u{D55C}"
    );
    assert_eq!(
        normalize_str("\u{FF21}\u{FF11}", NormForm::Nfkc).as_ref(),
        "A1"
    );
    assert_eq!(
        normalize_str("\u{FF21}\u{FF11}", NormForm::Nfkd).as_ref(),
        "A1"
    );
}

#[test]
fn pmu_rt_heap_alloc_chain_linear_must_allocate() -> TestRes {
    let rep = check_scaling_fresh(
        "r3_heap_alloc_chain_1k_to_8k",
        1_000,
        RUNS,
        |n| (RtHeap::new(), n),
        |(mut heap, n)| -> Result<OwnedChainFixture, RtError> {
            let root = build_tuple_chain(&mut heap, n)?;
            Ok(black_box(OwnedChainFixture {
                heap,
                root: Some(root),
            }))
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    log_and_assert_linear("r3_heap_alloc_chain_1k_to_8k", &rep)
}

#[test]
fn pmu_retire_queue_drain_all_linear_zero_alloc() -> TestRes {
    let rep = check_scaling_fresh(
        "r3_retire_drain_all_1k_to_8k",
        1_000,
        RUNS,
        |n| {
            let mut heap = RtHeap::new();
            let root = build_tuple_chain(&mut heap, n).expect("setup tuple chain");
            let mut queue = RetireQueue::new();
            let _ = queue.retire_owned(&mut heap, root).expect("setup retire");
            (heap, queue)
        },
        |(mut heap, mut queue)| -> Result<(u64, RtHeap), RtError> {
            let stats = queue.drain_all(&mut heap)?;
            debug_assert_eq!(stats.remaining_queued, 0);
            debug_assert_eq!(heap.live_objects(), 0);
            Ok(black_box((stats.freed_objects, heap)))
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    log_and_assert_linear("r3_retire_drain_all_1k_to_8k", &rep)
}

#[test]
fn pmu_abi_str_normalize_nfd_linear_must_allocate() -> TestRes {
    let rep = check_scaling(
        "r3_abi_str_nfd_1k_to_8k",
        1_000,
        RUNS,
        |n| "caf\u{00E9} \u{D55C} ".repeat(n),
        |text| black_box(normalize_str(text, NormForm::Nfd).len()),
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    log_and_assert_linear("r3_abi_str_nfd_1k_to_8k", &rep)
}

#[test]
fn pmu_abi_str_normalize_ascii_linear_zero_alloc() -> TestRes {
    let rep = check_scaling(
        "r3_abi_str_ascii_2k_to_16k",
        2_000,
        RUNS,
        |n| "zed_rt_ascii_slice_r3_".repeat(n),
        |text| black_box(normalize_str(text, NormForm::Nfc).len()),
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    log_and_assert_linear("r3_abi_str_ascii_2k_to_16k", &rep)
}

#[test]
fn pmu_region_arena_bump_and_leave_linear_zero_alloc() -> TestRes {
    let rep = check_scaling(
        "r3_region_arena_bump_1k_to_8k",
        1_000,
        RUNS,
        |n| {
            let mut heap = RtHeap::new();
            heap.set_arena_chunk_bytes(1024 * 1024);
            let m = heap.enter_region();
            let _ = heap.alloc_arena_tuple(&[Word::int(0), Word::int(1)]);
            heap.leave_region(m);
            (n, RefCell::new(heap))
        },
        |(n, cell)| {
            let mut heap = cell.borrow_mut();
            let mark = heap.enter_region();
            let mut last = Word::int(0);
            for i in 0..*n {
                if let Ok(w) = heap.alloc_arena_tuple(&[Word::int(i as i64), Word::int(1)]) {
                    last = w;
                }
            }
            let peak = heap.live_objects();
            heap.leave_region(mark);
            debug_assert_eq!(heap.live_objects(), 0);
            black_box((last, peak, heap.live_objects()))
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    log_and_assert_linear("r3_region_arena_bump_1k_to_8k", &rep)
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    // 1. Quadratic loop must fail closed with BenchError::WorkLimitExceeded.
    let quad = check_scaling(
        "r3_neg_ctrl_quadratic",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |data| {
            let mut acc = 0_u64;
            for &a in data {
                for &b in data {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    // 2. Heap allocation under ExpectZero must fail closed with UnexpectedAllocation.
    let rep = check_scaling(
        "r3_neg_ctrl_unexpected_alloc",
        128,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    let bytes_check = rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(bytes_check, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {bytes_check:?}"
    );
    Ok(())
}
