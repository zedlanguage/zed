//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification for
//! [`zed_rt::FrameRing`] and [`zed_rt::FrameBank`] (`R4-01b/frame-ring`).
//!
//! Enforces:
//! - `frame_ring_lookup_o1_64_to_512`: `O(1)` (`<= 1.5x` work, `0 -> 0` B `ExpectZero`)
//!   for relative `frames[-k]` and absolute `frames[g]` lookbacks across `8x` ring capacity,
//! - `frame_ring_fixed_ring_steady_push_o1_16_to_128`: `O(1)` (`<= 1.5x` work, `0 -> 0` B
//!   `ExpectZero`) for steady-state pushes after warm-up across `8x` ring capacity,
//! - `frame_ring_inplace_zero_steady_push_4096_to_32768`: `O(n)` (`<= 9.0x` work,
//!   `0 -> 0` B `ExpectZero`) for `InPlaceZero` in-place commits,
//! - `frame_ring_fixed_ring_stream_push_4096_to_32768`: `O(n)` (`<= 9.0x` work,
//!   `0 -> 0` B `ExpectZero`) for `FixedRing(16)` steady-state commits,
//! - `frame_ring_full_history_and_snapshot_256_to_2048`: `O(n)` (`<= 9.0x` work & bytes,
//!   `MustAllocate`, deferred drop outside measurement, `live_objects() == 0`),
//! - Negative controls proving both the `O(1)` (`<= 1.5x`) and `O(n)` (`<= 9.0x`)
//!   checks reject linear-scan and quadratic regressions.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_rt::word::Word;
use zed_rt::{FrameRetention, FrameRing, OwnedWord, RtHeap};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

/// Deferred cleanup guard that releases [`RtHeap`] allocations cleanly when
/// dropped outside the measured closure (`live_objects() == 0`).
struct HeapCleanup {
    heap: RtHeap,
    ring: FrameRing,
    snap: Option<OwnedWord>,
}

impl Drop for HeapCleanup {
    fn drop(&mut self) {
        if let Some(s) = self.snap.take() {
            let _ = self.heap.release(s);
        }
        let _ = self.ring.clear(&mut self.heap);
        debug_assert_eq!(self.heap.live_objects(), 0);
    }
}

fn assert_o1_zero_alloc(rep: &ScalingReport) -> TestResult {
    eprintln!(
        "[frame_ring_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= 1.5,
        "{} expected O(1) <= 1.5x, got {:.2}x",
        rep.name,
        rep.work_ratio
    );
    Ok(())
}

fn assert_linear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestResult {
    eprintln!(
        "[frame_ring_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

#[test]
fn frame_ring_hardware_pmu_scaling_suite() -> TestResult {
    // 1. O(1) relative + absolute lookback across 8x ring capacity (cap = 64 -> 512, 0 B alloc).
    let r_lookup = check_scaling(
        "frame_ring_lookup_o1_64_to_512",
        64,
        3,
        |cap| {
            let mut heap = RtHeap::new();
            let cap_u32 = u32::try_from(cap).unwrap_or(64);
            let mut ring = FrameRing::new(FrameRetention::FixedRing(cap_u32), 2).ok();
            if let Some(ref mut r) = ring {
                for i in 0..(cap * 3) {
                    let v = i64::try_from(i).unwrap_or(0);
                    let _ = r.push_scalars(&mut heap, &[Word::int(v), Word::int(v + 1)]);
                }
            }
            (ring, cap)
        },
        |(ring, cap)| {
            let mut acc = 0i64;
            if let Some(r) = ring {
                let start = r.window_start_gen();
                let cap_u64 = *cap as u64;
                for i in 0..20_000u64 {
                    let rel_k = (i % cap_u64) + 1;
                    let abs_g = start + (i % cap_u64);
                    let w1 = r.get_relative_or_oob(rel_k, 0);
                    let w2 = r.get_abs_or_oob(abs_g, 1);
                    acc = acc.wrapping_add(w1.as_int().unwrap_or(0));
                    acc = acc.wrapping_add(w2.as_int().unwrap_or(0));
                }
            }
            black_box(acc)
        },
    )?;
    assert_o1_zero_alloc(&r_lookup)?;

    // 2. O(1) steady-state FixedRing push across 8x ring capacity (cap = 16 -> 128, 0 B alloc).
    let r_push_o1 = check_scaling_fresh(
        "frame_ring_fixed_ring_steady_push_o1_16_to_128",
        16,
        3,
        |cap| {
            let mut heap = RtHeap::new();
            let cap_u32 = u32::try_from(cap).unwrap_or(16);
            let mut ring = FrameRing::new(FrameRetention::FixedRing(cap_u32), 2).ok();
            if let Some(ref mut r) = ring {
                // Warm up ring to full capacity outside measurement.
                for i in 0..cap {
                    let v = i64::try_from(i).unwrap_or(0);
                    let _ = r.push_scalars(&mut heap, &[Word::int(v), Word::int(v + 7)]);
                }
            }
            (heap, ring)
        },
        |(mut heap, mut ring)| {
            let mut last = 0i64;
            if let Some(ref mut r) = ring {
                for step in 0..20_000i64 {
                    let _ = r.push_scalars(&mut heap, &[Word::int(step), Word::int(step ^ 15)]);
                }
                last = r.latest_slot(0).ok().and_then(Word::as_int).unwrap_or(0);
            }
            black_box((last, heap, ring))
        },
    )?;
    assert_o1_zero_alloc(&r_push_o1)?;

    // 3. O(n) InPlaceZero steady-state push stream (4_096 -> 32_768 steps, strictly 0 B alloc).
    let r_inplace = check_scaling_fresh(
        "frame_ring_inplace_zero_steady_push_4096_to_32768",
        4_096,
        3,
        |n| {
            let mut heap = RtHeap::new();
            let mut ring = FrameRing::new(FrameRetention::InPlaceZero, 2).ok();
            if let Some(ref mut r) = ring {
                let _ = r.push_scalars(&mut heap, &[Word::int(0), Word::int(1)]);
            }
            (n, heap, ring)
        },
        |(n, mut heap, mut ring)| {
            let mut last = 0i64;
            if let Some(ref mut r) = ring {
                for step in 0..n as i64 {
                    let _ = r.push_scalars(&mut heap, &[Word::int(step), Word::int(step + 3)]);
                }
                last = r.latest_slot(0).ok().and_then(Word::as_int).unwrap_or(0);
            }
            black_box((last, heap, ring))
        },
    )?;
    assert_linear(
        &r_inplace,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.0,
    )?;

    // 4. O(n) FixedRing(16) steady-state push stream (4_096 -> 32_768 steps, strictly 0 B alloc).
    let r_stream = check_scaling_fresh(
        "frame_ring_fixed_ring_stream_push_4096_to_32768",
        4_096,
        3,
        |n| {
            let mut heap = RtHeap::new();
            let mut ring = FrameRing::new(FrameRetention::FixedRing(16), 2).ok();
            if let Some(ref mut r) = ring {
                for i in 0..16i64 {
                    let _ = r.push_scalars(&mut heap, &[Word::int(i), Word::int(i * 2)]);
                }
            }
            (n, heap, ring)
        },
        |(n, mut heap, mut ring)| {
            let mut last = 0i64;
            if let Some(ref mut r) = ring {
                for step in 0..n as i64 {
                    let _ = r.push_scalars(&mut heap, &[Word::int(step), Word::int(step + 5)]);
                }
                last = r.get_relative_or_oob(16, 0).as_int().unwrap_or(0);
            }
            black_box((last, heap, ring))
        },
    )?;
    assert_linear(
        &r_stream,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.0,
    )?;

    // 5. O(n) FullHistory growth + snapshot_array materialization (256 -> 2_048 frames).
    //    Deferred HeapCleanup drops & releases RtHeap objects cleanly outside measurement!
    let r_full = check_scaling_fresh(
        "frame_ring_full_history_and_snapshot_256_to_2048",
        256,
        3,
        |n| {
            let heap = RtHeap::new();
            let ring = FrameRing::new(FrameRetention::FullHistory, 2).ok();
            (n, heap, ring)
        },
        |(n, mut heap, ring)| {
            if let Some(mut r) = ring {
                for step in 0..n as i64 {
                    let _ = r.push_scalars(&mut heap, &[Word::int(step), Word::int(step * 3)]);
                }
                let snap = r.snapshot_array(&mut heap).ok();
                black_box(Some(HeapCleanup {
                    heap,
                    ring: r,
                    snap,
                }))
            } else {
                black_box(None)
            }
        },
    )?;
    assert_linear(
        &r_full,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 5b. Wide 12-slot (> 8 stack threshold) steady-state `push_frame` + `push_owned_refs`
    //     on `FixedRing(16)` (`4_096 -> 32_768` steps): strictly `0 -> 0` B (`ExpectZero`) and `<= 9.0x`!
    let r_wide = check_scaling_fresh(
        "frame_ring_wide_12slot_steady_push_zero_alloc_4096_to_32768",
        4_096,
        3,
        |n| {
            let mut heap = RtHeap::new();
            let mut ring = FrameRing::new(FrameRetention::FixedRing(16), 12).unwrap();
            let words = [Word::int(7); 12];
            for _ in 0..16 {
                ring.push_scalars(&mut heap, &words).unwrap();
            }
            let owned_slots: Vec<OwnedWord> = (0..12i64).map(OwnedWord::int).collect();
            (n, heap, ring, words, owned_slots)
        },
        |(n, mut heap, mut ring, words, owned_slots)| {
            let refs: [&OwnedWord; 12] = std::array::from_fn(|i| &owned_slots[i]);
            for step in 0..n {
                if step & 1 == 0 {
                    ring.push_scalars(&mut heap, &words).unwrap();
                } else {
                    ring.push_owned_refs(&mut heap, &refs).unwrap();
                }
            }
            let last = ring.latest_slot(11).unwrap().as_int().unwrap_or(0);
            black_box((last, heap, ring, owned_slots))
        },
    )?;
    assert_linear(&r_wide, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0)?;

    // 6. Negative control A: linear scan over `n` MUST fail the O(1) <= 1.5x check!
    let neg_o1 = check_scaling(
        "frame_ring_linear_scan_neg_control_for_o1",
        512,
        3,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |xs| {
            let mut sum = 0i64;
            for &x in xs {
                sum = sum.wrapping_add(x);
            }
            black_box(sum)
        },
    )?;
    assert!(
        neg_o1.work_ratio > 5.0,
        "O(1) negative control expected linear ratio > 5.0x, got {:.2}x",
        neg_o1.work_ratio
    );

    // 7. Negative control B: O(n^2) loop MUST fail zed-benchkit's linear work cap!
    let neg_quad = check_scaling(
        "frame_ring_quadratic_neg_control",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    match neg_quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[frame_ring_scaling] quadratic negative control rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
    Ok(())
}
