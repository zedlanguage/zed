//! Slice R4 hardware-PMU `1x -> 8x` scaling, soundness, leak-freedom, and
//! fail-closed negative-control suite (`ZED_RT_ASSERT_UNIQUE=1`,
//! `ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Covers DBSP/ZSet incremental delta scaling, `patch`/`replay`, `memo`
//! hit lookup & concurrent eviction leak-freedom, `wavefront` tiling &
//! skew/error bounds, and fail-closed negative controls.

#![forbid(unsafe_code)]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "PMU integration tests"
)]

use std::error::Error;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box, check_scaling,
};
use zed_rt::frame_ring::{FrameRetention, FrameRing};
use zed_rt::memo::{
    ArenaPolicy, ConcurrentMemoArena, FactAddr, MemoArena, MemoLimits, PromotedWord,
};
use zed_rt::owned::OwnedWord;
use zed_rt::patch::{EditRank, HeapEditOp, HeapKeyedEdit, PatchAtoms};
use zed_rt::replay::{ReplayEvent, ReplayLog};
use zed_rt::wavefront::{SkewSchedule2D, WavefrontError};
use zed_rt::zset::{ZBatch, ZEntry};
use zed_rt::{
    ClockReading, RtError, RtHeap, ZArrangement, edit_distance_serial_omin_i64, patch_pmap_owned,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
type UpFn = fn(&mut RtHeap, &OwnedWord) -> Result<OwnedWord, RtError>;

const ZSET_BASE_N: usize = 512;
const PATCH_BASE_N: usize = 128;
const REPLAY_BASE_N: usize = 256;
const MEMO_BASE_N: usize = 512;
const WF_BASE_N: usize = 512;
const QUAD_BASE_N: usize = 128;

fn assert_linear(rep: &zed_benchkit::ScalingReport, bytes: BytesExpectation) -> TestRes {
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(bytes)?;
    eprintln!("PMU_REPORT: {rep:?}");
    Ok(())
}

fn r4_dbsp_zset_incremental_delta_pmu() -> TestRes {
    // Verify incremental ZArrangement::apply_delta correctness on a 4096-entry base trace.
    let base_n = 4_096i64;
    let base_batch =
        ZBatch::from_unsorted((0..base_n).map(|i| ZEntry::new(i, i * 3, 1))).expect("base");
    let mut arr = ZArrangement::<i64, i64>::new();
    arr.integrate(&base_batch).expect("seed");
    let delta =
        ZBatch::from_unsorted((0..32i64).map(|i| ZEntry::new(base_n + i, i, 1))).expect("delta");
    arr.integrate(&delta).expect("apply");
    assert_eq!(arr.len(), (base_n + 32) as usize);

    // Measure pure O(|delta|) ZBatch signed-delta merge scaling (1x -> 8x).
    let rep_delta = check_scaling(
        "r4_dbsp_zbatch_delta_merge_linear",
        ZSET_BASE_N,
        3,
        |n| {
            let a =
                ZBatch::from_unsorted((0..n as i64).map(|i| ZEntry::new(i * 2, i, 1))).expect("a");
            let b = ZBatch::from_unsorted((0..n as i64).map(|i| ZEntry::new(i * 2 + 1, i, 1)))
                .expect("b");
            (a, b)
        },
        |(a, b)| {
            let merged = a.add(black_box(b)).expect("add");
            black_box(merged.len())
        },
    )?;
    assert_linear(&rep_delta, BytesExpectation::MustAllocate)
}

fn r4_patch_pmap_bulk_linear_pmu() -> TestRes {
    let atoms = PatchAtoms::canonical();
    let rep = check_scaling(
        "r4_patch_pmap_bulk_linear",
        PATCH_BASE_N,
        3,
        |n| {
            let keys: Vec<OwnedWord> = (0..n as i64).map(OwnedWord::int).collect();
            let vals: Vec<OwnedWord> = (0..n as i64).map(|i| OwnedWord::int(i * 7)).collect();
            (keys, vals)
        },
        |(keys, vals)| {
            let mut h = RtHeap::new();
            let empty = h.alloc_pmap_owned(&[]).expect("empty");
            let edits: Vec<HeapKeyedEdit<'_, UpFn>> = keys
                .iter()
                .zip(vals.iter())
                .enumerate()
                .map(|(i, (k, v))| HeapKeyedEdit {
                    key: k,
                    rank: EditRank(i as i64),
                    op: HeapEditOp::Set(v),
                })
                .collect();
            let patched = patch_pmap_owned::<UpFn>(&mut h, &empty, &edits, atoms).expect("patch");
            let raw = patched.as_raw_word();
            h.release(patched).expect("rel patched");
            h.release(empty).expect("rel empty");
            assert_eq!(h.live_objects(), 0);
            black_box(raw)
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

fn r4_replay_log_codec_linear_pmu() -> TestRes {
    let rep = check_scaling(
        "r4_replay_log_v3_codec_linear",
        REPLAY_BASE_N,
        3,
        |n| {
            let mut log = ReplayLog::new();
            for i in 0..n as u64 {
                log.push(ReplayEvent::ClockNow(ClockReading {
                    wall_ns: 1_700_000_000_000 + i * 13,
                    monotonic_ns: 1_000_000 + i * 13,
                }));
            }
            log
        },
        |log| {
            let enc = black_box(log).encode_v3();
            let dec = ReplayLog::decode(&enc).expect("decode");
            black_box(dec.len())
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

fn r4_memo_lookup_zero_alloc_and_concurrent_eviction_pmu() -> TestRes {
    let rep = check_scaling(
        "r4_memo_arena_hit_lookup_zero_alloc",
        MEMO_BASE_N,
        3,
        |n| {
            let heap = RtHeap::new();
            let mut arena = MemoArena::new();
            let mut keys = Vec::with_capacity(n);
            for i in 0..n as u64 {
                let mut bytes = [0u8; 32];
                bytes[..8].copy_from_slice(&i.to_le_bytes());
                let addr = FactAddr::from_bytes(bytes);
                let val = OwnedWord::int(i as i64 * 5);
                arena.insert(&heap, addr, val, 1).expect("insert");
                keys.push(addr);
            }
            (heap, arena, keys)
        },
        |(heap, arena, keys)| {
            let mut acc = 0i64;
            for &k in keys.iter() {
                if let Ok(Some(hit)) = arena.get_ref(heap, black_box(k)) {
                    acc = acc.wrapping_add(hit.0.as_word().as_int().unwrap_or(0));
                }
            }
            black_box(acc)
        },
    )?;
    assert_linear(&rep, BytesExpectation::ExpectZero)?;

    // ConcurrentMemoArena insertion + CryptoWipeOnDrop teardown leak-freedom.
    let mut heap = RtHeap::new();
    let mut conc =
        ConcurrentMemoArena::with_config(MemoLimits::unbounded(), ArenaPolicy::CryptoWipeOnDrop);
    for i in 0..64u64 {
        let mut bytes = [0u8; 32];
        bytes[..8].copy_from_slice(&i.to_le_bytes());
        let addr = FactAddr::from_bytes(bytes);
        let s = heap
            .alloc_rope_str_owned(&format!("memo_val_{i}"))
            .expect("str");
        let pw = PromotedWord::promote(&mut heap, s).expect("promote");
        let _ = conc.insert(addr, pw, addr, 1).expect("insert");
    }
    conc.release_all(&mut heap).expect("release_all");
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

fn r4_wavefront_tiling_and_bounds_pmu() -> TestRes {
    let fixed_b: [i64; 16] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];
    let rep = check_scaling(
        "r4_wavefront_omin_strip_linear",
        WF_BASE_N,
        3,
        |n| (0..n as i64).map(|i| (i % 16) + 1).collect::<Vec<_>>(),
        |a| {
            black_box(edit_distance_serial_omin_i64(
                black_box(a),
                black_box(&fixed_b),
            ))
        },
    )?;
    assert_linear(&rep, BytesExpectation::ExpectZero)?;

    // WavefrontError::from(FrameRingReleaseError) & SkewSchedule2D bounds coverage.
    let mut h1 = RtHeap::new();
    let mut h2 = RtHeap::new();
    let mut ring = FrameRing::new(FrameRetention::FixedRing(2), 1).expect("ring");
    let f1 = [h1
        .alloc_rope_str_owned("frame0_heap_allocated_long_string_payload")
        .expect("s1")];
    ring.push_frame(&mut h1, &f1).expect("push");
    for w in f1 {
        h1.release(w).expect("rel s1");
    }
    let rel_err = ring.release_into(&mut h2).unwrap_err();
    let (ring_back, _) = rel_err.into_parts();
    ring_back.release_into(&mut h1).expect("rel h1");

    let mut ring2 = FrameRing::new(FrameRetention::FixedRing(2), 1).expect("ring2");
    let f2 = [h1
        .alloc_rope_str_owned("frame1_heap_allocated_long_string_payload")
        .expect("s2")];
    ring2.push_frame(&mut h1, &f2).expect("push2");
    for w in f2 {
        h1.release(w).expect("rel s2");
    }
    let rel_err2 = ring2.release_into(&mut h2).unwrap_err();
    let (ring2_back, inner_err) = rel_err2.into_parts();
    ring2_back.release_into(&mut h1).expect("rel2 h1");
    let synthetic_rel_err = zed_rt::frame_ring::FrameRingReleaseError {
        ring: Box::new(FrameRing::new(FrameRetention::FixedRing(1), 1).expect("empty")),
        error: inner_err,
    };
    let wf_err: WavefrontError = synthetic_rel_err.into();
    assert!(matches!(wf_err, WavefrontError::FrameRing(_)));
    assert_eq!(h1.live_objects(), 0);
    assert_eq!(h2.live_objects(), 0);

    let sched = SkewSchedule2D {
        a: 2,
        b: 3,
        min_wave_step: 2,
        tile_rows: 4,
        tile_cols: 4,
    };
    assert_eq!(sched.wave_of(2, 3), 13);
    assert_eq!(sched.checked_total_waves(0, 5).expect("empty r"), 0);
    assert_eq!(sched.checked_total_waves(5, 0).expect("empty c"), 0);
    assert_eq!(sched.checked_total_waves(4, 4).expect("4x4"), 16);
    let huge = SkewSchedule2D {
        a: i64::MAX,
        b: i64::MAX,
        min_wave_step: 1,
        tile_rows: 1,
        tile_cols: 1,
    };
    assert!(matches!(
        huge.checked_total_waves(3, 3),
        Err(WavefrontError::InvalidGridDims { rows: 3, cols: 3 })
    ));
    Ok(())
}

fn r4_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "r4_neg_quadratic_exceeds_cap",
        QUAD_BASE_N,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        quad.is_err(),
        "check_scaling must fail closed on quadratic workload"
    );

    let alloc_neg = check_scaling(
        "r4_neg_alloc_under_expect_zero",
        256,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        alloc_neg
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "ExpectZero must reject heap-allocating workload"
    );

    let zero_neg = check_scaling(
        "r4_neg_zero_alloc_under_must_allocate",
        256,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| black_box(xs.iter().copied().sum::<u64>()),
    )?;
    assert!(
        zero_neg
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "MustAllocate must reject zero-alloc workload"
    );
    Ok(())
}

#[test]
fn audit_rt_slice_r4_dbsp_patch_replay_memo_wavefront_pmu() {
    r4_dbsp_zset_incremental_delta_pmu().expect("dbsp/zset pmu");
    r4_patch_pmap_bulk_linear_pmu().expect("patch_pmap pmu");
    r4_replay_log_codec_linear_pmu().expect("replay_log pmu");
    r4_memo_lookup_zero_alloc_and_concurrent_eviction_pmu().expect("memo pmu");
    r4_wavefront_tiling_and_bounds_pmu().expect("wavefront pmu");
    r4_negative_controls_fail_closed().expect("negative controls");
}
