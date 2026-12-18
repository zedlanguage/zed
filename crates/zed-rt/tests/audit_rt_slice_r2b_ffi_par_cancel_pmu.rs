//! Soundness, coverage-closure, and Core-0 Hardware-PMU `1x -> 8x` scaling suite
//! for `crates/zed-rt/src/` Slice R2B (FFI Arena/Handle/Isolate, CancelGroup,
//! ParFold/ParScan, FrameRing, Heartbeat, DAG Exec, and Join).

#![forbid(unsafe_code)]

use std::error::Error;
use std::panic::{AssertUnwindSafe, catch_unwind};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_rt::cancel_group::CancelGroup;
use zed_rt::ffi_arena::{FfiArenaLimits, HeldTensorRegistry, decode_dag_arena, encode_dag_arena};
use zed_rt::ffi_handle::{
    FfiHandleError, FfiHandleRegistry, HandleConsumePolicy, HandleId, HandleKind, HandleSpec,
};
use zed_rt::frame_ring::{FrameBank, FrameRetention, FrameRing};
use zed_rt::join::{Join3Kind, SameKeyCombine, join3_owned, policy_for_kind};
use zed_rt::par_fold::{
    ScanKind, par_fold_canonical_tree, par_scan_canonical, try_par_scan_canonical,
};
use zed_rt::{HeartbeatConfig, HeartbeatScheduler, OwnedWord, PamTree, RtHeap, SizeOnly, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const BENCH_RUNS: usize = 5;
const HARD_CAP_RATIO: f64 = 10.5;

fn fd_spec(raw_fd: i64, keeps: Vec<HandleId>) -> HandleSpec {
    HandleSpec {
        kind: HandleKind::IntegerFd {
            raw_fd,
            min_valid: 0,
        },
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: "close_fd".to_owned(),
        },
        keeps,
        not_passed_during_stop: false,
    }
}

fn held_spec(holder: HandleId, keeps: Vec<HandleId>) -> HandleSpec {
    HandleSpec {
        kind: HandleKind::HeldBuffer {
            holder,
            raw_addr: 0x1000,
            byte_len: 64,
            align: 8,
        },
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: "drop_buf".to_owned(),
        },
        keeps,
        not_passed_during_stop: false,
    }
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[audit_rt_slice_r2b_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn assert_linear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    min_work: f64,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    log_report(rep);
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear {
        min_ratio: min_work,
    })?;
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
fn slice_r2b_frame_ring_release_errors_and_retention_edges() -> TestRes {
    let mut h1 = RtHeap::new();
    let mut h2 = RtHeap::new();
    let w = h1.alloc_bytes_owned(b"frame-ring-heap-payload-0123456789")?;

    let mut ring = FrameRing::new(FrameRetention::FixedRing(1), 1)?;
    let w0 = [h1.alloc_bytes_owned(b"frame-ring-evicted-prev-0123456789")?];
    ring.push_frame(&mut h1, &w0)?;
    for x in w0 {
        h1.release(x)?;
    }
    let ws = [w];
    ring.push_frame(&mut h1, &ws)?;
    for x in ws {
        h1.release(x)?;
    }
    let rel_err = ring
        .release_into(&mut h2)
        .expect_err("wrong heap must return FrameRingReleaseError");
    assert!(!rel_err.to_string().is_empty());
    assert!(rel_err.source().is_some());
    let (ring_back, _inner) = rel_err.into_parts();
    ring_back.release_into(&mut h1)?;

    let mut ring2 = FrameRing::new(FrameRetention::FixedRing(2), 1)?;
    let s1 = h1.alloc_bytes_owned(b"frame-ring-sentinel-heap-0123456789")?;
    let s2 = [h1.alloc_bytes_owned(b"frame-ring-sentinel-two-0123456789")?];
    let s1s = [s1];
    ring2.push_sentinel(&mut h1, &s1s)?;
    for x in s1s {
        h1.release(x)?;
    }
    assert!(ring2.push_sentinel(&mut h2, &s2).is_err());
    for x in s2 {
        h1.release(x)?;
    }
    ring2.release_into(&mut h1)?;

    let mut bank = FrameBank::new(&[FrameRetention::InPlaceZero, FrameRetention::FixedRing(2)])?;
    let b1 = h1.alloc_bytes_owned(b"frame-bank-heap-payload-0123456789")?;
    let b2 = [
        OwnedWord::from_scalar(Word::int(8))?,
        h1.alloc_bytes_owned(b"frame-bank-heap-two-0123456789")?,
    ];
    let b1s = [OwnedWord::from_scalar(Word::int(7))?, b1];
    bank.push_step(&mut h1, &b1s)?;
    for x in b1s {
        h1.release(x)?;
    }
    assert!(bank.push_step(&mut h2, &b2).is_err());
    for x in b2 {
        h1.release(x)?;
    }
    let bank_err = bank
        .release_into(&mut h2)
        .expect_err("wrong heap must return FrameBankReleaseError");
    assert!(!bank_err.to_string().is_empty());
    assert!(bank_err.source().is_some());
    let (bank_back, _inner_b) = bank_err.into_parts();
    bank_back.release_into(&mut h1)?;

    assert_eq!(h1.live_objects(), 0);
    assert_eq!(h2.live_objects(), 0);
    Ok(())
}

#[test]
fn slice_r2b_ffi_handle_cycle_and_arena_bytes_dlpack_edges() -> TestRes {
    let mut reg = FfiHandleRegistry::new();
    let dead = reg.register(fd_spec(12, Vec::new()))?;
    let _ = reg.stop_release_all(None, |_, _, _| 0)?;
    assert!(!reg.is_live(dead));

    let a = reg.register(fd_spec(20, Vec::new()))?;
    let b = reg.register(fd_spec(21, vec![a]))?;
    assert!(matches!(
        reg.register(held_spec(dead, Vec::new())),
        Err(FfiHandleError::InactiveDependency { .. })
    ));
    assert!(matches!(
        reg.register(held_spec(a, vec![b])),
        Err(FfiHandleError::DependencyCycle { .. })
    ));
    let hb = reg.register(held_spec(b, Vec::new()))?;
    assert!(matches!(
        reg.register(held_spec(hb, vec![b])),
        Err(FfiHandleError::DependencyCycle { .. })
    ));
    let _ = reg.stop_release_all(None, |_, _, _| 0)?;

    let mut heap = RtHeap::new();
    let bytes_w = heap.alloc_bytes_owned(b"arena-bytes-payload")?;
    let arena = encode_dag_arena(&heap, bytes_w.as_ref(&heap)?, &FfiArenaLimits::default())?;
    let decoded = decode_dag_arena(&mut heap, arena.as_bytes(), &FfiArenaLimits::default())?;
    heap.release(decoded)?;
    heap.release(bytes_w)?;
    assert_eq!(heap.live_objects(), 0);

    let dl = HeldTensorRegistry::new();
    assert_eq!(dl.slot_table_len(), 0);
    Ok(())
}

#[test]
fn slice_r2b_par_scan_panic_propagation_and_recovery() -> TestRes {
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1))?;
    let data: Vec<i64> = (0..8192).collect();
    for (kind, thresh) in [
        (ScanKind::Inclusive, 10_000i64),
        (ScanKind::Exclusive, 500_000),
    ] {
        let res = catch_unwind(AssertUnwindSafe(|| {
            try_par_scan_canonical::<_, _, (), _, _, _>(
                &sched,
                &data,
                kind,
                &|| 0i64,
                &|&x| Ok(x),
                &|a, b| {
                    assert!(!(a > thresh && b > thresh), "intentional up-sweep panic");
                    Ok(a + b)
                },
            )
        }));
        assert!(res.is_err());
    }
    let ok = par_scan_canonical(
        &sched,
        &[1i64, 2, 3, 4],
        ScanKind::Inclusive,
        &|| 0i64,
        &|&x| x,
        &|a, b| a + b,
    );
    assert_eq!(ok, vec![1, 3, 6, 10]);
    Ok(())
}

#[test]
fn slice_r2b_hardware_pmu_scaling_and_negative_controls() -> TestRes {
    let arena_rep = check_scaling_fresh(
        "ffi_arena_encode_decode",
        128,
        BENCH_RUNS,
        |n| {
            let mut heap = RtHeap::new();
            let elems: Vec<OwnedWord> = (0..n)
                .map(|i| OwnedWord::from_scalar(Word::int(i as i64)).expect("scalar"))
                .collect();
            let refs: Vec<&OwnedWord> = elems.iter().collect();
            let arr = heap.alloc_array_owned(&refs).expect("alloc");
            for e in elems {
                heap.release(e).expect("rel scalar");
            }
            (heap, arr)
        },
        |(mut heap, arr)| {
            let arena = encode_dag_arena(
                &heap,
                arr.as_ref(&heap).expect("ref"),
                &FfiArenaLimits::default(),
            )
            .expect("encode");
            let dec = decode_dag_arena(&mut heap, arena.as_bytes(), &FfiArenaLimits::default())
                .expect("decode");
            black_box(dec.as_ref(&heap).expect("dec ref"));
            heap.release(dec).expect("rel dec");
            heap.release(arr).expect("rel arr");
            assert_eq!(heap.live_objects(), 0);
        },
    )?;
    assert_linear(
        &arena_rep,
        BytesExpectation::MustAllocate,
        4.0,
        HARD_CAP_RATIO,
        HARD_CAP_RATIO,
    )?;

    let handle_rep = check_scaling_fresh(
        "ffi_handle_register_release",
        256,
        BENCH_RUNS,
        |n| n,
        |n| {
            let mut reg = FfiHandleRegistry::new();
            for i in 0..n as i64 {
                reg.register(fd_spec(i, Vec::new())).expect("reg");
            }
            let rpt = reg.stop_release_all(None, |_, _, _| 0).expect("rel");
            black_box(rpt.entries.len());
        },
    )?;
    assert_linear(
        &handle_rep,
        BytesExpectation::MustAllocate,
        4.0,
        PREFERRED_RATIO,
        HARD_CAP_RATIO,
    )?;

    let lookup_rep = check_scaling(
        "ffi_handle_o1_lookup",
        512,
        BENCH_RUNS,
        |n| {
            let mut reg = FfiHandleRegistry::new();
            let mut last = None;
            for i in 0..n as i64 {
                last = Some(reg.register(fd_spec(i, Vec::new())).expect("reg"));
            }
            (reg, last.expect("non-empty"))
        },
        |(reg, target)| {
            let mut hits = 0usize;
            for _ in 0..4096 {
                if reg.is_live(*target) {
                    hits += 1;
                }
            }
            black_box(hits);
        },
    )?;
    log_report(&lookup_rep);
    lookup_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    lookup_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    let cancel_rep = check_scaling_fresh(
        "cancel_group_spawn_cancel_drop",
        256,
        BENCH_RUNS,
        |n| n,
        |n| {
            let grp = CancelGroup::new(1);
            let root = grp.lane_token(0).expect("lane 0");
            let mut children = Vec::with_capacity(n);
            for _ in 0..n {
                children.push(root.child());
            }
            grp.cancel_all();
            let mut cancelled = 0usize;
            for c in &children {
                if c.is_cancelled() {
                    cancelled += 1;
                }
            }
            black_box(cancelled);
        },
    )?;
    assert_linear(
        &cancel_rep,
        BytesExpectation::MustAllocate,
        4.0,
        HARD_CAP_RATIO,
        HARD_CAP_RATIO,
    )?;

    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(1, 1))?;
    let fold_rep = check_scaling_fresh(
        "par_fold_canonical_linear",
        2048,
        BENCH_RUNS,
        |n| (0..n as i64).collect::<Vec<i64>>(),
        |data| {
            let sum =
                par_fold_canonical_tree(&sched, &data, 0i64, &|a: i64, b: i64| a.wrapping_add(b));
            black_box(sum);
        },
    )?;
    assert_linear(
        &fold_rep,
        BytesExpectation::ExpectZero,
        4.0,
        PREFERRED_RATIO,
        HARD_CAP_RATIO,
    )?;

    // 6. FrameRing steady-state scalar push + lookback (1x -> 8x linear, ExpectZero).
    let ring_rep = check_scaling_fresh(
        "frame_ring_scalar_steady_state",
        2048,
        BENCH_RUNS,
        |n| {
            let heap = RtHeap::new();
            let ring = FrameRing::new(FrameRetention::FixedRing(8), 2).expect("ring");
            (heap, ring, n)
        },
        |(mut heap, mut ring, n)| {
            let mut acc = 0i64;
            for i in 0..n as i64 {
                ring.push_scalars(&mut heap, &[Word::int(i), Word::int(i * 2)])
                    .expect("push");
                let w = ring.get_relative_slot(1, 1).expect("get");
                acc = acc.wrapping_add(w.as_int().unwrap_or(0));
            }
            black_box(acc);
        },
    )?;
    assert_linear(
        &ring_rep,
        BytesExpectation::ExpectZero,
        4.0,
        PREFERRED_RATIO,
        HARD_CAP_RATIO,
    )?;

    // 7. Join PAM 3-region inner join (1x -> 8x linear, MustAllocate).
    let join_rep = check_scaling_fresh(
        "join_pam_3reg_inner",
        256,
        BENCH_RUNS,
        |n| {
            let mut lhs: PamTree<i64, i64, SizeOnly> = PamTree::new();
            let mut rhs: PamTree<i64, i64, SizeOnly> = PamTree::new();
            for i in 0..n as i64 {
                lhs = lhs.insert(i, i * 3).expect("ins l");
                rhs = rhs.insert(i, i * 5).expect("ins r");
            }
            (lhs, rhs)
        },
        |(lhs, rhs)| {
            let policy = policy_for_kind(Join3Kind::Inner);
            let out = join3_owned(lhs, rhs, policy, SameKeyCombine::Custom, |_, l, r| l + r)
                .expect("join");
            black_box(out.len());
        },
    )?;
    assert_linear(
        &join_rep,
        BytesExpectation::MustAllocate,
        4.0,
        HARD_CAP_RATIO,
        HARD_CAP_RATIO,
    )?;

    // 8. Fail-closed negative controls proving every check can fail.
    let quad_res = check_scaling_fresh(
        "neg_control_quadratic",
        64,
        BENCH_RUNS,
        |n| n,
        |n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i).wrapping_mul(black_box(j)));
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(
        quad_res,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let hidden_alloc_rep = check_scaling_fresh(
        "neg_control_unexpected_alloc",
        64,
        BENCH_RUNS,
        |n| n,
        |n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(matches!(
        hidden_alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let zero_alloc_rep = check_scaling_fresh(
        "neg_control_missing_alloc",
        64,
        BENCH_RUNS,
        |n| n,
        |n| {
            let mut acc = 0usize;
            for i in 0..n {
                acc = acc.wrapping_add(i);
            }
            black_box(acc);
        },
    )?;
    assert!(
        zero_alloc_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );
    Ok(())
}
