//! Hardware-PMU `1x -> 8x` scaling benchmark for cascading untracked-dependent
//! handle loss (`256 -> 2,048` handles, `<= 9.0x` work & bytes, plus negative
//! controls).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_rt::ffi_handle::{
    FfiHandleRegistry, HandleConsumePolicy, HandleKind, HandleSpec, HandleState,
};
use zed_rt::ffi_isolate::HandleLossTracker;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

/// Builds `n` handles organized into `n / 4` independent 4-node dependency chains
/// (`root <- mid1 <- mid2 <- held_buf`) where ONLY `root` is tracked and all
/// 3 downstream dependents (`keeps` + `HeldBuffer`) are untracked.
fn build_untracked_cascade_fixture(n: usize) -> (FfiHandleRegistry, HandleLossTracker, usize) {
    let mut reg = FfiHandleRegistry::with_capacity(n);
    let mut tracker = HandleLossTracker::new();
    let groups = n / 4;
    let mut total = 0usize;
    for g in 0..groups {
        let base_addr = ((g as u64) + 1) * 4096;
        let Ok(root) = reg.register(HandleSpec {
            kind: HandleKind::OpaquePtr {
                raw_addr: base_addr,
                type_tag: "Root".to_owned(),
                required_align: 8,
            },
            policy: HandleConsumePolicy::AutoRelease {
                release_fn: "close_root".to_owned(),
            },
            keeps: Vec::new(),
            not_passed_during_stop: false,
        }) else {
            continue;
        };
        tracker.track(root);
        total += 1;
        let mut prev = root;
        for step in 1..=2u64 {
            if let Ok(child) = reg.register(HandleSpec {
                kind: HandleKind::OpaquePtr {
                    raw_addr: base_addr + step * 32,
                    type_tag: "Dep".to_owned(),
                    required_align: 8,
                },
                policy: HandleConsumePolicy::AutoRelease {
                    release_fn: "close_dep".to_owned(),
                },
                keeps: vec![prev],
                not_passed_during_stop: false,
            }) {
                prev = child;
                total += 1;
            }
        }
        if reg
            .register(HandleSpec {
                kind: HandleKind::HeldBuffer {
                    raw_addr: base_addr + 128,
                    byte_len: 4096,
                    align: 4096,
                    holder: prev,
                },
                policy: HandleConsumePolicy::AutoRelease {
                    release_fn: "unmap".to_owned(),
                },
                keeps: Vec::new(),
                not_passed_during_stop: false,
            })
            .is_ok()
        {
            total += 1;
        }
    }
    (reg, tracker, total)
}

#[test]
fn handle_loss_untracked_cascade_scales_linearly_256_to_2048() -> BenchRes {
    let rep = check_scaling_fresh(
        "a10_handle_loss_untracked_cascade_256_to_2048",
        256,
        3,
        build_untracked_cascade_fixture,
        |(mut reg, mut tracker, expected)| {
            let marked = tracker.mark_all_lost(&mut reg, None);
            assert_eq!(marked.as_ref().ok(), Some(&expected));
            assert_eq!(reg.live_count(), 0);
            black_box((reg, tracker, marked))
        },
    )?;
    eprintln!(
        "[r7_a10_handle_loss_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "cascade work {:.2}x > {PREFERRED_RATIO:.2}x",
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "cascade bytes {:.2}x > {PREFERRED_RATIO:.2}x",
            br
        );
    }

    // Spot-check that all cascaded handles really reached `Lost`.
    let (mut reg, mut tracker, expected) = build_untracked_cascade_fixture(16);
    assert_eq!(tracker.mark_all_lost(&mut reg, None)?, expected);
    assert_eq!(reg.live_count(), 0);
    assert_ne!(
        reg.state(zed_rt::ffi_handle::HandleId::new(0, 1)),
        Some(HandleState::Live)
    );
    Ok(())
}

#[test]
fn handle_loss_cascade_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "a10_handle_loss_neg_ctrl_quadratic",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i ^ j.wrapping_mul(17));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {quad:?}"
    );
    let alloc = check_scaling(
        "a10_handle_loss_neg_ctrl_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
