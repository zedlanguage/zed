//! Hardware-PMU `1x -> 8x` scaling benchmarks for [`zed_rt::ffi_handle`]
//! (`R7-03a/foreign-call`):
//! 1. `O(N)` linear register + `mustConsume` consume + scope audit (`256 -> 2,048` handles,
//!    `BytesExpectation::MustAllocate`, `<= 9.0x` preferred).
//! 2. `O(V + E)` zero-allocation Step-2 DAG-postorder `stop_release_into` on a registry
//!    constructed via `FfiHandleRegistry::new()` with mixed `keeps` + `HeldBuffer` nodes
//!    (`256 -> 2,048` handles via `check_scaling_fresh`, `BytesExpectation::ExpectZero`
//!    `0 -> 0 B`, `<= 9.0x` preferred).
//! 3. `O(N)` linear multi-holder `HeldBuffer` + `drop_held_for_holder` intrusive-list scaling
//!    (`128 -> 1,024` distinct holders x 2 held buffers each, `BytesExpectation::MustAllocate`,
//!    `<= 9.0x` preferred).
//! 4. `O(1)` steady-state zero-allocation generational handle liveness/state queries
//!    (`1,024 -> 8,192` live handles, fixed query count, `BytesExpectation::ExpectZero`
//!    `0 -> 0 B`, `<= 1.5x`).
//! 5. Quadratic `O(n^2)` and allocating `ExpectZero` negative controls.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_rt::ResourceConsumeContract;
use zed_rt::ffi_handle::{
    ConsumeMode, FfiHandleRegistry, FinalizerReturnMapping, HandleConsumePolicy, HandleId,
    HandleKind, HandleSpec, StopReleaseReport,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> BenchRes {
    eprintln!(
        "[r7_ffi_handle_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {PREFERRED_RATIO:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

struct LifecycleFixture {
    n: usize,
    contract: ResourceConsumeContract,
    mapping: FinalizerReturnMapping,
}

fn build_lifecycle_fixture(n: usize) -> LifecycleFixture {
    let contract = ResourceConsumeContract::new(
        "Handle",
        vec!["close".to_owned()],
        "call close(h)",
        Some("abort_close".to_owned()),
    )
    .unwrap_or_else(|_| ResourceConsumeContract {
        type_name: "Handle".to_owned(),
        consumers: vec!["close".to_owned()],
        else_msg: "call close(h)".to_owned(),
        on_abort: None,
    });
    LifecycleFixture {
        n,
        contract,
        mapping: FinalizerReturnMapping::zero_is_ok_close_failed(),
    }
}

fn build_layered_dag(n: usize) -> (FfiHandleRegistry, StopReleaseReport) {
    // Built via `FfiHandleRegistry::new()` (NOT `with_capacity`) with mixed `keeps` +
    // `HeldBuffer` children to prove `reserve_stop_scratch` pre-reserves `free_slots` (P0-2).
    let mut reg = FfiHandleRegistry::new();
    let mut ids = Vec::with_capacity(n);
    for i in 0..n {
        let is_held = i >= 4 && i % 4 == 3;
        let (kind, keeps) = if is_held {
            (
                HandleKind::HeldBuffer {
                    raw_addr: ((i as u64) + 1) * 4096,
                    byte_len: 4096,
                    align: 4096,
                    holder: ids[i - 1],
                },
                Vec::new(),
            )
        } else {
            let parent = if i == 0 { Vec::new() } else { vec![ids[i / 2]] };
            (
                HandleKind::OpaquePtr {
                    raw_addr: ((i as u64) + 1) * 16,
                    type_tag: "Node".to_owned(),
                    required_align: 16,
                },
                parent,
            )
        };
        if let Ok(id) = reg.register(HandleSpec {
            kind,
            policy: HandleConsumePolicy::AutoRelease {
                release_fn: "close_node".to_owned(),
            },
            keeps,
            not_passed_during_stop: false,
        }) {
            ids.push(id);
        }
    }
    let report = StopReleaseReport::with_capacity(n);
    (reg, report)
}

struct LookupFixture {
    reg: FfiHandleRegistry,
    queries: Vec<HandleId>,
}

fn build_lookup_fixture(n: usize) -> LookupFixture {
    let mut reg = FfiHandleRegistry::with_capacity(n);
    let mut ids = Vec::with_capacity(n);
    for i in 0..n {
        if let Ok(id) = reg.register(HandleSpec {
            kind: HandleKind::IntegerFd {
                raw_fd: i as i64,
                min_valid: 0,
            },
            policy: HandleConsumePolicy::AutoRelease {
                release_fn: "close".to_owned(),
            },
            keeps: Vec::new(),
            not_passed_during_stop: false,
        }) {
            ids.push(id);
        }
    }
    let mask = ids.len() - 1;
    let mut queries = Vec::with_capacity(4_096);
    for step in 0..4_096usize {
        queries.push(ids[(step * 17) & mask]);
    }
    LookupFixture { reg, queries }
}

#[test]
fn r7_ffi_handle_hardware_pmu_scaling_suite() -> BenchRes {
    // 1. O(N) linear register + `mustConsume` consume + audit (`256 -> 2,048`, `MustAllocate`).
    let lifecycle_rep = check_scaling(
        "r7_ffi_handle_lifecycle_256_to_2048",
        256,
        3,
        build_lifecycle_fixture,
        |fx| {
            let mut reg = FfiHandleRegistry::new();
            let mut ids = Vec::with_capacity(fx.n);
            for i in 0..fx.n {
                if let Ok(id) = reg.register(HandleSpec {
                    kind: HandleKind::IntegerFd {
                        raw_fd: i as i64,
                        min_valid: 0,
                    },
                    policy: HandleConsumePolicy::MustConsume {
                        contract: fx.contract.clone(),
                    },
                    keeps: Vec::new(),
                    not_passed_during_stop: false,
                }) {
                    ids.push(id);
                }
            }
            let mut consumed = 0usize;
            for id in ids {
                if reg
                    .consume_with_finalizer(
                        id,
                        "close",
                        ConsumeMode::Unconditional,
                        &fx.mapping,
                        None,
                        |_| 0,
                    )
                    .is_ok()
                {
                    consumed += 1;
                }
            }
            let ok = reg.audit_scope_exit().is_ok();
            black_box((consumed, ok, reg))
        },
    )?;
    assert_linear(&lifecycle_rep, BytesExpectation::MustAllocate)?;

    // 2. O(V + E) ZERO-ALLOC Step-2 DAG-postorder `stop_release_into` (`256 -> 2,048`, `ExpectZero`).
    let stop_rep = check_scaling_fresh(
        "r7_ffi_handle_stop_postorder_zero_alloc_256_to_2048",
        256,
        3,
        build_layered_dag,
        |(mut reg, mut report)| {
            let res = reg.stop_release_into(&mut report, None, |_, _, _| 0);
            assert!(res.is_ok());
            assert_eq!(reg.live_count(), 0);
            black_box((reg, report))
        },
    )?;
    assert_linear(&stop_rep, BytesExpectation::ExpectZero)?;
    assert_eq!(stop_rep.bytes_small, 0);
    assert_eq!(stop_rep.bytes_large, 0);

    // 3. O(N) linear multi-holder `HeldBuffer` + `drop_held_for_holder` (`128 -> 1,024` holders, `MustAllocate`).
    let held_rep = check_scaling(
        "r7_ffi_handle_held_drops_128_to_1024",
        128,
        3,
        |n| (n, FinalizerReturnMapping::zero_is_ok_close_failed()),
        |(n, mapping)| {
            let mut reg = FfiHandleRegistry::new();
            let mut holders = Vec::with_capacity(*n);
            for i in 0..*n {
                if let Ok(ring) = reg.register(HandleSpec {
                    kind: HandleKind::OpaquePtr {
                        raw_addr: ((i as u64) + 1) * 64,
                        type_tag: "Ring".to_owned(),
                        required_align: 16,
                    },
                    policy: HandleConsumePolicy::AutoRelease {
                        release_fn: "ringExit".to_owned(),
                    },
                    keeps: Vec::new(),
                    not_passed_during_stop: false,
                }) {
                    for p in 0..2u64 {
                        let _ = reg.register(HandleSpec {
                            kind: HandleKind::HeldBuffer {
                                raw_addr: ((i as u64) * 2 + p + 1) * 4096,
                                byte_len: 4096,
                                align: 4096,
                                holder: ring,
                            },
                            policy: HandleConsumePolicy::AutoRelease {
                                release_fn: "freePage".to_owned(),
                            },
                            keeps: Vec::new(),
                            not_passed_during_stop: false,
                        });
                    }
                    holders.push(ring);
                }
            }
            let mut total_dropped = 0usize;
            for ring in holders {
                if let Ok(dropped) = reg.drop_held_for_holder(ring, None) {
                    total_dropped += dropped;
                }
                let _ = reg.consume_with_finalizer(
                    ring,
                    "ringExit",
                    ConsumeMode::Unconditional,
                    mapping,
                    None,
                    |_| 0,
                );
            }
            let ok = reg.audit_scope_exit().is_ok();
            black_box((total_dropped, ok, reg))
        },
    )?;
    assert_linear(&held_rep, BytesExpectation::MustAllocate)?;

    // 4. O(1) steady-state zero-alloc generational lookup (`1,024 -> 8,192`, `ExpectZero`, <= 1.5x).
    let lookup_rep = check_scaling(
        "r7_ffi_handle_lookup_o1_zero_alloc",
        1_024,
        3,
        build_lookup_fixture,
        |fx| {
            let mut acc = 0usize;
            for &id in &fx.queries {
                if fx.reg.is_live(id) {
                    acc += fx.reg.active_dependents(id).unwrap_or(0) + 1;
                }
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[r7_ffi_handle_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={}->{} B",
        lookup_rep.name,
        lookup_rep.metric,
        lookup_rep.work_ratio,
        lookup_rep.work_small,
        lookup_rep.work_large,
        lookup_rep.bytes_small,
        lookup_rep.bytes_large,
    );
    lookup_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        lookup_rep.work_ratio <= 1.5,
        "O(1) lookup work_ratio {:.2}x exceeded 1.5x",
        lookup_rep.work_ratio
    );

    // 4. Negative controls: quadratic O(n^2) work and allocating `ExpectZero`.
    let neg_quad = check_scaling(
        "r7_ffi_handle_neg_ctrl_quadratic",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i.wrapping_mul(j) ^ 0x55AA);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {neg_quad:?}"
    );
    let neg_alloc = check_scaling(
        "r7_ffi_handle_neg_ctrl_alloc_in_zero",
        128,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
