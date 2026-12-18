//! Core-0 hardware-PMU scaling, before/after fast-path verification, soundness,
//! and fail-closed negative-control suite for `zed-rt` FFI arena/handle,
//! resource table, reactive memo/retained ports, and RPC wire framing.

#![forbid(unsafe_code)]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "PMU integration tests"
)]

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_rt::RtContext;
use zed_rt::abi_rpc_split::{RT_RPC_KIND_REQUEST, rt_decode_rpc_frame, rt_encode_rpc_frame};
use zed_rt::ffi_arena::{ArenaKind, ArenaNode};
use zed_rt::ffi_handle::{
    ConsumeMode, FailureAtom, FfiHandleRegistry, FinalizerReturnMapping, HandleConsumePolicy,
    HandleKind, HandleSpec, HandleState,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear_pmu(
    tag: &str,
    rep: &zed_benchkit::ScalingReport,
    bytes: BytesExpectation,
    max_ratio: f64,
) -> TestRes {
    eprintln!(
        "[rt_ffi_pmu] {tag}: {} ({:?}) work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.work_ratio <= max_ratio,
        "{} {:.2}x > {:.2}x",
        rep.name,
        rep.work_ratio,
        max_ratio
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.5 })?;
    rep.assert_bytes(bytes)?;
    Ok(())
}

fn make_opaque_spec(raw_addr: u64, keeps: Vec<zed_rt::ffi_handle::HandleId>) -> HandleSpec {
    HandleSpec {
        kind: HandleKind::OpaquePtr {
            raw_addr,
            type_tag: "ctx".to_owned(),
            required_align: 8,
        },
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: "free_ctx".to_owned(),
        },
        keeps,
        not_passed_during_stop: false,
    }
}

#[test]
fn soundness_and_leak_freedom_ffi_resource_rpc() -> TestRes {
    // 1. Resource table acquire, lookup, on_error, close, release -> 0 live, 0 open
    let mut ctx = RtContext::new(256);
    let res = ctx.acquire_resource_with_finalizer(1, 42, None, false, |_| {})?;
    assert!(!ctx.heap.resource_is_closed_owned(&res));
    assert!(!ctx.heap.resource_on_error_owned(&res, 7)?);
    assert!(ctx.heap.resource_close_owned(&res)?);
    assert!(!ctx.heap.resource_close_owned(&res)?);
    assert!(ctx.heap.resource_is_closed_owned(&res));
    ctx.heap.release(res)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert!(ctx.resource_stats().is_conserved());

    // 2. FFI Handle registry register (empty & non-empty keeps), query, consume -> 0 live
    let mut reg = FfiHandleRegistry::with_capacity(16);
    let h0 = reg.register(make_opaque_spec(0x1000, Vec::new()))?;
    let h1 = reg.register(make_opaque_spec(0x2000, vec![h0]))?;
    assert_eq!(reg.state(h1), Some(HandleState::Live));
    let fm = FinalizerReturnMapping::ZeroIsOk {
        nonzero_atom: FailureAtom::IoError,
        overrides: Vec::new(),
    };
    let _ = reg.consume_with_finalizer(
        h1,
        "free_ctx",
        ConsumeMode::Unconditional,
        &fm,
        Some(&mut ctx.heap),
        |_| 0,
    )?;
    let _ = reg.consume_with_finalizer(
        h0,
        "free_ctx",
        ConsumeMode::Unconditional,
        &fm,
        Some(&mut ctx.heap),
        |_| 0,
    )?;
    assert_eq!(reg.live_count(), 0);

    // 3. FFI ArenaNode round-trip
    let node = ArenaNode {
        kind: ArenaKind::Int,
        flags: 0,
        aux: 0,
        meta: 7,
        data_a: 0x1234_5678_9ABC_DEF0,
        data_b: 0,
    };
    let mut buf = Vec::with_capacity(24);
    node.write_le(&mut buf);
    assert_eq!(ArenaNode::read_le(&buf)?, node);

    // 4. RPC v2 frame encode/decode round-trip
    let digest = [0xABu8; 32];
    let frame = rt_encode_rpc_frame(RT_RPC_KIND_REQUEST, 1, &digest, "svc.ping", b"hello")?;
    let dec = rt_decode_rpc_frame(&frame, 1024)?;
    assert_eq!(dec.nonce, 1);
    assert_eq!(dec.route_id, "svc.ping");
    assert_eq!(dec.payload, b"hello");
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn pmu_ffi_resource_rpc_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    // 1. Resource table acquire + is_closed + on_error + close + release
    let rep_res = check_scaling(
        "rt_resource_table_lifecycle",
        64,
        3,
        |n| {
            let mut ctx = RtContext::new(256);
            let w = ctx
                .acquire_resource_with_finalizer(1, 0, None, false, |_| {})
                .expect("warm");
            ctx.heap.release(w).expect("rel");
            (RefCell::new(ctx), n)
        },
        |(ctx_cell, n)| {
            let mut ctx = ctx_cell.borrow_mut();
            let mut closed_cnt = 0usize;
            for i in 0..*n {
                let r = ctx
                    .acquire_resource_with_finalizer(1, i as u64, None, false, |_| {})
                    .expect("alloc");
                let is_c = ctx.heap.resource_is_closed_owned(&r);
                let _ = ctx.heap.resource_on_error_owned(&r, 3).expect("err");
                if !is_c && ctx.heap.resource_close_owned(&r).expect("close") {
                    closed_cnt += 1;
                }
                ctx.heap.release(r).expect("rel");
            }
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(closed_cnt)
        },
    )?;
    assert_linear_pmu(
        "resource_lifecycle",
        &rep_res,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
    )?;

    // 2. RPC v2 wire frame encode + decode + BLAKE3 integrity verification
    let digest = [0x5Au8; 32];
    let payload = [0x33u8; 64];
    let rep_rpc = check_scaling(
        "rt_rpc_frame_encode_decode",
        64,
        3,
        |n| n,
        |&iters| {
            let mut acc = 0usize;
            for i in 1..=iters {
                let raw = rt_encode_rpc_frame(
                    RT_RPC_KIND_REQUEST,
                    i as u64,
                    &digest,
                    "svc.compute",
                    black_box(&payload),
                )
                .expect("enc");
                let dec = rt_decode_rpc_frame(&raw, 4096).expect("dec");
                acc = acc.wrapping_add(dec.payload.len());
            }
            black_box(acc)
        },
    )?;
    assert_linear_pmu(
        "rpc_encode_decode",
        &rep_rpc,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
    )?;

    // 3. FFI ArenaNode write_le + read_le burst (0 B heap with pre-allocated buffer)
    let sample_node = ArenaNode {
        kind: ArenaKind::Int,
        flags: 0,
        aux: 0,
        meta: 11,
        data_a: 0xDEAD_BEEF_CAFE_BABE,
        data_b: 0,
    };
    let rep_arena = check_scaling(
        "rt_ffi_arena_node_write_read",
        64,
        3,
        |n| (RefCell::new(Vec::<u8>::with_capacity(n * 24)), n),
        |(buf_cell, n)| {
            let mut buf = buf_cell.borrow_mut();
            buf.clear();
            for _ in 0..*n {
                black_box(sample_node).write_le(&mut buf);
            }
            let mut sum = 0u64;
            for chunk in buf.as_chunks::<24>().0 {
                let dec = ArenaNode::read_le(chunk).expect("node");
                sum = sum.wrapping_add(dec.data_a);
            }
            black_box(sum)
        },
    )?;
    assert_linear_pmu(
        "arena_node_codec",
        &rep_arena,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
    )?;

    // 4. FFI HandleRegistry register + is_live + consume_with_finalizer burst
    let rep_handle = check_scaling(
        "rt_ffi_handle_register_consume",
        64,
        3,
        |n| (RefCell::new(FfiHandleRegistry::with_capacity(n)), n),
        |(reg_cell, n)| {
            let mut reg = reg_cell.borrow_mut();
            let mut live_hits = 0usize;
            for i in 0..*n {
                let addr = 0x1000 + (i as u64) * 8;
                let id = reg
                    .register(make_opaque_spec(addr, Vec::new()))
                    .expect("reg");
                if reg.is_live(id) {
                    live_hits += 1;
                }
                let fm = FinalizerReturnMapping::ZeroIsOk {
                    nonzero_atom: FailureAtom::IoError,
                    overrides: Vec::new(),
                };
                let _ = reg
                    .consume_with_finalizer(
                        id,
                        "free_ctx",
                        ConsumeMode::Unconditional,
                        &fm,
                        None,
                        |_| 0,
                    )
                    .expect("consume");
            }
            assert_eq!(reg.live_count(), 0);
            black_box(live_hits)
        },
    )?;
    assert_linear_pmu(
        "ffi_handle_reg",
        &rep_handle,
        BytesExpectation::MustAllocate,
        10.5,
    )?;

    // 5. Fail-closed negative controls: WorkLimitExceeded, UnexpectedAllocation, UnexpectedZeroBytes
    let nq = check_scaling(
        "rt_ffi_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut a = 0u64;
            for i in 0..n {
                for j in 0..n {
                    a = a.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(a)
        },
    );
    assert!(matches!(nq, Err(BenchError::WorkLimitExceeded { .. })));

    let na = check_scaling(
        "rt_ffi_neg_alloc",
        64,
        3,
        |n| n,
        |&n| black_box((0..n as u64).map(black_box).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        na.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let nz = check_scaling(
        "rt_ffi_neg_zero",
        64,
        3,
        |n| n,
        |&n| black_box((0..n).fold(0usize, |a, i| a.wrapping_add(black_box(i)))),
    )?;
    assert!(matches!(
        nz.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));

    Ok(())
}
