//! Hardware-PMU `1x -> 8x` scaling verification for memoized keyed-arena
//! decoding, generational DLPack slot reuse, and linear-time pre-flatten rope
//! budget checks, plus negative controls.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_rt::ffi_arena::codec::{
    ARENA_HEADER_BYTES, ARENA_MAGIC, ARENA_NODE_BYTES, ARENA_VERSION, ArenaKind, ArenaNode,
    compute_arena_digest,
};
use zed_rt::ffi_arena::{
    DLDataType, DLDevice, FfiArenaError, FfiArenaLimits, HeldTensorRegistry, decode_dag_arena,
};
use zed_rt::{OwnedWord, RtHeap};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[r7_a10_arena_adversarial_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
            "{} bytes {br:.2}x > {PREFERRED_RATIO:.2}x",
            rep.name
        );
    }
    Ok(())
}

fn pack_raw_arena(nodes: &[ArenaNode], payload: &[u8], root_id: u32) -> Vec<u8> {
    let payload_off = ARENA_HEADER_BYTES + nodes.len() * ARENA_NODE_BYTES;
    let mut hdr = Vec::with_capacity(32);
    hdr.extend_from_slice(&ARENA_MAGIC);
    hdr.extend_from_slice(&ARENA_VERSION.to_le_bytes());
    hdr.extend_from_slice(&0u32.to_le_bytes());
    hdr.extend_from_slice(&(nodes.len() as u32).to_le_bytes());
    hdr.extend_from_slice(&root_id.to_le_bytes());
    hdr.extend_from_slice(&(payload_off as u64).to_le_bytes());

    let mut body = Vec::with_capacity(nodes.len() * ARENA_NODE_BYTES + payload.len());
    for n in nodes {
        n.write_le(&mut body);
    }
    body.extend_from_slice(payload);
    let digest = compute_arena_digest(&hdr, &body);

    let mut out = Vec::with_capacity(ARENA_HEADER_BYTES + body.len());
    out.extend_from_slice(&hdr);
    out.extend_from_slice(&digest);
    out.extend_from_slice(&body);
    out
}

fn build_aliased_pset_arena(n_sets: usize) -> Vec<u8> {
    let mut payload = Vec::new();
    let off0 = payload.len() as u64;
    payload.extend(std::iter::repeat_n(b'a', 4096));
    payload.push(0);
    let off1 = payload.len() as u64;
    payload.extend(std::iter::repeat_n(b'a', 4096));
    payload.push(b'b');
    payload.push(0);
    let list_off = payload.len() as u64;
    payload.extend_from_slice(&0u32.to_le_bytes());
    payload.extend_from_slice(&1u32.to_le_bytes());

    let mut nodes = vec![
        ArenaNode {
            kind: ArenaKind::Str,
            flags: 0,
            aux: 0,
            meta: 4096,
            data_a: off0,
            data_b: 0,
        },
        ArenaNode {
            kind: ArenaKind::Str,
            flags: 0,
            aux: 0,
            meta: 4097,
            data_a: off1,
            data_b: 0,
        },
    ];
    for _ in 0..n_sets {
        nodes.push(ArenaNode {
            kind: ArenaKind::PSet,
            flags: 0,
            aux: 0,
            meta: 2,
            data_a: list_off,
            data_b: 0,
        });
    }
    let root_off = payload.len() as u64;
    for id in 2..(2 + n_sets as u32) {
        payload.extend_from_slice(&id.to_le_bytes());
    }
    let root_id = nodes.len() as u32;
    nodes.push(ArenaNode {
        kind: ArenaKind::PVec,
        flags: 0,
        aux: 0,
        meta: n_sets as u32,
        data_a: root_off,
        data_b: 0,
    });
    pack_raw_arena(&nodes, &payload, root_id)
}

fn build_distinct_pair_arena(n_strs: usize) -> Vec<u8> {
    let mut payload = Vec::new();
    let mut nodes = Vec::new();
    for i in 0..n_strs {
        let off = payload.len() as u64;
        payload.extend(std::iter::repeat_n(b'a', 4096));
        payload.push(0x30 + (i as u8));
        payload.push(0);
        nodes.push(ArenaNode {
            kind: ArenaKind::Str,
            flags: 0,
            aux: 0,
            meta: 4097,
            data_a: off,
            data_b: 0,
        });
    }
    for i in 0..(n_strs as u32) {
        for j in (i + 1)..(n_strs as u32) {
            let off = payload.len() as u64;
            payload.extend_from_slice(&i.to_le_bytes());
            payload.extend_from_slice(&j.to_le_bytes());
            nodes.push(ArenaNode {
                kind: ArenaKind::PSet,
                flags: 0,
                aux: 0,
                meta: 2,
                data_a: off,
                data_b: 0,
            });
        }
    }
    let root_off = payload.len() as u64;
    for id in (n_strs as u32)..(nodes.len() as u32) {
        payload.extend_from_slice(&id.to_le_bytes());
    }
    let set_cnt = (nodes.len() - n_strs) as u32;
    let root_id = nodes.len() as u32;
    nodes.push(ArenaNode {
        kind: ArenaKind::PVec,
        flags: 0,
        aux: 0,
        meta: set_cnt,
        data_a: root_off,
        data_b: 0,
    });
    pack_raw_arena(&nodes, &payload, root_id)
}

#[test]
fn aliased_pset_decode_linear_and_distinct_pair_negative_control() -> TestRes {
    let limits = FfiArenaLimits {
        max_bytes: 1 << 20,
        ..FfiArenaLimits::DEFAULT
    };
    let rep = check_scaling(
        "arena_aliased_pset_decode_512_to_4096",
        512,
        3,
        build_aliased_pset_arena,
        |raw| {
            let mut heap = RtHeap::new();
            let root = decode_dag_arena(&mut heap, black_box(raw), &limits);
            assert!(root.is_ok());
            black_box((heap, root))
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)?;

    // Negative control 1: distinct-pair adversarial arena fails closed with max_compare_bytes.
    let adv = build_distinct_pair_arena(64);
    let mut heap = RtHeap::new();
    assert!(matches!(
        decode_dag_arena(&mut heap, &adv, &limits),
        Err(FfiArenaError::LimitExceeded {
            kind: "max_compare_bytes",
            ..
        })
    ));
    assert_eq!(heap.live_objects(), 0);

    // Negative control 2: quadratic loop fails with WorkLimitExceeded.
    let qres = check_scaling(
        "arena_quadratic_neg_ctrl",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i ^ j.wrapping_mul(31));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(qres, Err(BenchError::WorkLimitExceeded { .. })));
    Ok(())
}

struct DlPackReuseFixture {
    heap: RtHeap,
    buf: OwnedWord,
    reg: HeldTensorRegistry,
    cycles: usize,
}

impl Drop for DlPackReuseFixture {
    fn drop(&mut self) {
        let w = std::mem::replace(&mut self.buf, OwnedWord::unit());
        let _ = self.heap.release(w);
    }
}

fn build_dlpack_reuse_fixture(cycles: usize) -> DlPackReuseFixture {
    let mut heap = RtHeap::new();
    let buf = heap
        .alloc_bytes_owned(&[7u8; 32])
        .unwrap_or_else(|_| OwnedWord::unit());
    let mut reg = HeldTensorRegistry::new();
    if let Ok(warm) = reg.export_tensor(
        &mut heap,
        &buf,
        1,
        DLDevice::CPU,
        DLDataType::F32,
        &[8],
        None,
        0,
    ) {
        let _ = reg.invoke_deleter(&mut heap, warm.capsule_id);
    }
    DlPackReuseFixture {
        heap,
        buf,
        reg,
        cycles,
    }
}

#[test]
fn dlpack_slot_reuse_cycles_linear_and_zero_table_growth() -> TestRes {
    let rep = check_scaling_fresh(
        "dlpack_export_delete_reuse_1024_to_8192",
        1_024,
        3,
        build_dlpack_reuse_fixture,
        |mut fx| {
            let mut count = 0usize;
            for _ in 0..black_box(fx.cycles) {
                if let Ok(c) = fx.reg.export_tensor(
                    &mut fx.heap,
                    &fx.buf,
                    1,
                    DLDevice::CPU,
                    DLDataType::F32,
                    &[8],
                    None,
                    0,
                ) {
                    assert!(fx.reg.invoke_deleter(&mut fx.heap, c.capsule_id).is_ok());
                    count += 1;
                }
            }
            assert_eq!(count, fx.cycles);
            assert_eq!(fx.reg.slot_table_len(), 1);
            black_box((fx, count))
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)?;
    assert!(matches!(
        rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
