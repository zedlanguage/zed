//! Strict `1x -> 8x` hardware-PMU scaling suite for `zed_rt::ffi_arena`
//! (`R7-03a/dag-export`: DAG-preserving encode, decode, `O(1)` node lookup,
//! `DLPack` v1.0 `held(by:)` pin/release, plus non-vacuous negative controls).

#![forbid(unsafe_code)]

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
    check_scaling_allocating, check_scaling_fresh,
};
use zed_rt::ffi_arena::{
    DLDataType, DLDevice, FfiArenaBuf, FfiArenaLimits, HeldTensorRegistry, decode_dag_arena,
    encode_dag_arena,
};
use zed_rt::{OwnedWord, RtHeap};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

struct OwnedGuard {
    heap: RtHeap,
    words: Vec<OwnedWord>,
}

impl Drop for OwnedGuard {
    fn drop(&mut self) {
        for w in self.words.drain(..) {
            let _ = self.heap.release(w);
        }
    }
}

fn build_diamond_dag(depth: usize) -> Result<OwnedGuard, String> {
    let mut heap = RtHeap::new();
    let mut cur = heap
        .alloc_rope_str_owned("zed-shared-diamond-leaf")
        .map_err(|e| e.to_string())?;
    for _ in 0..depth {
        let next = heap
            .alloc_tuple_owned(&[&cur, &cur])
            .map_err(|e| e.to_string())?;
        heap.release(cur).map_err(|e| e.to_string())?;
        cur = next;
    }
    Ok(OwnedGuard {
        heap,
        words: vec![cur],
    })
}

#[test]
fn scale_diamond_dag_encode_1x_8x() {
    let report = check_scaling_allocating(
        "r7_ffi_arena_diamond_encode",
        256,
        5,
        |n| build_diamond_dag(n).expect("build diamond"),
        |guard| {
            let wref = guard.words[0].as_ref(&guard.heap).expect("ref");
            encode_dag_arena(&guard.heap, wref, &FfiArenaLimits::DEFAULT).expect("encode")
        },
    )
    .expect("diamond encode scaling must pass");
    report
        .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
        .expect("linear work");
    eprintln!(
        "PASS {}: metric={:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large
    );
    assert!(
        report.work_ratio <= 9.0,
        "preferred work ceiling <= 9.0x exceeded: {:.2}x",
        report.work_ratio
    );
}

#[test]
fn scale_diamond_dag_decode_1x_8x() {
    let report = check_scaling_fresh(
        "r7_ffi_arena_diamond_decode",
        256,
        5,
        |n| {
            let guard = build_diamond_dag(n).expect("build diamond");
            let wref = guard.words[0].as_ref(&guard.heap).expect("ref");
            let buf =
                encode_dag_arena(&guard.heap, wref, &FfiArenaLimits::DEFAULT).expect("encode");
            drop(guard);
            (buf, RtHeap::new())
        },
        |(buf, mut dst)| {
            let decoded = decode_dag_arena(&mut dst, buf.as_bytes(), &FfiArenaLimits::DEFAULT)
                .expect("decode");
            (
                buf,
                OwnedGuard {
                    heap: dst,
                    words: vec![decoded],
                },
            )
        },
    )
    .expect("diamond decode scaling must pass");
    report
        .assert_bytes(BytesExpectation::MustAllocate)
        .expect("must allocate");
    report
        .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
        .expect("linear work");
    eprintln!(
        "PASS {}: metric={:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large
    );
    assert!(
        report.work_ratio <= 9.0,
        "preferred work ceiling <= 9.0x exceeded: {:.2}x",
        report.work_ratio
    );
}

#[test]
fn scale_arena_node_o1_lookup_1x_8x() {
    let report = check_scaling(
        "r7_ffi_arena_node_o1_lookup",
        256,
        5,
        |n| {
            let guard = build_diamond_dag(n).expect("build diamond");
            let wref = guard.words[0].as_ref(&guard.heap).expect("ref");
            encode_dag_arena(&guard.heap, wref, &FfiArenaLimits::DEFAULT).expect("encode")
        },
        |buf: &FfiArenaBuf| {
            let count = buf.stats().node_count;
            let mut acc = 0u64;
            for i in 0..256u32 {
                let idx = (i.wrapping_mul(17)) % count;
                if let Ok(node) = buf.node(idx) {
                    acc = acc.wrapping_add(node.data_a ^ u64::from(node.meta));
                }
            }
            acc
        },
    )
    .expect("O(1) node lookup scaling must pass");
    report
        .assert_bytes(BytesExpectation::ExpectZero)
        .expect("zero allocation");
    report
        .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
        .expect("O(1) work ratio <= 1.5x");
    eprintln!(
        "PASS {}: metric={:?} work={:.2}x ({} -> {}) bytes={} -> {}",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_small,
        report.bytes_large
    );
}

#[test]
fn scale_dlpack_export_and_drops_held_1x_8x() {
    struct DlSetup {
        heap: RtHeap,
        backing: OwnedWord,
        count: usize,
    }
    impl Drop for DlSetup {
        fn drop(&mut self) {
            let w = std::mem::replace(&mut self.backing, OwnedWord::unit());
            let _ = self.heap.release(w);
        }
    }

    let report = check_scaling_fresh(
        "r7_ffi_arena_dlpack_batch",
        128,
        5,
        |n| {
            let mut heap = RtHeap::new();
            let backing = heap.alloc_bytes_owned(&[0u8; 64]).expect("backing");
            DlSetup {
                heap,
                backing,
                count: n,
            }
        },
        |mut s| {
            let mut reg = HeldTensorRegistry::new();
            let mut caps = Vec::with_capacity(s.count);
            let mut last_id = 0u64;
            for _ in 0..s.count {
                let cap = reg
                    .export_tensor(
                        &mut s.heap,
                        &s.backing,
                        42,
                        DLDevice::CPU,
                        DLDataType::F32,
                        &[4, 4],
                        None,
                        0,
                    )
                    .expect("export");
                last_id ^= cap.capsule_id;
                caps.push(cap);
            }
            let released = reg
                .drops_held_for_holder(&mut s.heap, 42)
                .expect("drops_held");
            (s, reg, caps, released, last_id)
        },
    )
    .expect("DLPack batch scaling must pass");
    report
        .assert_bytes(BytesExpectation::MustAllocate)
        .expect("must allocate");
    report
        .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
        .expect("linear work");
    eprintln!(
        "PASS {}: metric={:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large
    );
    assert!(
        report.work_ratio <= 9.0,
        "preferred work ceiling <= 9.0x exceeded: {:.2}x",
        report.work_ratio
    );
}

#[test]
fn scale_dlpack_multi_holder_drops_held_1x_8x() {
    struct MultiHolderSetup {
        heap: RtHeap,
        backing: OwnedWord,
        count: usize,
    }
    impl Drop for MultiHolderSetup {
        fn drop(&mut self) {
            let w = std::mem::replace(&mut self.backing, OwnedWord::unit());
            let _ = self.heap.release(w);
        }
    }

    let report = check_scaling_fresh(
        "r7_ffi_arena_dlpack_multi_holder",
        128,
        5,
        |n| {
            let mut heap = RtHeap::new();
            let backing = heap.alloc_bytes_owned(&[0u8; 64]).expect("backing");
            MultiHolderSetup {
                heap,
                backing,
                count: n,
            }
        },
        |mut s| {
            let mut reg = HeldTensorRegistry::new();
            let mut caps = Vec::with_capacity(s.count);
            let mut total_released = 0usize;
            for holder_id in 0..s.count as u64 {
                let cap = reg
                    .export_tensor(
                        &mut s.heap,
                        &s.backing,
                        holder_id,
                        DLDevice::CPU,
                        DLDataType::F32,
                        &[4, 4],
                        None,
                        0,
                    )
                    .expect("export");
                caps.push(cap);
                total_released += reg
                    .drops_held_for_holder(&mut s.heap, holder_id)
                    .expect("drops_held");
            }
            (s, reg, caps, total_released)
        },
    )
    .expect("DLPack multi-holder drops_held scaling must pass");
    report
        .assert_bytes(BytesExpectation::MustAllocate)
        .expect("must allocate");
    report
        .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
        .expect("linear work");
    eprintln!(
        "PASS {}: metric={:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large
    );
    assert!(
        report.work_ratio <= 9.0,
        "preferred work ceiling <= 9.0x exceeded: {:.2}x",
        report.work_ratio
    );
}

#[test]
fn negative_control_quadratic_rejected() {
    let res = check_scaling(
        "r7_ffi_arena_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            acc
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic control must fail with WorkLimitExceeded, got {res:?}"
    );
}

#[test]
fn negative_control_expect_zero_catches_allocation() {
    let report = check_scaling(
        "r7_ffi_arena_neg_expect_zero",
        64,
        3,
        |n| n,
        |&n| vec![1u64; n],
    )
    .expect("linear vec allocation passes work ratio");
    assert!(
        matches!(
            report.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero must reject allocating workload"
    );
}
