//! Strict `1x -> 8x` hardware-PMU scaling suite for `zed_rt::ffi_arena`
//! (`R7-03a/dag-export`: DAG-preserving encode, decode, `O(1)` node lookup,
//! `DLPack` v1.0 `held(by:)` pin/release, plus non-vacuous negative controls).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
    check_scaling_allocating, check_scaling_fresh,
};
use zed_rt::ffi_arena::{
    DLDataType, DLDevice, DLManagedTensorVersioned, FfiArenaBuf, FfiArenaLimits,
    HeldTensorRegistry, decode_dag_arena, encode_dag_arena,
};
use zed_rt::{OwnedWord, RtHeap};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct OwnedGuard {
    heap: RtHeap,
    word: Option<OwnedWord>,
}

impl Drop for OwnedGuard {
    fn drop(&mut self) {
        if let Some(w) = self.word.take() {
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
        word: Some(cur),
    })
}

#[test]
fn scale_diamond_dag_encode_1x_8x() -> BenchRes {
    let report = check_scaling_allocating(
        "r7_ffi_arena_diamond_encode",
        256,
        5,
        |n| {
            let res = build_diamond_dag(n);
            assert!(res.is_ok(), "build diamond failed: {:?}", res.err());
            res.unwrap_or_else(|_| OwnedGuard {
                heap: RtHeap::new(),
                word: None,
            })
        },
        |guard| {
            let Some(word) = guard.word.as_ref() else {
                assert!(guard.word.is_some(), "missing diamond root");
                return 0usize;
            };
            let wref = word.as_ref(&guard.heap);
            assert!(wref.is_ok(), "word ref failed");
            if let Ok(r) = wref {
                let enc = encode_dag_arena(&guard.heap, r, &FfiArenaLimits::DEFAULT);
                assert!(enc.is_ok(), "encode failed: {enc:?}");
                black_box(enc.map_or(0, |b| b.as_bytes().len()))
            } else {
                0
            }
        },
    )?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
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
    Ok(())
}

#[test]
fn scale_diamond_dag_decode_1x_8x() -> BenchRes {
    let report = check_scaling_fresh(
        "r7_ffi_arena_diamond_decode",
        256,
        5,
        |n| {
            let guard = build_diamond_dag(n).ok();
            assert!(guard.is_some(), "build diamond failed");
            let buf = guard.and_then(|g| {
                let r = g.word.as_ref()?.as_ref(&g.heap).ok()?;
                encode_dag_arena(&g.heap, r, &FfiArenaLimits::DEFAULT).ok()
            });
            assert!(buf.is_some(), "encode diamond failed");
            (buf, RtHeap::new())
        },
        |(buf, mut dst)| {
            let decoded = buf.as_ref().and_then(|b| {
                decode_dag_arena(&mut dst, b.as_bytes(), &FfiArenaLimits::DEFAULT).ok()
            });
            assert!(decoded.is_some(), "decode diamond failed");
            black_box((
                buf,
                OwnedGuard {
                    heap: dst,
                    word: decoded,
                },
            ))
        },
    )?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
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
    Ok(())
}

#[test]
fn scale_arena_node_o1_lookup_1x_8x() -> BenchRes {
    let report = check_scaling(
        "r7_ffi_arena_node_o1_lookup",
        256,
        5,
        |n| {
            let guard = build_diamond_dag(n).ok();
            let buf = guard.and_then(|g| {
                let r = g.word.as_ref()?.as_ref(&g.heap).ok()?;
                encode_dag_arena(&g.heap, r, &FfiArenaLimits::DEFAULT).ok()
            });
            assert!(buf.is_some(), "encode lookup fixture failed");
            buf
        },
        |buf_opt: &Option<FfiArenaBuf>| {
            let Some(buf) = buf_opt.as_ref() else {
                assert!(buf_opt.is_some(), "missing lookup buf");
                return 0u64;
            };
            let count = buf.stats().node_count;
            let mut acc = 0u64;
            for i in 0..256u32 {
                let idx = (i.wrapping_mul(17)) % count;
                if let Ok(node) = buf.node(idx) {
                    acc = acc.wrapping_add(node.data_a ^ u64::from(node.meta));
                }
            }
            black_box(acc)
        },
    )?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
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
    Ok(())
}

#[test]
fn scale_dlpack_export_and_drops_held_1x_8x() -> BenchRes {
    struct DlSetup {
        heap: RtHeap,
        backing: OwnedWord,
        reg: HeldTensorRegistry,
        caps: Vec<DLManagedTensorVersioned>,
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
            let backing = heap.alloc_bytes_owned(&[0u8; 64]);
            assert!(backing.is_ok(), "alloc backing failed");
            DlSetup {
                heap,
                backing: backing.unwrap_or_else(|_| OwnedWord::unit()),
                reg: HeldTensorRegistry::new(),
                caps: Vec::with_capacity(n),
                count: n,
            }
        },
        |mut s| {
            let mut last_id = 0u64;
            for _ in 0..s.count {
                let cap = s.reg.export_tensor(
                    &mut s.heap,
                    &s.backing,
                    42,
                    DLDevice::CPU,
                    DLDataType::F32,
                    &[4, 4],
                    None,
                    0,
                );
                assert!(cap.is_ok(), "export failed: {cap:?}");
                if let Ok(c) = cap {
                    last_id ^= c.capsule_id;
                    s.caps.push(c);
                }
            }
            let released = s.reg.drops_held_for_holder(&mut s.heap, 42);
            assert!(released.is_ok(), "drops_held failed: {released:?}");
            black_box((s, released, last_id))
        },
    )?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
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
    Ok(())
}

#[test]
fn scale_dlpack_multi_holder_drops_held_1x_8x() -> BenchRes {
    struct MultiHolderSetup {
        heap: RtHeap,
        backing: OwnedWord,
        reg: HeldTensorRegistry,
        caps: Vec<DLManagedTensorVersioned>,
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
            let backing = heap.alloc_bytes_owned(&[0u8; 64]);
            assert!(backing.is_ok(), "alloc backing failed");
            MultiHolderSetup {
                heap,
                backing: backing.unwrap_or_else(|_| OwnedWord::unit()),
                reg: HeldTensorRegistry::new(),
                caps: Vec::with_capacity(n),
                count: n,
            }
        },
        |mut s| {
            let mut total_released = 0usize;
            for holder_id in 0..s.count as u64 {
                let cap = s.reg.export_tensor(
                    &mut s.heap,
                    &s.backing,
                    holder_id,
                    DLDevice::CPU,
                    DLDataType::F32,
                    &[4, 4],
                    None,
                    0,
                );
                assert!(cap.is_ok(), "export failed: {cap:?}");
                if let Ok(c) = cap {
                    s.caps.push(c);
                }
                let rel = s.reg.drops_held_for_holder(&mut s.heap, holder_id);
                assert!(rel.is_ok(), "drops_held failed: {rel:?}");
                total_released += rel.unwrap_or(0);
            }
            black_box((s, total_released))
        },
    )?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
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
    Ok(())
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
            black_box(acc)
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic control must fail with WorkLimitExceeded, got {res:?}"
    );
}

#[test]
fn negative_control_expect_zero_catches_allocation() -> BenchRes {
    let report = check_scaling(
        "r7_ffi_arena_neg_expect_zero",
        64,
        3,
        |n| n,
        |&n| black_box(vec![1u64; n]),
    )?;
    assert!(
        matches!(
            report.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero must reject allocating workload"
    );
    Ok(())
}
