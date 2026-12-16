//! Hardware-PMU & heap-allocation `1x -> 8x` scaling benchmarks for `zed-rt`
//! Slice A core heap, Perceus RC, and persistent collections (`PMap`, `PVec`,
//! `Rope`, `FlatVec`, `ZFloatTree`), plus fail-closed quadratic and allocation
//! negative controls.
//!
//! Fixtures are constructed strictly outside measured closures and returned by
//! value so `Drop` / `dec_rc` teardown executes strictly after PMU and
//! allocator counters stop.

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling_fresh,
};
use zed_rt::{CanonF64, RtError, RtHeap, Word, ZBatch, ZEntry, ZFloatTree, ZSetError};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const O1_MAX_RATIO: f64 = 1.5;
const OLOGN_MAX_RATIO: f64 = 2.0;

struct WordFixture {
    heap: RtHeap,
    root: Word,
}

impl Drop for WordFixture {
    #[expect(unsafe_code, reason = "fixture teardown outside timed closure")]
    fn drop(&mut self) {
        // SAFETY: `self.root` belongs exclusively to `self.heap`.
        unsafe {
            assert_eq!(self.heap.dec_rc(self.root), Ok(()));
        }
        assert_eq!(self.heap.live_objects(), 0);
    }
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[audit_rt_heap_coll_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

#[expect(unsafe_code, reason = "fixture setup outside timed closure")]
fn setup_pmap(n: usize) -> Result<WordFixture, RtError> {
    let mut heap = RtHeap::new();
    let mut root = heap.alloc_pmap_empty()?;
    // SAFETY: immediate int keys and values on local `heap`.
    unsafe {
        for i in 0..n as i64 {
            root = heap.pmap_insert(root, Word::int(i), Word::int(i * 3))?;
        }
    }
    Ok(WordFixture { heap, root })
}

fn setup_rope(n: usize) -> Result<WordFixture, RtError> {
    let mut heap = RtHeap::new();
    let chunk = "abcd日本語🚀"; // 17 bytes, 8 chars
    let text = chunk.repeat(n);
    let root = heap.alloc_rope_str(&text)?;
    Ok(WordFixture { heap, root })
}

fn setup_flat_i64(n: usize) -> Result<WordFixture, RtError> {
    let mut heap = RtHeap::new();
    let vals: Vec<i64> = (0..n as i64).collect();
    let root = heap.alloc_flat_i64(&vals, n)?;
    Ok(WordFixture { heap, root })
}

fn setup_zbatch(n: usize) -> Result<ZBatch<i64, CanonF64>, ZSetError> {
    let entries: Vec<ZEntry<i64, CanonF64>> = (0..n as i64)
        .map(|i| ZEntry::new(i, CanonF64::new((i as f64) * 0.25), 1))
        .collect();
    ZBatch::from_unsorted(entries)
}

#[test]
#[expect(unsafe_code, reason = "measured closure exercises PMap insert scaling")]
fn pmu_pmap_build_nlogn_scaling() -> TestRes {
    let rep = check_scaling_fresh(
        "pmap_build_nlogn",
        1_024,
        3,
        |n| (RtHeap::new(), n),
        |(mut heap, n)| -> Result<WordFixture, RtError> {
            let mut root = heap.alloc_pmap_empty()?;
            // SAFETY: immediate integer keys/values on `heap`.
            unsafe {
                for i in 0..n as i64 {
                    root = heap.pmap_insert(root, Word::int(i), Word::int(i))?;
                }
            }
            Ok(black_box(WordFixture { heap, root }))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= 10.5,
        "pmap build work ratio {:.2}x > 10.5x",
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "pmap build bytes ratio {br:.2}x > 9.0x"
        );
    }
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "measured closure exercises zero-alloc PMap lookup"
)]
fn pmu_pmap_lookup_ologn_zero_alloc() -> TestRes {
    let rep = check_scaling_fresh(
        "pmap_lookup_ologn_zero_alloc",
        1_024,
        3,
        |n| (setup_pmap(n), n),
        |(fx_res, n)| -> Result<(WordFixture, i64), RtError> {
            let fx = fx_res?;
            let mut acc = 0_i64;
            // SAFETY: `fx.root` is a live PMap on `fx.heap`.
            unsafe {
                for step in 0..512_usize {
                    let k = ((step * 997) % n) as i64;
                    if let Some(v) = fx.heap.pmap_get(fx.root, Word::int(k))? {
                        acc = acc.wrapping_add(v.as_int().unwrap_or(0));
                    }
                }
            }
            Ok(black_box((fx, acc)))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= OLOGN_MAX_RATIO,
        "pmap lookup ratio {:.2}x > {OLOGN_MAX_RATIO}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "measured closure exercises zero-alloc Rope char_at"
)]
fn pmu_rope_char_at_ologn_zero_alloc() -> TestRes {
    let rep = check_scaling_fresh(
        "rope_char_at_ologn_zero_alloc",
        256,
        3,
        |n| (setup_rope(n), n),
        |(fx_res, n)| -> Result<(WordFixture, u64), RtError> {
            let fx = fx_res?;
            let total_chars = (n as u64) * 8;
            let mut acc = 0_u64;
            // SAFETY: `fx.root` is a live multi-chunk Rope on `fx.heap`.
            unsafe {
                for step in 0..512_u64 {
                    let idx = (step * 131) % total_chars;
                    acc = acc.wrapping_add(u64::from(fx.heap.rope_char_at(fx.root, idx)?));
                }
            }
            Ok(black_box((fx, acc)))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= OLOGN_MAX_RATIO,
        "rope char_at ratio {:.2}x > {OLOGN_MAX_RATIO}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "measured closure exercises unique FlatI64 in-place reuse"
)]
fn pmu_flat_vec_unique_set_o1_zero_alloc() -> TestRes {
    let rep = check_scaling_fresh(
        "flat_vec_unique_set_o1_zero_alloc",
        2_048,
        3,
        |n| (setup_flat_i64(n), n),
        |(fx_res, n)| -> Result<WordFixture, RtError> {
            let mut fx = fx_res?;
            // SAFETY: `fx.root` is uniquely owned (`rc == 1`) FlatI64 on `fx.heap`.
            unsafe {
                for step in 0..1_024_u64 {
                    let idx = (step * 17) % (n as u64);
                    fx.root = fx.heap.flat_set(fx.root, idx, Word::int(step as i64))?;
                }
            }
            Ok(black_box(fx))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= O1_MAX_RATIO,
        "unique flat_set ratio {:.2}x > {O1_MAX_RATIO}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn pmu_zfloat_tree_apply_delta_linear_scaling() -> TestRes {
    let rep = check_scaling_fresh(
        "zfloat_tree_apply_delta_linear",
        4_096,
        3,
        |n| (ZFloatTree::<i64>::new(), setup_zbatch(n)),
        |(mut ft, batch_res)| -> Result<(ZFloatTree<i64>, ZBatch<i64, CanonF64>), ZSetError> {
            let batch = batch_res?;
            ft.apply_delta(&batch)?;
            Ok(black_box((ft, batch)))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= 10.5,
        "zfloat_tree apply_delta ratio {:.2}x > 10.5x",
        rep.work_ratio
    );
    Ok(())
}

/// Fail-closed negative control #1: proves `WorkExpectation::Linear` rejects `O(n^2)`.
#[test]
fn pmu_negative_control_quadratic_rejected() -> TestRes {
    let res = check_scaling_fresh(
        "neg_ctrl_quadratic",
        256,
        3,
        |n| n,
        |n| {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on O(n^2), got {res:?}"
    );
    eprintln!("[audit_rt_heap_coll_pmu] neg_ctrl_quadratic rejected as expected: {res:?}");
    Ok(())
}

/// Fail-closed negative control #2: proves `BytesExpectation::ExpectZero` rejects heap allocation.
#[test]
fn pmu_negative_control_unexpected_allocation_rejected() -> TestRes {
    let rep = check_scaling_fresh(
        "neg_ctrl_unexpected_alloc",
        512,
        3,
        |n| n,
        |n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v)
        },
    )?;
    log_report(&rep);
    let err = rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation on Vec allocation, got {err:?}"
    );
    Ok(())
}
