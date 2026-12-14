//! Hardware-PMU `1x -> 8x` scaling & allocation-discipline suite for the GPU lowering,
//! numeric/DS, and prelude adversarial audit (`--profile bench-test -- --test-threads=1`).
//! Covers `O(1)` zero-allocation fast paths (`<= 1.5x`, `ExpectZero`), `O(n)` linear paths
//! (`<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`), and fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, check_scaling,
    check_scaling_fresh,
};
use zed_codegen::gpu::dlpack::{
    DLPACK_FLAG_READ_ONLY, DlDataType, DlDataTypeCode, DlDevice, DlDeviceType,
    build_dlpack_managed, encode_dlpack_words, verify_dlpack_words,
};
use zed_codegen::gpu::quant::{dequantize_mxfp8_block32, quantize_mxfp8_block32};
use zed_codegen::gpu::tiled::{
    GemmPlanRequest, GpuArch, compute_occupancy, plan_gemm_schedule, smem_col_conflicts,
};
use zed_ds::{BitSet, UnionFind};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const PREFERRED: f64 = 9.0;

#[test]
fn tiled_plan_schedule_and_occupancy_o1_zero_alloc() -> BenchRes {
    let rep = check_scaling(
        "r10_tiled_plan_o1",
        1024,
        3,
        |n| n as u32,
        |&dim| {
            let mut acc = 0u64;
            for iter in 0..64u32 {
                let req = GemmPlanRequest {
                    arch: GpuArch::HopperSm90,
                    mat_m: dim.saturating_add(iter),
                    mat_n: dim.saturating_add(iter),
                    mat_k: dim,
                    batch_z: 1,
                    tile_m: 16,
                    tile_n: 16,
                    tile_k: 32,
                    elem_bytes: 4,
                    double_buf: true,
                    explicit_pad: None,
                };
                if let Ok(sched) = plan_gemm_schedule(req)
                    && let Ok(occ) = compute_occupancy(&sched, 32, 4)
                    && let Ok(c) = smem_col_conflicts(16, 32, sched.pad_a, 4)
                {
                    acc = acc
                        .wrapping_add(u64::from(sched.smem_bytes))
                        .wrapping_add(u64::from(occ.arith_intensity_x100))
                        .wrapping_add(u64::from(c));
                }
            }
            black_box(acc)
        },
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn dlpack_and_mxfp8_linear_scaling_must_allocate() -> BenchRes {
    let dev = DlDevice {
        device_type: DlDeviceType::Cpu,
        device_id: 0,
    };
    let dt = DlDataType {
        code: DlDataTypeCode::Float,
        bits: 32,
        lanes: 1,
    };
    let rep = check_scaling_fresh(
        "r10_dlpack_mxfp8_linear",
        64,
        3,
        |n| n,
        |n| {
            let mut acc = 0u64;
            let mut vals = [0.0f32; 32];
            for i in 0..n {
                for (k, slot) in vals.iter_mut().enumerate() {
                    *slot = ((i + k) as f32) * 0.25 - 4.0;
                }
                if let Ok(blk) = quantize_mxfp8_block32(&vals) {
                    let deq = dequantize_mxfp8_block32(&blk);
                    acc = acc.wrapping_add(deq[0].to_bits() as u64);
                }
                let shape = [4i64, ((i % 16) + 1) as i64];
                let backing = (shape[0] * shape[1] * 4) as u64;
                if let Ok(mt) =
                    build_dlpack_managed(dev, dt, &shape, &[], 0, backing, DLPACK_FLAG_READ_ONLY)
                {
                    let words = encode_dlpack_words(&mt);
                    if let Ok(req_bytes) = verify_dlpack_words(&words, backing) {
                        acc = acc.wrapping_add(req_bytes);
                    }
                }
            }
            black_box(acc)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= PREFERRED,
        "dlpack+mxfp8 work ratio {:.2}x exceeds cap",
        rep.work_ratio
    );
    let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
    assert!(
        br <= PREFERRED,
        "dlpack+mxfp8 bytes ratio {br:.2}x exceeds cap"
    );
    Ok(())
}

#[test]
fn bitset_and_union_find_linear_scaling_must_allocate() -> BenchRes {
    let rep = check_scaling_fresh(
        "r10_bitset_uf_linear",
        512,
        3,
        |n| n,
        |n| {
            let mut bs = BitSet::with_capacity(n);
            let mut uf = UnionFind::with_len(n);
            for i in 0..n {
                if i % 3 == 0 {
                    bs.insert(i);
                }
                if i > 0 && i % 4 != 0 {
                    uf.union((i - 1) as u32, i as u32);
                }
            }
            let ones: usize = bs.ones().count();
            let classes = uf.classes().len();
            black_box(ones + classes)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= PREFERRED,
        "bitset+uf work ratio {:.2}x exceeds cap",
        rep.work_ratio
    );
    let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
    assert!(
        br <= PREFERRED,
        "bitset+uf bytes ratio {br:.2}x exceeds cap"
    );
    Ok(())
}

#[test]
fn benchkit_fail_closed_negative_controls() -> BenchRes {
    let e_quad = check_scaling(
        "r10_gpu_num_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * 31 + j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(e_quad, Err(BenchError::WorkLimitExceeded { .. })));

    let rep_alloc = check_scaling_fresh(
        "r10_gpu_num_neg_alloc",
        32,
        3,
        |n| n,
        |n| black_box((0..n).map(|i| i as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let rep_lin = check_scaling_fresh(
        "r10_gpu_num_neg_sublin",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 10).collect::<Vec<_>>(),
        |v| black_box(v.iter().fold(0i64, |acc, &x| acc.wrapping_add(x))),
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
