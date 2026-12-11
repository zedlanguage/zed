//! Hardware-PMU `1x -> 8x` scaling benchmarks for multi-block `__shared__` GPU tile planning,
//! CUDA/SPIR-V tiled kernel emission, DLPack v1.0 descriptors, and `O(1)` `ExpectZero` descriptor
//! lookups (`R9-02b`, `ZED_BENCH_REQUIRE_PMU=1`).
#![forbid(unsafe_code)]

use std::error::Error;
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating, keep,
};
use zed_codegen::gpu::{
    dlpack::{
        DlDataType, DlDataTypeCode, DlDevice, DlDeviceType, build_dlpack_managed,
        encode_dlpack_words, lookup_dlpack_descriptor_o1, verify_dlpack_words,
    },
    ozaki::{OzakiSku, VerifiedOzakiCert, default_ozaki_int8_spec, verify_ozaki_cert_with},
    quant::lookup_quant_carrier_o1,
    tiled::{
        GemmPlanRequest, GpuArch, SpirvTiledKind, TiledKernelSpec, compute_occupancy,
        emit_cuda_tiled_bundle, emit_spirv_tiled_shader, plan_gemm_schedule,
    },
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn print_report(rep: &ScalingReport) {
    println!(
        "[r9_gpu_multiblock_scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        rep.name,
        rep.metric,
        rep.small_n,
        rep.large_n,
        rep.work_small,
        rep.work_large,
        rep.work_ratio,
        rep.bytes_small,
        rep.bytes_large,
        rep.bytes_ratio
    );
}

fn assert_linear_alloc(rep: &ScalingReport) -> Result<(), BenchError> {
    print_report(rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO && !rep.above_preferred,
        "{} exceeded preferred {:.1}x: work={:.2}x bytes={:?}",
        rep.name,
        PREFERRED_RATIO,
        rep.work_ratio,
        rep.bytes_ratio
    );
    Ok(())
}

fn assert_o1_zero_alloc(rep: &ScalingReport) -> Result<(), BenchError> {
    print_report(rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn make_verified_cert() -> Result<VerifiedOzakiCert, Box<dyn Error>> {
    Ok(verify_ozaki_cert_with(
        &default_ozaki_int8_spec(OzakiSku::AmpereSm86),
        || Ok(include_bytes!("../src/gpu/ozaki2.cert").to_vec()),
    )?)
}

#[test]
fn r9_gpu_multiblock_pmu_scaling_suite() -> BenchRes {
    let cert = make_verified_cert()?;

    // 1. O(N) linear multi-block tile-plan + occupancy + CUDA tiled bundle emission (16 -> 128).
    let cuda_rep = check_scaling_allocating(
        "gpu_multiblock_tile_plan_and_cuda_emit",
        16,
        5,
        |n| {
            (0..n)
                .map(|i| {
                    let dim = 64 + ((i % 4) as u32) * 32;
                    let side = if i % 2 == 0 { 16 } else { 8 };
                    (dim, side)
                })
                .collect::<Vec<_>>()
        },
        |jobs| {
            let mut total_bytes = 0usize;
            for &(dim, side) in jobs {
                let sched = plan_gemm_schedule(GemmPlanRequest {
                    arch: GpuArch::AmpereSm86,
                    mat_m: dim,
                    mat_n: dim,
                    mat_k: dim,
                    batch_z: 1,
                    tile_m: side,
                    tile_n: side,
                    tile_k: side,
                    elem_bytes: 4,
                    double_buf: true,
                    explicit_pad: None,
                })
                .ok();
                if let Some(s) = sched {
                    let occ = compute_occupancy(&s, 32, 4).ok();
                    let spec = TiledKernelSpec {
                        tile_m: s.tile_m,
                        tile_n: s.tile_n,
                        tile_k: s.tile_k,
                        pad_a: s.pad_a,
                        pad_b: s.pad_b,
                        ..TiledKernelSpec::default()
                    };
                    if let Ok(src) = emit_cuda_tiled_bundle(&spec, &cert) {
                        total_bytes += src.len() + occ.map_or(0, |o| o.occupancy_pct as usize);
                        keep(&src);
                    }
                }
            }
            black_box(total_bytes)
        },
    )?;
    assert_linear_alloc(&cuda_rep)?;

    // 2. O(N) linear multi-block tile-plan + Vulkan GLSL 450 tiled shader emission (16 -> 128).
    let spv_rep = check_scaling_allocating(
        "gpu_multiblock_tile_plan_and_spirv_emit",
        16,
        5,
        |n| {
            (0..n)
                .map(|i| {
                    let side = if i % 2 == 0 { 16 } else { 8 };
                    let kind = match i % 5 {
                        0 => SpirvTiledKind::TiledGemmF32,
                        1 => SpirvTiledKind::QuantI4GemmF32,
                        2 => SpirvTiledKind::QuantFp8GemmF32,
                        3 => SpirvTiledKind::MxFp8DequantF32,
                        _ => SpirvTiledKind::OzakiResidueGemm { modulus: 251 },
                    };
                    (side, kind)
                })
                .collect::<Vec<_>>()
        },
        |jobs| {
            let mut total_bytes = 0usize;
            for &(side, kind) in jobs {
                let spec = TiledKernelSpec {
                    tile_m: side,
                    tile_n: side,
                    tile_k: side,
                    ..TiledKernelSpec::default()
                };
                if let Ok(glsl) = emit_spirv_tiled_shader(&spec, kind, Some(&cert)) {
                    total_bytes += glsl.len();
                    keep(&glsl);
                }
            }
            black_box(total_bytes)
        },
    )?;
    assert_linear_alloc(&spv_rep)?;

    // 3. O(N) linear DLPack v1.0 descriptor build + wire encode + verify (16 -> 128).
    let dlp_rep = check_scaling_allocating(
        "gpu_dlpack_managed_codec_linear",
        16,
        5,
        |n| {
            (0..n)
                .map(|i| (32 + ((i % 4) as i64) * 16, 64i64))
                .collect::<Vec<_>>()
        },
        |shapes| {
            let dev = DlDevice {
                device_type: DlDeviceType::Cuda,
                device_id: 0,
            };
            let dt = DlDataType {
                code: DlDataTypeCode::Float,
                bits: 32,
                lanes: 1,
            };
            let mut sum = 0u64;
            for &(r, c) in shapes {
                let bytes = (r * c * 4) as u64;
                if let Ok(mt) = build_dlpack_managed(dev, dt, &[r, c], &[], 0, bytes, 0) {
                    let words = encode_dlpack_words(&mt);
                    sum += verify_dlpack_words(&words, bytes).unwrap_or(0);
                    keep(&words);
                }
            }
            black_box(sum)
        },
    )?;
    assert_linear_alloc(&dlp_rep)?;

    // 4. O(1) ExpectZero DLPack descriptor lookup (64 -> 512, 0 -> 0 B, <= 1.5x).
    let dlp_o1 = check_scaling(
        "gpu_dlpack_descriptor_lookup_o1",
        64,
        5,
        |n| n as u64,
        |&seed| {
            let mut acc = 0u64;
            for k in 0..4096u64 {
                acc = acc.wrapping_add(lookup_dlpack_descriptor_o1(black_box(seed + k)));
            }
            black_box(acc)
        },
    )?;
    assert_o1_zero_alloc(&dlp_o1)?;

    // 5. O(1) ExpectZero quantization carrier lookup (64 -> 512, 0 -> 0 B, <= 1.5x).
    let quant_o1 = check_scaling(
        "gpu_quant_carrier_lookup_o1",
        64,
        5,
        |n| n as u64,
        |&seed| {
            let mut acc = 0u64;
            for k in 0..4096u64 {
                acc = acc.wrapping_add(lookup_quant_carrier_o1(black_box(seed + k)));
            }
            black_box(acc)
        },
    )?;
    assert_o1_zero_alloc(&quant_o1)?;

    // Negative control 1: O(n^2) workload must fail closed with WorkLimitExceeded.
    let quad = check_scaling(
        "neg_ctrl_quadratic_work_limit",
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
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    // Negative control 2: ExpectZero must fail closed when closure allocates on the heap.
    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let buf = vec![black_box(1u64); n];
            keep(&buf);
            black_box(buf.len())
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation"
    );

    // Negative control 3: Linear workload checked against Sublinear ceiling must fail closed.
    let sublin_err = cuda_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 });
    assert!(
        matches!(sublin_err, Err(BenchError::SublinearLimitExceeded { .. })),
        "expected SublinearLimitExceeded, got {sublin_err:?}"
    );
    Ok(())
}
