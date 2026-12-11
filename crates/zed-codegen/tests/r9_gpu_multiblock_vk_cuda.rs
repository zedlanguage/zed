//! End-to-end verification of multi-block `__shared__` tiled GPU lowering, quantization
//! (`i4`/`fp8`/OCP `MXFP8`), cert-gated Ozaki II CRT `fp64`, DLPack v1.0 C-ABI layout, and live
//! RTX 3050 CUDA + Vulkan compute queue execution (`R9-02b`).
#![forbid(unsafe_code)]

use std::{error::Error, fs, path::Path, process::Command};
use zed_codegen::{
    AtomTable,
    gpu::{
        GpuPlacementMetadata, GpuTarget,
        dlpack::{
            DLPACK_FLAG_IS_COPIED, DLPACK_FLAG_READ_ONLY, DlDataType, DlDataTypeCode, DlDevice,
            DlDeviceType, DlPackError, build_dlpack_managed, c_contiguous_strides,
            emit_dlpack_c_header, encode_dlpack_words, is_c_contiguous, is_f_contiguous,
            lookup_dlpack_descriptor_o1, validate_dtype, verify_dlpack_c_abi_layout,
            verify_dlpack_words,
        },
        lower_gpu_with_placement,
        ozaki::{
            OzakiAlphabet, OzakiSku, compute_garner_inverses, default_ozaki_int8_spec,
            sku_accum_bits, verify_ozaki_cert_with,
        },
        quant::{
            QuantCarrier, check_quant_policy, decode_e8m0, decode_fp8_e4m3fn,
            dequantize_mxfp8_block32, encode_e8m0, encode_fp8_e4m3fn, lookup_quant_carrier_o1,
            pack_i4_pair, quant_carrier_info, quantize_mxfp8_block32, unpack_i4,
        },
        tiled::{
            GemmPlanRequest, GpuArch, SpirvTiledKind, TiledGpuError, TiledKernelSpec, arch_limits,
            choose_bank_free_pad, compile_cuda_tiled_executable, compile_spirv_glsl_validated,
            compute_occupancy, emit_cuda_tiled_bundle, emit_spirv_tiled_shader, plan_gemm_schedule,
            smem_col_conflicts, validate_kernel_spec,
        },
        vulkan_exec::{
            SPIRV_MAGIC, check_spirv_header, compile_multiblock_vulkan_runner,
            compile_spirv_with_launcher, compile_zir_vulkan_runner, emit_zir_vulkan_host_source,
            validate_spirv_bytes, vulkan_launcher_path,
        },
    },
    mlir::with_temporary_artifact,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, PrimOp, ZirModule, ZirType};

type Res<T = ()> = Result<T, Box<dyn Error>>;

fn ozaki_cert_bytes() -> Result<Vec<u8>, String> {
    Ok(include_bytes!("../src/gpu/ozaki2.cert").to_vec())
}

fn dt(code: DlDataTypeCode, bits: u8, lanes: u16) -> DlDataType {
    DlDataType { code, bits, lanes }
}

fn req(
    arch: GpuArch,
    m: u32,
    tile: (u32, u32, u32),
    elem_bytes: u32,
    double_buf: bool,
    explicit_pad: Option<u32>,
) -> GemmPlanRequest {
    GemmPlanRequest {
        arch,
        mat_m: m,
        mat_n: 64,
        mat_k: 64,
        batch_z: 1,
        tile_m: tile.0,
        tile_n: tile.1,
        tile_k: tile.2,
        elem_bytes,
        double_buf,
        explicit_pad,
    }
}

fn simple_zir_module(val: i64, cryptosafe: bool) -> Res<(ZirModule, Interner, AtomTable)> {
    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let atoms = AtomTable::from_interner(&mut names);
    let sp = Span::synthetic();
    let ty = EdgeFact::typed(ZirType::Int);
    let (fid, r, _) = b.begin_function(names.intern("main"), &[], true, sp)?;
    b.set_entry(fid);
    let (_, a) = b.emit_const(r, ConstVal::Int(Int::from(val)), ty.clone(), sp)?;
    let (_, c) = b.emit_const(r, ConstVal::Int(Int::from(2)), ty.clone(), sp)?;
    let (_, out) = b.emit_prim(r, PrimOp::Mul, &[a, c], ty, sp)?;
    b.set_region_results(r, &[out])?;
    let mut m = b.finish();
    if cryptosafe {
        m.cryptosafe_funcs.push(fid);
    }
    Ok((m, names, atoms))
}

#[test]
fn dlpack_layout_header_codec_and_all_error_paths() -> Res {
    let layout = verify_dlpack_c_abi_layout();
    assert_eq!(
        (layout.device_size_align, layout.dtype_size_align),
        ((8, 4), (4, 2))
    );
    assert_eq!(
        (layout.tensor_size_align, layout.managed_size_align),
        ((48, 8), (80, 8))
    );
    assert_eq!(layout.tensor_field_offsets, [0, 8, 16, 20, 24, 32, 40]);
    assert_eq!(layout.managed_field_offsets, [0, 8, 16, 24, 32]);

    // Compile the emitted DLPack C header under both C11 and C++17 to prove static_assert layout.
    let hdr = emit_dlpack_c_header();
    with_temporary_artifact(|path| {
        let dir = path.parent().ok_or("missing parent")?;
        fs::write(dir.join("zed_dlpack.h"), &hdr)?;
        let driver = "#include \"zed_dlpack.h\"\nint main(void){ DLManagedTensorVersioned m = {0}; m.version.major = 1; return m.version.major == 1 ? 0 : 1; }\n";
        for (ext, cc, std_flag) in [("c", "cc", "-std=c11"), ("cpp", "c++", "-std=c++17")] {
            let src_p = dir.join(format!("check_dlpack.{ext}"));
            let exe_p = dir.join(format!("check_dlpack_{ext}"));
            fs::write(&src_p, driver)?;
            assert!(
                Command::new(cc)
                    .args([std_flag, "-Wall", "-Werror", "-o"])
                    .arg(&exe_p)
                    .arg(&src_p)
                    .status()?
                    .success()
            );
            assert!(Command::new(&exe_p).status()?.success());
        }
        Ok::<_, Box<dyn Error>>(())
    })?;

    for code in [1u32, 2, 3, 7, 8, 10, 13] {
        assert_eq!(DlDeviceType::try_from_code(code)?.code(), code);
    }
    assert!(matches!(
        DlDeviceType::try_from_code(99),
        Err(DlPackError::InvalidDevice(99))
    ));
    for code in 0u8..=15 {
        assert_eq!(DlDataTypeCode::try_from_code(code)?.code(), code);
    }
    assert!(matches!(
        DlDataTypeCode::try_from_code(16),
        Err(DlPackError::InvalidDtype { code: 16, .. })
    ));

    let f32_dt = dt(DlDataTypeCode::Float, 32, 1);
    let f64_dt = dt(DlDataTypeCode::Float, 64, 1);
    let c128_dt = dt(DlDataTypeCode::Complex, 128, 1);
    let i128_dt = dt(DlDataTypeCode::Int, 128, 1);
    for (dev, ty) in [
        (DlDeviceType::Cuda, f64_dt),
        (DlDeviceType::Cpu, c128_dt),
        (DlDeviceType::Cuda, dt(DlDataTypeCode::OpaqueHandle, 64, 1)),
        (DlDeviceType::Cuda, dt(DlDataTypeCode::Bfloat, 16, 1)),
        (DlDeviceType::Cuda, dt(DlDataTypeCode::Float8E4m3fn, 8, 1)),
        (DlDeviceType::Cuda, dt(DlDataTypeCode::Float4E2m1fn, 4, 1)),
        (DlDeviceType::Cuda, dt(DlDataTypeCode::Float6E2m3fn, 6, 1)),
    ] {
        validate_dtype(dev, ty)?;
    }
    for (dev, ty) in [
        (DlDeviceType::Metal, f64_dt),
        (DlDeviceType::Metal, c128_dt),
        (DlDeviceType::Vulkan, i128_dt),
    ] {
        assert!(matches!(
            validate_dtype(dev, ty),
            Err(DlPackError::UnsupportedDeviceDtype { .. })
        ));
    }
    assert!(validate_dtype(DlDeviceType::Cpu, dt(DlDataTypeCode::Float, 8, 1)).is_err());
    assert!(validate_dtype(DlDeviceType::Cpu, dt(DlDataTypeCode::Float, 32, 0)).is_err());

    assert_eq!(c_contiguous_strides(&[4, 8, 2])?, vec![16, 2, 1]);
    assert_eq!(c_contiguous_strides(&[4, 0, 2])?, vec![2, 2, 1]);
    assert!(matches!(
        c_contiguous_strides(&[-1]),
        Err(DlPackError::InvalidShape)
    ));
    assert!(matches!(
        c_contiguous_strides(&[i64::MAX, 2]),
        Err(DlPackError::Overflow)
    ));
    assert!(is_c_contiguous(&[4, 8], &[8, 1]) && !is_c_contiguous(&[4, 8], &[1, 4]));
    assert!(!is_c_contiguous(&[4], &[1, 1]) && !is_c_contiguous(&[i64::MAX, 2], &[2, 1]));
    assert!(is_f_contiguous(&[4, 8], &[1, 4]) && !is_f_contiguous(&[4, 8], &[8, 1]));
    assert!(!is_f_contiguous(&[4], &[1, 1]) && !is_f_contiguous(&[i64::MAX, 2], &[1, i64::MAX]));

    let cuda0 = DlDevice {
        device_type: DlDeviceType::Cuda,
        device_id: 0,
    };
    let mt = build_dlpack_managed(cuda0, f32_dt, &[64, 64], &[], 0, 16_384, 0)?;
    assert!(mt.is_c_contiguous && !mt.is_f_contiguous && mt.is_zero_copy);
    assert_eq!((mt.required_bytes, mt.total_elems), (16_384, 4_096));
    let words = encode_dlpack_words(&mt);
    assert_eq!(verify_dlpack_words(&words, 16_384)?, 16_384);
    assert!(
        verify_dlpack_words(&words[..5], 16_384).is_err()
            && verify_dlpack_words(&words, 0).is_err()
    );
    for (idx, val) in [
        (0, 2),
        (10, 999),
        (4, u64::MAX),
        (8, u64::MAX),
        (3, u64::MAX),
        (3, 99),
        (5, u64::MAX),
        (5, 99),
        (6, u64::MAX),
        (7, u64::MAX),
    ] {
        let mut w = words.clone();
        w[idx] = val;
        assert!(verify_dlpack_words(&w, 16_384).is_err());
    }

    assert_eq!(
        build_dlpack_managed(cuda0, f32_dt, &[0, 4], &[], 16, 16, 0)?.total_elems,
        0
    );
    assert_eq!(
        build_dlpack_managed(cuda0, f32_dt, &[], &[], 0, 4, 0)?.required_bytes,
        4
    );
    assert!(
        build_dlpack_managed(
            cuda0,
            f32_dt,
            &[8, 4],
            &[0, 1],
            0,
            16,
            DLPACK_FLAG_READ_ONLY
        )?
        .is_zero_copy
    );
    assert!(
        !build_dlpack_managed(cuda0, f32_dt, &[4], &[1], 0, 16, DLPACK_FLAG_IS_COPIED)?
            .is_zero_copy
    );

    let bad_dev = DlDevice {
        device_type: DlDeviceType::Cpu,
        device_id: -1,
    };
    assert!(build_dlpack_managed(bad_dev, f32_dt, &[4], &[], 0, 16, 0).is_err());
    assert!(build_dlpack_managed(cuda0, f32_dt, &[-2], &[], 0, 16, 0).is_err());
    assert!(build_dlpack_managed(cuda0, f32_dt, &[4, 4], &[1], 0, 64, 0).is_err());
    assert!(build_dlpack_managed(cuda0, f32_dt, &[4], &[1], 2, 64, 0).is_err());
    assert!(build_dlpack_managed(cuda0, f32_dt, &[4], &[1], 0, 12, 0).is_err());
    assert!(build_dlpack_managed(cuda0, f32_dt, &[8, 4], &[0, 1], 0, 16, 0).is_err());
    assert!(
        build_dlpack_managed(cuda0, f32_dt, &[i64::MAX, 2], &[2, 1], 0, u64::MAX, 0)
            == Err(DlPackError::Overflow)
            && build_dlpack_managed(cuda0, f32_dt, &[3, 3], &[i64::MAX, 1], 0, u64::MAX, 0)
                == Err(DlPackError::Overflow)
            && build_dlpack_managed(
                cuda0,
                f32_dt,
                &[2, 2],
                &[i64::MAX, i64::MAX],
                0,
                u64::MAX,
                0
            ) == Err(DlPackError::Overflow)
            && build_dlpack_managed(cuda0, f32_dt, &[2], &[1], u64::MAX - 3, u64::MAX, 0)
                == Err(DlPackError::Overflow)
    );
    for seed in 0u64..64 {
        assert!(lookup_dlpack_descriptor_o1(seed) > 0);
    }
    Ok(())
}

#[test]
fn quant_carriers_codecs_mxfp8_and_ozaki_cert_policy() -> Res {
    for c in [
        QuantCarrier::I1,
        QuantCarrier::I2,
        QuantCarrier::I4,
        QuantCarrier::I8,
        QuantCarrier::Fixed,
        QuantCarrier::UFixed,
        QuantCarrier::Fp4E2m1,
        QuantCarrier::Fp6E2m3,
        QuantCarrier::Fp6E3m2,
        QuantCarrier::Fp8E4m3Fn,
        QuantCarrier::Fp8E5m2,
        QuantCarrier::Fp8E4m3Fnuz,
        QuantCarrier::Fp8E5m2Fnuz,
        QuantCarrier::Fp16,
        QuantCarrier::Bf16,
        QuantCarrier::E8m0,
    ] {
        assert!(quant_carrier_info(c).bits > 0);
    }
    assert_ne!(
        quant_carrier_info(QuantCarrier::Fp8E4m3Fn).exp_bias,
        quant_carrier_info(QuantCarrier::Fp8E4m3Fnuz).exp_bias
    );
    assert!(check_quant_policy(QuantCarrier::Fp8E4m3Fn, true, false, false).is_ok());
    assert!(check_quant_policy(QuantCarrier::Fixed, true, true, true).is_ok());
    assert!(check_quant_policy(QuantCarrier::Fp8E4m3Fn, false, false, false).is_err());
    assert!(check_quant_policy(QuantCarrier::Fp8E4m3Fn, true, true, false).is_err());
    assert!(check_quant_policy(QuantCarrier::I4, true, false, true).is_err());
    for seed in 0u64..32 {
        assert!(lookup_quant_carrier_o1(seed) > 0);
    }

    for (lo, hi) in [(-8i8, 7i8), (-1, 0), (3, -5), (7, -8), (0, 0)] {
        let b = pack_i4_pair(lo, hi)?;
        assert_eq!((unpack_i4(b, false), unpack_i4(b, true)), (lo, hi));
    }
    assert!(pack_i4_pair(-9, 0).is_err() && pack_i4_pair(0, 8).is_err());

    assert!(decode_fp8_e4m3fn(0x7F).is_nan() && decode_fp8_e4m3fn(0xFF).is_nan());
    assert_eq!(encode_fp8_e4m3fn(f32::NAN), 0x7F);
    assert_eq!((encode_fp8_e4m3fn(0.0), encode_fp8_e4m3fn(-0.0)), (0, 0x80));
    assert!(decode_fp8_e4m3fn(0x80).is_sign_negative());
    assert_eq!(decode_fp8_e4m3fn(encode_fp8_e4m3fn(500.0)), 448.0);
    assert_eq!(decode_fp8_e4m3fn(encode_fp8_e4m3fn(-500.0)), -448.0);
    assert_eq!(decode_fp8_e4m3fn(encode_fp8_e4m3fn(1.5)), 1.5);
    assert_eq!(decode_fp8_e4m3fn(0x01), 2.0f32.powi(-9));
    assert_eq!(encode_e8m0(0)?, 127);
    assert!(encode_e8m0(-128).is_err() && encode_e8m0(128).is_err());
    assert_eq!(decode_e8m0(127), 1.0);
    assert!(decode_e8m0(255).is_nan());

    let zeros = [0.0f32; 32];
    assert_eq!(
        dequantize_mxfp8_block32(&quantize_mxfp8_block32(&zeros)?),
        zeros
    );
    let mut vals = [0.0f32; 32];
    for (i, v) in vals.iter_mut().enumerate() {
        *v = if i % 2 == 0 { 1.5 } else { -0.75 };
    }
    assert_eq!(
        dequantize_mxfp8_block32(&quantize_mxfp8_block32(&vals)?),
        vals
    );
    let mut nan_vals = vals;
    nan_vals[5] = f32::NAN;
    assert!(matches!(
        quantize_mxfp8_block32(&nan_vals),
        Err(TiledGpuError::NonFiniteInput)
    ));

    assert_eq!(
        sku_accum_bits(OzakiSku::AmpereSm86, OzakiAlphabet::Int8)?,
        31
    );
    assert_eq!(
        sku_accum_bits(OzakiSku::HopperSm90, OzakiAlphabet::Int8)?,
        31
    );
    assert_eq!(sku_accum_bits(OzakiSku::Metal, OzakiAlphabet::Int8)?, 31);
    assert_eq!(
        sku_accum_bits(OzakiSku::BlackwellSm100, OzakiAlphabet::Fp8E4m3)?,
        24
    );
    assert_eq!(sku_accum_bits(OzakiSku::Cdna4, OzakiAlphabet::Fp4E2m1)?, 24);
    for (sku, alpha) in [
        (OzakiSku::AmpereSm86, OzakiAlphabet::Fp8E4m3),
        (OzakiSku::HopperSm90, OzakiAlphabet::Fp8E4m3),
        (OzakiSku::Metal, OzakiAlphabet::Fp4E2m1),
        (OzakiSku::Unverified, OzakiAlphabet::Int8),
        (OzakiSku::BlackwellSm100, OzakiAlphabet::Fp6E2m3),
    ] {
        assert!(sku_accum_bits(sku, alpha).is_err());
    }

    let base = default_ozaki_int8_spec(OzakiSku::AmpereSm86);
    let verified = verify_ozaki_cert_with(&base, ozaki_cert_bytes)?;
    assert_eq!((verified.accum_bits, verified.moduli.len()), (31, 16));
    assert!(verify_ozaki_cert_with(&base, || Err("tampered".into())).is_err());
    assert!(verify_ozaki_cert_with(&base, || Ok(vec![1, 2, 3])).is_err());

    let mut b = base.clone();
    b.moduli.clear();
    assert!(matches!(
        verify_ozaki_cert_with(&b, ozaki_cert_bytes),
        Err(TiledGpuError::InvalidOzakiTable)
    ));
    let mut b = base.clone();
    b.moduli[0] = 300;
    assert!(matches!(
        verify_ozaki_cert_with(&b, ozaki_cert_bytes),
        Err(TiledGpuError::InvalidOzakiTable)
    ));
    let mut b = base.clone();
    b.sku = OzakiSku::BlackwellSm100;
    b.alphabet = OzakiAlphabet::Fp4E2m1;
    assert!(matches!(
        verify_ozaki_cert_with(&b, ozaki_cert_bytes),
        Err(TiledGpuError::InvalidOzakiTable)
    ));
    let mut b = base.clone();
    b.moduli = vec![251, 251];
    b.garner_invs = compute_garner_inverses(&b.moduli);
    assert!(matches!(
        verify_ozaki_cert_with(&b, ozaki_cert_bytes),
        Err(TiledGpuError::NonCoprimeModuli)
    ));
    let mut b = base.clone();
    b.garner_invs[0] = 2;
    assert!(matches!(
        verify_ozaki_cert_with(&b, ozaki_cert_bytes),
        Err(TiledGpuError::InvalidGarnerInverse)
    ));
    let mut b = base.clone();
    b.garner_invs[1] = 1;
    assert!(matches!(
        verify_ozaki_cert_with(&b, ozaki_cert_bytes),
        Err(TiledGpuError::InvalidGarnerInverse)
    ));
    let mut b = base;
    b.moduli.truncate(4);
    b.garner_invs = compute_garner_inverses(&b.moduli);
    assert!(matches!(
        verify_ozaki_cert_with(&b, ozaki_cert_bytes),
        Err(TiledGpuError::InsufficientDynamicRange)
    ));
    Ok(())
}

#[test]
fn tile_plan_occupancy_placement_and_validation_edges() -> Res {
    for arch in [
        GpuArch::AmpereSm86,
        GpuArch::HopperSm90,
        GpuArch::BlackwellSm100,
        GpuArch::Vulkan,
    ] {
        assert!(arch_limits(arch).smem_limit_bytes >= 32_768);
    }
    assert!(smem_col_conflicts(0, 16, 0, 4).is_err());
    assert!(smem_col_conflicts(16, 16, 0, 4)? > 1);
    assert_eq!(
        (
            choose_bank_free_pad(16, 16, 4),
            choose_bank_free_pad(32, 32, 8)
        ),
        (1, 1)
    );

    let sched = plan_gemm_schedule(req(GpuArch::AmpereSm86, 64, (16, 16, 16), 4, true, None))?;
    assert_eq!((sched.grid_x, sched.grid_y, sched.stages), (4, 4, 2));
    assert_eq!((sched.bank_conflicts_a, sched.bank_conflicts_b), (1, 1));
    let occ = compute_occupancy(&sched, 32, 4)?;
    assert!(occ.active_blocks_per_sm >= 1 && occ.occupancy_pct > 0 && occ.arith_intensity_x100 > 0);
    assert_eq!(
        plan_gemm_schedule(req(GpuArch::Vulkan, 64, (16, 16, 16), 4, false, None))?.stages,
        1
    );
    assert!(matches!(
        plan_gemm_schedule(req(GpuArch::AmpereSm86, 0, (16, 16, 16), 4, false, None)),
        Err(TiledGpuError::InvalidTileShape)
    ));
    assert!(matches!(
        plan_gemm_schedule(req(
            GpuArch::AmpereSm86,
            64,
            (16, 16, 16),
            4,
            false,
            Some(0)
        )),
        Err(TiledGpuError::BankConflict { .. })
    ));
    assert!(matches!(
        plan_gemm_schedule(req(GpuArch::Vulkan, 64, (32, 32, 64), 8, true, Some(1))),
        Err(TiledGpuError::SmemLimitExceeded { .. })
    ));
    assert!(compute_occupancy(&sched, 0, 4).is_err());
    let mut huge_blk = sched;
    (huge_blk.block_x, huge_blk.block_y) = (32, 32);
    assert!(matches!(
        compute_occupancy(&huge_blk, 255, 4),
        Err(TiledGpuError::RegLimitExceeded { .. })
    ));
    let mut zero_smem = sched;
    zero_smem.smem_bytes = 0;
    assert!(compute_occupancy(&zero_smem, 32, 4)?.blocks_by_smem >= 1);

    let spec = TiledKernelSpec::default();
    let bad_spec = TiledKernelSpec { tile_m: 2, ..spec };
    let smem_spec = TiledKernelSpec {
        tile_m: 32,
        tile_n: 32,
        tile_k: 128,
        ..spec
    };
    assert!(validate_kernel_spec(&spec, GpuArch::Vulkan)? <= 32_768);
    assert!(matches!(
        validate_kernel_spec(&bad_spec, GpuArch::Vulkan),
        Err(TiledGpuError::InvalidTileShape)
    ));
    assert!(matches!(
        validate_kernel_spec(&smem_spec, GpuArch::Vulkan),
        Err(TiledGpuError::SmemLimitExceeded { .. })
    ));
    let cert = verify_ozaki_cert_with(
        &default_ozaki_int8_spec(OzakiSku::AmpereSm86),
        ozaki_cert_bytes,
    )?;
    assert!(emit_cuda_tiled_bundle(&bad_spec, &cert).is_err());
    assert!(emit_spirv_tiled_shader(&bad_spec, SpirvTiledKind::TiledGemmF32, None).is_err());
    assert!(
        emit_spirv_tiled_shader(
            &spec,
            SpirvTiledKind::OzakiResidueGemm { modulus: 251 },
            None
        )
        .is_err()
    );
    assert!(
        emit_spirv_tiled_shader(
            &spec,
            SpirvTiledKind::OzakiResidueGemm { modulus: 17 },
            Some(&cert)
        )
        .is_err()
    );
    assert!(
        check_spirv_header(&[0u8; 4]).is_err()
            && check_spirv_header(&[0u8; 21]).is_err()
            && check_spirv_header(&[0u8; 20]).is_err()
            && validate_spirv_bytes(&[0u8; 4]).is_err()
    );

    assert_eq!(GpuPlacementMetadata::default().gpu_offloaded_values, 0);
    let (z_safe, names_s, atoms_s) = simple_zir_module(21, true)?;
    let meta = GpuPlacementMetadata {
        gpu_offloaded_values: 4,
        max_antichain_width: 2,
        estimated_makespan_us: 100,
        wavefront_schedule_ids: vec![1],
        plan_digest: [0; 32],
    };
    assert_eq!(meta.clone(), meta);
    assert!(format!("{meta:?}").contains("gpu_offloaded_values"));
    assert!(
        lower_gpu_with_placement(
            &z_safe,
            &names_s,
            atoms_s,
            GpuTarget::Cuda,
            false,
            &meta,
            ozaki_cert_bytes
        )
        .is_err()
    );
    let (z_ok, names_o, atoms_o) = simple_zir_module(21, false)?;
    assert!(
        lower_gpu_with_placement(
            &z_ok,
            &names_o,
            atoms_o,
            GpuTarget::Cuda,
            false,
            &meta,
            || Err("bad".into())
        )
        .is_err()
    );
    let spv_p = lower_gpu_with_placement(
        &z_ok,
        &names_o,
        atoms_o,
        GpuTarget::Spirv,
        false,
        &meta,
        ozaki_cert_bytes,
    )?;
    let cu_p = lower_gpu_with_placement(
        &z_ok,
        &names_o,
        atoms_o,
        GpuTarget::Cuda,
        false,
        &meta,
        ozaki_cert_bytes,
    )?;
    assert!(
        spv_p.starts_with("#version 450\n// zed-gpu-placement:")
            && cu_p.starts_with("// zed-gpu-placement:")
    );
    assert!(emit_zir_vulkan_host_source(&z_ok, &names_o, false, 16, &[0u8; 8]).is_err());

    with_temporary_artifact(|anchor| {
        let dir = anchor.parent().ok_or("parent")?;
        let missing = dir.join("no_such_dir").join("out");
        assert!(compile_cuda_tiled_executable("", &missing).is_err());
        assert!(compile_cuda_tiled_executable("__invalid_cuda__", &dir.join("bad_cu")).is_err());
        assert!(compile_spirv_glsl_validated("", &missing).is_err());
        assert!(
            compile_spirv_glsl_validated("#version 450\nvoid main(){bad;}", &dir.join("bad_spv"))
                .is_err()
        );
        assert!(compile_multiblock_vulkan_runner("", &missing).is_err());
        assert!(compile_multiblock_vulkan_runner("int main( {", &dir.join("bad_vk")).is_err());
        assert!(
            compile_zir_vulkan_runner(&z_ok, &names_o, atoms_o, false, &missing, ozaki_cert_bytes)
                .is_err()
        );
        assert!(
            compile_zir_vulkan_runner(&z_ok, &names_o, atoms_o, false, &dir.join("bad_z"), || Err(
                "bad".into()
            ))
            .is_err()
        );
        assert!(
            compile_spirv_with_launcher(
                &z_ok,
                &names_o,
                atoms_o,
                false,
                &missing,
                ozaki_cert_bytes
            )
            .is_err()
        );
        assert!(
            compile_spirv_with_launcher(
                &z_ok,
                &names_o,
                atoms_o,
                false,
                &dir.join("bad_cert.spv"),
                || Err("bad".into())
            )
            .is_err()
        );
        let dir_as_spv = dir.join("dir_as_spv");
        fs::create_dir(&dir_as_spv)?;
        assert!(
            compile_spirv_with_launcher(
                &z_ok,
                &names_o,
                atoms_o,
                false,
                &dir_as_spv,
                ozaki_cert_bytes
            )
            .is_err()
        );
        let dir_as_launcher = dir.join("ok_spv_bad_launcher");
        fs::create_dir(vulkan_launcher_path(&dir_as_launcher))?;
        assert!(
            compile_spirv_with_launcher(
                &z_ok,
                &names_o,
                atoms_o,
                false,
                &dir_as_launcher,
                ozaki_cert_bytes
            )
            .is_err()
        );
        let good_spv = dir.join("host_src_ok.spv");
        let _ = compile_spirv_with_launcher(
            &z_ok,
            &names_o,
            atoms_o,
            false,
            &good_spv,
            ozaki_cert_bytes,
        )?;
        assert!(
            emit_zir_vulkan_host_source(&z_ok, &names_o, false, 16, &fs::read(&good_spv)?)?
                .contains("ZED_SPV_WORDS")
        );
        Ok::<_, Box<dyn Error>>(())
    })?;
    Ok(())
}

const CUDA_LIVE_HARNESS: &str = r#"
#include <stdio.h>
#include <vector>
#define CK(c) do { cudaError_t e = (c); if (e != cudaSuccess) { fprintf(stderr, "CUDA %s:%d\n", cudaGetErrorString(e), __LINE__); return 2; } } while(0)
static float host_fp8(uint8_t b) {
  int e = (b >> 3) & 0xF, m = b & 0x7;
  if (e == 0 && m == 0) return (b & 0x80u) ? -0.0f : 0.0f;
  float mag = (e == 0) ? ldexpf((float)m, -9) : ldexpf((float)(8 + m), e - 10);
  return (b & 0x80u) ? -mag : mag;
}
int main() {
  DLManagedTensorVersioned dl{}; dl.version = {1, 0};
  cudaDeviceProp prop{}; CK(cudaGetDeviceProperties(&prop, 0));
  ZedNanOrigin* d_nan = nullptr; CK(cudaMalloc(&d_nan, sizeof(ZedNanOrigin)));
  const int M = 64, N = 64, K = 64;
  std::vector<float> hA(M * K), hB(K * N), hC(M * N, 0.0f);
  for (int i = 0; i < M * K; ++i) hA[i] = ((i * 7 + 3) % 15 - 7) * 0.25f;
  for (int i = 0; i < K * N; ++i) hB[i] = ((i * 11 + 5) % 13 - 6) * 0.5f;
  float *dA, *dB, *dC;
  CK(cudaMalloc(&dA, M*K*4)); CK(cudaMalloc(&dB, K*N*4)); CK(cudaMalloc(&dC, M*N*4));
  CK(cudaMemcpy(dA, hA.data(), M*K*4, cudaMemcpyHostToDevice)); CK(cudaMemcpy(dB, hB.data(), K*N*4, cudaMemcpyHostToDevice));
  CK(cudaMemset(d_nan, 0, sizeof(ZedNanOrigin)));
  zed_tiled_gemm_f32<<<dim3(4, 4), dim3(16, 16)>>>(dA, dB, dC, M, N, K, d_nan);
  CK(cudaDeviceSynchronize()); CK(cudaMemcpy(hC.data(), dC, M*N*4, cudaMemcpyDeviceToHost));
  ZedNanOrigin h_nan{}; CK(cudaMemcpy(&h_nan, d_nan, sizeof(ZedNanOrigin), cudaMemcpyDeviceToHost));
  for (int r = 0; r < M; ++r) for (int c = 0; c < N; ++c) { float ref = 0.0f; for (int k = 0; k < K; ++k) ref = fmaf(hA[r*K+k], hB[k*N+c], ref); if (hC[r*N+c] != ref) return 3; }
  if (h_nan.recorded != 0u) return 3;
  int pcols = (N + 1) / 2; std::vector<uint8_t> hBi4(K * pcols); std::vector<float> hSc(N);
  for (int c = 0; c < N; ++c) hSc[c] = 0.125f * (float)((c % 4) + 1);
  for (int k = 0; k < K; ++k) for (int pc = 0; pc < pcols; ++pc) { int lo = ((k*3+pc*5)%15)-7, hi = ((k*7+pc*2+1)%15)-7; hBi4[k*pcols+pc] = (uint8_t)((lo&0xF)|((hi&0xF)<<4)); }
  uint8_t* dBi4; float* dSc; CK(cudaMalloc(&dBi4, hBi4.size())); CK(cudaMalloc(&dSc, N*4));
  CK(cudaMemcpy(dBi4, hBi4.data(), hBi4.size(), cudaMemcpyHostToDevice)); CK(cudaMemcpy(dSc, hSc.data(), N*4, cudaMemcpyHostToDevice));
  zed_quant_i4_gemm_f32<<<dim3(4, 4), dim3(16, 16)>>>(dA, dBi4, dSc, dC, M, N, K, d_nan);
  CK(cudaDeviceSynchronize()); CK(cudaMemcpy(hC.data(), dC, M*N*4, cudaMemcpyDeviceToHost));
  for (int r = 0; r < M; ++r) for (int c = 0; c < N; ++c) { float ref = 0.0f; for (int k = 0; k < K; ++k) { uint8_t pb = hBi4[k*pcols+(c>>1)]; int nib = (c&1)?((pb>>4)&0xF):(pb&0xF); ref = fmaf(hA[r*K+k], (float)((nib>=8)?(nib-16):nib)*hSc[c], ref); } if (hC[r*N+c] != ref) return 4; }
  const uint8_t lut[8] = {0x38, 0x3C, 0x40, 0x44, 0xB8, 0xBC, 0xC0, 0x30};
  std::vector<uint8_t> hA8(M*K), hB8(K*N); for (int i = 0; i < M*K; ++i) { hA8[i] = lut[(i*5+1)&7]; hB8[i] = lut[(i*3+2)&7]; }
  uint8_t *dA8, *dB8; CK(cudaMalloc(&dA8, hA8.size())); CK(cudaMalloc(&dB8, hB8.size()));
  CK(cudaMemcpy(dA8, hA8.data(), hA8.size(), cudaMemcpyHostToDevice)); CK(cudaMemcpy(dB8, hB8.data(), hB8.size(), cudaMemcpyHostToDevice));
  zed_quant_fp8_gemm_f32<<<dim3(4, 4), dim3(16, 16)>>>(dA8, dB8, dC, M, N, K, d_nan);
  CK(cudaDeviceSynchronize()); CK(cudaMemcpy(hC.data(), dC, M*N*4, cudaMemcpyDeviceToHost));
  for (int r = 0; r < M; ++r) for (int c = 0; c < N; ++c) { float ref = 0.0f; for (int k = 0; k < K; ++k) ref = fmaf(host_fp8(hA8[r*K+k]), host_fp8(hB8[k*N+c]), ref); if (hC[r*N+c] != ref) return 5; }
  const int nblk = 8; std::vector<uint8_t> hMxP(nblk*32), hMxS(nblk); std::vector<float> hMxO(nblk*32);
  for (int b = 0; b < nblk; ++b) { hMxS[b] = (uint8_t)(124+b); for (int j = 0; j < 32; ++j) hMxP[b*32+j] = lut[(b*7+j)&7]; }
  uint8_t *dMxP, *dMxS; float* dMxO; CK(cudaMalloc(&dMxP, hMxP.size())); CK(cudaMalloc(&dMxS, nblk)); CK(cudaMalloc(&dMxO, hMxO.size()*4));
  CK(cudaMemcpy(dMxP, hMxP.data(), hMxP.size(), cudaMemcpyHostToDevice)); CK(cudaMemcpy(dMxS, hMxS.data(), nblk, cudaMemcpyHostToDevice));
  zed_mxfp8_dequant_f32<<<dim3(4), dim3(64)>>>(dMxP, dMxS, dMxO, nblk);
  CK(cudaDeviceSynchronize()); CK(cudaMemcpy(hMxO.data(), dMxO, hMxO.size()*4, cudaMemcpyDeviceToHost));
  for (int i = 0; i < nblk*32; ++i) if (hMxO[i] != host_fp8(hMxP[i]) * ldexpf(1.0f, (int)hMxS[i>>5]-127)) return 6;
  const int OM = 32, ON = 32, OK = 32, FB = 20; std::vector<int64_t> hOA(OM*OK), hOB(OK*ON); std::vector<double> hOC(OM*ON);
  for (int i = 0; i < OM*OK; ++i) { hOA[i] = (int64_t)((i*197+13)%4001-2000)*1024LL+(i%97); hOB[i] = (int64_t)((i*131+29)%3001-1500)*1024LL-(i%89); }
  int64_t *dOA, *dOB; double* dOC; CK(cudaMalloc(&dOA, hOA.size()*8)); CK(cudaMalloc(&dOB, hOB.size()*8)); CK(cudaMalloc(&dOC, hOC.size()*8));
  CK(cudaMemcpy(dOA, hOA.data(), hOA.size()*8, cudaMemcpyHostToDevice)); CK(cudaMemcpy(dOB, hOB.data(), hOB.size()*8, cudaMemcpyHostToDevice));
  zed_ozaki2_crt_gemm_f64<<<dim3(2, 2), dim3(16, 16)>>>(dOA, dOB, dOC, OM, ON, OK, FB, d_nan);
  CK(cudaDeviceSynchronize()); CK(cudaMemcpy(hOC.data(), dOC, hOC.size()*8, cudaMemcpyDeviceToHost));
  for (int r = 0; r < OM; ++r) for (int c = 0; c < ON; ++c) { __int128 acc = 0; for (int k = 0; k < OK; ++k) acc += (__int128)hOA[r*OK+k]*(__int128)hOB[k*ON+c]; if (hOC[r*ON+c] != ldexp((double)acc, -2*FB)) return 7; }
  const int RN = 2048, RBLK = 16; std::vector<float> hRIn(RN), hROut(RBLK); float cpu_sum = 0.0f, gpu_sum = 0.0f;
  for (int i = 0; i < RN; ++i) { hRIn[i] = (float)((i%9)-4)*0.5f; cpu_sum += hRIn[i]; }
  float *dRIn, *dROut; CK(cudaMalloc(&dRIn, RN*4)); CK(cudaMalloc(&dROut, RBLK*4)); CK(cudaMemcpy(dRIn, hRIn.data(), RN*4, cudaMemcpyHostToDevice));
  zed_warp_reduce_sum_f32<<<RBLK, 128>>>(dRIn, dROut, RN, d_nan);
  CK(cudaDeviceSynchronize()); CK(cudaMemcpy(hROut.data(), dROut, RBLK*4, cudaMemcpyDeviceToHost));
  for (int b = 0; b < RBLK; ++b) gpu_sum += hROut[b];
  if (gpu_sum != cpu_sum) return 8;
  hA[17 * K + 3] = NAN; CK(cudaMemcpy(dA, hA.data(), M*K*4, cudaMemcpyHostToDevice)); CK(cudaMemset(d_nan, 0, sizeof(ZedNanOrigin)));
  zed_tiled_gemm_f32<<<dim3(4, 4), dim3(16, 16)>>>(dA, dB, dC, M, N, K, d_nan);
  CK(cudaDeviceSynchronize()); CK(cudaMemcpy(&h_nan, d_nan, sizeof(ZedNanOrigin), cudaMemcpyDeviceToHost));
  if (h_nan.recorded != 1u || h_nan.stage_id != 1 || (h_nan.elem_idx / N) != 17) return 9;
  printf("RUST_CUDA_LIVE_OK gpu=%s sm=%d%d dl=%u nan_row=%d\n", prop.name, prop.major, prop.minor, dl.version.major, h_nan.elem_idx / N);
  return 0;
}
"#;

#[test]
fn live_rtx3050_cuda_multiblock_gemm_quant_ozaki2_dlpack() -> Res {
    assert!(Path::new("/opt/cuda-13.5/bin/nvcc").exists());
    let cert = verify_ozaki_cert_with(
        &default_ozaki_int8_spec(OzakiSku::AmpereSm86),
        ozaki_cert_bytes,
    )?;
    let no_nan = emit_cuda_tiled_bundle(
        &TiledKernelSpec {
            enable_nan_origin: false,
            ..TiledKernelSpec::default()
        },
        &cert,
    )?;
    assert!(!no_nan.contains("atomicCAS"));

    let cu_bundle = format!(
        "{}\n{}\n{CUDA_LIVE_HARNESS}",
        emit_dlpack_c_header(),
        emit_cuda_tiled_bundle(&TiledKernelSpec::default(), &cert)?
    );
    with_temporary_artifact(|exe| {
        compile_cuda_tiled_executable(&cu_bundle, exe)?;
        let out = Command::new(exe).output()?;
        let stdout = String::from_utf8(out.stdout)?;
        assert!(
            out.status.success(),
            "CUDA live exec failed:\n{stdout}\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            stdout.contains("RUST_CUDA_LIVE_OK")
                && stdout.contains("sm=86")
                && stdout.contains("nan_row=17")
        );
        eprintln!("[r9_gpu_multiblock_vk_cuda] {stdout}");
        Ok::<_, Box<dyn Error>>(())
    })
}

const VK_MULTIBLOCK_HARNESS_C: &str = r#"
#include <vulkan/vulkan.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define VKCK(x) do { VkResult r = (x); if (r != VK_SUCCESS) { fprintf(stderr, "VK %d:%d\n", (int)r, __LINE__); return 2; } } while(0)
static float host_fp8(uint8_t b) {
  int e = (b >> 3) & 0xF, m = b & 0x7;
  if (e == 0 && m == 0) return (b & 0x80u) ? -0.0f : 0.0f;
  float mag = (e == 0) ? ldexpf((float)m, -9) : ldexpf((float)(8 + m), e - 10);
  return (b & 0x80u) ? -mag : mag;
}
static uint32_t find_mem(VkPhysicalDevice pd, uint32_t bits, VkMemoryPropertyFlags props) {
  VkPhysicalDeviceMemoryProperties mp; vkGetPhysicalDeviceMemoryProperties(pd, &mp);
  for (uint32_t i = 0; i < mp.memoryTypeCount; ++i)
    if ((bits & (1u << i)) && ((mp.memoryTypes[i].propertyFlags & props) == props)) return i;
  return UINT32_MAX;
}
static int dispatch_spv(VkDevice dev, VkPhysicalDevice pd, VkQueue q, uint32_t qf, const char* path,
                        int nbuf, const void** inputs, size_t* sizes, int out_idx, void* out_dst,
                        const void* pc, uint32_t pc_bytes, uint32_t gx, uint32_t gy) {
  FILE* f = fopen(path, "rb"); if (!f) return 10;
  fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);
  uint32_t* code = (uint32_t*)malloc((size_t)sz);
  if (fread(code, 1, (size_t)sz, f) != (size_t)sz) { fclose(f); free(code); return 11; }
  fclose(f);
  VkShaderModule sm; VkShaderModuleCreateInfo smci = {VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO, NULL, 0, (size_t)sz, code};
  VKCK(vkCreateShaderModule(dev, &smci, NULL, &sm)); free(code);
  VkBuffer bufs[4]; VkDeviceMemory mems[4]; VkDescriptorSetLayoutBinding bnd[4]; VkDescriptorBufferInfo dbis[4]; VkWriteDescriptorSet ws[4];
  for (int i = 0; i < nbuf; ++i) {
    VkBufferCreateInfo bci = {VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, NULL, 0, sizes[i], VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, VK_SHARING_MODE_EXCLUSIVE, 0, NULL};
    VKCK(vkCreateBuffer(dev, &bci, NULL, &bufs[i]));
    VkMemoryRequirements mr; vkGetBufferMemoryRequirements(dev, bufs[i], &mr);
    uint32_t mt = find_mem(pd, mr.memoryTypeBits, VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT);
    VkMemoryAllocateInfo mai = {VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, NULL, mr.size, mt};
    VKCK(vkAllocateMemory(dev, &mai, NULL, &mems[i])); VKCK(vkBindBufferMemory(dev, bufs[i], mems[i], 0));
    if (inputs[i] != NULL) { void* p = NULL; VKCK(vkMapMemory(dev, mems[i], 0, sizes[i], 0, &p)); memcpy(p, inputs[i], sizes[i]); vkUnmapMemory(dev, mems[i]); }
    bnd[i] = (VkDescriptorSetLayoutBinding){(uint32_t)i, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1, VK_SHADER_STAGE_COMPUTE_BIT, NULL};
    dbis[i] = (VkDescriptorBufferInfo){bufs[i], 0, sizes[i]};
  }
  VkDescriptorSetLayoutCreateInfo dslci = {VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO, NULL, 0, (uint32_t)nbuf, bnd};
  VkDescriptorSetLayout dsl; VKCK(vkCreateDescriptorSetLayout(dev, &dslci, NULL, &dsl));
  VkPushConstantRange pcr = {VK_SHADER_STAGE_COMPUTE_BIT, 0, pc_bytes};
  VkPipelineLayoutCreateInfo plci = {VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO, NULL, 0, 1, &dsl, 1, &pcr};
  VkPipelineLayout pl; VKCK(vkCreatePipelineLayout(dev, &plci, NULL, &pl));
  VkPipelineShaderStageCreateInfo stg = {VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, NULL, 0, VK_SHADER_STAGE_COMPUTE_BIT, sm, "main", NULL};
  VkComputePipelineCreateInfo cpci = {VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO, NULL, 0, stg, pl, VK_NULL_HANDLE, 0};
  VkPipeline pipe; VKCK(vkCreateComputePipelines(dev, VK_NULL_HANDLE, 1, &cpci, NULL, &pipe));
  VkDescriptorPoolSize ps = {VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, (uint32_t)nbuf};
  VkDescriptorPoolCreateInfo dpci = {VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO, NULL, 0, 1, 1, &ps};
  VkDescriptorPool dp; VKCK(vkCreateDescriptorPool(dev, &dpci, NULL, &dp));
  VkDescriptorSetAllocateInfo dsai = {VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO, NULL, dp, 1, &dsl};
  VkDescriptorSet ds; VKCK(vkAllocateDescriptorSets(dev, &dsai, &ds));
  for (int i = 0; i < nbuf; ++i) ws[i] = (VkWriteDescriptorSet){VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, NULL, ds, (uint32_t)i, 0, 1, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, NULL, &dbis[i], NULL};
  vkUpdateDescriptorSets(dev, (uint32_t)nbuf, ws, 0, NULL);
  VkCommandPoolCreateInfo cmdpci = {VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO, NULL, 0, qf};
  VkCommandPool cp; VKCK(vkCreateCommandPool(dev, &cmdpci, NULL, &cp));
  VkCommandBufferAllocateInfo cbai = {VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO, NULL, cp, VK_COMMAND_BUFFER_LEVEL_PRIMARY, 1};
  VkCommandBuffer cb; VKCK(vkAllocateCommandBuffers(dev, &cbai, &cb));
  VkCommandBufferBeginInfo cbbi = {VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO, NULL, VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT, NULL};
  VKCK(vkBeginCommandBuffer(cb, &cbbi));
  vkCmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipe); vkCmdBindDescriptorSets(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pl, 0, 1, &ds, 0, NULL);
  vkCmdPushConstants(cb, pl, VK_SHADER_STAGE_COMPUTE_BIT, 0, pc_bytes, pc); vkCmdDispatch(cb, gx, gy, 1);
  VKCK(vkEndCommandBuffer(cb));
  VkSubmitInfo si = {VK_STRUCTURE_TYPE_SUBMIT_INFO, NULL, 0, NULL, NULL, 1, &cb, 0, NULL};
  VKCK(vkQueueSubmit(q, 1, &si, VK_NULL_HANDLE)); VKCK(vkQueueWaitIdle(q));
  void* p = NULL; VKCK(vkMapMemory(dev, mems[out_idx], 0, sizes[out_idx], 0, &p)); memcpy(out_dst, p, sizes[out_idx]); vkUnmapMemory(dev, mems[out_idx]);
  vkDestroyCommandPool(dev, cp, NULL); vkDestroyDescriptorPool(dev, dp, NULL); vkDestroyPipeline(dev, pipe, NULL);
  vkDestroyPipelineLayout(dev, pl, NULL); vkDestroyDescriptorSetLayout(dev, dsl, NULL); vkDestroyShaderModule(dev, sm, NULL);
  for (int i = 0; i < nbuf; ++i) { vkDestroyBuffer(dev, bufs[i], NULL); vkFreeMemory(dev, mems[i], NULL); }
  return 0;
}
int main(int argc, char** argv) {
  if (argc < 7) return 1;
  VkApplicationInfo ai = {VK_STRUCTURE_TYPE_APPLICATION_INFO, NULL, "zed_vk_mb", 1, "zed", 1, VK_API_VERSION_1_2};
  VkInstanceCreateInfo ici = {VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, NULL, 0, &ai, 0, NULL, 0, NULL};
  VkInstance inst; VKCK(vkCreateInstance(&ici, NULL, &inst));
  uint32_t pcnt = 0; VKCK(vkEnumeratePhysicalDevices(inst, &pcnt, NULL)); if (pcnt == 0) return 12;
  VkPhysicalDevice* pds = (VkPhysicalDevice*)malloc(pcnt * sizeof(VkPhysicalDevice)); VKCK(vkEnumeratePhysicalDevices(inst, &pcnt, pds));
  VkPhysicalDevice chosen = pds[0]; VkPhysicalDeviceProperties props;
  for (uint32_t i = 0; i < pcnt; ++i) { vkGetPhysicalDeviceProperties(pds[i], &props); if (props.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU) { chosen = pds[i]; break; } }
  vkGetPhysicalDeviceProperties(chosen, &props); free(pds);
  uint32_t qcnt = 0; vkGetPhysicalDeviceQueueFamilyProperties(chosen, &qcnt, NULL);
  VkQueueFamilyProperties* qps = (VkQueueFamilyProperties*)malloc(qcnt * sizeof(VkQueueFamilyProperties));
  vkGetPhysicalDeviceQueueFamilyProperties(chosen, &qcnt, qps);
  uint32_t qf = UINT32_MAX; for (uint32_t i = 0; i < qcnt; ++i) if (qps[i].queueFlags & VK_QUEUE_COMPUTE_BIT) { qf = i; break; }
  free(qps); float prio = 1.0f;
  VkDeviceQueueCreateInfo dqci = {VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO, NULL, 0, qf, 1, &prio};
  VkDeviceCreateInfo dci = {VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO, NULL, 0, 1, &dqci, 0, NULL, 0, NULL, NULL};
  VkDevice dev; VKCK(vkCreateDevice(chosen, &dci, NULL, &dev)); VkQueue q; vkGetDeviceQueue(dev, qf, 0, &q);
  const uint32_t D = 64; uint32_t dims[3] = {D, D, D}; float hA[4096], hB[4096], hC[4096];
  for (uint32_t i = 0; i < 4096; ++i) { hA[i] = (float)(((int)(i*7+1)%11)-5)*0.25f; hB[i] = (float)(((int)(i*5+3)%9)-4)*0.5f; }
  const void* in1[3] = {hA, hB, NULL}; size_t sz1[3] = {sizeof(hA), sizeof(hB), sizeof(hC)};
  if (dispatch_spv(dev, chosen, q, qf, argv[1], 3, in1, sz1, 2, hC, dims, 12, 4, 4) != 0) return 13;
  for (uint32_t r = 0; r < D; ++r) for (uint32_t c = 0; c < D; ++c) { float ref = 0.0f; for (uint32_t k = 0; k < D; ++k) ref = fmaf(hA[r*D+k], hB[k*D+c], ref); if (hC[r*D+c] != ref) return 14; }
  uint32_t bi4[512]; float sc[64]; for (uint32_t c = 0; c < D; ++c) sc[c] = 0.125f * (float)((c%4)+1);
  for (uint32_t k = 0; k < D; ++k) for (uint32_t w = 0; w < 8; ++w) { uint32_t word = 0; for (uint32_t j = 0; j < 8; ++j) { int v = ((int)(k*3+w*5+j)%15)-7; word |= ((uint32_t)(v&0xF))<<(j*4); } bi4[k*8+w] = word; }
  const void* in2[4] = {hA, bi4, sc, NULL}; size_t sz2[4] = {sizeof(hA), sizeof(bi4), sizeof(sc), sizeof(hC)};
  if (dispatch_spv(dev, chosen, q, qf, argv[2], 4, in2, sz2, 3, hC, dims, 12, 4, 4) != 0) return 15;
  for (uint32_t r = 0; r < D; ++r) for (uint32_t c = 0; c < D; ++c) { float ref = 0.0f; for (uint32_t k = 0; k < D; ++k) { uint32_t nib = (bi4[k*8+(c>>3)]>>((c&7)*4))&0xFu; ref = fmaf(hA[r*D+k], (float)((nib>=8u)?((int)nib-16):(int)nib)*sc[c], ref); } if (hC[r*D+c] != ref) return 16; }
  const uint8_t lut[8] = {0x38, 0x3C, 0x40, 0x44, 0xB8, 0xBC, 0xC0, 0x30};
  uint8_t a8[4096], b8[4096]; for (uint32_t i = 0; i < 4096; ++i) { a8[i] = lut[(i*5+1)&7]; b8[i] = lut[(i*3+2)&7]; }
  const void* in3[3] = {a8, b8, NULL}; size_t sz3[3] = {sizeof(a8), sizeof(b8), sizeof(hC)};
  if (dispatch_spv(dev, chosen, q, qf, argv[3], 3, in3, sz3, 2, hC, dims, 12, 4, 4) != 0) return 17;
  for (uint32_t r = 0; r < D; ++r) for (uint32_t c = 0; c < D; ++c) { float ref = 0.0f; for (uint32_t k = 0; k < D; ++k) ref = fmaf(host_fp8(a8[r*D+k]), host_fp8(b8[k*D+c]), ref); if (hC[r*D+c] != ref) return 18; }
  uint32_t nblk = 8; uint8_t mxp[256], mxs[8]; float mxo[256];
  for (uint32_t b = 0; b < nblk; ++b) { mxs[b] = (uint8_t)(124+b); for (uint32_t j = 0; j < 32; ++j) mxp[b*32+j] = lut[(b*7+j)&7]; }
  const void* in4[3] = {mxp, mxs, NULL}; size_t sz4[3] = {sizeof(mxp), sizeof(mxs), sizeof(mxo)};
  if (dispatch_spv(dev, chosen, q, qf, argv[4], 3, in4, sz4, 2, mxo, &nblk, 4, 2, 1) != 0) return 19;
  for (uint32_t i = 0; i < 256; ++i) if (mxo[i] != host_fp8(mxp[i]) * ldexpf(1.0f, (int)mxs[i>>5]-127)) return 20;
  uint32_t rn = 2048; float rin[2048], rout[16], csum = 0.0f, gsum = 0.0f;
  for (uint32_t i = 0; i < rn; ++i) { rin[i] = (float)(((int)i%9)-4)*0.5f; csum += rin[i]; }
  const void* in5[2] = {rin, NULL}; size_t sz5[2] = {sizeof(rin), sizeof(rout)};
  if (dispatch_spv(dev, chosen, q, qf, argv[5], 2, in5, sz5, 1, rout, &rn, 4, 16, 1) != 0) return 21;
  for (uint32_t b = 0; b < 16; ++b) gsum += rout[b];
  if (gsum != csum) return 22;
  int32_t iA[4096], iB[4096], iC[4096]; for (uint32_t i = 0; i < 4096; ++i) { iA[i] = ((int)(i*13+7)%251)-125; iB[i] = ((int)(i*17+5)%251)-125; }
  const void* in6[3] = {iA, iB, NULL}; size_t sz6[3] = {sizeof(iA), sizeof(iB), sizeof(iC)};
  if (dispatch_spv(dev, chosen, q, qf, argv[6], 3, in6, sz6, 2, iC, dims, 12, 4, 4) != 0) return 23;
  for (uint32_t r = 0; r < D; ++r) for (uint32_t c = 0; c < D; ++c) { int acc = 0; for (uint32_t k = 0; k < D; ++k) acc += iA[r*D+k]*iB[k*D+c]; if (iC[r*D+c] != ((acc%251)+251)%251) return 24; }
  printf("RUST_VULKAN_MB_OK device=%s gemm=0 i4=0 fp8=0 mxfp8=0 red=0 ozaki251=0\n", props.deviceName);
  vkDestroyDevice(dev, NULL); vkDestroyInstance(inst, NULL);
  return 0;
}
"#;

#[test]
fn live_rtx3050_vulkan_multiblock_and_zir_compute_queue() -> Res {
    let cert = verify_ozaki_cert_with(
        &default_ozaki_int8_spec(OzakiSku::AmpereSm86),
        ozaki_cert_bytes,
    )?;
    let spec = TiledKernelSpec::default();
    with_temporary_artifact(|base| {
        let dir = base.parent().ok_or("parent")?;
        let kinds = [
            ("gemm.spv", SpirvTiledKind::TiledGemmF32),
            ("i4.spv", SpirvTiledKind::QuantI4GemmF32),
            ("fp8.spv", SpirvTiledKind::QuantFp8GemmF32),
            ("mxfp8.spv", SpirvTiledKind::MxFp8DequantF32),
            ("reduce.spv", SpirvTiledKind::WorkgroupReduceF32),
            (
                "oz251.spv",
                SpirvTiledKind::OzakiResidueGemm { modulus: 251 },
            ),
        ];
        let mut spv_paths = Vec::new();
        for (fname, kind) in kinds {
            let glsl = emit_spirv_tiled_shader(&spec, kind, Some(&cert))?;
            let out_p = dir.join(fname);
            let bytes = compile_spirv_glsl_validated(&glsl, &out_p)?;
            assert!(bytes.starts_with(&SPIRV_MAGIC));
            validate_spirv_bytes(&bytes)?;
            spv_paths.push(out_p);
        }

        let mut corrupt = fs::read(&spv_paths[0])?;
        corrupt[20] ^= 0xFF;
        corrupt[21] ^= 0xFF;
        assert!(validate_spirv_bytes(&corrupt).is_err());

        let runner = dir.join("vk_mb_runner");
        compile_multiblock_vulkan_runner(VK_MULTIBLOCK_HARNESS_C, &runner)?;
        let out = Command::new(&runner).args(&spv_paths).output()?;
        let stdout = String::from_utf8(out.stdout)?;
        assert!(
            out.status.success(),
            "Vulkan multi-block failed:\n{stdout}\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(stdout.contains("RUST_VULKAN_MB_OK"));
        eprintln!("[r9_gpu_multiblock_vk_cuda] {stdout}");

        let (z, names, atoms) = simple_zir_module(21, false)?;
        let zir_spv = dir.join("zir_prog.spv");
        let launcher =
            compile_spirv_with_launcher(&z, &names, atoms, true, &zir_spv, ozaki_cert_bytes)?;
        assert_eq!(launcher, vulkan_launcher_path(&zir_spv));
        assert!(fs::read(&zir_spv)?.starts_with(&SPIRV_MAGIC));
        let l_out = Command::new(&launcher).output()?;
        assert!(l_out.status.success());
        assert_eq!(String::from_utf8(l_out.stdout)?.trim(), "42");
        assert_eq!(String::from_utf8(l_out.stderr)?.trim(), "nan-origins=0");

        let direct_runner = dir.join("zir_direct");
        compile_zir_vulkan_runner(&z, &names, atoms, false, &direct_runner, ozaki_cert_bytes)?;
        let d_out = Command::new(&direct_runner).arg(&zir_spv).output()?;
        assert!(d_out.status.success());
        assert_eq!(String::from_utf8(d_out.stdout)?.trim(), "42");

        let bad_spv = dir.join("bad.spv");
        fs::write(&bad_spv, b"not_spirv_at_all_1234")?;
        let bad_run = Command::new(&direct_runner).arg(&bad_spv).output()?;
        assert!(!bad_run.status.success());
        assert!(String::from_utf8(bad_run.stderr)?.contains("Vulkan:"));
        Ok::<_, Box<dyn Error>>(())
    })
}
