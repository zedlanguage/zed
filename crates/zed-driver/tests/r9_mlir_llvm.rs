//! End-to-end verification of the pure-Zed MLIR/LLVM optimizing backend & GPU
//! dialect lowering suite (`R9-02b/mlir-llvm`):
//! - `zed/backend/mlir_llvm/targets.zed` (exhaustive `TargetProfile`/`TargetHooks`)
//! - `zed/backend/mlir_llvm/layout_gpu.zed` (GF(2) swizzle, 32-bank SMEM, MMA)
//! - `zed/backend/mlir_llvm/device_abi.zed` (`DeviceTypeEncoder` + `DLPack` v1.0)
//! - `zed/backend/mlir_llvm/pipeline.zed` (vendor-abstracted GPU `PipelineBackend`)
//! - `zed/backend/mlir_llvm.zed` (MLIR & LLVM IR lowering + strict IEEE / `@approx`
//!   / `@cryptosafe` enforcement)

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::CheckConfig;
use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::strategy::{ALL_TARGETS, LowerSupport, NumericCarrier, target_profile};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    compile_source_with_mode, format_word_surface, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::ffi_arena::{
    DLDataType, DLDataTypeCode, DLDeviceType, DLPACK_FLAG_BITMASK_IS_COPIED,
    DLPACK_FLAG_BITMASK_IS_SUBBYTE_TYPE_PADDED, DLPACK_FLAG_BITMASK_READ_ONLY,
    DLPACK_MAJOR_VERSION, DLPACK_MINOR_VERSION, MAX_DLPACK_RANK, compute_checked_tensor_span,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};
use zed_zir::layout::{SwizzleSpec, apply_gf2_masks};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const MODULE_PATHS: [&str; 6] = [
    "zed/backend/mlir_llvm/targets.zed",
    "zed/backend/mlir_llvm/layout_gpu.zed",
    "zed/backend/mlir_llvm/device_abi.zed",
    "zed/backend/mlir_llvm/pipeline.zed",
    "zed/backend/mlir_llvm.zed",
    "zed/backend/mlir_llvm/llvm_text.zed",
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag_name: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_mlir_llvm_{tag_name}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn read_zed_file(rel: &str) -> Result<String, Box<dyn Error>> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel);
    Ok(fs::read_to_string(path)?)
}

fn compile_checked_default(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    const { assert!(CheckConfig::DOT_ASSIGN.dot_assign) };
    let mut interner = zed_intern::Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    assert!(
        parsed.errors.is_empty(),
        "[{name}] parse errors: {:?}",
        parsed.errors
    );
    let fmt1 = format_source_canonical_with_mode(FileId(0), src, SyntaxMode::DotAssign)?;
    let fmt2 =
        format_source_canonical_with_mode(FileId(1), &fmt1.formatted, SyntaxMode::DotAssign)?;
    assert_eq!(
        fmt1.formatted, fmt2.formatted,
        "[{name}] formatter not idempotent"
    );
    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.as_slice().is_empty(),
        "[{name}] zed-check diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn compile_unit_jit(unit: &CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
    let elab = unit.elaborated().ok_or("missing elaborated unit")?;
    let cfg = JitConfig {
        atoms: unit.atoms,
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    Ok(JitModule::compile(&elab.module, &elab.rc_plan, cfg)?)
}

fn eval_jit_surface(name: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let unit = compile_checked_default(name, src)?;
    let jit = compile_unit_jit(&unit)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_entry_owned(&mut ctx)?;
    let rendered = {
        let w = out.as_ref(&ctx.heap)?;
        format_word_surface(&ctx, w, &unit.interner)
    };
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{name}] heap leak");
    Ok(rendered)
}

fn call_fn_surface(
    unit: &CompiledUnit,
    jit: &JitModule,
    fn_name: &str,
    args: &[OwnedWord],
) -> Result<String, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing symbol `{fn_name}`"))?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let refs: Vec<&OwnedWord> = args.iter().collect();
    let out = jit.call_by_name_owned(sym, &mut ctx, &refs)?;
    let rendered = {
        let w = out.as_ref(&ctx.heap)?;
        format_word_surface(&ctx, w, &unit.interner)
    };
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{fn_name}] heap leak");
    Ok(rendered)
}

fn verify_four_way_and_elf_audit(tag_name: &str, src: &str, expected: &str) -> TestRes {
    let unit = compile_checked_default(&format!("{tag_name}.zed"), src)?;
    let rep = verify_differential_with_mode(
        tag_name,
        src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.max_check_executions, 1, "[{tag_name}] duplicated check");
    assert_eq!(rep.kernel_canonical, expected, "[{tag_name}] kernel");
    assert_eq!(rep.jit_pre_pe_canonical, expected, "[{tag_name}] pre-PE");
    assert_eq!(rep.jit_post_pe_canonical, expected, "[{tag_name}] post-PE");
    assert_eq!(rep.aot_canonical, expected, "[{tag_name}] AOT");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag_name}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let residual = unit.residual().ok_or("missing residual ZIR")?;
    let obj = emit_module_object(
        &residual.residual_module,
        &residual.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());

    let tmp = TempDirGuard::new(tag_name)?;
    let exe_path = tmp.path().join(tag_name);
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym_name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym_name.to_ascii_lowercase().contains(bad),
                "[{tag_name}] compiler symbol `{sym_name}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{tag_name}] AOT run failed: {out:?}");
    assert_eq!(String::from_utf8(out.stdout)?.trim(), expected);
    Ok(())
}

#[test]
fn r9_mlir_llvm_all_five_modules_parse_format_and_check_cleanly() -> TestRes {
    for rel in MODULE_PATHS {
        let src = read_zed_file(rel)?;
        let loc = src.lines().count();
        assert!(loc <= 500, "{rel} exceeds 500 LOC budget ({loc} lines)");
        let fmt = format_source_canonical_with_mode(FileId(0), &src, SyntaxMode::DotAssign)?;
        assert!(!fmt.changed, "{rel}: CanonFmt(DotAssign) drift");
        let _ = compile_checked_default(rel, &src)?;
    }
    Ok(())
}

#[test]
fn r9_mlir_llvm_targets_exact_rust_strategy_parity() -> TestRes {
    let src = read_zed_file("zed/backend/mlir_llvm/targets.zed")?;
    let unit = compile_checked_default("targets.zed", &src)?;
    let jit = compile_unit_jit(&unit)?;

    let carriers = [
        (1_i64, NumericCarrier::I64),
        (2_i64, NumericCarrier::F64),
        (3_i64, NumericCarrier::F32),
        (4_i64, NumericCarrier::Fp8),
        (5_i64, NumericCarrier::FixedPoint),
        (6_i64, NumericCarrier::QuantI4),
    ];

    // Verify all 12 exhaustive Rust `TargetKind` profiles & all 6 `TargetHooks` carriers 1-to-1.
    for kind in ALL_TARGETS {
        let prof = target_profile(kind);
        let tid = i64::from(kind.tag());
        let name_out = call_fn_surface(&unit, &jit, "target_name", &[OwnedWord::int(tid)])?;
        assert_eq!(
            name_out,
            format!("\"{}\"", prof.name),
            "name mismatch for {kind:?}"
        );

        for (cid, carrier) in carriers {
            let expected = match prof.hooks.support_for(carrier) {
                LowerSupport::Native => "0",
                LowerSupport::VerifiedEmulation => "1",
                LowerSupport::TargetBlocker(_) => "2",
            };
            let got = call_fn_surface(
                &unit,
                &jit,
                "target_hook_support",
                &[OwnedWord::int(tid), OwnedWord::int(cid)],
            )?;
            assert_eq!(
                got, expected,
                "TargetHooks mismatch for ({kind:?}, {carrier:?})"
            );
        }
    }

    // Verify full field parity on CPU AVX-512 (2), CUDA (10), ROCm CDNA3 (11), Metal (12),
    // Vulkan SPIR-V (13), plus fail-closed bounds, port matrix, and lowering-plan checks.
    let probe = format!(
        "{src}\nmain() -> int = {{\n\
        p2 = target_profile_of(2) else #targetBlocker -> MlirTargetProfile(target_id: -1);\n\
        p10 = target_profile_of(10) else #targetBlocker -> MlirTargetProfile(target_id: -1);\n\
        p11 = target_profile_of(11) else #targetBlocker -> MlirTargetProfile(target_id: -1);\n\
        p12 = target_profile_of(12) else #targetBlocker -> MlirTargetProfile(target_id: -1);\n\
        p13 = target_profile_of(13) else #targetBlocker -> MlirTargetProfile(target_id: -1);\n\
        bad_t = target_hook_support(14, 1) else #targetBlocker -> -99;\n\
        bad_c = target_hook_support(10, 7) else #targetBlocker -> -98;\n\
        gpu_stdio = target_check_port(10, 0) else #targetBlocker -> -97;\n\
        gpu_buf = target_check_port(10, 6) else #targetBlocker -> -1;\n\
        cs_if = target_validate_pass(2, 8, true, true, 100) else #targetBlocker -> -96;\n\
        non_aff = target_validate_pass(10, 6, false, false, 100) else #targetBlocker -> -95;\n\
        mcu_fpu = target_validate_pass(7, 4, false, true, 100) else #targetBlocker -> -94;\n\
        low_tau = target_validate_pass(10, 5, false, true, 20) else #targetBlocker -> -93;\n\
        rank_srch = target_validate_pass(10, 10, false, true, 100) else #targetBlocker -> -92;\n\
        if p2.simd_lane_bits == 512 && p2.primary_backend == 2 && p2.dit_support == 1\n\
            && p10.warp_width == 32 && p10.fp8_support == 2 && p10.supports_f64\n\
            && p11.warp_width == 64 && p11.has_cdna3_fp8_fnuz && p11.simd_lane_bits == 2048\n\
            && !p12.supports_f64 && p12.flushes_subnormals && !p12.has_generic_addrspace\n\
            && p13.warp_width == 32 && p13.supports_f64 && !p13.has_generic_addrspace\n\
            && bad_t == -99 && bad_c == -98 && gpu_stdio == -97 && gpu_buf == 1\n\
            && cs_if == -96 && non_aff == -95 && mcu_fpu == -94 && low_tau == -93\n\
            && rank_srch == -92 {{ 0 }} else {{ -1 }}\n\
        }};\n"
    );
    assert_eq!(eval_jit_surface("r9_targets_probe", &probe)?, "0");
    Ok(())
}

#[test]
fn r9_mlir_llvm_layout_gpu_swizzle_bank_conflicts_and_mma() -> TestRes {
    let src = read_zed_file("zed/backend/mlir_llvm/layout_gpu.zed")?;
    let unit = compile_checked_default("layout_gpu.zed", &src)?;
    let jit = compile_unit_jit(&unit)?;

    // 1-to-1 GF(2) swizzle parity against Rust `zed_zir::layout::SwizzleSpec`.
    let specs = [(3_u8, 4_u8, 3_u8, 12_u8), (5, 2, 5, 12), (2, 1, 3, 8)];
    for (bits, base, shift, width) in specs {
        let rust_spec = SwizzleSpec::new(bits, base, shift, width)?;
        let masks = rust_spec.basis_masks();
        for x in [0_u64, 1, 7, 16, 33, 128, 255] {
            if x >= (1_u64 << width) {
                continue;
            }
            let rust_y = apply_gf2_masks(x, &masks);
            let zed_y = call_fn_surface(
                &unit,
                &jit,
                "swizzle_eval",
                &[
                    OwnedWord::int(x as i64),
                    OwnedWord::int(i64::from(bits)),
                    OwnedWord::int(i64::from(base)),
                    OwnedWord::int(i64::from(shift)),
                    OwnedWord::int(i64::from(width)),
                ],
            )?;
            assert_eq!(
                zed_y,
                rust_y.to_string(),
                "GF(2) swizzle mismatch for ({bits},{base},{shift},{width}) at x={x}"
            );
        }
    }

    // Bank-conflict rejection vs swizzle acceptance, involution, non-affine guard, & MMA tiles.
    let probe = format!(
        "{src}\nmain() -> int = {{\n\
        inv_ok = swizzle_verify_involution(5, 2, 5, 12, 64);\n\
        bad_sw = swizzle_eval(0, 4, 0, 2, 12) else #invalidLayout -> -10;\n\
        non_aff = layout_check_affine_stride(3) else #nonAffineLayout -> -11;\n\
        c_unsw = smem_col_bank_conflicts(32, 32, 4, 0, 0, 0, 0, 12) else #invalidLayout -> -1;\n\
        c_sw = smem_col_bank_conflicts(32, 32, 4, 0, 5, 2, 5, 12) else #invalidLayout -> -1;\n\
        tile_bad = smem_plan_tile(10, 32, 32, 4, 0, 0, 0, 12)\n\
            else #invalidLayout -> SmemTilePlan(max_bank_conflicts: -1)\n\
            else #bankConflict -> SmemTilePlan(max_bank_conflicts: -20)\n\
            else #targetBlocker -> SmemTilePlan(max_bank_conflicts: -30);\n\
        tile_ok = smem_plan_tile(10, 32, 32, 4, 5, 2, 5, 12)\n\
            else #invalidLayout -> SmemTilePlan(max_bank_conflicts: -1)\n\
            else #bankConflict -> SmemTilePlan(max_bank_conflicts: -2)\n\
            else #targetBlocker -> SmemTilePlan(max_bank_conflicts: -3);\n\
        mma_cuda = mma_plan_warp_tile(10, 1, 64, 64, 32, 8)\n\
            else #invalidLayout -> MmaTilePlan(isa_tag: -1)\n\
            else #targetBlocker -> MmaTilePlan(isa_tag: -2);\n\
        mma_rocm = mma_plan_warp_tile(11, 2, 64, 64, 64, 4)\n\
            else #invalidLayout -> MmaTilePlan(isa_tag: -1)\n\
            else #targetBlocker -> MmaTilePlan(isa_tag: -2);\n\
        mma_metal_f64 = mma_plan_warp_tile(12, 3, 32, 32, 16, 4)\n\
            else #invalidLayout -> MmaTilePlan(isa_tag: -1)\n\
            else #targetBlocker -> MmaTilePlan(isa_tag: -40);\n\
        mma_unbal = mma_plan_warp_tile(10, 1, 48, 8, 16, 2)\n\
            else #invalidLayout -> MmaTilePlan(isa_tag: -41)\n\
            else #targetBlocker -> MmaTilePlan(isa_tag: -2);\n\
        tile_oob_sw = smem_plan_tile(10, 64, 32, 4, 5, 2, 5, 12)\n\
            else #invalidLayout -> SmemTilePlan(max_bank_conflicts: -42)\n\
            else #bankConflict -> SmemTilePlan(max_bank_conflicts: -2)\n\
            else #targetBlocker -> SmemTilePlan(max_bank_conflicts: -3);\n\
        tile_col1_bad = smem_plan_tile(10, 16, 17, 2, 1, 0, 1, 13)\n\
            else #invalidLayout -> SmemTilePlan(max_bank_conflicts: -1)\n\
            else #bankConflict -> SmemTilePlan(max_bank_conflicts: -43)\n\
            else #targetBlocker -> SmemTilePlan(max_bank_conflicts: -3);\n\
        if inv_ok && bad_sw == -10 && non_aff == -11 && c_unsw == 32 && c_sw == 1\n\
            && tile_bad.max_bank_conflicts == -20 && tile_ok.max_bank_conflicts == 1 && !tile_ok.is_affine\n\
            && mma_cuda.isa_tag == 1 && mma_cuda.warp_width == 32 && mma_cuda.k_steps == 2\n\
            && mma_rocm.isa_tag == 5 && mma_rocm.warp_width == 64 && mma_rocm.k_steps == 2\n\
            && mma_metal_f64.isa_tag == -40 && mma_unbal.isa_tag == -41\n\
            && tile_oob_sw.max_bank_conflicts == -42 && tile_col1_bad.max_bank_conflicts == -43 {{ 0 }} else {{ -1 }}\n\
        }};\n"
    );
    assert_eq!(eval_jit_surface("r9_layout_gpu_probe", &probe)?, "0");
    Ok(())
}

#[test]
fn r9_mlir_llvm_device_abi_and_dlpack_exact_rust_parity() -> TestRes {
    let src = read_zed_file("zed/backend/mlir_llvm/device_abi.zed")?;
    let unit = compile_checked_default("device_abi.zed", &src)?;
    let jit = compile_unit_jit(&unit)?;

    // Exact DLPack v1.0 constants parity against `zed_rt::ffi_arena::dlpack`.
    assert_eq!(
        call_fn_surface(&unit, &jit, "dlpack_major_version", &[])?,
        DLPACK_MAJOR_VERSION.to_string()
    );
    assert_eq!(
        call_fn_surface(&unit, &jit, "dlpack_minor_version", &[])?,
        DLPACK_MINOR_VERSION.to_string()
    );
    assert_eq!(
        call_fn_surface(&unit, &jit, "dlpack_max_rank", &[])?,
        MAX_DLPACK_RANK.to_string()
    );
    assert_eq!(
        call_fn_surface(&unit, &jit, "dlpack_flag_read_only", &[])?,
        DLPACK_FLAG_BITMASK_READ_ONLY.to_string()
    );
    assert_eq!(
        call_fn_surface(&unit, &jit, "dlpack_flag_is_copied", &[])?,
        DLPACK_FLAG_BITMASK_IS_COPIED.to_string()
    );
    assert_eq!(
        call_fn_surface(&unit, &jit, "dlpack_flag_subbyte_padded", &[])?,
        DLPACK_FLAG_BITMASK_IS_SUBBYTE_TYPE_PADDED.to_string()
    );

    // Exact `DLDeviceType` mapping parity.
    for (tid, dev) in [
        (1_i64, DLDeviceType::Cpu),
        (10, DLDeviceType::Cuda),
        (11, DLDeviceType::Rocm),
        (12, DLDeviceType::Metal),
        (13, DLDeviceType::Vulkan),
    ] {
        let got = call_fn_surface(
            &unit,
            &jit,
            "dlpack_device_type_for_target",
            &[OwnedWord::int(tid)],
        )?;
        assert_eq!(got, (dev as u32).to_string());
    }

    // Exact `compute_checked_tensor_span` parity (rank-0, row-major, strided, zero-dim).
    let (_, span_rm) = compute_checked_tensor_span(DLDataType::F32, &[4, 8], None, 16)?;
    let (_, span_st) = compute_checked_tensor_span(DLDataType::F64, &[3, 5], Some(&[10, 2]), 8)?;
    let (_, span_z) = compute_checked_tensor_span(DLDataType::I32, &[4, 0, 8], None, 64)?;
    let (_, span_r0) = compute_checked_tensor_span(DLDataType::U8, &[], None, 12)?;
    let f32_code = DLDataTypeCode::Float as i64;
    let i32_code = DLDataTypeCode::Int as i64;
    let u8_code = DLDataTypeCode::UInt as i64;

    let probe = format!(
        "{src}\nmain() -> int = {{\n\
        s_cuda = device_encode_struct(10, [1, 7])\n\
            else #abiRejected -> DeviceStructLayout(total_size: -1)\n\
            else #targetBlocker -> DeviceStructLayout(total_size: -2);\n\
        s_rocm = device_encode_struct(11, [1, 7])\n\
            else #abiRejected -> DeviceStructLayout(total_size: -1)\n\
            else #targetBlocker -> DeviceStructLayout(total_size: -2);\n\
        s_vk = device_encode_struct(13, [1, 7])\n\
            else #abiRejected -> DeviceStructLayout(total_size: -1)\n\
            else #targetBlocker -> DeviceStructLayout(total_size: -2);\n\
        s_flat = device_encode_struct(10, [3])\n\
            else #abiRejected -> DeviceStructLayout(total_size: -1)\n\
            else #targetBlocker -> DeviceStructLayout(total_size: -2);\n\
        metal_f64 = device_encode_struct(12, [5])\n\
            else #abiRejected -> DeviceStructLayout(total_size: -1)\n\
            else #targetBlocker -> DeviceStructLayout(total_size: -50);\n\
        metal_gptr = device_encode_struct(12, [9])\n\
            else #abiRejected -> DeviceStructLayout(total_size: -1)\n\
            else #targetBlocker -> DeviceStructLayout(total_size: -51);\n\
        sp_rm = dlpack_checked_span({f32_code}, 32, 1, [4, 8], [], 16) else #invalidDlPack -> -1;\n\
        sp_st = dlpack_checked_span({f32_code}, 64, 1, [3, 5], [10, 2], 8) else #invalidDlPack -> -1;\n\
        sp_z = dlpack_checked_span({i32_code}, 32, 1, [4, 0, 8], [], 64) else #invalidDlPack -> -1;\n\
        sp_r0 = dlpack_checked_span({u8_code}, 8, 1, [], [], 12) else #invalidDlPack -> -1;\n\
        cap_cuda = dlpack_build_device_capsule(10, 0, {f32_code}, 32, 1, [4, 8], [], 16, {span_rm})\n\
            else #invalidDlPack -> DeviceDlPackDesc(flags: -1)\n\
            else #targetBlocker -> DeviceDlPackDesc(flags: -2);\n\
        cap_small = dlpack_build_device_capsule(10, 0, {f32_code}, 32, 1, [4, 8], [], 16, 32)\n\
            else #invalidDlPack -> DeviceDlPackDesc(flags: -60)\n\
            else #targetBlocker -> DeviceDlPackDesc(flags: -2);\n\
        cap_m64 = dlpack_build_device_capsule(12, 0, {f32_code}, 64, 1, [4], [], 0, 64)\n\
            else #invalidDlPack -> DeviceDlPackDesc(flags: -1)\n\
            else #targetBlocker -> DeviceDlPackDesc(flags: -61);\n\
        cap_m128 = dlpack_build_device_capsule(12, 0, {i32_code}, 128, 1, [4], [], 0, 64)\n\
            else #invalidDlPack -> DeviceDlPackDesc(flags: -1)\n\
            else #targetBlocker -> DeviceDlPackDesc(flags: -62);\n\
        cap_v128 = dlpack_build_device_capsule(13, 0, {u8_code}, 128, 1, [4], [], 0, 64)\n\
            else #invalidDlPack -> DeviceDlPackDesc(flags: -1)\n\
            else #targetBlocker -> DeviceDlPackDesc(flags: -63);\n\
        imp_zc = dlpack_import_mode(1, true);\n\
        imp_cp = dlpack_import_mode(0, true);\n\
        o_cuda = s_cuda.field_offsets[1] else #outOfBounds -> -1;\n\
        o_rocm = s_rocm.field_offsets[1] else #outOfBounds -> -1;\n\
        o_vk = s_vk.field_offsets[1] else #outOfBounds -> -1;\n\
        if o_cuda == 4 && s_cuda.total_size == 16 && s_cuda.struct_align == 4\n\
            && o_rocm == 16 && s_rocm.total_size == 32 && s_rocm.struct_align == 16\n\
            && o_vk == 16 && s_vk.total_size == 32 && s_vk.struct_align == 16\n\
            && s_flat.flattened_single_field && metal_f64.total_size == -50 && metal_gptr.total_size == -51\n\
            && sp_rm == {span_rm} && sp_st == {span_st} && sp_z == {span_z} && sp_r0 == {span_r0}\n\
            && cap_cuda.flags == 1 && cap_cuda.device_type == 2 && cap_cuda.required_bytes == {span_rm}\n\
            && cap_small.flags == -60 && cap_m64.flags == -61 && cap_m128.flags == -62 && cap_v128.flags == -63\n\
            && imp_zc == 0 && imp_cp == 1\n\
        {{ 0 }} else {{ -1 }}\n\
        }};\n"
    );
    assert_eq!(eval_jit_surface("r9_device_abi_probe", &probe)?, "0");
    Ok(())
}

#[test]
fn r9_mlir_llvm_pipeline_and_textual_ir_emission() -> TestRes {
    let pipe_src = read_zed_file("zed/backend/mlir_llvm/pipeline.zed")?;
    let mlir_src = read_zed_file("zed/backend/mlir_llvm.zed")?;
    let llvm_src = read_zed_file("zed/backend/mlir_llvm/llvm_text.zed")?;

    // 1. Verify vendor-abstracted GPU `PipelineBackend` emits vendor-specific schedules & fails closed.
    for (tid, ring, want_substr) in [
        (10, 4, "nvgpu.mbarrier.try_wait.parity"),
        (11, 4, "amdgpu.lds_barrier"),
        (12, 3, "metal::threadgroup_barrier"),
        (13, 3, "spirv.ControlBarrier"),
    ] {
        let sched_src = format!(
            "{pipe_src}\nmain() -> Utf8String = {{\n\
            pl = pipeline_verify_and_plan({tid}, 3, {ring}, 1, 1, 1, 4096, 1024)\n\
                else #pipelineRejected -> GpuPipelinePlan(backend_kind: -1)\n\
                else #targetBlocker -> GpuPipelinePlan(backend_kind: -2);\n\
            pipeline_emit_mlir_schedule(pl) else #targetBlocker -> \"ERR\"\n\
            }};\n"
        );
        let txt = eval_jit_surface(&format!("r9_pipe_t{tid}"), &sched_src)?;
        assert!(
            txt.contains(want_substr),
            "target {tid} schedule missing `{want_substr}`: {txt}"
        );
    }

    // Negative controls on PipelineBackend: non-GPU, ROCm non-pow2 ring, deadlock ring, CUDA 0 ticks, SMEM overflow.
    let pipe_neg = format!(
        "{pipe_src}\nmain() -> int = {{\n\
        a = pipeline_verify_and_plan(2, 3, 4, 1, 1, 1, 4096, 1024)\n\
            else #pipelineRejected -> GpuPipelinePlan(backend_kind: -1)\n\
            else #targetBlocker -> GpuPipelinePlan(backend_kind: -10);\n\
        b = pipeline_verify_and_plan(11, 3, 3, 1, 1, 1, 4096, 0)\n\
            else #pipelineRejected -> GpuPipelinePlan(backend_kind: -11)\n\
            else #targetBlocker -> GpuPipelinePlan(backend_kind: -2);\n\
        c = pipeline_verify_and_plan(10, 3, 2, 2, 2, 0, 4096, 1024)\n\
            else #pipelineRejected -> GpuPipelinePlan(backend_kind: -12)\n\
            else #targetBlocker -> GpuPipelinePlan(backend_kind: -2);\n\
        d = pipeline_verify_and_plan(10, 3, 4, 1, 1, 1, 4096, 0)\n\
            else #pipelineRejected -> GpuPipelinePlan(backend_kind: -13)\n\
            else #targetBlocker -> GpuPipelinePlan(backend_kind: -2);\n\
        e = pipeline_verify_and_plan(12, 2, 4, 1, 1, 1, 16384, 0)\n\
            else #pipelineRejected -> GpuPipelinePlan(backend_kind: -14)\n\
            else #targetBlocker -> GpuPipelinePlan(backend_kind: -2);\n\
        if a.backend_kind == -10 && b.backend_kind == -11 && c.backend_kind == -12\n\
            && d.backend_kind == -13 && e.backend_kind == -14 {{ 0 }} else {{ -1 }}\n\
        }};\n"
    );
    assert_eq!(eval_jit_surface("r9_pipe_neg", &pipe_neg)?, "0");

    // 2. Verify typed SSA textual MLIR & LLVM IR emission: strict IEEE vs @approx, Metal Ozaki II f64
    //    & matmul, @cryptosafe barriers, GPU dialects, type-consistent returns, and fail-closed checks.
    let mlir_strict = eval_jit_surface(
        "r9_mlir_strict",
        &format!(
            "{mlir_src}\nmain() -> Utf8String = mlir_emit_module_text(2, false, false, [2, 2, 7, 9, 1, 13, 14], [0, 0, 0, 2, 0, 4, 0], [0, 0, 1, 1, 0, 0, 0], [3, 4, 0, 0, 10, 8, 0]) else #loweringRejected -> \"E1\" else #cryptosafeViolation -> \"E2\" else #targetBlocker -> \"E3\";\n"
        ),
    )?;
    assert!(mlir_strict.contains("zed.strict_ieee = true"));
    assert!(mlir_strict.contains("arith.addf"));
    assert!(mlir_strict.contains("math.fma"));
    assert!(mlir_strict.contains("scf.for"));
    assert!(mlir_strict.contains("linalg.matmul"));
    assert!(mlir_strict.contains("func.return\\n"));
    assert!(!mlir_strict.contains("fastmath<"));

    let mlir_f64_ret = eval_jit_surface(
        "r9_mlir_f64_ret",
        &format!(
            "{mlir_src}\nmain() -> Utf8String = mlir_emit_module_text(2, false, false, [2, 2, 7, 8], [0, 0, 0, 2], [0, 0, 1, 1], [3, 4, 0, 0]) else #loweringRejected -> \"E1\" else #cryptosafeViolation -> \"E2\" else #targetBlocker -> \"E3\";\n"
        ),
    )?;
    assert!(mlir_f64_ret.contains("-> f64"));
    assert!(mlir_f64_ret.contains("func.return %v3 : f64"));

    let mlir_approx = eval_jit_surface(
        "r9_mlir_approx",
        &format!(
            "{mlir_src}\nmain() -> Utf8String = mlir_emit_module_text(10, true, false, [2, 2, 7, 1, 15, 16], [0, 0, 0, 0, 3, 4], [0, 0, 1, 0, 0, 3], [3, 4, 0, 5, 0, 0]) else #loweringRejected -> \"E1\" else #cryptosafeViolation -> \"E2\" else #targetBlocker -> \"E3\";\n"
        ),
    )?;
    assert!(mlir_approx.contains("gpu.module @zed_gpu_mod"));
    assert!(mlir_approx.contains("fastmath<contract,afn>"));
    assert!(mlir_approx.contains("arith.index_cast"));
    assert!(mlir_approx.contains("memref.load"));
    assert!(mlir_approx.contains("memref.store"));
    assert!(mlir_approx.contains("nvptx64-nvidia-cuda"));

    let mlir_gpu_launch_blocked = eval_jit_surface(
        "r9_mlir_gpu_launch_blocked",
        &format!(
            "{mlir_src}\nmain() -> Utf8String = mlir_emit_module_text(10, true, false, [1, 1, 17], [0, 0, 0], [0, 0, 1], [1, 2, 0]) else #loweringRejected -> \"E1\" else #cryptosafeViolation -> \"E2\" else #targetBlocker -> \"E3\";\n"
        ),
    )?;
    assert_eq!(mlir_gpu_launch_blocked, "\"E3\"");

    let mlir_metal_strict_blocked = eval_jit_surface(
        "r9_mlir_metal_strict_blocked",
        &format!(
            "{mlir_src}\nmain() -> Utf8String = mlir_emit_module_text(12, false, false, [2, 2, 7, 14], [0, 0, 0, 0], [0, 0, 1, 0], [3, 4, 0, 0]) else #loweringRejected -> \"E1\" else #cryptosafeViolation -> \"E2\" else #targetBlocker -> \"E3\";\n"
        ),
    )?;
    assert_eq!(mlir_metal_strict_blocked, "\"E3\"");

    let mlir_metal_f64 = eval_jit_surface(
        "r9_mlir_metal_f64",
        &format!(
            "{mlir_src}\nmain() -> Utf8String = mlir_emit_module_text(12, true, false, [2, 2, 7, 14], [0, 0, 0, 0], [0, 0, 1, 0], [3, 4, 0, 0]) else #loweringRejected -> \"E1\" else #cryptosafeViolation -> \"E2\" else #targetBlocker -> \"E3\";\n"
        ),
    )?;
    assert!(mlir_metal_f64.contains("@zed.ozaki2.add_f64"));
    assert!(mlir_metal_f64.contains("@zed.ozaki2.matmul_f64"));
    assert!(!mlir_metal_f64.contains("arith.addf"));
    assert!(!mlir_metal_f64.contains("memref<?x?xf64>"));

    let llvm_ct = eval_jit_surface(
        "r9_llvm_ct",
        &format!(
            "{mlir_src}\n{llvm_src}\nmain() -> Utf8String = llvm_emit_module_text(2, false, true, [1, 1, 11, 12], [0, 0, 0, 2], [0, 0, 1, 0], [7, 9, 0, 0]) else #loweringRejected -> \"E1\" else #cryptosafeViolation -> \"E2\" else #targetBlocker -> \"E3\";\n"
        ),
    )?;
    assert!(llvm_ct.contains("target triple ="));
    assert!(llvm_ct.contains("x86_64-unknown-linux-gnu"));
    assert!(llvm_ct.contains("define i64 @zed_entry"));
    assert!(llvm_ct.contains("ret i64 %t3"));
    assert!(llvm_ct.contains("@zed.ct.select.spectre_guard(i64 %t0, i64 %t0, i64 %t1)"));
    assert!(llvm_ct.contains("@zed.ct.wipe.barrier"));
    assert!(!llvm_ct.contains("contract afn"));

    let llvm_strict_cpu = eval_jit_surface(
        "r9_llvm_strict_cpu",
        &format!(
            "{mlir_src}\n{llvm_src}\nmain() -> Utf8String = llvm_emit_module_text(2, false, false, [2, 2, 7, 8], [0, 0, 0, 2], [0, 0, 1, 1], [3, 4, 0, 0]) else #loweringRejected -> \"E1\" else #cryptosafeViolation -> \"E2\" else #targetBlocker -> \"E3\";\n"
        ),
    )?;
    assert!(llvm_strict_cpu.contains("define double @zed_entry"));
    assert!(llvm_strict_cpu.contains("fadd double"));
    assert!(llvm_strict_cpu.contains("ret double %t3"));
    assert!(!llvm_strict_cpu.contains("contract afn"));

    let llvm_strict_gpu = eval_jit_surface(
        "r9_llvm_strict_gpu",
        &format!(
            "{mlir_src}\n{llvm_src}\nmain() -> Utf8String = llvm_emit_module_text(10, false, false, [2, 2, 7, 8], [0, 0, 0, 2], [0, 0, 1, 1], [3, 4, 0, 0]) else #loweringRejected -> \"E1\" else #cryptosafeViolation -> \"E2\" else #targetBlocker -> \"E3\";\n"
        ),
    )?;
    assert!(llvm_strict_gpu.contains("nvptx64-nvidia-cuda"));
    assert!(llvm_strict_gpu.contains("define void @zed_entry"));
    assert!(llvm_strict_gpu.contains("ret void"));

    // Negative controls on MLIR validator: @cryptosafe float/div/select/@approx/matmul/memref,
    // SSA i64/f64 operand mismatches, void SSA ref, negative scf.for trip count, MCU float/matmul, CPU GpuLaunch.
    let mlir_neg = format!(
        "{mlir_src}\nmain() -> int = {{\n\
        e1 = mlir_validate_zir_ops(2, true, true, [1], [0], [0], [1]) else #loweringRejected -> -1 else #cryptosafeViolation -> -21 else #targetBlocker -> -3;\n\
        e2 = mlir_validate_zir_ops(2, false, true, [1, 1, 6], [0, 0, 0], [0, 0, 1], [1, 2, 0]) else #loweringRejected -> -1 else #cryptosafeViolation -> -22 else #targetBlocker -> -3;\n\
        e3 = mlir_validate_zir_ops(2, false, true, [1, 1, 10], [0, 0, 0], [0, 0, 1], [1, 2, 0]) else #loweringRejected -> -1 else #cryptosafeViolation -> -23 else #targetBlocker -> -3;\n\
        e4 = mlir_validate_zir_ops(2, false, false, [1, 1, 16, 3], [0, 0, 0, 2], [0, 0, 1, 0], [1, 2, 0, 0]) else #loweringRejected -> -24 else #cryptosafeViolation -> -2 else #targetBlocker -> -3;\n\
        e5 = mlir_validate_zir_ops(2, false, false, [1, 13], [0, 0], [0, 0], [1, -5]) else #loweringRejected -> -25 else #cryptosafeViolation -> -2 else #targetBlocker -> -3;\n\
        e6 = mlir_validate_zir_ops(2, false, false, [1, 1, 17], [0, 0, 0], [0, 0, 1], [1, 2, 0]) else #loweringRejected -> -1 else #cryptosafeViolation -> -2 else #targetBlocker -> -26;\n\
        e7 = mlir_validate_zir_ops(7, false, false, [14], [0], [0], [0]) else #loweringRejected -> -1 else #cryptosafeViolation -> -2 else #targetBlocker -> -27;\n\
        e8 = mlir_validate_zir_ops(2, false, true, [14], [0], [0], [0]) else #loweringRejected -> -1 else #cryptosafeViolation -> -28 else #targetBlocker -> -3;\n\
        e9 = mlir_validate_zir_ops(2, false, true, [1, 15], [0, 0], [0, 0], [0, 0]) else #loweringRejected -> -1 else #cryptosafeViolation -> -29 else #targetBlocker -> -3;\n\
        e10 = mlir_validate_zir_ops(2, false, true, [1, 16], [0, 0], [0, 0], [0, 0]) else #loweringRejected -> -1 else #cryptosafeViolation -> -30 else #targetBlocker -> -3;\n\
        e11 = mlir_validate_zir_ops(2, false, false, [2, 1, 3], [0, 0, 0], [0, 0, 1], [1, 2, 0]) else #loweringRejected -> -31 else #cryptosafeViolation -> -2 else #targetBlocker -> -3;\n\
        e12 = mlir_validate_zir_ops(2, false, false, [2, 13], [0, 0], [0, 0], [1, 4]) else #loweringRejected -> -32 else #cryptosafeViolation -> -2 else #targetBlocker -> -3;\n\
        e13 = mlir_validate_zir_ops(2, false, false, [2, 15], [0, 0], [0, 0], [1, 0]) else #loweringRejected -> -33 else #cryptosafeViolation -> -2 else #targetBlocker -> -3;\n\
        if e1 == -21 && e2 == -22 && e3 == -23 && e4 == -24 && e5 == -25 && e6 == -26 && e7 == -27\n\
            && e8 == -28 && e9 == -29 && e10 == -30 && e11 == -31 && e12 == -32 && e13 == -33 {{ 0 }} else {{ -1 }}\n\
        }};\n"
    );
    assert_eq!(eval_jit_surface("r9_mlir_neg", &mlir_neg)?, "0");
    Ok(())
}

#[test]
fn r9_mlir_llvm_composed_4way_differential_parity_and_elf_audit() -> TestRes {
    let mut combined = String::new();
    for rel in MODULE_PATHS {
        combined.push_str(&read_zed_file(rel)?);
        combined.push_str("\n\n");
    }
    combined.push_str(
        r#"
main() -> (int, int, int, int, int) = {
    p10 = target_profile_of(10) else #targetBlocker -> MlirTargetProfile(target_id: -1);
    tile = smem_plan_tile(10, 32, 32, 4, 5, 2, 5, 12)
        else #invalidLayout -> SmemTilePlan(smem_bytes: -1)
        else #bankConflict -> SmemTilePlan(smem_bytes: -2)
        else #targetBlocker -> SmemTilePlan(smem_bytes: -3);
    mma = mma_plan_warp_tile(10, 1, 64, 64, 32, 8)
        else #invalidLayout -> MmaTilePlan(k_steps: -1)
        else #targetBlocker -> MmaTilePlan(k_steps: -2);
    abi = device_encode_struct(11, [1, 7])
        else #abiRejected -> DeviceStructLayout(total_size: -1)
        else #targetBlocker -> DeviceStructLayout(total_size: -2);
    cap = dlpack_build_device_capsule(10, 0, 2, 32, 1, [32, 32], [], 0, 4096)
        else #invalidDlPack -> DeviceDlPackDesc(required_bytes: -1)
        else #targetBlocker -> DeviceDlPackDesc(required_bytes: -2);
    pl = pipeline_verify_and_plan(10, 3, 4, 1, 1, 1, 4096, 1024)
        else #pipelineRejected -> GpuPipelinePlan(sync_op_count: -1)
        else #targetBlocker -> GpuPipelinePlan(sync_op_count: -2);
    sc = mlir_llvm_self_check();
    (
        p10.warp_width * 100 + mma.k_steps,
        tile.smem_bytes + tile.max_bank_conflicts,
        abi.total_size * 100 + cap.flags,
        pl.sync_op_count * 10000 + cap.required_bytes,
        if sc > 0 { 1 } else { 0 },
    )
};
"#,
    );
    // p10.warp_width(32)*100 + mma.k_steps(2) = 3202
    // tile.smem_bytes(4096) + max_bank_conflicts(1) = 4097
    // abi.total_size(32)*100 + cap.flags(1) = 3201
    // pl.sync_op_count(9)*10000 + cap.required_bytes(4096) = 94096
    // sc > 0 -> 1
    verify_four_way_and_elf_audit(
        "r9_mlir_llvm_composed",
        &combined,
        "tuple:(int:3202,int:4097,int:3201,int:94096,int:1)",
    )
}
