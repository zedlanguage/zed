//! Adversarial regression suite for `zed/backend/mop_verify/` (M1–M5) and
//! `zed/backend/mlir_llvm/` (G1–G7).

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{PackageConfig, RunConfig, SyntaxMode, run_workspace_jit};

type TestRes = Result<(), Box<dyn Error>>;
static NEXT_ID: AtomicU64 = AtomicU64::new(1);

fn repo() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .map_or_else(|| PathBuf::from("."), Path::to_path_buf)
}

fn eval_jit(tag: &str, mod_dir: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    let tmp = std::env::temp_dir().join(format!(
        "zed_mop_mlir_audit_{}_{}_{}",
        std::process::id(),
        seq,
        tag
    ));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp)?;
    let src_dir = repo().join(mod_dir);
    for ent in fs::read_dir(&src_dir)? {
        let p = ent?.path();
        if p.extension().and_then(|e| e.to_str()) == Some("zed")
            && let Some(name) = p.file_name()
        {
            fs::copy(&p, tmp.join(name))?;
        }
    }
    fs::write(
        tmp.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    let entry = tmp.join("audit_entry.zed");
    fs::write(&entry, entry_src)?;
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let out = run_workspace_jit(&entry, cfg, &RunConfig::default(), None);
    let _ = fs::remove_dir_all(&tmp);
    let res = out?;
    assert_eq!(res.live_objects, 0, "[{tag}] Perceus RC leak");
    Ok(res.surface)
}

/// M1: `a64_fields_ok` must reject non-zero unused operand fields so `a64_encode`/`a64_decode` is bijective.
#[test]
fn m01_a64_encode_rejects_nonzero_unused_fields() -> TestRes {
    let src = r#"
import a64.{A64_ADD_IMM, A64_RET, a64_encode, a64_inst};
main() -> int {
  r1 = match a64_encode(a64_inst(A64_RET, 1, 2, 3, 4, 5)) { #invalidInst -> 1, _ -> 0 };
  r2 = match a64_encode(a64_inst(A64_ADD_IMM, 1, 2, 99, 10, 99)) { #invalidInst -> 1, _ -> 0 };
  r1 * 10 + r2
}
"#;
    assert_eq!(eval_jit("m01", "zed/backend/mop_verify", src)?, "11");
    Ok(())
}

/// M2: `fact_at` must guard `0 <= reg <= 63` so negative `src1` cannot alias another PC's `PtrFact`.
#[test]
fn m02_check_fact_at_blocks_cross_pc_key_aliasing() -> TestRes {
    let src = r#"
import check.{MopHints, PtrFact, mop_check};
import mop.{MOP_LOAD, MOP_SET_REG, MOP_SYS, SYS_RET, mk_mop};
main() -> int {
  prog = [
    mk_mop(MOP_SET_REG, 63, -1, -1, 999, 1),
    mk_mop(MOP_SET_REG, 2, -1, -1, 0, 0),
    mk_mop(MOP_LOAD, 3, 2, -1, 0, 0),
    mk_mop(MOP_SYS, -1, -1, -1, 0, SYS_RET),
  ];
  hints = MopHints(
    region_lens: [64],
    facts: [
      PtrFact(pc: 0, reg: 63, region: 0, lo: 0, hi: 0, md: 0, res: 0),
      PtrFact(pc: 2, reg: 2, region: 0, lo: 0, hi: 0, md: 0, res: 0),
    ],
    live: [1, 1, 1, 1],
    callee_saved: 0,
  );
  match mop_check(prog, hints) { #hintMismatch -> 1, _ -> 0 }
}
"#;
    assert_eq!(eval_jit("m02", "zed/backend/mop_verify", src)?, "1");
    Ok(())
}

/// M3: `MOP_BRANCH` with `flag == 2` must be treated as conditional by both `ct_check` and `mop_check`.
#[test]
fn m03_branch_nonzero_flag_cannot_bypass_ct_or_mop_check() -> TestRes {
    let src = r#"
import check.{MopHints, PtrFact, mop_check};
import ct.{ct_check, ct_infer_hints};
import mop.{MOP_BRANCH, MOP_FLAGS, MOP_LOAD, MOP_SYS, SYS_RET, mk_mop};
main() -> int {
  prog = [
    mk_mop(MOP_FLAGS, -1, 1, 5, 0, 0),
    mk_mop(MOP_BRANCH, -1, -1, -1, 3, 2),
    mk_mop(MOP_LOAD, 2, 0, -1, 0, 0),
    mk_mop(MOP_SYS, -1, -1, -1, 0, SYS_RET),
  ];
  c1 = match ct_check(prog, ct_infer_hints(prog, 2), 2) { #ctViolation -> 1, _ -> 0 };
  hints = MopHints(
    region_lens: [64],
    facts: [PtrFact(pc: 2, reg: 0, region: 0, lo: 0, hi: 0, md: 0, res: 0)],
    live: [1, 1, 1, 1],
    callee_saved: 0,
  );
  c2 = match mop_check(prog, hints) { #hintMismatch -> 1, _ -> 0 };
  c1 * 10 + c2
}
"#;
    assert_eq!(eval_jit("m03", "zed/backend/mop_verify", src)?, "11");
    Ok(())
}

/// M4: `ct_step` must reject register indices outside `-1..=31` (no taint wipe/drop).
#[test]
fn m04_ct_step_rejects_out_of_range_gpr_indices() -> TestRes {
    let src = r#"
import ct.{ct_check, ct_infer_hints};
import mop.{MOP_BRANCH, MOP_FLAGS, MOP_LOAD, MOP_SET_REG, MOP_SYS, SYS_RET, mk_mop};
main() -> int {
  p_wipe = [
    mk_mop(MOP_FLAGS, -1, 1, 5, 0, 0),
    mk_mop(MOP_SET_REG, 32, -1, -1, 0, 1),
    mk_mop(MOP_BRANCH, -1, -1, -1, 4, 1),
    mk_mop(MOP_LOAD, 2, 0, -1, 0, 0),
    mk_mop(MOP_SYS, -1, -1, -1, 0, SYS_RET),
  ];
  p_drop = [
    mk_mop(MOP_SET_REG, 34, 1, -1, 0, 0),
    mk_mop(MOP_LOAD, 2, 34, -1, 0, 0),
    mk_mop(MOP_SYS, -1, -1, -1, 0, SYS_RET),
  ];
  r1 = match ct_check(p_wipe, ct_infer_hints(p_wipe, 2), 2) { #ctViolation -> 1, _ -> 0 };
  r2 = match ct_check(p_drop, ct_infer_hints(p_drop, 2), 2) { #ctViolation -> 1, _ -> 0 };
  r1 * 10 + r2
}
"#;
    assert_eq!(eval_jit("m04", "zed/backend/mop_verify", src)?, "11");
    Ok(())
}

/// M5: Out-of-bounds `SYS_CALL` target (`m.imm == -1`) must return `#cfgError` in `mop_check` and `ct_check`.
#[test]
fn m05_unresolved_sys_call_target_returns_cfg_error() -> TestRes {
    let src = r#"
import a64.{A64_BL, A64_RET, a64_encode, a64_inst};
import check.{MopHints, mop_check};
import ct.{ct_check, ct_infer_hints};
import pipeline.{cert_lower_a64};
main() -> int {
  w0 = a64_encode(a64_inst(A64_BL, 0, 0, 0, 999, 0)) else #invalidInst -> 0;
  w1 = a64_encode(a64_inst(A64_RET, 0, 0, 0, 0, 0)) else #invalidInst -> 0;
  prog = cert_lower_a64([w0, w1]) else #decodeError -> [];
  hints = MopHints(region_lens: [64], facts: [], live: [1, 1], callee_saved: 0);
  r1 = match mop_check(prog, hints) { #cfgError -> 1, _ -> 0 };
  r2 = match ct_check(prog, ct_infer_hints(prog, 0), 0) { #cfgError -> 1, _ -> 0 };
  r1 * 10 + r2
}
"#;
    assert_eq!(eval_jit("m05", "zed/backend/mop_verify", src)?, "11");
    Ok(())
}

/// G1: `lt_validate_zir_ops` must reject out-of-`i64` `aux` values on `ConstF64` (op 2) and `ScfFor` (op 13).
#[test]
fn g01_llvm_text_rejects_out_of_range_const_f64_and_scf_for() -> TestRes {
    let src = r#"
import llvm_text.{llvm_emit_module_text};
main() -> int {
  r1 = match llvm_emit_module_text(12, true, false, [2], [0], [0], [shl(1, 64)]) {
    #loweringRejected -> 1, _ -> 0
  };
  r2 = match llvm_emit_module_text(2, false, false, [1, 13], [0, 0], [0, 0], [0, shl(1, 64)]) {
    #loweringRejected -> 1, _ -> 0
  };
  r1 * 10 + r2
}
"#;
    assert_eq!(eval_jit("g01", "zed/backend/mlir_llvm", src)?, "11");
    Ok(())
}

/// G2: `mlir_emit_ti_func` must emit newline-separated MLIR ops with `func.return`, never `; return`.
#[test]
fn g02_mlir_intrinsics_uses_newline_and_func_return() -> TestRes {
    let src = r#"
import intrinsics.{mlir_emit_ti_func};
main() -> Utf8String = mlir_emit_ti_func(0, 1023, true, 8, false);
"#;
    let ir = eval_jit("g02", "zed/backend/mlir_llvm", src)?;
    assert!(!ir.contains(';'), "invalid `;` separator in MLIR: {ir}");
    assert!(
        ir.contains("func.return %r : f64"),
        "missing func.return: {ir}"
    );
    Ok(())
}

/// G3: `mlir_emit_ti_func` must emit `llvm.intr.ctlz` with `<{is_zero_poison = false}>`, not `llvm.ctlz.i64`.
#[test]
fn g03_mlir_intrinsics_bitops_use_llvm_intr_dialect_ops() -> TestRes {
    let src = r#"
import intrinsics.{mlir_emit_ti_func};
main() -> Utf8String = mlir_emit_ti_func(0, 1023, true, 1, true);
"#;
    let ir = eval_jit("g03", "zed/backend/mlir_llvm", src)?;
    assert!(
        ir.contains("llvm.intr.ctlz"),
        "expected llvm.intr.ctlz: {ir}"
    );
    assert!(
        ir.contains("is_zero_poison = false"),
        "expected is_zero_poison attr on ctlz: {ir}"
    );
    assert!(
        !ir.contains("llvm.ctlz.i64"),
        "invalid LLVM IR symbol in MLIR: {ir}"
    );
    Ok(())
}

/// G4: Crypto/CRC/SIMD intrinsics (`id = 17..=25`) must emit valid LLVM/MLIR arities, types, and op names.
#[test]
fn g04_mlir_intrinsics_crypto_and_simd_signatures_valid() -> TestRes {
    let src = r#"
import intrinsics.{mlir_emit_ti_func};
main() -> Utf8String {
  a = mlir_emit_ti_func(0, 8192, true, 21, true);
  b = mlir_emit_ti_func(1, 32768, true, 17, true);
  c = mlir_emit_ti_func(0, 4096, true, 20, true);
  d = mlir_emit_ti_func(0, 1023, true, 23, false);
  a ++ "\n---\n" ++ b ++ "\n---\n" ++ c ++ "\n---\n" ++ d
}
"#;
    let ir = eval_jit("g04", "zed/backend/mlir_llvm", src)?.replace("\\\"", "\"");
    let exp_pclmul = concat!(
        "llvm.call_intrinsic \"llvm.x86.pclmulqdq\"(%a, %b, %imm) : ",
        "(vector<2xi64>, vector<2xi64>, i8) -> vector<2xi64>"
    );
    assert!(ir.contains(exp_pclmul), "bad pclmulqdq lowering: {ir}");
    assert!(
        ir.contains("llvm.call_intrinsic \"llvm.aarch64.crc32cx\"(%a, %b) : (i32, i64) -> i32"),
        "bad crc32cx lowering: {ir}"
    );
    let exp_sha = concat!(
        "llvm.call_intrinsic \"llvm.x86.sha256rnds2\"(%a, %b, %c) : ",
        "(vector<4xi32>, vector<4xi32>, vector<4xi32>) -> vector<4xi32>"
    );
    assert!(ir.contains(exp_sha), "bad sha256rnds2 lowering: {ir}");
    assert!(
        !ir.contains("vector.utf8.swizzle"),
        "fabricated vector.utf8.swizzle op still present: {ir}"
    );
    Ok(())
}

/// G5: ROCm MLIR pipeline schedule must not reuse `%c0` as both `i32` and `index`.
#[test]
fn g05_rocm_pipeline_avoids_c0_ssa_type_conflict() -> TestRes {
    let src = r#"
import pipeline.{GpuPipelinePlan, pipeline_emit_mlir_schedule, pipeline_verify_and_plan};
main() -> Utf8String {
  pl = pipeline_verify_and_plan(11, 3, 4, 1, 1, 1, 4096, 0)
    else #pipelineRejected -> GpuPipelinePlan(backend_kind: -1)
    else #targetBlocker -> GpuPipelinePlan(backend_kind: -2);
  pipeline_emit_mlir_schedule(pl) else #targetBlocker -> "ERR"
}
"#;
    let ir = eval_jit("g05", "zed/backend/mlir_llvm", src)?;
    assert!(
        ir.contains("amdgpu.raw_buffer_load %gmem[%c0_i32]"),
        "ROCm raw_buffer_load must use i32 index %c0_i32, not index %c0: {ir}"
    );
    Ok(())
}

/// G6: CUDA `nvgpu.device_async_copy` on `f16` memrefs must copy `8` elements (16 B), not `16` (32 B).
#[test]
fn g06_cuda_device_async_copy_respects_16_byte_limit() -> TestRes {
    let src = r#"
import pipeline.{GpuPipelinePlan, pipeline_emit_mlir_schedule, pipeline_verify_and_plan};
main() -> Utf8String {
  pl = pipeline_verify_and_plan(10, 3, 4, 1, 1, 1, 4096, 1024)
    else #pipelineRejected -> GpuPipelinePlan(backend_kind: -1)
    else #targetBlocker -> GpuPipelinePlan(backend_kind: -2);
  pipeline_emit_mlir_schedule(pl) else #targetBlocker -> "ERR"
}
"#;
    let ir = eval_jit("g06", "zed/backend/mlir_llvm", src)?;
    assert!(
        ir.contains("nvgpu.device_async_copy %gmem[%c0], %smem[%c0], 8 :"),
        "expected 8 f16 elements (16 B) in nvgpu.device_async_copy: {ir}"
    );
    Ok(())
}

/// G7: `mma_plan_warp_tile` must satisfy `warps_m * warps_n == num_warps`.
#[test]
fn g07_mma_plan_warp_tile_factors_num_warps() -> TestRes {
    let src = r#"
import layout_gpu.{MmaTilePlan, mma_plan_warp_tile};
main() -> int {
  p = mma_plan_warp_tile(10, 1, 64, 64, 32, 8)
    else #invalidLayout -> MmaTilePlan(warps_m: -1, warps_n: -1)
    else #targetBlocker -> MmaTilePlan(warps_m: -2, warps_n: -2);
  p.warps_m * 100 + p.warps_n
}
"#;
    assert_eq!(eval_jit("g07", "zed/backend/mlir_llvm", src)?, "402");
    Ok(())
}
