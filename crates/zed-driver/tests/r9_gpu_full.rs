//! End-to-end verification of `R9-02b` (`zed/backend/gpu_full/`):
//! 1. `CanonFmt(DotAssign)` 0-drift, `<= 500` LOC, `<= 110` cols, 0-warning check across all 9 modules.
//! 2. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!    `0` compiler symbols, `0` RPATHs, `live_objects() == 0`) covering quantization (`i1`..`bf16`,
//!    CDNA3 FNUZ, OCP `MXFP4`/`MXFP8`, max-ULP audit), Ozaki II `BilinearCert` + CRT emulation,
//!    multi-block tile/WMMA/occupancy planning, DLPack v1.0, and CUDA/Vulkan shader emission.
//! 3. Cross-verification of `ozaki_cert.zed` bilinear tensors against Rust `zed_verify::verify_bilinear_cert`.
//! 4. Live `nvcc -arch=sm_86` compilation & execution on the host NVIDIA RTX 3050 GPU (`64x64` multi-block
//!    `__shared__` tiled GEMM, quantized `i4` & `fp8` GEMM + `MXFP8` dequant, Ozaki II `BilinearCert`-gated
//!    INT8 CRT `fp64` matmul, warp-shuffle reduction, dynamic NaN-origin capture, and DLPack checks).
//! 5. Vulkan GLSL 450 -> `glslc` -> `spirv-val` validation, fail-closed invalid-shader/SPIR-V mutation
//!    controls, and live Vulkan compute dispatch on the host RTX 3050 GPU.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    check_standalone_elf, emit_module_object, find_disallowed_symbols, link_executable,
};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    compile_source_with_mode, format_word_surface, inspect_elf64, verify_differential_with_mode,
};
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::{
    SyntaxMode, check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};
use zed_verify::{
    BilinearCert, FactorEntry, Grade, RingScope, TensorEntry, karatsuba_2limb_cert,
    toom_cook_3way_cert, verify_bilinear_cert,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const MODULE_PATHS: [&str; 11] = [
    "zed/backend/gpu_full/quant_formats.zed",
    "zed/backend/gpu_full/quant_microscale.zed",
    "zed/backend/gpu_full/ozaki_cert.zed",
    "zed/backend/gpu_full/ozaki_emulate.zed",
    "zed/backend/gpu_full/tile_schedule.zed",
    "zed/backend/gpu_full/dlpack.zed",
    "zed/backend/gpu_full/cuda_emit.zed",
    "zed/backend/gpu_full/cuda_ozaki_emit.zed",
    "zed/backend/gpu_full/spirv_emit.zed",
    "zed/backend/gpu_full/kernel_verify.zed",
    "zed/backend/gpu_full/ptx_cuda_verify.zed",
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_gpu_full_{tag}_{}_{}",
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
    Ok(fs::read_to_string(
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join(rel),
    )?)
}

fn read_all_modules_concat() -> Result<String, Box<dyn Error>> {
    let mut combined = String::new();
    for rel in MODULE_PATHS {
        combined.push_str(&read_zed_file(rel)?);
        combined.push('\n');
    }
    Ok(combined)
}

fn compile_dot_assign(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.as_slice().is_empty(),
        "[{name}] zed-check diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn compile_jit(name: &str, src: &str) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let unit = compile_dot_assign(name, src)?;
    let elab = unit.elaborated().ok_or("missing elaborated unit")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    Ok((unit, jit))
}

fn invoke_jit(
    u: &CompiledUnit,
    jit: &JitModule,
    name: &str,
    ctx: &mut RtContext,
    owned: Vec<OwnedWord>,
) -> Result<OwnedWord, Box<dyn Error>> {
    let sym = u
        .interner
        .get(name)
        .ok_or_else(|| format!("missing `{name}`"))?;
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let out = jit.call_by_name_owned(sym, ctx, &refs)?;
    for a in owned {
        ctx.heap.release(a)?;
    }
    Ok(out)
}
fn finish_surf(
    u: &CompiledUnit,
    mut ctx: RtContext,
    out: OwnedWord,
    name: &str,
) -> Result<String, Box<dyn Error>> {
    let s = format_word_surface(&ctx, out.as_ref(&ctx.heap)?, &u.interner);
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{name}] heap leak");
    Ok(s)
}
fn call_jit_surface(
    u: &CompiledUnit,
    jit: &JitModule,
    name: &str,
    args: &[i64],
) -> Result<String, Box<dyn Error>> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let owned: Vec<OwnedWord> = args.iter().map(|&v| OwnedWord::int(v)).collect();
    let out = invoke_jit(u, jit, name, &mut ctx, owned)?;
    finish_surf(u, ctx, out, name)
}
fn call_jit_words(
    u: &CompiledUnit,
    jit: &JitModule,
    name: &str,
    words: &[i64],
) -> Result<String, Box<dyn Error>> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let owned: Vec<OwnedWord> = words.iter().map(|&v| OwnedWord::int(v)).collect();
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for o in owned {
        ctx.heap.release(o)?;
    }
    let out = invoke_jit(u, jit, name, &mut ctx, vec![arr])?;
    finish_surf(u, ctx, out, name)
}
fn call_jit_str_arg(
    u: &CompiledUnit,
    jit: &JitModule,
    name: &str,
    arg: &str,
) -> Result<String, Box<dyn Error>> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let sw = ctx.heap.alloc_rope_str_owned(arg)?;
    let out = invoke_jit(u, jit, name, &mut ctx, vec![sw])?;
    finish_surf(u, ctx, out, name)
}
fn call_jit_raw_string(
    u: &CompiledUnit,
    jit: &JitModule,
    name: &str,
    args: &[i64],
) -> Result<String, Box<dyn Error>> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let owned: Vec<OwnedWord> = args.iter().map(|&v| OwnedWord::int(v)).collect();
    let out = invoke_jit(u, jit, name, &mut ctx, owned)?;
    let raw = ctx
        .heap
        .inspect_rope_to_string(out.as_ref(&ctx.heap)?)
        .map_err(|e| format!("{e:?}"))?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{name}] heap leak");
    Ok(raw)
}
fn parse_surface_int_vec(rendered: &str) -> Result<Vec<i64>, Box<dyn Error>> {
    let inner = rendered
        .trim()
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or("bad list")?;
    if inner.trim().is_empty() {
        return Ok(Vec::new());
    }
    inner
        .split(',')
        .map(|t| t.trim().parse::<i64>().map_err(Into::into))
        .collect()
}
fn flat_to_sparse_factors(rows: u32, rank: u32, flat: &[i64]) -> Vec<FactorEntry> {
    (0..rank)
        .flat_map(|r| {
            (0..rows).filter_map(move |i| {
                let v = flat[(i * rank + r) as usize];
                (v != 0).then(|| FactorEntry::new(r, i, v))
            })
        })
        .collect()
}
fn poly_mul_target(dim_l: u32) -> Vec<TensorEntry> {
    (0..dim_l)
        .flat_map(|i| (0..dim_l).map(move |j| TensorEntry::new(i, j, i + j, 1)))
        .collect()
}

fn verify_four_way_and_elf_audit(
    tag: &str,
    src: &str,
    expected_canonical: &str,
    expected_surface: &str,
) -> TestRes {
    let unit = compile_dot_assign(&format!("{tag}.zed"), src)?;
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(
        (
            &rep.kernel_canonical,
            &rep.jit_pre_pe_canonical,
            &rep.jit_post_pe_canonical,
            &rep.aot_canonical
        ),
        (
            &expected_canonical.to_owned(),
            &expected_canonical.to_owned(),
            &expected_canonical.to_owned(),
            &expected_canonical.to_owned()
        ),
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let residual = unit.residual().ok_or("missing residual ZIR")?;
    let aot_cfg = AotConfig {
        atoms: unit.atoms,
        opt_level: OptLevel::Speed,
        output_mode: AotOutputMode::PrintResult,
        emit_dwarf: false,
        ..AotConfig::default()
    };
    let obj = emit_module_object(
        &residual.residual_module,
        &residual.residual_rc_plan,
        None,
        Some(&unit.interner),
        &aot_cfg,
    )?;
    assert!(
        !extract_elf_symbol_records(&obj.bytes)?.is_empty()
            && extract_elf_rpaths(&obj.bytes)?.is_empty()
    );
    let tmp = TempDirGuard::new(tag)?;
    let mut link_cfg = LinkConfig::new(tmp.path().join(tag));
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    let elf_bytes = fs::read(&linked.path)?;
    let summary = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        summary.total_bytes < MAX_STANDALONE_AOT_BYTES
            && find_disallowed_symbols(&elf_bytes, COMPILER_SYMBOL_DENYLIST)?.is_empty()
            && extract_elf_rpaths(&elf_bytes)?.is_empty()
    );
    let info = inspect_elf64(&elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        assert!(
            !COMPILER_SYMBOL_DENYLIST
                .iter()
                .any(|b| sym.to_ascii_lowercase().contains(b))
        );
    }
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success() && String::from_utf8(out.stdout)?.trim() == expected_canonical);
    let elab = unit.elaborated().ok_or("missing elaborated unit")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let res = jit.call_entry_owned(&mut ctx)?;
    assert_eq!(finish_surf(&unit, ctx, res, tag)?, expected_surface);
    eprintln!(
        "[r9_gpu_full] 4-way + ELF OK: {tag} ({} B < 1 MB, 0 compiler syms, live=0)",
        summary.total_bytes
    );
    Ok(())
}

#[test]
fn r9_gpu_full_all_modules_parse_format_loc_and_check_cleanly() -> TestRes {
    let mut combined = String::new();
    for (idx, rel) in MODULE_PATHS.iter().enumerate() {
        let src = read_zed_file(rel)?;
        assert!(src.lines().count() <= 500, "{rel} > 500 LOC");
        for (lno, line) in src.lines().enumerate() {
            assert!(line.chars().count() <= 110, "{rel}:{} > 110 cols", lno + 1);
        }
        let fid = FileId(idx as u32);
        let (mut i1, mut i2) = (zed_intern::Interner::new(), zed_intern::Interner::new());
        let p1 = parse_module_with_mode(fid, &src, &mut i1, SyntaxMode::DotAssign);
        assert!(p1.errors.is_empty(), "[{rel}] parse: {:?}", p1.errors);
        let f1 = format_source_canonical_with_mode(fid, &src, SyntaxMode::DotAssign)?;
        let f2 = format_source_canonical_with_mode(fid, &f1.formatted, SyntaxMode::DotAssign)?;
        assert!(
            f1.formatted == f2.formatted && f1.formatted == src,
            "[{rel}] non-canonical DotAssign"
        );
        let p2 = parse_module_with_mode(fid, &f1.formatted, &mut i2, SyntaxMode::DotAssign);
        check_modules_structurally_equal_with_mode(
            &p1.arena,
            &i1,
            &p1.top_decls,
            &p2.arena,
            &i2,
            &p2.top_decls,
            SyntaxMode::DotAssign,
        )?;
        let _ = compile_dot_assign(rel, &src)?;
        combined.push_str(&src);
        combined.push('\n');
    }
    let _ = compile_dot_assign("gpu_full_combined.zed", &combined)?;
    Ok(())
}

#[test]
fn r9_gpu_full_ozaki_bilinear_cert_rust_cross_check() -> TestRes {
    let src = read_zed_file("zed/backend/gpu_full/ozaki_cert.zed")?;
    let (unit, jit) = compile_jit("ozaki_cert.zed", &src)?;
    for alpha in 1_i64..=4 {
        let dim_l = call_jit_surface(&unit, &jit, "oz_limbs_for", &[alpha])?.parse::<u32>()?;
        let rank = call_jit_surface(&unit, &jit, "oz_rank_for", &[alpha])?.parse::<u32>()?;
        let scale = call_jit_surface(&unit, &jit, "oz_scale_for", &[alpha])?.parse::<i64>()?;
        let u_flat = parse_surface_int_vec(&call_jit_surface(&unit, &jit, "oz_u_for", &[alpha])?)?;
        let v_flat = parse_surface_int_vec(&call_jit_surface(&unit, &jit, "oz_v_for", &[alpha])?)?;
        let w_flat = parse_surface_int_vec(&call_jit_surface(&unit, &jit, "oz_w_for", &[alpha])?)?;
        let cert = BilinearCert {
            dim_a: dim_l,
            dim_b: dim_l,
            dim_c: 2 * dim_l - 1,
            rank_count: rank,
            scale: Int::from(scale),
            target: poly_mul_target(dim_l),
            u: flat_to_sparse_factors(dim_l, rank, &u_flat),
            v: flat_to_sparse_factors(dim_l, rank, &v_flat),
            w: flat_to_sparse_factors(2 * dim_l - 1, rank, &w_flat),
        };
        let report = verify_bilinear_cert(&cert)?;
        assert_eq!(report.grade, Grade::Proved);
        if scale == 1 {
            assert_eq!(report.ring_scope, RingScope::AllCommutativeRings);
        } else {
            assert_eq!(
                report.ring_scope,
                RingScope::RequiresInvertibleScale(Int::from(scale))
            );
        }
        if alpha == 2 {
            assert_eq!(cert, karatsuba_2limb_cert());
        } else if alpha == 3 {
            assert_eq!(cert, toom_cook_3way_cert());
        }
        let mut tampered = cert;
        tampered.w[0].value = Int::from(99);
        assert!(verify_bilinear_cert(&tampered).is_err());
    }
    Ok(())
}

const FOUR_WAY_QUANT_OZ_MAIN: &str = r#"
local unwrap_qf_i(r: int | QfError) -> int = match r {
  (#unknownFormat | #silentPrecisionDowngrade | #storageOnlyCarrier | #cryptosafeViolation | #invalidCode | #fixedOverflow | #invalidPackInput) -> -99, v -> v,
};
main() -> int {
  w_a = unwrap_qf_i(qf_pack_i1([1, -1, 1, 1, -1, 1, -1, -1])); w_b = unwrap_qf_i(qf_pack_i1([1, -1, -1, 1, -1, 1, 1, -1]));
  dot_i1 = unwrap_qf_i(qf_i1_xnor_popcnt_dot(w_a, w_b, 8));
  b_i2 = unwrap_qf_i(qf_pack_i2_byte(-2, -1, 0, 1)); u_i2: [int] = if b_i2 >= 0 && b_i2 <= 255 then qf_unpack_i2_byte(b_i2) else [];
  b_i4 = unwrap_qf_i(qf_pack_i4_byte(-7, 6)); u_i4: [int] = if b_i4 >= 0 && b_i4 <= 255 then qf_unpack_i4_byte(b_i4) else [];
  q_i8 = unwrap_qf_i(qf_quant_i8(1.5, 0.25)); fx_ok = unwrap_qf_i(qf_fixed_quantize(16384, 0, 1, 15));
  fx_ovf = match qf_fixed_quantize(40000, 0, 1, 15) { #fixedOverflow -> true, _ -> false };
  ufx_ok = unwrap_qf_i(qf_ufixed_quantize(512, 1, 8, 8));
  fp4_v = match qf_float_decode(6, qf_float_encode(6, 3.5)) { (#unknownFormat | #silentPrecisionDowngrade | #storageOnlyCarrier | #cryptosafeViolation | #invalidCode | #fixedOverflow | #invalidPackInput) -> 0.0, v -> v };
  fp4_exact = match qf_float_decode(6, qf_float_encode(6, 3.0)) { (#unknownFormat | #silentPrecisionDowngrade | #storageOnlyCarrier | #cryptosafeViolation | #invalidCode | #fixedOverflow | #invalidPackInput) -> 0.0, v -> v };
  fp6_len = match qf_pack_fp6_quad(1, 17, 42, 63) { (#unknownFormat | #silentPrecisionDowngrade | #storageOnlyCarrier | #cryptosafeViolation | #invalidCode | #fixedOverflow | #invalidPackInput) -> 0, bs -> bs.len };
  no_alias = !qf_aliasing_compatible(9, 11) && qf_float_encode(9, 1.5) != qf_float_encode(11, 1.5);
  pol_rej = match qf_check_policy(9, false, false, false) { #silentPrecisionDowngrade -> true, _ -> false }
    && match qf_check_policy(6, true, false, true) { #storageOnlyCarrier -> true, _ -> false }
    && match qf_check_policy(9, true, true, false) { #cryptosafeViolation -> true, _ -> false };
  ok_qf = dot_i1 == 4 && (u_i2[0] else #outOfBounds -> 0) == -2 && (u_i4[0] else #outOfBounds -> 0) == -7
    && (u_i4[1] else #outOfBounds -> 0) == 6 && q_i8 == 6 && fx_ok == 16384 && fx_ovf && ufx_ok == 256
    && fp4_v == 4.0 && fp4_exact == 3.0 && fp6_len == 3 && no_alias && pol_rej;
  b32 = loop j { initial out: [f64] = []; while j < 32; out' = out.push(if j mod 2 == 0 then 1.5 else -0.75); out' };
  mx8 = qm_mxfp8_quantize_pack(b32) else #invalidBlock -> QmMxBlock(kind: 0, e8m0_scale: 0, packed_bytes: []);
  dq8 = qm_mxfp8_unpack_dequant(mx8) else #invalidBlock -> [];
  ulp_ok = match qm_verify_ulp_bounds(b32, dq8, 3, 1.0, true) { (#invalidBlock | #invalidScale | #invalidUlpBudget | #nonFiniteSample | #ulpBoundExceeded | #silentPrecisionDowngrade) -> false, a -> a.passed && a.sample_count == 32 && a.max_f64_ulps == 0 };
  ulp_rej = match qm_verify_ulp_bounds(b32, dq8, 3, 1.0, false) { #silentPrecisionDowngrade -> true, _ -> false };
  ok_qm = mx8.packed_bytes.len == 32 && dq8.len == 32 && ulp_ok && ulp_rej;
  oz_ok = match oz_verify_builtin(5, 1) { (#silentPrecisionDowngrade | #cryptosafeViolation | #targetBlocker | #invalidTableShape | #nonCoprimeModuli | #insufficientLimbs | #invalidGarnerInverse | #invalidBilinearCert) -> false, vc -> vc.accum_bits == 31 && vc.modulus_count == 16 && vc.cert_digest > 0 };
  oz_blk = match oz_verify_builtin(5, 2) { #targetBlocker -> true, _ -> false } && match oz_verify_builtin(2, 2) { #targetBlocker -> true, _ -> false };
  m16 = oz_moduli_for(1); g16 = oz_garner_invs(m16);
  oz_tamp = match oz_verify_table_cert(5, 1, m16.slice(0, 4), oz_garner_invs(m16.slice(0, 4)), 65536, 53, 1, 1, 1, [1], [1], [1]) { #insufficientLimbs -> true, _ -> false };
  dot_oz = oze_certified_fp64_dot([1.5, -2.25, 4.0], [2.0, 4.0, 0.5], m16, g16, false, true, true) else #silentPrecisionDowngrade -> 0.0 else #unverifiedOzakiCert -> 0.0 else #invalidTableShape -> 0.0;
  dot_rej = match oze_certified_fp64_dot([1.0], [1.0], m16, g16, false, false, true) { #unverifiedOzakiCert -> true, _ -> false };
  g0 = if qf_float_encode(9, 1.0 / 0.0) == 127 && qf_float_encode(9, -1.0 / 0.0) == 255 then 1 else 0;
  z32 = loop j { initial out: [int] = []; while j < 32; out' = out.push(128); out' };
  dq_nz: [f64] = qm_mxfp8_unpack_dequant(QmMxBlock(kind: 1, e8m0_scale: 127, packed_bytes: z32)) else #invalidBlock -> [];
  nz0 = dq_nz[0] else #outOfBounds -> 1.0;
  g1 = if nz0 == 0.0 && 1.0 / nz0 < 0.0 then 2 else 0;
  g2 = match qm_verify_ulp_bounds([5.0e-324], [1.0e-323], 52, 2.0, true) { (#invalidBlock | #invalidScale | #invalidUlpBudget | #nonFiniteSample | #ulpBoundExceeded | #silentPrecisionDowngrade) -> 0, a -> if a.passed then 4 else 0 };
  g3 = match oze_certified_fp64_dot([0.0 / 0.0], [1.0], m16, g16, false, true, true) { #invalidTableShape -> 8, _ -> 0 };
  g4 = match oze_certified_fp64_dot([1.0 / 0.0], [1.0], m16, g16, false, true, true) { #invalidTableShape -> 16, _ -> 0 };
  g5 = match oze_garner_reconstruct([3, 5], [1, -3], [1, 2]) { #invalidTableShape -> 32, _ -> 0 };
  m17 = m16.push(163);
  g6 = match oz_verify_table_cert(5, 1, m17, oz_garner_invs(m17), 65536, 53, 1, 1, 1, [1], [1], [1]) { #invalidTableShape -> 64, _ -> 0 };
  g7 = match oze_certified_fp64_dot([100.0], [100.0], [3, 5], [1, 2], false, true, true) { #invalidTableShape -> 128, _ -> 0 };
  g8 = match qf_quant_i8(1.0 / 0.0, 1.0) { #invalidCode -> 256, _ -> 0 };
  b500 = loop j { initial out: [f64] = []; while j < 32; out' = out.push(if j == 0 then 500.0 else -0.0); out' };
  mx500 = qm_mxfp8_quantize_pack(b500) else #invalidBlock -> QmMxBlock(kind: 1, e8m0_scale: 0, packed_bytes: []);
  pb500: [int] = mx500.packed_bytes;
  b_ovf = loop j { initial out: [f64] = []; while j < 32; out' = out.push(1.0e100); out' };
  g9 = if mx500.e8m0_scale == 128 && (pb500[1] else #outOfBounds -> 0) == 128
    && match qm_mxfp8_quantize_pack(b_ovf) { #invalidBlock -> true, _ -> false } then 512 else 0;
  if ok_qf && ok_qm && oz_ok && oz_blk && oz_tamp && dot_oz == -4.0 && dot_rej then g0 + g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8 + g9 else -1
}
"#;

const FOUR_WAY_SCHED_DLP_MAIN: &str = r#"
main() -> int {
  m16 = oz_moduli_for(1); g16 = oz_garner_invs(m16);
  sc_ok = match ts_plan_gemm_schedule(1, 64, 64, 64, 1, 16, 16, 16, 4, true, -1) { (#invalidTileShape | #smemLimitExceeded | #regLimitExceeded | #bankConflict | #invalidWmmaShape) -> false, sc -> sc.grid_x == 4 && sc.grid_y == 4 && sc.stages == 2 && sc.bank_conflicts_a == 1 };
  wm_ok = match ts_plan_wmma_16x16x16(1, 64, 64, 32, 1, true) { (#invalidWmmaShape | #smemLimitExceeded) -> false, w -> w.mma_m == 16 && w.k_steps == 2 };
  dl_ok = match dlp_build_managed(DlDevice(device_type: 2, device_id: 0), DlDataType(code: 2, bits: 32, lanes: 1), [64, 64], [], 0, 16384, 0) {
    (#invalidDevice | #invalidDtype | #unsupportedDeviceDtype | #invalidShape | #invalidStride | #bufferTooSmall | #mutableBroadcastAlias | #invalidDlPackHeader) -> false,
    mt -> {
      words = dlp_encode_managed_words(mt);
      ok_w = match dlp_verify_encoded_words(words, 16384) { (#invalidDevice | #invalidDtype | #unsupportedDeviceDtype | #invalidShape | #invalidStride | #bufferTooSmall | #mutableBroadcastAlias | #invalidDlPackHeader) -> false, v -> v > 0 };
      bad_w = words.set(0, 999) else #outOfBounds -> [];
      rej_w = match dlp_verify_encoded_words(bad_w, 16384) { #invalidDlPackHeader -> true, _ -> false };
      mt.is_c_contiguous && mt.is_zero_copy && ok_w && rej_w
    },
  };
  cu_rej = match cu_oz_emit_crt_gemm_f64(CuOzakiSpec(tile_m: 16, tile_n: 16, tile_k: 16, pad_a: 1, pad_b: 1, cert_verified: false, moduli: m16, garner_invs: g16)) { #unverifiedOzakiCert -> true, _ -> false };
  spv_rej = match spv_emit_ozaki_residue_gemm_glsl(SpvKernelSpec(local_x: 16, local_y: 16, tile_k: 16, pad_smem: 1, reduce_local_x: 128, ozaki_cert_verified: false, ozaki_modulus: 251)) { #unverifiedOzakiCert -> true, _ -> false };
  h0 = match cu_oz_validate_spec(CuOzakiSpec(tile_m: 16, tile_n: 16, tile_k: 16, pad_a: 1, pad_b: 1, cert_verified: true, moduli: [0], garner_invs: [1])) { #invalidOzakiTable -> 1, _ -> 0 };
  h1 = match cu_oz_validate_spec(CuOzakiSpec(tile_m: 16, tile_n: 16, tile_k: 16, pad_a: 1, pad_b: 1, cert_verified: true, moduli: [3, 5], garner_invs: [1, 4])) { #invalidOzakiTable -> 2, _ -> 0 };
  h2 = match ts_plan_warp_reduce(1, 2048, 128, 4) { (#invalidTileShape | #smemLimitExceeded) -> 0, p -> if p.grid_blocks == 16 then 4 else 0 };
  h3 = if !dlp_is_c_contiguous([-2], [1]) && !dlp_is_c_contiguous([1], [-5]) && !dlp_is_f_contiguous([1], [-5]) && dlp_is_c_contiguous([0, 4], [999, 999]) then 8 else 0;
  h4 = match dlp_build_managed(DlDevice(device_type: 2, device_id: 0), DlDataType(code: 2, bits: 32, lanes: 1), [4], [-1], 0, 64, 0) { #invalidStride -> 16, _ -> 0 };
  h5 = match dlp_span_and_elems(DlDataType(code: 2, bits: 0, lanes: 1), [4], [1], 0) { #invalidShape -> 32, _ -> 0 };
  h6 = match cu_validate_spec(CuKernelSpec(tile_m: 16, tile_n: 16, tile_k: 16, pad_a: 0, pad_b: 0, block_reduce_threads: 128, enable_nan_origin: false)) { #invalidTileSpec -> 64, _ -> 0 };
  h7 = match spv_validate_spec(SpvKernelSpec(local_x: 5, local_y: 5, tile_k: 16, pad_smem: 1, reduce_local_x: 128, ozaki_cert_verified: true, ozaki_modulus: 251)) { #invalidWorkgroup -> 128, _ -> 0 };
  f64_dt = DlDataType(code: 2, bits: 64, lanes: 1); cu0 = DlDevice(device_type: 2, device_id: 0);
  h8 = match dlp_build_managed(cu0, f64_dt, [4], [1], 3, 256, 0) { #invalidStride -> 256, _ -> 0 };
  h9 = match dlp_build_managed(cu0, f64_dt, [10000000000, 10000000000], [], 0, 1000, 0) { #invalidShape -> 512, _ -> 0 };
  h10 = if match dlp_build_managed(cu0, f64_dt, [4, 4], [2, 1], 0, 256, 0) { #mutableBroadcastAlias -> true, _ -> false }
    && match dlp_build_managed(cu0, f64_dt, [3, 3], [4, 2], 0, 256, 0) { #mutableBroadcastAlias -> true, _ -> false }
    && match dlp_build_managed(cu0, f64_dt, [4, 4], [0, 1], 0, 256, 0) { #mutableBroadcastAlias -> true, _ -> false }
    && match dlp_build_managed(cu0, f64_dt, [4, 4], [2, 1], 0, 256, 1) { (#invalidDevice | #invalidDtype | #unsupportedDeviceDtype | #invalidShape | #invalidStride | #bufferTooSmall | #mutableBroadcastAlias | #invalidDlPackHeader) -> false, _ -> true }
    && match dlp_build_managed(cu0, f64_dt, [4], [1], 0, 64, 16) { #invalidDlPackHeader -> true, _ -> false }
    && match oze_dot_int8_crt([1000], [1000], [7], [1]) { #invalidTableShape -> true, _ -> false }
    && match oz_verify_table_cert(5, 1, m16, g16, 65536, 1000, 1, 1, 1, [1], [1], [1]) { #invalidTableShape -> true, _ -> false }
    && qf_float_encode(11, -0.0) == 0 && qf_float_encode(11, -1.0 / 0.0) == 128 && qf_float_encode(11, 0.0 / 0.0) == 128 then 1024 else 0;
  if sc_ok && wm_ok && dl_ok && cu_rej && spv_rej then h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 + h10 else -1
}
"#;

#[test]
fn r9_gpu_full_four_way_parity_and_elf_audit() -> TestRes {
    let all = read_all_modules_concat()?;
    let src_qo = format!("{all}\n{FOUR_WAY_QUANT_OZ_MAIN}");
    verify_four_way_and_elf_audit("r9_gpu_full_quant_ozaki", &src_qo, "int:1023", "1023")?;
    let src_sd = format!("{all}\n{FOUR_WAY_SCHED_DLP_MAIN}");
    verify_four_way_and_elf_audit("r9_gpu_full_sched_dlpack_emit", &src_sd, "int:2047", "2047")?;
    let spv_src = format!(
        "{}\nmain() -> int = kv_spirv_r8_self_check();\n",
        read_zed_file("zed/backend/gpu_full/kernel_verify.zed")?
    );
    verify_four_way_and_elf_audit("r9_gpu_full_spirv_verify", &spv_src, "int:63", "63")?;
    let kv_src = format!(
        "{}\nmain() -> int = kv_cr4_self_check();\n",
        read_zed_file("zed/backend/gpu_full/ptx_cuda_verify.zed")?
    );
    verify_four_way_and_elf_audit("r9_gpu_full_ptx_cuda_verify", &kv_src, "int:4095", "4095")
}

const EMIT_DRIVER_ZED: &str = r#"
emit_live_cuda_bundle(enable_nan: int) -> Utf8String {
  m16 = oz_moduli_for(1);
  g16 = oz_garner_invs(m16);
  verified = match oz_verify_builtin(5, 1) {
    #silentPrecisionDowngrade -> false, #cryptosafeViolation -> false, #targetBlocker -> false,
    #invalidTableShape -> false, #nonCoprimeModuli -> false, #insufficientLimbs -> false,
    #invalidGarnerInverse -> false, #invalidBilinearCert -> false, _vc -> true,
  };
  core_spec = CuKernelSpec(
    tile_m: 16, tile_n: 16, tile_k: 16, pad_a: 1, pad_b: 1,
    block_reduce_threads: 128, enable_nan_origin: enable_nan != 0,
  );
  oz_spec = CuOzakiSpec(
    tile_m: 16, tile_n: 16, tile_k: 16, pad_a: 1, pad_b: 1,
    cert_verified: verified, moduli: m16, garner_invs: g16,
  );
  core = cu_emit_core_module(core_spec) else #invalidTileSpec -> "" else #smemLimitExceeded -> "";
  oz = cu_oz_emit_crt_gemm_f64(oz_spec)
    else #invalidTileSpec -> "" else #unverifiedOzakiCert -> "" else #invalidOzakiTable -> "";
  core ++ oz
}

emit_live_spv_shader(kind: int) -> Utf8String {
  spec = SpvKernelSpec(
    local_x: 16, local_y: 16, tile_k: 16, pad_smem: 1,
    reduce_local_x: 128, ozaki_cert_verified: true, ozaki_modulus: 251,
  );
  res = if kind == 0 { spv_emit_tiled_gemm_glsl(spec) } else if kind == 1 {
    spv_emit_quant_i4_gemm_glsl(spec)
  } else if kind == 2 { spv_emit_workgroup_reduce_glsl(spec) } else if kind == 3 {
    spv_emit_ozaki_residue_gemm_glsl(spec)
  } else if kind == 4 { spv_emit_divergent_barrier_mutation() } else if kind >= 5
    && kind <= 10 { spv_emit_r8_adversarial_glsl(kind) } else { spv_emit_invalid_shader_mutation() };
  match res {
    #invalidWorkgroup -> "", #smemLimitExceeded -> "",
    #unverifiedOzakiCert -> "", #invalidOzakiModulus -> "", s -> s,
  }
}

check_live_mxfp8_block0_scale(_unused: int) -> int {
  vals = loop j {
    initial out: [f64] = [];
    while j < 32;
    v = if j mod 4 == 0 then 3.0 else if j mod 4 == 1 then -2.5 else if j mod 4 == 2 then 1.5 else -0.5;
    out' = out.push(v);
    out'
  };
  blk = qm_mxfp8_quantize_pack(vals) else #invalidBlock -> QmMxBlock(kind: 1, e8m0_scale: 127, packed_bytes: []);
  deq = qm_mxfp8_unpack_dequant(blk) else #invalidBlock -> [];
  if blk.packed_bytes.len == 32 && deq.len == 32 then blk.e8m0_scale else -1
}
"#;

const CUDA_HOST_HARNESS: &str = r#"
#include <stdio.h>
#include <stdlib.h>
#include <vector>
#include <cmath>
#define CK(c) do { cudaError_t e = (c); if (e != cudaSuccess) { fprintf(stderr, "CUDA %s:%d\n", cudaGetErrorString(e), __LINE__); return 2; } } while(0)

static float host_fp8(uint8_t b) {
  int e = (b >> 3) & 0xF, m = b & 0x7;
  if (e == 0 && m == 0) return 0.0f;
  float mag = (e == 0) ? ldexpf((float)m, -9) : ldexpf((float)(8 + m), e - 10);
  return (b & 0x80u) ? -mag : mag;
}

int main() {
  cudaDeviceProp prop{}; CK(cudaGetDeviceProperties(&prop, 0));
  ZedNanOrigin* d_nan = nullptr; CK(cudaMalloc(&d_nan, sizeof(ZedNanOrigin)));
  const int M = 64, N = 64, K = 64; std::vector<float> hA(M * K), hB(K * N), hC(M * N, 0.0f);
  for (int i = 0; i < M * K; ++i) hA[i] = ((i * 7 + 3) % 15 - 7) * 0.25f;
  for (int i = 0; i < K * N; ++i) hB[i] = ((i * 11 + 5) % 13 - 6) * 0.5f;
  float *dA, *dB, *dC; CK(cudaMalloc(&dA, M * K * 4)); CK(cudaMalloc(&dB, K * N * 4)); CK(cudaMalloc(&dC, M * N * 4));
  CK(cudaMemcpy(dA, hA.data(), M * K * 4, cudaMemcpyHostToDevice)); CK(cudaMemcpy(dB, hB.data(), K * N * 4, cudaMemcpyHostToDevice));
  CK(cudaMemset(d_nan, 0, sizeof(ZedNanOrigin)));
  zed_tiled_gemm_f32<<<dim3(4, 4), dim3(16, 16)>>>(dA, dB, dC, M, N, K, d_nan); CK(cudaDeviceSynchronize());
  CK(cudaMemcpy(hC.data(), dC, M * N * 4, cudaMemcpyDeviceToHost));
  ZedNanOrigin h_nan{}; CK(cudaMemcpy(&h_nan, d_nan, sizeof(ZedNanOrigin), cudaMemcpyDeviceToHost));
  for (int r = 0; r < M; ++r) for (int c = 0; c < N; ++c) { float ref = 0.0f; for (int k = 0; k < K; ++k) ref = fmaf(hA[r * K + k], hB[k * N + c], ref); if (hC[r * N + c] != ref) return 3; }
  if (h_nan.recorded != 0u) return 3;
  int pcols = (N + 1) / 2; std::vector<uint8_t> hBi4(K * pcols); std::vector<float> hSc(N);
  for (int c = 0; c < N; ++c) hSc[c] = 0.125f * (float)((c % 4) + 1);
  for (int k = 0; k < K; ++k) for (int pc = 0; pc < pcols; ++pc) { int lo = ((k * 3 + pc * 5) % 15) - 7, hi = ((k * 7 + pc * 2 + 1) % 15) - 7; hBi4[k * pcols + pc] = (uint8_t)((lo & 0xF) | ((hi & 0xF) << 4)); }
  uint8_t* dBi4; float* dSc; CK(cudaMalloc(&dBi4, hBi4.size())); CK(cudaMalloc(&dSc, N * 4));
  CK(cudaMemcpy(dBi4, hBi4.data(), hBi4.size(), cudaMemcpyHostToDevice)); CK(cudaMemcpy(dSc, hSc.data(), N * 4, cudaMemcpyHostToDevice));
  zed_quant_i4_gemm_f32<<<dim3(4, 4), dim3(16, 16)>>>(dA, dBi4, dSc, dC, M, N, K, d_nan); CK(cudaDeviceSynchronize()); CK(cudaMemcpy(hC.data(), dC, M * N * 4, cudaMemcpyDeviceToHost));
  for (int r = 0; r < M; ++r) for (int c = 0; c < N; ++c) { float ref = 0.0f; for (int k = 0; k < K; ++k) { uint8_t pb = hBi4[k * pcols + (c >> 1)]; int nib = (c & 1) ? ((pb >> 4) & 0xF) : (pb & 0xF); ref = fmaf(hA[r * K + k], (float)((nib >= 8) ? (nib - 16) : nib) * hSc[c], ref); } if (hC[r * N + c] != ref) return 4; }
  const uint8_t lut[8] = {0x38, 0x3C, 0x40, 0x44, 0xB8, 0xBC, 0xC0, 0x30}; std::vector<uint8_t> hA8(M * K), hB8(K * N);
  for (int i = 0; i < M * K; ++i) hA8[i] = lut[(i * 5 + 1) & 7]; for (int i = 0; i < K * N; ++i) hB8[i] = lut[(i * 3 + 2) & 7];
  uint8_t *dA8, *dB8; CK(cudaMalloc(&dA8, hA8.size())); CK(cudaMalloc(&dB8, hB8.size()));
  CK(cudaMemcpy(dA8, hA8.data(), hA8.size(), cudaMemcpyHostToDevice)); CK(cudaMemcpy(dB8, hB8.data(), hB8.size(), cudaMemcpyHostToDevice));
  zed_quant_fp8_gemm_f32<<<dim3(4, 4), dim3(16, 16)>>>(dA8, dB8, dC, M, N, K, d_nan); CK(cudaDeviceSynchronize()); CK(cudaMemcpy(hC.data(), dC, M * N * 4, cudaMemcpyDeviceToHost));
  for (int r = 0; r < M; ++r) for (int c = 0; c < N; ++c) { float ref = 0.0f; for (int k = 0; k < K; ++k) ref = fmaf(host_fp8(hA8[r * K + k]), host_fp8(hB8[k * N + c]), ref); if (hC[r * N + c] != ref) return 5; }
  const int nblk = 8; std::vector<uint8_t> hMxP(nblk * 32), hMxS(nblk); std::vector<float> hMxO(nblk * 32);
  for (int b = 0; b < nblk; ++b) { hMxS[b] = (uint8_t)(124 + b); for (int j = 0; j < 32; ++j) hMxP[b * 32 + j] = lut[(b * 7 + j) & 7]; }
  uint8_t *dMxP, *dMxS; float* dMxO; CK(cudaMalloc(&dMxP, hMxP.size())); CK(cudaMalloc(&dMxS, nblk)); CK(cudaMalloc(&dMxO, hMxO.size() * 4));
  CK(cudaMemcpy(dMxP, hMxP.data(), hMxP.size(), cudaMemcpyHostToDevice)); CK(cudaMemcpy(dMxS, hMxS.data(), nblk, cudaMemcpyHostToDevice));
  zed_mxfp8_dequant_f32<<<dim3(4), dim3(64)>>>(dMxP, dMxS, dMxO, nblk); CK(cudaDeviceSynchronize()); CK(cudaMemcpy(hMxO.data(), dMxO, hMxO.size() * 4, cudaMemcpyDeviceToHost));
  for (int i = 0; i < nblk * 32; ++i) if (hMxO[i] != host_fp8(hMxP[i]) * ldexpf(1.0f, (int)hMxS[i >> 5] - 127)) return 6;

  // (c) Ozaki II BilinearCert-verified INT8 CRT fp64 matmul (32x32x32 across 2x2 blocks).
  const int OM = 32, ON = 32, OK = 32, FB = 20;
  std::vector<int64_t> hOA(OM * OK), hOB(OK * ON); std::vector<double> hOC(OM * ON);
  for (int i = 0; i < OM * OK; ++i) hOA[i] = (int64_t)((i * 197 + 13) % 4001 - 2000) * 1024LL + (i % 97);
  for (int i = 0; i < OK * ON; ++i) hOB[i] = (int64_t)((i * 131 + 29) % 3001 - 1500) * 1024LL - (i % 89);
  int64_t *dOA, *dOB; double* dOC;
  CK(cudaMalloc(&dOA, hOA.size() * 8)); CK(cudaMalloc(&dOB, hOB.size() * 8)); CK(cudaMalloc(&dOC, hOC.size() * 8));
  CK(cudaMemcpy(dOA, hOA.data(), hOA.size() * 8, cudaMemcpyHostToDevice));
  CK(cudaMemcpy(dOB, hOB.data(), hOB.size() * 8, cudaMemcpyHostToDevice));
  zed_ozaki2_crt_gemm_f64<<<dim3(2, 2), dim3(16, 16)>>>(dOA, dOB, dOC, OM, ON, OK, FB, d_nan);
  CK(cudaDeviceSynchronize()); CK(cudaMemcpy(hOC.data(), dOC, hOC.size() * 8, cudaMemcpyDeviceToHost));
  for (int r = 0; r < OM; ++r) for (int c = 0; c < ON; ++c) {
    __int128 acc = 0; for (int k = 0; k < OK; ++k) acc += (__int128)hOA[r * OK + k] * (__int128)hOB[k * ON + c];
    if (hOC[r * ON + c] != ldexp((double)acc, -2 * FB)) return 7;
  }

  // (d) Multi-block 32-lane __shfl_down_sync warp reduction (2048 elems across 16 blocks).
  const int RN = 2048, RBLK = 16;
  std::vector<float> hRIn(RN), hROut(RBLK); float cpu_sum = 0.0f, gpu_sum = 0.0f;
  for (int i = 0; i < RN; ++i) { hRIn[i] = (float)((i % 9) - 4) * 0.5f; cpu_sum += hRIn[i]; }
  float *dRIn, *dROut; CK(cudaMalloc(&dRIn, RN * 4)); CK(cudaMalloc(&dROut, RBLK * 4));
  CK(cudaMemcpy(dRIn, hRIn.data(), RN * 4, cudaMemcpyHostToDevice));
  zed_warp_reduce_sum_f32<<<RBLK, 128>>>(dRIn, dROut, RN, d_nan);
  CK(cudaDeviceSynchronize()); CK(cudaMemcpy(hROut.data(), dROut, RBLK * 4, cudaMemcpyDeviceToHost));
  for (int b = 0; b < RBLK; ++b) gpu_sum += hROut[b];
  if (gpu_sum != cpu_sum) return 8;

  // (e) Dynamic NaN-origin capture on live RTX 3050 (inject NaN at row 17, col 3).
  hA[17 * K + 3] = NAN;
  CK(cudaMemcpy(dA, hA.data(), M * K * 4, cudaMemcpyHostToDevice));
  CK(cudaMemset(d_nan, 0, sizeof(ZedNanOrigin)));
  zed_tiled_gemm_f32<<<dim3(4, 4), dim3(16, 16)>>>(dA, dB, dC, M, N, K, d_nan);
  CK(cudaDeviceSynchronize()); CK(cudaMemcpy(&h_nan, d_nan, sizeof(ZedNanOrigin), cudaMemcpyDeviceToHost));
  if (h_nan.recorded != 1u || h_nan.stage_id != 1 || (h_nan.elem_idx / N) != 17) return 9;

  // (f) Non-multiple-of-tile-size live RTX 3050 guards (37x43x29 GEMM/i4, 21x19x25 Ozaki, 500 warp, -0.0 FP8).
  hA[17 * K + 3] = 1.25f; CK(cudaMemcpy(dA, hA.data(), M * K * 4, cudaMemcpyHostToDevice));
  zed_tiled_gemm_f32<<<dim3(3, 3), dim3(16, 16)>>>(dA, dB, dC, 37, 43, 29, d_nan);
  zed_ozaki2_crt_gemm_f64<<<dim3(2, 2), dim3(16, 16)>>>(dOA, dOB, dOC, 21, 19, 25, FB, d_nan);
  zed_warp_reduce_sum_f32<<<4, 128>>>(dRIn, dROut, 500, d_nan);
  hMxP[0] = 0x80; hMxS[0] = 127; CK(cudaMemcpy(dMxP, hMxP.data(), 32, cudaMemcpyHostToDevice));
  CK(cudaMemcpy(dMxS, hMxS.data(), 1, cudaMemcpyHostToDevice));
  zed_mxfp8_dequant_f32<<<1, 32>>>(dMxP, dMxS, dMxO, 1); CK(cudaDeviceSynchronize());
  CK(cudaMemcpy(hC.data(), dC, 37 * 43 * 4, cudaMemcpyDeviceToHost));
  CK(cudaMemcpy(hOC.data(), dOC, 21 * 19 * 8, cudaMemcpyDeviceToHost));
  CK(cudaMemcpy(hROut.data(), dROut, 16, cudaMemcpyDeviceToHost));
  CK(cudaMemcpy(hMxO.data(), dMxO, 4, cudaMemcpyDeviceToHost));
  for (int r = 0; r < 37; ++r) for (int c = 0; c < 43; ++c) {
    float ref = 0.0f; for (int k = 0; k < 29; ++k) ref = fmaf(hA[r * 29 + k], hB[k * 43 + c], ref);
    if (hC[r * 43 + c] != ref) return 10;
  }
  for (int r = 0; r < 21; ++r) for (int c = 0; c < 19; ++c) {
    __int128 acc = 0; for (int k = 0; k < 25; ++k) acc += (__int128)hOA[r * 25 + k] * (__int128)hOB[k * 19 + c];
    if (hOC[r * 19 + c] != ldexp((double)acc, -2 * FB)) return 11;
  }
  float c500 = 0.0f, g500 = hROut[0] + hROut[1] + hROut[2] + hROut[3];
  for (int i = 0; i < 500; ++i) c500 += hRIn[i];
  if (g500 != c500 || !std::signbit(hMxO[0]) || hMxO[0] != 0.0f) return 12;

  printf("CUDA_LIVE_OK gpu=%s sm=%d%d gemm_err=0 i4_err=0 fp8_err=0 mxfp8=ok ozaki2_err=0 warp_sum=%.1f nan_row=%d\n",
         prop.name, prop.major, prop.minor, gpu_sum, h_nan.elem_idx / N);
  return 0;
}
"#;

#[test]
fn r9_gpu_full_live_cuda_rtx3050_execution() -> TestRes {
    let nvcc = Path::new("/opt/cuda-13.5/bin/nvcc");
    assert!(nvcc.exists(), "expected nvcc at {}", nvcc.display());
    let src = format!("{}\n{EMIT_DRIVER_ZED}", read_all_modules_concat()?);
    let (unit, jit) = compile_jit("gpu_full_cuda_emit_driver.zed", &src)?;

    let emitted_cu = call_jit_raw_string(&unit, &jit, "emit_live_cuda_bundle", &[1])?;
    let syms = "zed_tiled_gemm_f32 zed_quant_i4_gemm_f32 zed_quant_fp8_gemm_f32 zed_mxfp8_dequant_f32 zed_ozaki2_crt_gemm_f64 zed_warp_reduce_sum_f32 atomicCAS(&rec->recorded";
    for sym in syms.split_whitespace() {
        assert!(emitted_cu.contains(sym), "missing `{sym}` in emitted CUDA");
    }
    let no_nan = call_jit_raw_string(&unit, &jit, "emit_live_cuda_bundle", &[0])?;
    assert!(!no_nan.contains("atomicCAS"));
    let mx_scale =
        call_jit_surface(&unit, &jit, "check_live_mxfp8_block0_scale", &[0])?.parse::<i64>()?;
    assert!((118..=132).contains(&mx_scale));
    let tmp = TempDirGuard::new("cuda_live")?;
    let (cu_path, ptx_path, exe_path) = (
        tmp.path().join("zed_gpu_full_live.cu"),
        tmp.path().join("zed_gpu_full_live.ptx"),
        tmp.path().join("zed_gpu_full_live"),
    );
    fs::write(&cu_path, format!("{emitted_cu}\n{CUDA_HOST_HARNESS}"))?;
    let cu_unif = call_jit_str_arg(&unit, &jit, "kv_verify_cuda_uniformity", &emitted_cu)?;
    assert!(cu_unif.parse::<i64>()? >= 9, "CUDA uniformity: {cu_unif}");
    let ptx_c = Command::new(nvcc)
        .args(["-ptx", "-arch=sm_86", "-O2", "-o"])
        .arg(&ptx_path)
        .arg(&cu_path)
        .output()?;
    assert!(
        ptx_c.status.success(),
        "nvcc -ptx: {}",
        String::from_utf8_lossy(&ptx_c.stderr)
    );
    let ptx_src = fs::read_to_string(&ptx_path)?;
    assert!(ptx_src.contains(".target sm_86") && ptx_src.contains("bar.sync"));
    let ptx_ok = call_jit_str_arg(&unit, &jit, "kv_verify_ptx_text", &ptx_src)?;
    assert!(ptx_ok.parse::<i64>()? >= 5, "PTX verify failed: {ptx_ok}");
    let comp = Command::new(nvcc)
        .args(["-arch=sm_86", "-O2", "-o"])
        .arg(&exe_path)
        .arg(&cu_path)
        .output()?;
    assert!(
        comp.status.success(),
        "nvcc: {}",
        String::from_utf8_lossy(&comp.stderr)
    );
    let run = Command::new(&exe_path).output()?;
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success(),
        "CUDA run:\n{stdout}\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert!(
        stdout.contains("CUDA_LIVE_OK")
            && stdout.contains("sm=86")
            && stdout.contains("nan_row=17")
    );
    eprintln!("[r9_gpu_full] {stdout} (PTX sm_86 verified: {ptx_ok} barriers)");
    Ok(())
}

const VULKAN_COMPUTE_RUNNER_C: &str = r#"
#include <vulkan/vulkan.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#define VKCK(x) do { VkResult r = (x); if (r != VK_SUCCESS) { fprintf(stderr, "VK %d:%d\n", (int)r, __LINE__); return 2; } } while(0)

static uint32_t find_mem(VkPhysicalDevice pd, uint32_t bits, VkMemoryPropertyFlags props) {
  VkPhysicalDeviceMemoryProperties mp; vkGetPhysicalDeviceMemoryProperties(pd, &mp);
  for (uint32_t i = 0; i < mp.memoryTypeCount; ++i)
    if ((bits & (1u << i)) && ((mp.memoryTypes[i].propertyFlags & props) == props)) return i;
  return UINT32_MAX;
}

static int run_spv(VkDevice dev, VkPhysicalDevice pd, VkQueue q, uint32_t qf,
                   const char* path, const void* a, const void* b, void* out, uint32_t dim) {
  FILE* f = fopen(path, "rb"); if (!f) return 10;
  fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);
  uint32_t* code = (uint32_t*)malloc((size_t)sz);
  if (fread(code, 1, (size_t)sz, f) != (size_t)sz) { fclose(f); free(code); return 11; }
  fclose(f);
  VkShaderModule sm;
  VkShaderModuleCreateInfo smci = {VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO, NULL, 0, (size_t)sz, code};
  VKCK(vkCreateShaderModule(dev, &smci, NULL, &sm)); free(code);
  VkDeviceSize bytes = (VkDeviceSize)dim * dim * 4;
  VkBuffer bufs[3]; VkDeviceMemory mems[3];
  for (int i = 0; i < 3; ++i) {
    VkBufferCreateInfo bci = {VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, NULL, 0, bytes,
      VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, VK_SHARING_MODE_EXCLUSIVE, 0, NULL};
    VKCK(vkCreateBuffer(dev, &bci, NULL, &bufs[i]));
    VkMemoryRequirements mr; vkGetBufferMemoryRequirements(dev, bufs[i], &mr);
    uint32_t mt = find_mem(pd, mr.memoryTypeBits, VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT);
    VkMemoryAllocateInfo mai = {VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, NULL, mr.size, mt};
    VKCK(vkAllocateMemory(dev, &mai, NULL, &mems[i]));
    VKCK(vkBindBufferMemory(dev, bufs[i], mems[i], 0));
  }
  void* ptr = NULL;
  VKCK(vkMapMemory(dev, mems[0], 0, bytes, 0, &ptr)); memcpy(ptr, a, (size_t)bytes); vkUnmapMemory(dev, mems[0]);
  VKCK(vkMapMemory(dev, mems[1], 0, bytes, 0, &ptr)); memcpy(ptr, b, (size_t)bytes); vkUnmapMemory(dev, mems[1]);
  VkDescriptorSetLayoutBinding bnd[3] = {
    {0, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1, VK_SHADER_STAGE_COMPUTE_BIT, NULL},
    {1, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1, VK_SHADER_STAGE_COMPUTE_BIT, NULL},
    {2, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1, VK_SHADER_STAGE_COMPUTE_BIT, NULL},
  };
  VkDescriptorSetLayoutCreateInfo dslci = {VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO, NULL, 0, 3, bnd};
  VkDescriptorSetLayout dsl; VKCK(vkCreateDescriptorSetLayout(dev, &dslci, NULL, &dsl));
  VkPushConstantRange pcr = {VK_SHADER_STAGE_COMPUTE_BIT, 0, 12};
  VkPipelineLayoutCreateInfo plci = {VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO, NULL, 0, 1, &dsl, 1, &pcr};
  VkPipelineLayout pl; VKCK(vkCreatePipelineLayout(dev, &plci, NULL, &pl));
  VkPipelineShaderStageCreateInfo stg = {VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, NULL, 0,
    VK_SHADER_STAGE_COMPUTE_BIT, sm, "main", NULL};
  VkComputePipelineCreateInfo cpci = {VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO, NULL, 0, stg, pl, VK_NULL_HANDLE, 0};
  VkPipeline pipe; VKCK(vkCreateComputePipelines(dev, VK_NULL_HANDLE, 1, &cpci, NULL, &pipe));
  VkDescriptorPoolSize ps = {VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 3};
  VkDescriptorPoolCreateInfo dpci = {VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO, NULL, 0, 1, 1, &ps}; VkDescriptorPool dp; VKCK(vkCreateDescriptorPool(dev, &dpci, NULL, &dp));
  VkDescriptorSetAllocateInfo dsai = {VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO, NULL, dp, 1, &dsl}; VkDescriptorSet ds; VKCK(vkAllocateDescriptorSets(dev, &dsai, &ds));
  VkDescriptorBufferInfo dbis[3] = {{bufs[0], 0, bytes}, {bufs[1], 0, bytes}, {bufs[2], 0, bytes}}; VkWriteDescriptorSet ws[3];
  for (int i = 0; i < 3; ++i) ws[i] = (VkWriteDescriptorSet){VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, NULL, ds, (uint32_t)i, 0, 1, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, NULL, &dbis[i], NULL};
  vkUpdateDescriptorSets(dev, 3, ws, 0, NULL);
  VkCommandPoolCreateInfo cmdpci = {VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO, NULL, 0, qf}; VkCommandPool cp; VKCK(vkCreateCommandPool(dev, &cmdpci, NULL, &cp));
  VkCommandBufferAllocateInfo cbai = {VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO, NULL, cp, VK_COMMAND_BUFFER_LEVEL_PRIMARY, 1}; VkCommandBuffer cb; VKCK(vkAllocateCommandBuffers(dev, &cbai, &cb));
  VkCommandBufferBeginInfo cbbi = {VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO, NULL, VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT, NULL}; VKCK(vkBeginCommandBuffer(cb, &cbbi));
  vkCmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipe); vkCmdBindDescriptorSets(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pl, 0, 1, &ds, 0, NULL);
  uint32_t dims[3] = {dim, dim, dim}; vkCmdPushConstants(cb, pl, VK_SHADER_STAGE_COMPUTE_BIT, 0, 12, dims); vkCmdDispatch(cb, dim / 16, dim / 16, 1); VKCK(vkEndCommandBuffer(cb));
  VkSubmitInfo si = {VK_STRUCTURE_TYPE_SUBMIT_INFO, NULL, 0, NULL, NULL, 1, &cb, 0, NULL}; VKCK(vkQueueSubmit(q, 1, &si, VK_NULL_HANDLE)); VKCK(vkQueueWaitIdle(q));
  VKCK(vkMapMemory(dev, mems[2], 0, bytes, 0, &ptr)); memcpy(out, ptr, (size_t)bytes); vkUnmapMemory(dev, mems[2]);
  vkDestroyCommandPool(dev, cp, NULL); vkDestroyDescriptorPool(dev, dp, NULL); vkDestroyPipeline(dev, pipe, NULL); vkDestroyPipelineLayout(dev, pl, NULL); vkDestroyDescriptorSetLayout(dev, dsl, NULL); vkDestroyShaderModule(dev, sm, NULL);
  for (int i = 0; i < 3; ++i) { vkDestroyBuffer(dev, bufs[i], NULL); vkFreeMemory(dev, mems[i], NULL); }
  return 0;
}
int main(int argc, char** argv) {
  if (argc < 3) return 1;
  VkApplicationInfo ai = {VK_STRUCTURE_TYPE_APPLICATION_INFO, NULL, "zed_vk", 1, "zed", 1, VK_API_VERSION_1_1}; VkInstanceCreateInfo ici = {VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, NULL, 0, &ai, 0, NULL, 0, NULL};
  VkInstance inst; VKCK(vkCreateInstance(&ici, NULL, &inst)); uint32_t pcnt = 0; VKCK(vkEnumeratePhysicalDevices(inst, &pcnt, NULL)); if (pcnt == 0) return 12;
  VkPhysicalDevice* pds = (VkPhysicalDevice*)malloc(pcnt * sizeof(VkPhysicalDevice)); VKCK(vkEnumeratePhysicalDevices(inst, &pcnt, pds));
  VkPhysicalDevice chosen = pds[0]; VkPhysicalDeviceProperties props;
  for (uint32_t i = 0; i < pcnt; ++i) { vkGetPhysicalDeviceProperties(pds[i], &props); if (props.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU) { chosen = pds[i]; break; } }
  vkGetPhysicalDeviceProperties(chosen, &props); free(pds);
  uint32_t qcnt = 0; vkGetPhysicalDeviceQueueFamilyProperties(chosen, &qcnt, NULL); VkQueueFamilyProperties* qps = (VkQueueFamilyProperties*)malloc(qcnt * sizeof(VkQueueFamilyProperties));
  vkGetPhysicalDeviceQueueFamilyProperties(chosen, &qcnt, qps); uint32_t qf = UINT32_MAX;
  for (uint32_t i = 0; i < qcnt; ++i) if (qps[i].queueFlags & VK_QUEUE_COMPUTE_BIT) { qf = i; break; }
  free(qps); float prio = 1.0f;
  VkDeviceQueueCreateInfo dqci = {VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO, NULL, 0, qf, 1, &prio}; VkDeviceCreateInfo dci = {VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO, NULL, 0, 1, &dqci, 0, NULL, 0, NULL, NULL};
  VkDevice dev; VKCK(vkCreateDevice(chosen, &dci, NULL, &dev)); VkQueue q; vkGetDeviceQueue(dev, qf, 0, &q);
  const uint32_t D = 64; float hA[4096], hB[4096], hC[4096];
  for (uint32_t i = 0; i < 4096; ++i) { hA[i] = (float)(((int)(i * 7 + 1) % 11) - 5) * 0.25f; hB[i] = (float)(((int)(i * 5 + 3) % 9) - 4) * 0.5f; }
  if (run_spv(dev, chosen, q, qf, argv[1], hA, hB, hC, D) != 0) return 13;
  for (uint32_t r = 0; r < D; ++r) for (uint32_t c = 0; c < D; ++c) { float ref = 0.0f; for (uint32_t k = 0; k < D; ++k) ref = fmaf(hA[r * D + k], hB[k * D + c], ref); if (hC[r * D + c] != ref) return 14; }
  int32_t iA[4096], iB[4096], iC[4096];
  for (uint32_t i = 0; i < 4096; ++i) { iA[i] = ((int)(i * 13 + 7) % 251) - 125; iB[i] = ((int)(i * 17 + 5) % 251) - 125; }
  if (run_spv(dev, chosen, q, qf, argv[2], iA, iB, iC, D) != 0) return 15;
  for (uint32_t r = 0; r < D; ++r) for (uint32_t c = 0; c < D; ++c) { int acc = 0; for (uint32_t k = 0; k < D; ++k) acc += iA[r * D + k] * iB[k * D + c]; if (iC[r * D + c] != ((acc % 251) + 251) % 251) return 16; }
  printf("VULKAN_LIVE_OK device=%s gemm64_err=0 ozaki251_err=0\n", props.deviceName);
  vkDestroyDevice(dev, NULL); vkDestroyInstance(inst, NULL); return 0;
}
"#;

fn glslc_compile(src_path: &Path, spv_path: &Path) -> Result<std::process::Output, Box<dyn Error>> {
    Ok(Command::new("glslc")
        .args(["-fshader-stage=compute", "-o"])
        .arg(spv_path)
        .arg(src_path)
        .output()?)
}

#[test]
fn r9_gpu_full_vulkan_spirv_compile_validate_and_live_run() -> TestRes {
    let src = format!("{}\n{EMIT_DRIVER_ZED}", read_all_modules_concat()?);
    let (unit, jit) = compile_jit("gpu_full_spirv_emit_driver.zed", &src)?;
    let tmp = TempDirGuard::new("vulkan_spirv")?;
    let mut spv_paths = Vec::new();
    for (kind, fname) in [
        (0_i64, "tiled_gemm.comp"),
        (1, "quant_i4_gemm.comp"),
        (2, "workgroup_reduce.comp"),
        (3, "ozaki_res_gemm.comp"),
    ] {
        let glsl = call_jit_raw_string(&unit, &jit, "emit_live_spv_shader", &[kind])?;
        assert!(glsl.contains("#version 450") && glsl.contains("barrier()"));
        let (comp_path, spv_path) = (
            tmp.path().join(fname),
            tmp.path().join(format!("{fname}.spv")),
        );
        fs::write(&comp_path, &glsl)?;
        let g = glslc_compile(&comp_path, &spv_path)?;
        assert!(
            g.status.success(),
            "glslc {fname}: {}",
            String::from_utf8_lossy(&g.stderr)
        );
        let bytes = fs::read(&spv_path)?;
        assert!(bytes.len() >= 20 && bytes[0..4] == [0x03, 0x02, 0x23, 0x07]);
        let v = Command::new("spirv-val").arg(&spv_path).output()?;
        assert!(
            v.status.success(),
            "spirv-val {fname}: {}",
            String::from_utf8_lossy(&v.stderr)
        );
        let spv_words: Vec<i64> = bytes
            .as_chunks::<4>()
            .0
            .iter()
            .map(|&c| i64::from(u32::from_le_bytes(c)))
            .collect();
        let audit = call_jit_words(&unit, &jit, "kv_verify_spirv_words", &spv_words)?;
        assert!(
            audit.contains("barrier_count:") && audit.contains("smem_bytes:"),
            "SPIR-V audit {fname}: {audit}"
        );
        spv_paths.push(spv_path);
    }
    for (kind, exp_err) in [
        (4_i64, "#divergentBarrier"),
        (5, "#divergentBarrier"),
        (6, "#divergentBarrier"),
        (7, "#divergentBarrier"),
        (8, "#divergentBarrier"),
        (9, "#smemLimitExceeded"),
        (10, "#divergentBarrier"),
    ] {
        let adv_glsl = call_jit_raw_string(&unit, &jit, "emit_live_spv_shader", &[kind])?;
        let (ap, as_p) = (
            tmp.path().join(format!("adv_{kind}.comp")),
            tmp.path().join(format!("adv_{kind}.spv")),
        );
        fs::write(&ap, &adv_glsl)?;
        assert!(
            glslc_compile(&ap, &as_p)?.status.success(),
            "glslc adv_{kind}"
        );
        let adv_w: Vec<i64> = fs::read(&as_p)?
            .as_chunks::<4>()
            .0
            .iter()
            .map(|&c| i64::from(u32::from_le_bytes(c)))
            .collect();
        assert_eq!(
            call_jit_words(&unit, &jit, "kv_verify_spirv_words", &adv_w)?,
            exp_err,
            "adv_{kind}"
        );
    }
    let bad_glsl = call_jit_raw_string(&unit, &jit, "emit_live_spv_shader", &[99])?;
    let (bad_path, bad_spv) = (
        tmp.path().join("invalid_mut.comp"),
        tmp.path().join("invalid_mut.spv"),
    );
    fs::write(&bad_path, &bad_glsl)?;
    assert!(!glslc_compile(&bad_path, &bad_spv)?.status.success());
    let mut corrupt = fs::read(&spv_paths[0])?;
    corrupt[20] ^= 0xFF;
    corrupt[21] ^= 0xFF;
    let corrupt_path = tmp.path().join("corrupt.spv");
    fs::write(&corrupt_path, &corrupt)?;
    assert!(
        !Command::new("spirv-val")
            .arg(&corrupt_path)
            .output()?
            .status
            .success()
    );

    if Path::new("/usr/include/vulkan/vulkan.h").exists() {
        let (vk_c, vk_exe) = (tmp.path().join("vk_runner.c"), tmp.path().join("vk_runner"));
        fs::write(&vk_c, VULKAN_COMPUTE_RUNNER_C)?;
        let cc = Command::new("cc")
            .args(["-O2", "-o"])
            .arg(&vk_exe)
            .arg(&vk_c)
            .args(["-lvulkan", "-lm"])
            .output()?;
        assert!(
            cc.status.success(),
            "cc: {}",
            String::from_utf8_lossy(&cc.stderr)
        );
        let run = Command::new(&vk_exe)
            .arg(&spv_paths[0])
            .arg(&spv_paths[3])
            .output()?;
        let stdout = String::from_utf8_lossy(&run.stdout);
        assert!(
            run.status.success() && stdout.contains("VULKAN_LIVE_OK"),
            "Vulkan:\n{stdout}\n{}",
            String::from_utf8_lossy(&run.stderr)
        );
        eprintln!("[r9_gpu_full] {stdout}");
    }
    Ok(())
}
