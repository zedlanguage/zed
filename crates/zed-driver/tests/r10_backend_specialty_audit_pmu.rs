//! Adversarial pre-v0.0.1 audit regression, 4-way differential parity (< 1 MB stripped AOT ELF),
//! and hardware-PMU `1x -> 8x` scaling + negative-control suite for the 9 specialty pure-Zed
//! backends (`zed/backend/{gpu_full,gpu_verify,hdl,mcu,mlir_llvm,dist_exec,approx_quant,wasm_simd,
//! edge_tests}/**`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, check_scaling, keep,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, build_aot, compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_stage::{MixConfig, MixResidualCache, mix_staged_unit};
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const PMU_RUNS: usize = 5;

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_r10_spec_{tag}_{}_{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .unwrap_or(manifest)
}

fn read_rel(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn collect_specialty_zed_files() -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let root = repo_root();
    let dirs = [
        "gpu_full",
        "gpu_verify",
        "hdl",
        "mcu",
        "mlir_llvm",
        "dist_exec",
        "approx_quant",
        "wasm_simd",
        "edge_tests",
    ];
    let mut targets = Vec::new();
    for d in dirs {
        targets.push(format!("zed/backend/{d}"));
        let f = format!("zed/backend/{d}.zed");
        if root.join(&f).is_file() {
            targets.push(f);
        }
    }
    let mut out = Vec::new();
    for rel in targets {
        let p = root.join(rel);
        if p.is_file() {
            out.push(p);
        } else if p.is_dir() {
            for ent in fs::read_dir(&p)? {
                let fp = ent?.path();
                if fp.is_file() && fp.extension().and_then(|e| e.to_str()) == Some("zed") {
                    out.push(fp);
                }
            }
        }
    }
    out.sort();
    Ok(out)
}

fn run_four_way_parity_under_1mb(tag: &str, src: &str, expected: &str) -> TestRes {
    let fname = format!("{tag}.zed");
    let cu: CompiledUnit = compile_source_with_mode(
        &fname,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }

    let diff = verify_differential_with_mode(&fname, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(diff.max_check_executions, 1, "{tag}: check executed != 1");
    assert_eq!(diff.kernel_canonical, expected, "{tag}: kernel mismatch");
    assert_eq!(
        diff.jit_pre_pe_canonical, expected,
        "{tag}: pre-PE JIT mismatch"
    );
    assert_eq!(
        diff.jit_post_pe_canonical, expected,
        "{tag}: post-PE JIT mismatch"
    );
    assert_eq!(diff.aot_canonical, expected, "{tag}: AOT mismatch");
    assert!(
        diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: oracle AOT ELF {} B >= 1 MB",
        diff.aot_size_bytes,
    );

    let tmp = TempDirGuard::new(tag)?;
    let bin = tmp.0.join(tag);
    let _built = build_aot(&cu, &BuildConfig::new(&bin))?;
    let elf_bytes = fs::read(&bin)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: ELF {} B >= 1 MB",
        audit.total_bytes,
    );
    assert_eq!(audit.debug_bytes, 0, "{tag}: non-zero debug bytes");
    eprintln!(
        "{tag}: 4-way PASS ({expected}), stripped AOT ELF = {} B (< 1 MB), debug = {} B, compiler syms = 0, live_objects = 0",
        audit.total_bytes, audit.debug_bytes,
    );
    Ok(())
}

fn compile_jit_fn(
    tag: &str,
    src: &str,
    entry_name: &str,
) -> Result<(JitModule, zed_zir::FuncId), Box<dyn Error>> {
    let fname = format!("{tag}.zed");
    let cu: CompiledUnit = compile_source_with_mode(
        &fname,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    let mut interner = cu.interner;
    let mut cache = MixResidualCache::default();
    let mixed = mix_staged_unit(&cu.staged, &mut interner, MixConfig::default(), &mut cache)?
        .ok_or("missing mixed residual")?;
    let (opt_mod, _) = zed_driver::middle_end::optimize_residual(
        &mixed.residual.residual_module,
        &interner,
        MiddleEndLevel::Release,
    )?;
    let (module, rc_plan) = opt_mod.unwrap_or_else(|| {
        (
            mixed.residual.residual_module.clone(),
            mixed.residual.residual_rc_plan.clone(),
        )
    });
    let fid = module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| interner.resolve(f.name) == Some(entry_name))
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing entry func `{entry_name}` in `{tag}`"))?;
    let jit = JitModule::compile(
        &module,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, fid))
}

#[test]
fn t01_hygiene_all_54_specialty_files() -> TestRes {
    let files = collect_specialty_zed_files()?;
    assert_eq!(files.len(), 54, "expected 54 specialty backend .zed files");
    for path in &files {
        let src = fs::read_to_string(path)?;
        let lines = src.lines().count();
        let max_col = src.lines().map(str::len).max().unwrap_or(0);
        assert!(lines <= 500, "{} exceeds 500 LOC ({lines})", path.display());
        assert!(
            max_col <= 110,
            "{} exceeds 110 cols ({max_col})",
            path.display()
        );
        let canon = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
            .map_err(|e| format!("{}: canon fmt err: {e:?}", path.display()))?;
        let mut it = zed_intern::Interner::new();
        let m_orig = parse_module_with_mode(FileId(0), &src, &mut it, DotAssign);
        assert!(
            m_orig.errors.is_empty(),
            "{}: parse err: {:?}",
            path.display(),
            m_orig.errors
        );
        let m_canon = parse_module_with_mode(FileId(0), &canon.formatted, &mut it, DotAssign);
        assert!(
            m_canon.errors.is_empty(),
            "{}: canon parse err: {:?}",
            path.display(),
            m_canon.errors
        );
        check_modules_structurally_equal_with_mode(
            &m_orig.arena,
            &it,
            &m_orig.top_decls,
            &m_canon.arena,
            &it,
            &m_canon.top_decls,
            DotAssign,
        )
        .map_err(|e| format!("{}: AST drift: {e:?}", path.display()))?;
        assert_eq!(
            src,
            canon.formatted,
            "{} is not canonically formatted",
            path.display()
        );
    }
    eprintln!(
        "t01_hygiene_all_54_specialty_files: 54/54 PASS (<= 500 LOC, <= 110 cols, 0-drift CanonFmt)"
    );
    Ok(())
}

#[test]
fn t02_audit_regression_four_way_parity_under_1mb() -> TestRes {
    // Probe A: PTX predicated divergent barrier + CUDA negative-dim guard + DLPack RC=1 alias
    let ptx_src = read_rel("zed/backend/gpu_full/ptx_cuda_verify.zed")?;
    let cu_src = read_rel("zed/backend/gpu_full/cuda_emit.zed")?;
    let dlp_src = read_rel("zed/backend/gpu_full/dlpack.zed")?;
    let probe_a = format!(
        "{ptx_src}\n{cu_src}\n{dlp_src}\n\nmain() -> int {{\n\
         \x20 r_pred_bar = match kv_verify_ptx_text(\".target sm_86\\n.entry k() {{\\n mov.u32 %r1, %tid.x;\\n setp.lt.s32 %p1, %r1, 16;\\n @%p1 bar.sync 0;\\n}}\\n\") {{\n\
         \x20   #divergentBarrier -> 1,\n\
         \x20   _ -> 0,\n\
         \x20 }};\n\
         \x20 r_pred_bar2 = match kv_verify_ptx_text(\".target sm_86\\n.entry k() {{\\n mov.u32 %r1, %tid.x;\\n setp.lt.s32 %p1, %r1, 16;\\n @%p1 barrier.sync 0;\\n}}\\n\") {{\n\
         \x20   #divergentBarrier -> 1,\n\
         \x20   _ -> 0,\n\
         \x20 }};\n\
         \x20 r_cr4 = if kv_cr4_self_check() == 4095 then 1 else 0;\n\
         \x20 cu_spec = CuKernelSpec(tile_m: 16, tile_n: 16, tile_k: 16, pad_a: 1, pad_b: 1, block_reduce_threads: 128, enable_nan_origin: true);\n\
         \x20 cu_ok = match cu_emit_tiled_gemm(cu_spec) {{\n\
         \x20   (#invalidTileSpec | #smemLimitExceeded) -> 0,\n\
         \x20   s -> if s.bytes().len > 400 then 1 else 0,\n\
         \x20 }};\n\
         \x20 r_alias1 = if dlp_has_broadcast_alias([4, 4], [2, 1]) then 1 else 0;\n\
         \x20 r_alias2 = if !dlp_has_broadcast_alias([4, 4], [4, 1]) then 1 else 0;\n\
         \x20 r_pred_bar + r_pred_bar2 + r_cr4 + cu_ok + r_alias1 + r_alias2\n\
         }}\n"
    );
    run_four_way_parity_under_1mb("specialty_audit_gpu_probe", &probe_a, "int:6")?;

    // Probe B: MLIR device_abi 64-bit DLPack overflow + llvm_text i64::MIN + Wasm SIMD negative ULEB
    let dabi_src = read_rel("zed/backend/mlir_llvm/device_abi.zed")?;
    let llt_src = read_rel("zed/backend/mlir_llvm/llvm_text.zed")?;
    let ws_src = read_rel("zed/backend/wasm_simd.zed")?;
    let probe_b = format!(
        "{dabi_src}\n{llt_src}\n{ws_src}\n\nmain() -> int {{\n\
         \x20 r_ovf1 = match dlpack_checked_span(2, 32, 1, [1000000000, 1000000000, 1000000000], [], 0) {{\n\
         \x20   #invalidDlPack -> 1,\n\
         \x20   _ -> 0,\n\
         \x20 }};\n\
         \x20 r_ovf2 = match dlpack_checked_span(2, 32, 1, [4, 4], [4, 1], 9223372036854775807) {{\n\
         \x20   #invalidDlPack -> 1,\n\
         \x20   _ -> 0,\n\
         \x20 }};\n\
         \x20 r_ok_span = match dlpack_checked_span(2, 32, 1, [4, 4], [4, 1], 0) {{\n\
         \x20   #invalidDlPack -> 0,\n\
         \x20   n -> if n == 64 then 1 else 0,\n\
         \x20 }};\n\
         \x20 min_i64 = -shl(1, 63);\n\
         \x20 r_min_ir = match llvm_emit_module_text(1, false, false, [1], [0], [0], [min_i64]) {{\n\
         \x20   (#loweringRejected | #cryptosafeViolation | #targetBlocker) -> 0,\n\
         \x20   s -> if s.bytes().len > 100 then 1 else 0,\n\
         \x20 }};\n\
         \x20 uleb_neg = wasm_simd_push_uleb([], -7);\n\
         \x20 r_uleb = if uleb_neg.len == 1 && (uleb_neg[0] else #outOfBounds -> -1) == 0 then 1 else 0;\n\
         \x20 r_ws = if wasm_simd_self_check() > 0 then 1 else 0;\n\
         \x20 r_ovf1 + r_ovf2 + r_ok_span + r_min_ir + r_uleb + r_ws\n\
         }}\n"
    );
    run_four_way_parity_under_1mb("specialty_audit_mlir_wasm_probe", &probe_b, "int:6")?;
    Ok(())
}

#[test]
fn t03_pmu_scaling_and_negative_controls() -> TestRes {
    // Pre-compile JIT modules outside measured closures (zero setup/compile noise).
    let ws_src = read_rel("zed/backend/wasm_simd.zed")?;
    let (ws_emit_jit, fn_emit) = compile_jit_fn(
        "pmu_wasm_simd_emit",
        &ws_src,
        "wasm_simd_bench_emit_lut_groups",
    )?;
    let (ws_o1_jit, fn_o1) =
        compile_jit_fn("pmu_wasm_simd_o1", &ws_src, "wasm_simd_bench_o1_lookup")?;

    let cu_src = read_rel("zed/backend/gpu_full/cuda_emit.zed")?;
    let (cu_jit, fn_cu) = compile_jit_fn("pmu_cuda_emit", &cu_src, "cu_bench_emit_batch_linear")?;

    // 1. O(N) Wasm SIMD128 T-MAC binary emission (`1x -> 8x`)
    let ws_rep = check_scaling(
        "wasm_simd_emit_lut_groups_linear",
        64,
        PMU_RUNS,
        |n| n as i64,
        |&n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let arg = OwnedWord::int(black_box(n));
            let res = ws_emit_jit
                .call_func_owned(fn_emit, &mut ctx, &[&arg])
                .expect("ws_jit emit");
            let len_hint = ctx.heap.live_objects();
            let _ = ctx.heap.release(res);
            assert_eq!(ctx.heap.live_objects(), 0);
            keep(&len_hint);
            len_hint
        },
    )?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        ws_rep.name,
        ws_rep.work_ratio,
        ws_rep.work_small,
        ws_rep.work_large,
        ws_rep.bytes_ratio,
        ws_rep.bytes_small,
        ws_rep.bytes_large,
        ws_rep.metric,
    );
    ws_rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    assert!(
        ws_rep.work_ratio <= HARD_LIMIT_RATIO,
        "wasm_simd work_ratio {:.2}x > {:.1}x (preferred {:.1}x)",
        ws_rep.work_ratio,
        HARD_LIMIT_RATIO,
        PREFERRED_RATIO,
    );
    ws_rep.assert_bytes(BytesExpectation::MustAllocate)?;

    // 2. O(N) CUDA kernel batch emission (`1x -> 8x`)
    let cu_rep = check_scaling(
        "cuda_emit_bench_batch_linear",
        16,
        PMU_RUNS,
        |n| n as i64,
        |&n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let arg = OwnedWord::int(black_box(n));
            let res = cu_jit
                .call_func_owned(fn_cu, &mut ctx, &[&arg])
                .expect("cu_jit batch");
            let v = res.as_int().unwrap_or(0);
            let _ = ctx.heap.release(res);
            assert_eq!(ctx.heap.live_objects(), 0);
            keep(&v);
            v
        },
    )?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        cu_rep.name,
        cu_rep.work_ratio,
        cu_rep.work_small,
        cu_rep.work_large,
        cu_rep.bytes_ratio,
        cu_rep.bytes_small,
        cu_rep.bytes_large,
        cu_rep.metric,
    );
    cu_rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    assert!(
        cu_rep.work_ratio <= HARD_LIMIT_RATIO,
        "cuda_emit work_ratio {:.2}x > {:.1}x (preferred {:.1}x)",
        cu_rep.work_ratio,
        HARD_LIMIT_RATIO,
        PREFERRED_RATIO,
    );
    cu_rep.assert_bytes(BytesExpectation::MustAllocate)?;

    // 3. O(1) zero-allocation Wasm SIMD opcode/LUT lookup (`<= 1.5x`, `ExpectZero`)
    let o1_rep = check_scaling(
        "wasm_simd_o1_lookup_zero_alloc",
        64,
        PMU_RUNS,
        |n| n as i64,
        |&n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let mut acc = 0i64;
            for i in 0..64i64 {
                let arg = OwnedWord::int(black_box(n + i));
                let res = ws_o1_jit
                    .call_func_owned(fn_o1, &mut ctx, &[&arg])
                    .expect("ws_jit o1");
                acc = acc.wrapping_add(res.as_int().unwrap_or(0));
                let _ = ctx.heap.release(res);
            }
            assert_eq!(ctx.heap.live_objects(), 0);
            keep(&acc);
            acc
        },
    )?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes=({} -> {}) metric={:?}",
        o1_rep.name,
        o1_rep.work_ratio,
        o1_rep.work_small,
        o1_rep.work_large,
        o1_rep.bytes_small,
        o1_rep.bytes_large,
        o1_rep.metric,
    );
    assert!(
        o1_rep.work_ratio <= 1.5,
        "O(1) lookup work_ratio {:.2}x exceeded 1.5x",
        o1_rep.work_ratio,
    );
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    // 4. Fail-closed negative controls: quadratic work fails Linear; allocation fails ExpectZero.
    let quad = check_scaling(
        "neg_ctrl_quadratic_fails_linear",
        64,
        PMU_RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            keep(&acc);
            acc
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected quadratic negative control to fail with WorkLimitExceeded, got {quad:?}",
    );

    let alloc_ctrl = check_scaling(
        "neg_ctrl_alloc_fails_expect_zero",
        64,
        PMU_RUNS,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            keep(&v);
            v
        },
    )?;
    assert!(
        matches!(
            alloc_ctrl.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected allocating negative control to fail ExpectZero",
    );
    Ok(())
}
