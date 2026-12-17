//! Pre-v0.0.1 closure audit for all 14 remaining pure-Zed backend subdirectories (`118` `.zed`
//! files): hygiene + `CanonFmt(DotAssign)`, 4-way `< 1 MB` stripped AOT ELF parity (`x64_full`,
//! `mop_verify`, `gpu_full`, `wasm_simd`), and Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed
//! negative controls.

#![forbid(unsafe_code)]

#[path = "r10_mop_verify_scaling/jit_fixture.rs"]
mod mop_jit_fixture;
mod ump_pure_zed_backends_support;

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::process::Command;

use mop_jit_fixture::{MopVerifyJit, PrebuiltFixture, invoke_prebuilt};
use ump_pure_zed_backends_support::{
    TempDirGuard, link_and_compile_dot, repo_root, stage_backend_driver,
};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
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
const PMU_RUNS: usize = 5;
const OWNED_SUBDIRS: [&str; 14] = [
    "x64_full",
    "x64",
    "mop_verify",
    "gpu_full",
    "gpu_verify",
    "hdl",
    "mcu",
    "mlir_llvm",
    "approx_quant",
    "dist_exec",
    "edge_tests",
    "arm64",
    "wasm",
    "wasm_simd",
];

fn read_rel(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn collect_owned_zed_files() -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let root = repo_root();
    let mut out = Vec::new();
    for dir in OWNED_SUBDIRS {
        let mut stack = vec![root.join("zed/backend").join(dir)];
        while let Some(p) = stack.pop() {
            for ent in fs::read_dir(&p)? {
                let fp = ent?.path();
                if fp.is_dir() {
                    stack.push(fp);
                } else if fp.extension().and_then(|e| e.to_str()) == Some("zed") {
                    out.push(fp);
                }
            }
        }
    }
    out.sort();
    Ok(out)
}

fn verify_four_way_unit(tag: &str, src: &str, cu: &CompiledUnit, expected: &str) -> TestRes {
    let fname = format!("{tag}.zed");
    let rep = verify_differential_with_mode(&fname, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicated check");
    assert_eq!(rep.kernel_canonical, expected, "[{tag}] kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, expected,
        "[{tag}] pre-PE mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "[{tag}] post-PE mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "[{tag}] AOT mismatch");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let tmp = TempDirGuard::new(tag)?;
    let bin = tmp.path().join(tag);
    let _ = build_aot(cu, &BuildConfig::new(&bin))?;
    let elf = fs::read(&bin)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "[{tag}] RPATH leaked");
    let run = Command::new(&bin).output()?;
    assert!(run.status.success(), "[{tag}] AOT run failed: {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected);
    eprintln!(
        "{tag}: 4-way PASS ({expected}), stripped AOT ELF={} B (< 1 MB), debug=0, syms=0",
        audit.total_bytes,
    );
    Ok(())
}

fn run_four_way_single(tag: &str, src: &str, expected: &str) -> TestRes {
    let cu = compile_source_with_mode(
        &format!("{tag}.zed"),
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    verify_four_way_unit(tag, src, &cu, expected)
}

fn run_four_way_pkg(subpath: &str, tag: &str, drv_src: &str, expected: &str) -> TestRes {
    let (_tmp_d, entry) = stage_backend_driver(subpath, tag, drv_src)?;
    let (linked, cu) = link_and_compile_dot(tag, &entry)?;
    verify_four_way_unit(tag, &linked, &cu, expected)
}

fn compile_jit_fn(
    tag: &str,
    src: &str,
    entry_name: &str,
) -> Result<(JitModule, zed_zir::FuncId), Box<dyn Error>> {
    let cu = compile_source_with_mode(
        &format!("{tag}.zed"),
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
        .ok_or_else(|| format!("missing entry `{entry_name}` in `{tag}`"))?;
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

fn assert_pmu_linear(rep: &ScalingReport, min_ratio: f64) -> TestRes {
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio })?;
    assert!(
        rep.work_ratio <= HARD_LIMIT_RATIO,
        "{}: {:.2}x > {:.1}x (preferred {:.1}x)",
        rep.name,
        rep.work_ratio,
        HARD_LIMIT_RATIO,
        PREFERRED_RATIO,
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn t01_hygiene_all_118_remaining_backend_files() -> TestRes {
    let files = collect_owned_zed_files()?;
    assert_eq!(
        files.len(),
        118,
        "expected 118 remaining backend .zed files"
    );
    for path in &files {
        let src = fs::read_to_string(path)?;
        assert!(src.lines().count() <= 500, "{} > 500 LOC", path.display());
        let max_col = src.lines().map(str::len).max().unwrap_or(0);
        assert!(max_col <= 110, "{} > 110 cols ({max_col})", path.display());
        assert!(!src.contains(".filter("), "{} has .filter(", path.display());
        assert!(
            !src.to_ascii_lowercase().contains(concat!("zed", "lang")),
            "{} has stale brand",
            path.display()
        );
        assert!(
            !src.contains(concat!("/", "home/")) && !src.contains(concat!("/", "working_dir/")),
            "{} leaks path",
            path.display()
        );
        let canon = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
            .map_err(|e| format!("{}: canon fmt err: {e:?}", path.display()))?;
        let mut it = zed_intern::Interner::new();
        let m_orig = parse_module_with_mode(FileId(0), &src, &mut it, DotAssign);
        let m_canon = parse_module_with_mode(FileId(0), &canon.formatted, &mut it, DotAssign);
        assert!(
            m_orig.errors.is_empty() && m_canon.errors.is_empty(),
            "{}: parse err",
            path.display()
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
    eprintln!("t01_hygiene_all_118_remaining_backend_files: 118/118 PASS");
    Ok(())
}

#[test]
fn t02_four_way_parity_under_1mb_remaining_backends() -> TestRes {
    run_four_way_pkg(
        "zed/backend/x64_full",
        "be_rem_x64_full_4way",
        r#"
import decode.{decode_inst};
import encode.{encode_inst_into};
import inst.{OP, REG, inst_rr};
import isa_tiers.{TIER_V4_PLUS_MASK, TIER_V4_SKYLAKE_MASK, isa_allows_evex_vl, isa_allows_zmm512, isa_o1_tier_doit_probe};
main() -> int {
  bs = encode_inst_into([], inst_rr(OP[#add_rr], REG[#rax], REG[#rdi])) else #invalidInst -> [];
  ok_rt = match decode_inst(bs, 0) {
    #decodeError -> false,
    dec -> dec.inst.op == OP[#add_rr] && dec.next_off == bs.len,
  };
  ok_vl = isa_allows_evex_vl(TIER_V4_SKYLAKE_MASK) && !isa_allows_zmm512(TIER_V4_SKYLAKE_MASK);
  ok_zmm = isa_allows_zmm512(TIER_V4_PLUS_MASK);
  if ok_rt && ok_vl && ok_zmm && isa_o1_tier_doit_probe(7) > 0 then 401 else -1
}
"#,
        "int:401",
    )?;
    run_four_way_pkg(
        "zed/backend/mop_verify",
        "be_rem_mop_verify_4way",
        "import bench.{mv_bench_build_a64_check, mv_bench_run_a64_check};\nmain() -> int { c = mv_bench_build_a64_check(16); if mv_bench_run_a64_check(c) > 0 then 402 else -1 }\n",
        "int:402",
    )?;
    let gpu_probe = format!(
        "{}\n{}\n\nmain() -> int {{\n\
         \x20 cu = CuKernelSpec(tile_m: 16, tile_n: 16, tile_k: 16, pad_a: 1, pad_b: 1, block_reduce_threads: 128, enable_nan_origin: true);\n\
         \x20 r1 = match cu_emit_tiled_gemm(cu) {{ (#invalidTileSpec | #smemLimitExceeded) -> 0, s -> if s.bytes().len > 400 then 1 else 0 }};\n\
         \x20 spv = SpvKernelSpec(local_x: 16, local_y: 16, tile_k: 16, pad_smem: 1, reduce_local_x: 128, ozaki_cert_verified: true, ozaki_modulus: 251);\n\
         \x20 r2 = match spv_emit_tiled_gemm_glsl(spv) {{ (#invalidWorkgroup | #smemLimitExceeded | #unverifiedOzakiCert | #invalidOzakiModulus) -> 0, s -> if s.bytes().len > 400 then 1 else 0 }};\n\
         \x20 if r1 == 1 && r2 == 1 then 403 else -1\n}}\n",
        read_rel("zed/backend/gpu_full/cuda_emit.zed")?,
        read_rel("zed/backend/gpu_full/spirv_emit.zed")?,
    );
    run_four_way_single("be_rem_gpu_full_4way", &gpu_probe, "int:403")?;
    let ws_probe = format!(
        "{}\n{}\n\nmain() -> int {{ if ws_i4_self_check() > 0 && ws_t158_self_check() > 0 then 404 else -1 }}\n",
        read_rel("zed/backend/wasm_simd/lut_i4.zed")?,
        read_rel("zed/backend/wasm_simd/lut_t158.zed")?,
    );
    run_four_way_single("be_rem_wasm_simd_4way", &ws_probe, "int:404")?;
    Ok(())
}

#[test]
fn t03_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let (i4_jit, fn_i4) = compile_jit_fn(
        "pmu_ws_i4",
        &read_rel("zed/backend/wasm_simd/lut_i4.zed")?,
        "ws_i4_bench_emit_ops",
    )?;
    let i4_rep = check_scaling(
        "wasm_simd_lut_i4_emit_ops_linear",
        256,
        PMU_RUNS,
        |n| n as i64,
        |&n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let arg = OwnedWord::int(black_box(n));
            let ok = i4_jit
                .call_func_owned(fn_i4, &mut ctx, &[&arg])
                .map_or(0, |w| {
                    let live = ctx.heap.live_objects();
                    let _ = ctx.heap.release(w);
                    live
                });
            assert_eq!(ctx.heap.live_objects(), 0);
            keep(&ok);
            ok
        },
    )?;
    assert_pmu_linear(&i4_rep, 3.5)?;

    let (cu_jit, fn_cu) = compile_jit_fn(
        "pmu_cu_emit",
        &read_rel("zed/backend/gpu_full/cuda_emit.zed")?,
        "cu_bench_emit_batch_linear",
    )?;
    let cu_rep = check_scaling(
        "gpu_full_cuda_emit_batch_linear",
        16,
        PMU_RUNS,
        |n| n as i64,
        |&n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let arg = OwnedWord::int(black_box(n));
            let v = cu_jit
                .call_func_owned(fn_cu, &mut ctx, &[&arg])
                .map_or(0, |w| {
                    let x = w.as_int().unwrap_or(0);
                    let _ = ctx.heap.release(w);
                    x
                });
            assert_eq!(ctx.heap.live_objects(), 0);
            keep(&v);
            v
        },
    )?;
    assert_pmu_linear(&cu_rep, 3.5)?;

    let mv = MopVerifyJit::build()?;
    let (cert_build, cert_run) = (mv.sym("b_cert_build")?, mv.sym("b_cert_run")?);
    let cert_s = PrebuiltFixture::build(&mv.jit, cert_build, 128)?;
    let cert_l = PrebuiltFixture::build(&mv.jit, cert_build, 1024)?;
    let mv_rep = check_scaling(
        "mop_verify_cert_encode_decode",
        128,
        PMU_RUNS,
        |n| if n == 128 { &cert_s } else { &cert_l },
        |fx| invoke_prebuilt(&mv.jit, cert_run, fx, 1_000),
    )?;
    assert_pmu_linear(&mv_rep, 4.0)?;
    cert_s.release_and_assert_zero_leaks()?;
    cert_l.release_and_assert_zero_leaks()?;

    let (_tmp_x64, entry_x64) = stage_backend_driver(
        "zed/backend/x64_full",
        "pmu_x64_isa_o1",
        "import isa_tiers.{isa_o1_tier_doit_probe};\nprobe(n: int) -> int = isa_o1_tier_doit_probe(n);\nmain() -> int = probe(1);\n",
    )?;
    let (linked_x64, _) = link_and_compile_dot("pmu_x64_isa_o1", &entry_x64)?;
    let (x64_jit, fn_probe) = compile_jit_fn("pmu_x64_isa_o1_jit", &linked_x64, "probe")?;
    let o1_rep = check_scaling(
        "x64_full_isa_o1_tier_doit_probe",
        64,
        PMU_RUNS,
        |n| n as i64,
        |&n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let mut acc = 0i64;
            for i in 0..64i64 {
                let arg = OwnedWord::int(black_box(n + i));
                if let Ok(w) = x64_jit.call_func_owned(fn_probe, &mut ctx, &[&arg]) {
                    acc = acc.wrapping_add(w.as_int().unwrap_or(0));
                    let _ = ctx.heap.release(w);
                }
            }
            assert_eq!(ctx.heap.live_objects(), 0);
            keep(&acc);
            acc
        },
    )?;
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(o1_rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[pmu] {} ({:?}): work={:.2}x ({}->{}) bytes=({}->{} B)",
        o1_rep.name,
        o1_rep.metric,
        o1_rep.work_ratio,
        o1_rep.work_small,
        o1_rep.work_large,
        o1_rep.bytes_small,
        o1_rep.bytes_large,
    );
    assert!(
        o1_rep.work_ratio <= 1.5,
        "O(1) probe {:.2}x > 1.5x",
        o1_rep.work_ratio
    );
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;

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
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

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
    assert!(matches!(
        alloc_ctrl.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
