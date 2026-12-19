//! Pre-v0.0.1 idiomatic BiMap/Constant-Map & Perf Closure (§4 & §6.1) for the 9 owned pure-Zed
//! backend subdirectories (`gpu_full`, `gpu_verify`, `hdl`, `mcu`, `mlir_llvm`, `mop_verify`,
//! `approx_quant`, `dist_exec`, `edge_tests`): hygiene + `CanonFmt(DotAssign)`, 4-way `< 1 MB`
//! stripped AOT ELF parity, and Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed controls.

#![forbid(unsafe_code)]

#[path = "r10_mop_verify_scaling/jit_fixture.rs"]
mod mop_jit_fixture;
mod ump_pure_zed_backends_support;

use std::cell::RefCell;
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
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, check_scaling, check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    build_aot, compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const PMU_RUNS: usize = 5;
const OWNED_SUBDIRS: [&str; 9] = [
    "gpu_full",
    "gpu_verify",
    "hdl",
    "mcu",
    "mlir_llvm",
    "mop_verify",
    "approx_quant",
    "dist_exec",
    "edge_tests",
];

fn concat_rel(paths: &[&str], tail: &str) -> Result<String, Box<dyn Error>> {
    let root = repo_root();
    let mut out = String::new();
    for p in paths {
        out.push_str(&fs::read_to_string(root.join(p))?);
        out.push('\n');
    }
    out.push_str(tail);
    Ok(out)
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

fn compile_unit(tag: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let cu = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !cu.has_errors() && cu.diagnostics.warning_count() == 0,
        "[{tag}] compile diagnostics:\n{}",
        cu.render_diagnostics(DiagFormat::Plain)
    );
    Ok(cu)
}

fn compile_jit(unit: &CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual ZIR")?;
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?)
}

fn run_jit_scaling(
    name: &str,
    unit: &CompiledUnit,
    fn_name: &str,
    n_small: usize,
) -> Result<ScalingReport, Box<dyn Error>> {
    let jit = compile_jit(unit)?;
    let sym = unit.interner.get(fn_name).ok_or("missing sym")?;
    Ok(check_scaling_fresh(
        name,
        n_small,
        PMU_RUNS,
        |n| (n, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx_cell)| {
            let mut ctx = ctx_cell.borrow_mut();
            let arg = OwnedWord::int(n as i64);
            let res = jit.call_by_name_owned(sym, &mut ctx, &[&arg]);
            assert!(res.is_ok(), "jit call failed");
            let mut v = 0i64;
            if let Ok(out) = res {
                v = out
                    .as_ref(&ctx.heap)
                    .ok()
                    .and_then(|w| w.as_word().as_int())
                    .unwrap_or(0);
                assert!(ctx.heap.release(out).is_ok());
            }
            assert_eq!(ctx.heap.live_objects(), 0, "RC leak in {fn_name}");
            black_box(v);
        },
    )?)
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
        "[4way] {tag}: PASS ({expected}), stripped AOT ELF={} B (< 1 MB), debug=0, syms=0",
        audit.total_bytes,
    );
    Ok(())
}

fn assert_linear_report(rep: &ScalingReport) {
    assert_eq!(
        rep.metric,
        WorkMetric::RetiredInstructions,
        "[{}] non-PMU",
        rep.name
    );
    eprintln!(
        "[pmu-linear] {}: work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok()
    );
    assert!(rep.assert_bytes(BytesExpectation::MustAllocate).is_ok());
    assert!(
        rep.work_ratio < HARD_LIMIT_RATIO,
        "work_ratio={} >= {}",
        rep.work_ratio,
        HARD_LIMIT_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br < HARD_LIMIT_RATIO, "[{}] bytes ratio {br:.2}x", rep.name);
    }
}

fn assert_o1_report(rep: &ScalingReport) {
    assert_eq!(
        rep.metric,
        WorkMetric::RetiredInstructions,
        "[{}] non-PMU",
        rep.name
    );
    eprintln!(
        "[pmu-o1] {}: work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_ok()
    );
    assert!(rep.assert_bytes(BytesExpectation::ExpectZero).is_ok());
}

#[test]
fn owned_55_files_hygiene_and_canon_fmt() -> TestRes {
    let files = collect_owned_zed_files()?;
    assert!(
        files.len() >= 55,
        "expected >= 55 owned .zed files, got {}",
        files.len()
    );
    for fp in &files {
        let src = fs::read_to_string(fp)?;
        assert!(src.lines().count() <= 500, "{}: > 500 LOC", fp.display());
        for (idx, line) in src.lines().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "{}:{}: > 110 cols",
                fp.display(),
                idx + 1
            );
        }
        assert!(
            !src.contains(".filter("),
            "{}: forbidden .filter(",
            fp.display()
        );
        let canon = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
            .map_err(|e| format!("{}: fmt error: {e:?}", fp.display()))?;
        assert_eq!(
            canon.formatted,
            src,
            "{}: not canonically formatted",
            fp.display()
        );
        let mut interner = zed_intern::Interner::new();
        let parsed = parse_module_with_mode(FileId(0), &src, &mut interner, DotAssign);
        assert!(
            parsed.errors.is_empty(),
            "{}: parse error: {:?}",
            fp.display(),
            parsed.errors
        );
    }
    eprintln!("[hygiene] 55/55 owned .zed files PASS (<=500 LOC, <=110 cols, CanonFmt)");
    Ok(())
}

#[test]
fn four_way_parity_and_stripped_aot_elf_across_owned_backends() -> TestRes {
    let mop_drv = r#"
import suite.{mv_a64_roundtrip, mv_cert_roundtrip, mv_x64_roundtrip};
import controls.{mv_check_controls, mv_check_x64, mv_ct_controls};

main() -> int {
  a = mv_a64_roundtrip();
  x = mv_x64_roundtrip();
  c = mv_cert_roundtrip(32);
  chk = mv_check_controls();
  chkx = mv_check_x64();
  ct = mv_ct_controls();
  if a >= 18000 && x >= 16000 && c > 200 && chk == 409 && chkx == 2031 && ct == 1111 { 0 } else { 1 }
}
"#;
    let (_tmp_mop, entry_mop) =
        stage_backend_driver("zed/backend/mop_verify", "mop_audit_4way", mop_drv)?;
    let (linked_mop, cu_mop) = link_and_compile_dot("mop_audit_4way", &entry_mop)?;
    verify_four_way_unit("mop_verify_bimap_rc1", &linked_mop, &cu_mop, "int:0")?;

    let mlir_drv = r#"
main() -> int {
  b0 = match pipeline_backend_kind(10) { #targetBlocker -> -1, k -> k };
  b3 = match pipeline_backend_kind(13) { #targetBlocker -> -1, k -> k };
  bad = match pipeline_backend_kind(99) { #targetBlocker -> 1, _ -> 0 };
  txt = llvm_bench_emit_text_linear(16);
  if b0 == 1 && b3 == 4 && bad == 1 && txt.byte_len > 100 { 0 } else { 1 }
}
"#;
    let mlir_src = concat_rel(
        &[
            "zed/backend/mlir_llvm/pipeline.zed",
            "zed/backend/mlir_llvm/llvm_text.zed",
        ],
        mlir_drv,
    )?;
    let cu_mlir = compile_unit("mlir_llvm_bimap_concat", &mlir_src)?;
    verify_four_way_unit("mlir_llvm_bimap_concat", &mlir_src, &cu_mlir, "int:0")?;

    let gpu_drv = r#"
main() -> int {
  spec = CuOzakiSpec(
    tile_m: 16, tile_n: 16, tile_k: 16, pad_a: 1, pad_b: 1,
    cert_verified: true, moduli: [251, 241], garner_invs: [1, 217],
  );
  n = match cu_oz_emit_crt_gemm_f64(spec) {
    #invalidTileSpec -> -1,
    #unverifiedOzakiCert -> -2,
    #invalidOzakiTable -> -3,
    s -> s.byte_len,
  };
  if n == 3345 { 0 } else { 1 }
}
"#;
    let gpu_src = concat_rel(&["zed/backend/gpu_full/cuda_ozaki_emit.zed"], gpu_drv)?;
    let cu_gpu = compile_unit("gpu_full_concat_maps", &gpu_src)?;
    verify_four_way_unit("gpu_full_concat_maps", &gpu_src, &cu_gpu, "int:0")?;

    let combo_drv = r#"
main() -> int {
  m_ok = fixed_mode_wrapping() == 1 && fixed_mode_saturating() == 2 && fixed_mode_checked() == 3;
  ir_ok = fixed_ir_add() == 1 && fixed_ir_fdiv() == 8 && fixed_err_ok() == 0;
  oc_ok = ozaki_cert_kmax_for(2) == 32768 && ozaki_cert_rank_for(1) == 1 && ozaki_cert_rank_for(2) == 3;
  nan_ok = match qfmt_nan_encoding(13) { #unknownFormat -> false, v -> v == 3 };
  v_ok = verify_target_is_valid(10) && verify_target_is_remote_or_gpu(14);
  g = hdl_build_fir_alu_dag();
  sr = hdl_schedule_pipeline_raw(g, HDL_TARGET_FPGA_LUT6(), 4);
  rtl = hdl_emit_rtl_raw(g, sr.sched, HDL_DIALECT_SV2012());
  if m_ok && ir_ok && oc_ok && nan_ok && v_ok && sr.err_code == 0 && rtl.len > 64 { 0 } else { 1 }
}
"#;
    let combo_src = concat_rel(
        &[
            "zed/backend/hdl/targets.zed",
            "zed/backend/hdl/digest.zed",
            "zed/backend/hdl/graph.zed",
            "zed/backend/hdl/pipeline.zed",
            "zed/backend/hdl/circuits.zed",
            "zed/backend/hdl/verilog.zed",
            "zed/backend/mcu/fixed.zed",
            "zed/backend/gpu_verify/ozaki_cert.zed",
            "zed/backend/approx_quant/formats.zed",
            "zed/backend/dist_exec/verify_pipe.zed",
        ],
        combo_drv,
    )?;
    let cu_combo = compile_unit("hdl_mcu_gpuverify_aq_dist", &combo_src)?;
    verify_four_way_unit("hdl_mcu_gpuverify_aq_dist", &combo_src, &cu_combo, "int:0")?;
    Ok(())
}

#[test]
fn pmu_core0_scaling_1x_to_8x_o1_and_linear() -> TestRes {
    let o1_drv = r#"
bench_bimap_o1(n: int) -> int {
  q = match qfmt_nan_encoding(n mod 20) { #unknownFormat -> 0, v -> v };
  k = ozaki_cert_kmax_for(1 + (n mod 2)) + ozaki_cert_rank_for(1 + (n mod 2));
  q + k + fixed_mode_saturating() + fixed_ir_fmul()
}
"#;
    let o1_src = concat_rel(
        &[
            "zed/backend/gpu_verify/ozaki_cert.zed",
            "zed/backend/approx_quant/formats.zed",
            "zed/backend/mcu/fixed.zed",
        ],
        o1_drv,
    )?;
    let cu_o1 = compile_unit("bimap_o1_pmu", &o1_src)?;
    assert_o1_report(&run_jit_scaling(
        "backend_bimap_inv_o1_64_to_512",
        &cu_o1,
        "bench_bimap_o1",
        64,
    )?);

    let llvm_src = concat_rel(
        &["zed/backend/mlir_llvm/llvm_text.zed"],
        "bench_llvm_concat(n: int) -> int = llvm_bench_emit_text_linear(n).byte_len;\n",
    )?;
    let cu_llvm = compile_unit("llvm_concat_pmu", &llvm_src)?;
    assert_linear_report(&run_jit_scaling(
        "mlir_llvm_text_concat_64_to_512",
        &cu_llvm,
        "bench_llvm_concat",
        64,
    )?);

    let cu_oz_src = concat_rel(&["zed/backend/gpu_full/cuda_ozaki_emit.zed"], "")?;
    let cu_oz = compile_unit("gpu_ozaki_concat_pmu", &cu_oz_src)?;
    assert_linear_report(&run_jit_scaling(
        "gpu_full_cuda_ozaki_concat_64_to_512",
        &cu_oz,
        "cu_oz_bench_emit_linear",
        64,
    )?);

    let mv = MopVerifyJit::build()?;
    let a64_build = mv.sym("b_a64_build")?;
    let a64_run = mv.sym("b_a64_run")?;
    let fix_small = PrebuiltFixture::build(&mv.jit, a64_build, 256)?;
    let fix_large = PrebuiltFixture::build(&mv.jit, a64_build, 2048)?;
    let rep_mop = check_scaling(
        "mop_verify_a64_bimap_inv_256_to_2048",
        256,
        PMU_RUNS,
        |n| if n == 256 { &fix_small } else { &fix_large },
        |fx| black_box(invoke_prebuilt(&mv.jit, a64_run, fx, 25_500_255)),
    )?;
    assert_linear_report(&rep_mop);
    fix_small.release_and_assert_zero_leaks()?;
    fix_large.release_and_assert_zero_leaks()?;
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling_fresh(
        "backend_neg_quadratic",
        64,
        3,
        |n| n,
        |n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling_fresh(
        "backend_neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v.len());
        },
    );
    let alloc = alloc?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_sub = check_scaling_fresh(
        "backend_neg_unexpected_zero_bytes",
        64,
        3,
        |n| n,
        |n| {
            let mut s: u64 = (n as u64).wrapping_mul(6364136223846793005).wrapping_add(1);
            for _ in 0..n {
                s = s
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
            }
            black_box(s);
        },
    );
    let neg_sub = neg_sub?;
    assert!(matches!(
        neg_sub.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
