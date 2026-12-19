//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//! `debug_bytes == 0`, `0` RPATHs, `0` compiler symbols, `live_objects() == 0`) and Core-0 Hardware-PMU
//! `1x -> 8x` scaling suite for `zed/backend/{abi,link,wasm_full}/`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_wal_pmu_{tag}_{}_{}",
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

fn backend_pkg_dir(sub: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/backend")
        .join(sub)
}

fn stage_pkg(
    sub: &str,
    tag: &str,
    driver_src: &str,
) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let src_dir = backend_pkg_dir(sub);
    let tmp = TempDirGuard::new(tag)?;
    fs::copy(
        src_dir.join("zed.manifest"),
        tmp.path().join("zed.manifest"),
    )?;
    let mut entries: Vec<PathBuf> = fs::read_dir(&src_dir)?
        .filter_map(|e| e.ok().map(|x| x.path()))
        .filter(|p| p.extension().is_some_and(|e| e == "zed"))
        .collect();
    entries.sort();
    for path in entries {
        let fname = path.file_name().ok_or("missing file name")?;
        fs::copy(&path, tmp.path().join(fname))?;
    }
    let entry = tmp.path().join("_wal_audit_driver.zed");
    fs::write(&entry, driver_src)?;
    Ok((tmp, entry))
}

fn link_and_compile(tag: &str, entry: &Path) -> Result<(String, CompiledUnit), Box<dyn Error>> {
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(entry, &cfg)?;
    assert!(
        !ws.has_errors(),
        "[{tag}] workspace errors:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let linked = link_workspace_to_source(&ws);
    let unit = compile_source_with_mode(tag, &linked, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] compile diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok((linked, unit))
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

fn verify_four_way_sub1mb(sub: &str, tag: &str, drv: &str, expected: &str) -> TestRes {
    let (_tmp, entry) = stage_pkg(sub, tag, drv)?;
    let (linked, unit) = link_and_compile(tag, &entry)?;
    let rep = verify_differential_with_mode(tag, &linked, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, expected);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= {MAX_STANDALONE_AOT_BYTES} B",
        rep.aot_size_bytes
    );

    let jit = compile_jit(&unit)?;
    let main_sym = unit.interner.get("main").ok_or("missing main symbol")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] RC leak after main");

    let elf_dir = TempDirGuard::new(&format!("{tag}_elf"))?;
    let elf_path = elf_dir.path().join(tag);
    let aot = build_aot(&unit, &BuildConfig::new(&elf_path))?;
    let elf_bytes = fs::read(&aot.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] expected 0 debug bytes");
    let rpaths = extract_elf_rpaths(&elf_bytes)?;
    assert!(rpaths.is_empty(), "[{tag}] unexpected RPATHs: {rpaths:?}");
    eprintln!(
        "[wal_parity] {tag}: 4-way OK ({expected}, {} B stripped ELF, 0 debug, 0 RPATH, 0 leaks)",
        elf_bytes.len()
    );
    Ok(())
}

#[test]
fn backend_abi_link_wasm_four_way_stripped_elf_parity() -> TestRes {
    let abi_drv_a = r#"
import regalloc_coalesce_test.{
  test_regalloc_move_coalescing_reduces_moves, test_regalloc_phi_backedge_coalescing,
};

main() -> int = if test_regalloc_move_coalescing_reduces_moves()
  && test_regalloc_phi_backedge_coalescing() { 0 } else { 1 };
"#;
    verify_four_way_sub1mb("abi", "abi_regalloc_coalesce", abi_drv_a, "int:0")?;

    let abi_drv_b = r#"
import regalloc_coalesce_test.{
  test_regalloc_call_boundary_splitting, test_regalloc_loop_depth_spill_weighting,
};

main() -> int = if test_regalloc_loop_depth_spill_weighting()
  && test_regalloc_call_boundary_splitting() { 0 } else { 1 };
"#;
    verify_four_way_sub1mb("abi", "abi_regalloc_split", abi_drv_b, "int:0")?;

    let abi_drv_c = "import regalloc_coalesce_test.{test_regalloc_coalescing_negative_controls, test_regalloc_remat_zero_spill_slots};\nmain() -> int = if test_regalloc_remat_zero_spill_slots() && test_regalloc_coalescing_negative_controls() { 0 } else { 1 };\n";
    verify_four_way_sub1mb("abi", "abi_regalloc_remat", abi_drv_c, "int:0")?;
    let abi_drv_d = "import regalloc_coalesce_test.{test_regalloc_weighted_auto_remat_and_per_call_split};\nmain() -> int = if test_regalloc_weighted_auto_remat_and_per_call_split() { 0 } else { 1 };\n";
    verify_four_way_sub1mb("abi", "abi_regalloc_weighted", abi_drv_d, "int:0")?;

    let link_drv = r#"
import mach_buffer.{
  mach_buf_jcc, mach_buf_jmp, mach_buf_label, mach_buf_new, mach_buf_nops, mach_buf_to_text_atom,
  test_mach_buf_cascading_chain, test_mach_buf_exact_boundaries, test_mach_buf_savings_and_neg_controls,
};
import unit_image.{unit_image_new};

main() -> int {
  b = mach_buf_label(mach_buf_jmp(mach_buf_nops(mach_buf_jcc(mach_buf_label(mach_buf_new(2), 0), 5, 1), 16), 0), 1);
  img_ok = match mach_buf_to_text_atom(unit_image_new(#x86_64), "_start", b, 16) {
    #invalidBranch -> false,
    (img, aid, res) -> aid == 0 && img.atom_name.len == 1 && res.short_count == 2 && res.bytes_saved == 7,
  };
  if test_mach_buf_exact_boundaries()
    && test_mach_buf_cascading_chain()
    && test_mach_buf_savings_and_neg_controls()
    && img_ok { 0 } else { 1 }
}
"#;
    verify_four_way_sub1mb("link", "link_mach_buffer", link_drv, "int:0")?;

    let wasm_drv = r#"
import consts.{WASM_LIMITS, WASM_VAL};
import leb128.{append_bytes};
import lower_bigint.{WASM_BI_CFG};
import lower_ir.{ZIR_INT_MODE};
import sections.{
  emit_code_section, emit_function_section, emit_type_section, encode_code_body,
  encode_func_type, validate_core_module, wasm_core_header,
};
import ump_elide.{UMP_CFG};

main() -> int {
  s_ty = emit_type_section(1, encode_func_type([WASM_VAL[#i32]], [WASM_VAL[#i32]]));
  s_fn = emit_function_section([0]);
  body = [0, 32, 0, 11];
  s_cd = emit_code_section(1, encode_code_body(body));
  m = append_bytes(append_bytes(append_bytes(wasm_core_header(), s_ty), s_fn), s_cd);
  val_ok = match validate_core_module(m) {
    (#wasmBadHeader | #wasmBadSection | #wasmBadOrder | #wasmTruncated | #wasmFuncCodeMismatch) -> false,
    r -> r.func_count == 1,
  };
  cfg_ok = WASM_LIMITS[#stdGcTypes] == 3 && WASM_BI_CFG[#importFnCount] == 7 && ZIR_INT_MODE[#checked] == 1 && UMP_CFG[#maxDropMaskSlots] == 62;
  if val_ok && cfg_ok { 0 } else { 1 }
}
"#;
    verify_four_way_sub1mb("wasm_full", "wasm_full_const_sweep", wasm_drv, "int:0")?;
    Ok(())
}

fn assert_linear_scaling(rep: &ScalingReport) {
    eprintln!(
        "[pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "[{}] expected linear work scaling: {rep:?}",
        rep.name
    );
    assert!(
        rep.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "[{}] expected MustAllocate: {rep:?}",
        rep.name
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "[{}] work ratio {:.2}x > {PREFERRED_RATIO:.1}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "[{}] bytes ratio {br:.2}x > {PREFERRED_RATIO:.1}x",
            rep.name
        );
    }
}

#[test]
fn pmu_abi_regalloc_and_link_mach_buffer_scale_1x_to_8x() -> TestRes {
    let abi_drv = r#"
import consts.{NO_REG};
import reg_model.{OP_CLASS, arch_reg_model_from_abi};
import regalloc.{RaProgram, verify_ra_result, wimmer_franz_alloc_weighted};
import spec.{TARGET_ID, abi_spec_for_target};
import util.{fill_i};

build_weighted_prog(n: int) -> (RaProgram, [int]) {
  starts = loop i { initial .o: [int] = []; while i < n; o' = o.push(i * 2); }.o;
  ends = loop i { initial .o: [int] = []; while i < n; o' = o.push(i * 2 + 12); }.o;
  depths = loop i { initial .o: [int] = []; while i < n; o' = o.push(i mod 3); }.o;
  opcs = loop i { initial .o: [int] = []; while i < n; o' = o.push(if i mod 5 == 0 then OP_CLASS[#const] else OP_CLASS[#alu]); }.o;
  prog = RaProgram(
    num_vregs: n, start_pos: starts, end_pos: ends, is_vec: fill_i(n, 0),
    fixed_reg: fill_i(n, NO_REG), op_class: opcs, src0_vreg: fill_i(n, NO_REG),
    src1_vreg: fill_i(n, NO_REG), call_positions: [], clobber_pos: [], clobber_mask: [],
    out_arg_bytes: 0,
  );
  (prog, depths)
}

run_weighted_prog(pair: (RaProgram, [int])) -> int = match abi_spec_for_target(TARGET_ID[#x86_64Linux]) {
  #invalidTarget -> -1,
  sp -> {
    (prog, depths) = pair;
    m = arch_reg_model_from_abi(sp);
    match wimmer_franz_alloc_weighted(m, prog, depths) {
      #reservedRegViolation -> -2,
      res -> if verify_ra_result(m, prog, res) then res.vreg_phys.len else -3,
    }
  },
};
"#;
    let (_tmp_a, entry_a) = stage_pkg("abi", "pmu_abi", abi_drv)?;
    let (_linked_a, unit_a) = link_and_compile("pmu_abi", &entry_a)?;
    let jit_a = compile_jit(&unit_a)?;
    let sym_build_a = unit_a
        .interner
        .get("build_weighted_prog")
        .ok_or("missing sym")?;
    let sym_run_a = unit_a
        .interner
        .get("run_weighted_prog")
        .ok_or("missing sym")?;

    let ctx_a = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    let rep_abi = check_scaling_fresh(
        "abi_regalloc_weighted_128_to_1024",
        128,
        3,
        |n| {
            let mut ctx = ctx_a.borrow_mut();
            let arg = OwnedWord::int(n as i64);
            jit_a
                .call_by_name_owned(sym_build_a, &mut ctx, &[&arg])
                .expect("build_weighted_prog")
        },
        |pre| {
            let mut ctx = ctx_a.borrow_mut();
            let out = jit_a
                .call_by_name_owned(sym_run_a, &mut ctx, &[&pre])
                .expect("run_weighted_prog");
            let v = out
                .as_ref(&ctx.heap)
                .expect("ref")
                .as_word()
                .as_int()
                .expect("int");
            ctx.heap.release(out).expect("release out");
            ctx.heap.release(pre).expect("release pre");
            assert_eq!(
                ctx.heap.live_objects(),
                0,
                "RC leak in abi_regalloc_weighted"
            );
            black_box(v);
        },
    )?;
    assert_linear_scaling(&rep_abi);

    let link_drv = r#"
import mach_buffer.{
  MachBuffer, mach_buf_jcc, mach_buf_jmp, mach_buf_label, mach_buf_new, mach_buf_nops,
  mach_buf_relax, mach_buf_verify,
};

build_mach_buf(n: int) -> MachBuffer {
  b0 = loop i {
    initial .b = mach_buf_new(n + 1);
    while i < n;
    b1 = mach_buf_label(b, i);
    b2 = mach_buf_jcc(b1, i mod 16, i + 1);
    b3 = mach_buf_nops(b2, 8);
    b' = mach_buf_jmp(b3, i + 1);
  }.b;
  mach_buf_label(b0, n)
}

run_mach_buf(b: MachBuffer) -> int = match mach_buf_relax(b) {
  #invalidBranch -> -1,
  res -> if mach_buf_verify(b, res) then res.bytes.len else -2,
};
"#;
    let (_tmp_l, entry_l) = stage_pkg("link", "pmu_link", link_drv)?;
    let (_linked_l, unit_l) = link_and_compile("pmu_link", &entry_l)?;
    let jit_l = compile_jit(&unit_l)?;
    let sym_build_l = unit_l.interner.get("build_mach_buf").ok_or("missing sym")?;
    let sym_run_l = unit_l.interner.get("run_mach_buf").ok_or("missing sym")?;

    let ctx_l = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    let rep_link = check_scaling_fresh(
        "link_mach_buffer_relax_512_to_4096",
        512,
        3,
        |n| {
            let mut ctx = ctx_l.borrow_mut();
            let arg = OwnedWord::int(n as i64);
            jit_l
                .call_by_name_owned(sym_build_l, &mut ctx, &[&arg])
                .expect("build_mach_buf")
        },
        |pre| {
            let mut ctx = ctx_l.borrow_mut();
            let out = jit_l
                .call_by_name_owned(sym_run_l, &mut ctx, &[&pre])
                .expect("run_mach_buf");
            let v = out
                .as_ref(&ctx.heap)
                .expect("ref")
                .as_word()
                .as_int()
                .expect("int");
            ctx.heap.release(out).expect("release out");
            ctx.heap.release(pre).expect("release pre");
            assert_eq!(
                ctx.heap.live_objects(),
                0,
                "RC leak in link_mach_buffer_relax"
            );
            black_box(v);
        },
    )?;
    assert_linear_scaling(&rep_link);
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() {
    // 1. Quadratic O(n^2) must fail WorkLimitExceeded.
    let quad = check_scaling_fresh(
        "wal_neg_quadratic",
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
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    // 2. Unexpected heap allocation must fail BytesExpectation::ExpectZero.
    let alloc = check_scaling_fresh(
        "wal_neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v.len());
        },
    )
    .expect("alloc scaling measurement");
    assert!(
        alloc.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "expected ExpectZero failure on heap-allocating closure"
    );

    // 3. Linear LCG work must fail WorkExpectation::Sublinear (LCG prevents LLVM O(1) folding).
    let neg_sub = check_scaling_fresh(
        "wal_neg_sublinear_lcg",
        1024,
        3,
        |n| n,
        |n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s);
        },
    )
    .expect("neg_sub scaling measurement");
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })
            .is_err(),
        "expected Sublinear failure on linear LCG loop"
    );
}
