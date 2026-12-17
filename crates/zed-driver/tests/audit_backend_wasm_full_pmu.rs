//! Pre-`v0.0.1` 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF`)
//! and Core-0 Hardware-PMU `1x -> 8x` scaling suite for `zed/backend/wasm_full/`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    compile_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics, verify_differential_with_mode,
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
            "zed_wasm_full_pmu_{tag}_{}_{}",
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

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn stage_wasm_full(tag: &str, driver_src: &str) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let src_dir = repo_root().join("zed/backend/wasm_full");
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
    let entry = tmp.path().join("_wasm_audit_driver.zed");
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

#[test]
fn wasm_full_4way_differential_parity_and_stripped_aot_elf() -> TestRes {
    let drv = r#"
import consts.{WASM_VAL};
import leb128.{append_bytes, decode_sleb32, decode_uleb32, encode_sleb32, encode_uleb32};
import sections.{
  emit_code_section, emit_function_section, emit_type_section, encode_code_body,
  encode_func_type, validate_core_module, wasm_core_header,
};

main() -> int {
  u_ok = match decode_uleb32((encode_uleb32(300) else #lebBoundsError -> []), 0) {
    #lebDecodeError -> false,
    r -> r.value == 300,
  };
  s_ok = match decode_sleb32((encode_sleb32(-12345) else #lebBoundsError -> []), 0) {
    #lebDecodeError -> false,
    r -> r.value == -12345,
  };
  // Single-function module with if/else/call exercising decomposed step_ctrl_op + step_call_op.
  s_ty = emit_type_section(1, encode_func_type([WASM_VAL[#i32]], [WASM_VAL[#i32]]));
  s_fn = emit_function_section([0]);
  body = [0, 32, 0, 4, WASM_VAL[#i32], 32, 0, 16, 0, 5, 65, 1, 11, 11];
  s_cd = emit_code_section(1, encode_code_body(body));
  m = append_bytes(append_bytes(append_bytes(wasm_core_header(), s_ty), s_fn), s_cd);
  val_ok = match validate_core_module(m) {
    (#wasmBadHeader | #wasmBadSection | #wasmBadOrder | #wasmTruncated | #wasmFuncCodeMismatch) -> false,
    r -> r.func_count == 1,
  };
  if u_ok && s_ok && val_ok { 0 } else { 1 }
}
"#;
    let (_tmp, entry) = stage_wasm_full("4way", drv)?;
    let (linked, _unit) = link_and_compile("wasm_full_4way", &entry)?;
    let rep = verify_differential_with_mode(
        "wasm_full_4way",
        &linked,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, "int:0");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} B >= {MAX_STANDALONE_AOT_BYTES} B",
        rep.aot_size_bytes
    );
    Ok(())
}

fn assert_linear(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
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
            .is_ok()
    );
    assert!(rep.assert_bytes(BytesExpectation::MustAllocate).is_ok());
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= PREFERRED_RATIO);
    }
}

#[test]
fn pmu_wasm_full_leb128_and_wasmgc_scale_linearly_1x_to_8x() -> TestRes {
    let drv = r#"
import leb128.{decode_uleb32, encode_uleb32};
import wasmgc.{wasmgc_bench_emit_structs};

bench_leb_roundtrip(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  bs = encode_uleb32(i * 17 + 3) else #lebBoundsError -> [];
  v = match decode_uleb32(bs, 0) { #lebDecodeError -> 0, r -> r.value };
  acc' = acc + v;
}.acc;

bench_wasmgc_structs(n: int) -> int = if n < 0 { 0 } else { wasmgc_bench_emit_structs(n).len };
"#;
    let (_tmp, entry) = stage_wasm_full("pmu", drv)?;
    let (_linked, unit) = link_and_compile("wasm_full_pmu", &entry)?;
    let jit = compile_jit(&unit)?;
    let sym_leb = unit
        .interner
        .get("bench_leb_roundtrip")
        .ok_or("missing sym")?;
    let sym_gc = unit
        .interner
        .get("bench_wasmgc_structs")
        .ok_or("missing sym")?;

    let rep_leb = check_scaling_fresh(
        "wasm_full_leb128_roundtrip_64_to_512",
        64,
        3,
        |n| (n, RtContext::new(DEFAULT_STACK_LIMIT)),
        |(n, mut ctx)| {
            let arg = OwnedWord::int(n as i64);
            let out = jit
                .call_by_name_owned(sym_leb, &mut ctx, &[&arg])
                .expect("jit leb");
            let v = out
                .as_ref(&ctx.heap)
                .expect("ref")
                .as_word()
                .as_int()
                .expect("int");
            ctx.heap.release(out).expect("release");
            assert_eq!(ctx.heap.live_objects(), 0, "RC leak in bench_leb_roundtrip");
            black_box(v);
        },
    )?;
    assert_linear(&rep_leb);

    let rep_gc = check_scaling_fresh(
        "wasm_full_wasmgc_emit_structs_64_to_512",
        64,
        3,
        |n| (n, RtContext::new(DEFAULT_STACK_LIMIT)),
        |(n, mut ctx)| {
            let arg = OwnedWord::int(n as i64);
            let out = jit
                .call_by_name_owned(sym_gc, &mut ctx, &[&arg])
                .expect("jit wasmgc");
            let v = out
                .as_ref(&ctx.heap)
                .expect("ref")
                .as_word()
                .as_int()
                .expect("int");
            ctx.heap.release(out).expect("release");
            assert_eq!(
                ctx.heap.live_objects(),
                0,
                "RC leak in bench_wasmgc_structs"
            );
            black_box(v);
        },
    )?;
    assert_linear(&rep_gc);
    Ok(())
}

#[test]
fn pmu_wasm_full_negative_controls_fail_closed() {
    let quad = check_scaling_fresh(
        "wasm_full_neg_quadratic",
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

    let alloc = check_scaling_fresh(
        "wasm_full_neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v.len());
        },
    )
    .expect("linear alloc succeeds");
    assert!(
        matches!(
            alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation"
    );
}
