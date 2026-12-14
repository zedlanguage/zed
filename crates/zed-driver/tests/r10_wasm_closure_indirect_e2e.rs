//! End-to-end verification of Wasm32 `NodeKind::Lambda` + `ApplyTarget::Indirect`
//! (`table funcref` + `elem` + `call_indirect`) and lockstep `zed/backend/wasm_full/`
//! `ZIR_CALL_INDIRECT` support:
//! 1. 4-way + WASI parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB
//!    == wasm32-wasip1`, `0` compiler symbols, `0` RPATHs, `live_objects() == 0`) on 0/1/multi-capture
//!    closures, higher-order functions, nested closures, and shared `else (#a | #b)` handlers.
//! 2. Fail-closed negative controls (arity mismatch & non-callable indirect target trap in Wasmtime
//!    while passing `wasm-validate`).
//! 3. Pure-Zed `zed/backend/wasm_full/` `ZIR_CALL_INDIRECT` lockstep emission, `wasm-validate`,
//!    live Wasmtime execution, and `@cryptosafe` / bounds negative controls.
//! 4. `zed-benchkit` hardware-PMU `1x -> 8x` linear scaling + negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::wasm::{WasmHost, compile_wasm};
use zed_codegen::{AtomTable, COMPILER_SYMBOL_DENYLIST, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, compile_workspace_file,
    inspect_elf64, run_jit, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirModule,
    ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes<T = ()> = Result<T, Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> TestRes<Self> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_wasm_clo_{tag}_{}_{seq}",
            std::process::id()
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
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn wasm_validate(path: &Path) -> TestRes {
    let out = Command::new("wasm-validate").arg(path).output()?;
    if !out.status.success() {
        return Err(String::from_utf8_lossy(&out.stderr).into_owned().into());
    }
    Ok(())
}

fn run_wasmtime(path: &Path, extra_args: &[&str]) -> TestRes<(i32, String, String)> {
    let out = Command::new("wasmtime")
        .arg("run")
        .args(extra_args)
        .arg(path)
        .output()?;
    Ok((
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    ))
}

const CLOSURE_PARITY_SRC: &str = r#"
apply_twice(f: (int) -> int, x: int) -> int = f(f(x));

make_affine(m: int, b: int) -> (int) -> int = (x: int) -> x * m + b;

fallible_step(code: int) -> int | #errA | #errB =
  if code == 1 then #errA
  else if code == 2 then #errB
  else code * 10;

recover_shared(code: int) -> int =
  fallible_step(code) else (#errA | #errB) -> 77;

main() -> int {
  zero_cap = (x: int) -> x * 3 + 1;
  k = 10;
  one_cap = (x: int) -> x + k;
  a = 2;
  b = 5;
  c = 7;
  multi_cap = (x: int, y: int) -> x * a + y * b + c;
  aff = make_affine(3, 4);
  r0 = zero_cap(6);
  r1 = one_cap(9);
  r2 = multi_cap(4, 3);
  r3 = apply_twice(aff, 2);
  r4 = recover_shared(1) + recover_shared(2) + recover_shared(3);
  r0 + r1 + r2 + r3 + r4
}
"#;

#[test]
fn t01_wasm_closure_and_indirect_4way_plus_wasi_parity() -> TestRes {
    let tmp = TempDirGuard::new("parity")?;
    let rep = verify_differential_with_mode(
        "r10_wasm_closure_4way",
        CLOSURE_PARITY_SRC,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.aot_canonical, "int:286", "4-way canonical mismatch");

    let unit = compile_source_with_mode(
        "r10_wasm_closure_4way",
        CLOSURE_PARITY_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "JIT live_objects leak");

    let elf_path = tmp.path().join("closure_aot");
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.opt_level = OptLevel::Speed;
    cfg.enable_proof_opts = true;
    cfg.strip = true;
    cfg.emit_dwarf = false;
    let _ = build_aot(&unit, &cfg)?;
    let elf = fs::read(&elf_path)?;
    check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "AOT ELF has RPATH");
    let info = inspect_elf64(&elf)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        assert!(
            !COMPILER_SYMBOL_DENYLIST.iter().any(|b| sym.contains(b)),
            "AOT ELF leaked compiler symbol `{sym}`"
        );
    }
    let elf_run = Command::new(&elf_path).output()?;
    assert!(elf_run.status.success());
    let native_stdout = String::from_utf8(elf_run.stdout)?.trim().to_owned();
    // 19 + 19 + 30 + 34 + (77 + 77 + 30) = 286
    assert_eq!(native_stdout, "int:286", "unexpected native closure result");

    let zir = &unit.elaborated().ok_or("missing elaborated ZIR")?.module;
    let wasm_bytes = compile_wasm(zir, &unit.interner, unit.atoms, WasmHost::Wasi)?;
    let wasm_path = tmp.path().join("closure_wasi.wasm");
    fs::write(&wasm_path, &wasm_bytes)?;
    wasm_validate(&wasm_path)?;
    let (wcode, wout, werr) = run_wasmtime(&wasm_path, &[])?;
    assert_eq!(wcode, 0, "wasmtime failed: {werr}");
    assert_eq!(
        format!("int:{}", wout.trim()),
        native_stdout,
        "WASI closure output diverged from 4-way native oracle"
    );
    Ok(())
}

#[test]
fn t02_wasm_indirect_negative_controls_trap_fail_closed() -> TestRes {
    let tmp = TempDirGuard::new("neg")?;
    let int_f = EdgeFact::typed(ZirType::Int);
    let sp = Span::synthetic();

    let unk_f = EdgeFact::typed(ZirType::Unknown);
    // 1. Arity mismatch: 2-param lambda called indirectly with 1 arg must trap fail-closed.
    {
        let mut names = Interner::new();
        let atoms = AtomTable::from_interner(&mut names);
        let mut b = ModuleBuilder::new();
        let (id_fn, id_reg, id_ps) = b.begin_function(
            names.intern("hide"),
            &[ParamSpec::new(unk_f.clone())],
            false,
            sp,
        )?;
        b.set_region_results(id_reg, &[id_ps[0]])?;
        let (r, _) = b.create_region(RegionKind::Function, &[])?;
        let (lr, lps) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        )?;
        let (_, sum) = b.emit_prim(lr, PrimOp::Add, &[lps[0], lps[1]], int_f.clone(), sp)?;
        b.set_region_results(lr, &[sum])?;
        let (_, lam) = b.emit_lambda(r, lr, 2, 1, &[], unk_f.clone(), sp)?;
        let (_, hidden) = b.emit_apply(
            r,
            ApplyTarget::Direct(id_fn),
            &[lam],
            std::slice::from_ref(&unk_f),
            sp,
        )?;
        let (_, arg) = b.emit_const(r, ConstVal::Int(Int::from(5)), int_f.clone(), sp)?;
        let (_, out) = b.emit_apply(
            r,
            ApplyTarget::Indirect,
            &[hidden[0], arg],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(r, &[out[0]])?;
        let f = b.add_function(names.intern("main"), r, true, sp)?;
        b.set_entry(f);
        let bytes = compile_wasm(&b.finish(), &names, atoms, WasmHost::Wasi)?;
        let p = tmp.path().join("arity_mismatch.wasm");
        fs::write(&p, &bytes)?;
        wasm_validate(&p)?;
        let (code, _, _) = run_wasmtime(&p, &[])?;
        assert_ne!(code, 0, "arity mismatch must trap fail-closed in Wasmtime");
    }

    // 2. Non-callable target: integer 42 passed as callee must trap fail-closed.
    {
        let mut names = Interner::new();
        let atoms = AtomTable::from_interner(&mut names);
        let mut b = ModuleBuilder::new();
        let (r, _) = b.create_region(RegionKind::Function, &[])?;
        let (_, not_fn) = b.emit_const(r, ConstVal::Int(Int::from(42)), int_f.clone(), sp)?;
        let (_, arg) = b.emit_const(r, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
        let (_, out) = b.emit_apply(
            r,
            ApplyTarget::Indirect,
            &[not_fn, arg],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(r, &[out[0]])?;
        let f = b.add_function(names.intern("main"), r, true, sp)?;
        b.set_entry(f);
        let bytes = compile_wasm(&b.finish(), &names, atoms, WasmHost::Wasi)?;
        let p = tmp.path().join("non_callable.wasm");
        fs::write(&p, &bytes)?;
        wasm_validate(&p)?;
        let (code, _, _) = run_wasmtime(&p, &[])?;
        assert_ne!(
            code, 0,
            "non-callable indirect target must trap fail-closed in Wasmtime"
        );
    }
    Ok(())
}

#[test]
fn t03_pure_zed_wasm_full_call_indirect_lockstep_and_negative_controls() -> TestRes {
    let tmp = TempDirGuard::new("zed_wasm_full")?;
    let probe = repo_root().join("zed/backend/wasm_full/_tmp_ci_probe.zed");
    let src = r#"
import lower.{lower_zir_module};
import lower_ir.{
  ZIR_CALL_INDIRECT,
  ZIR_I64_ADD,
  ZIR_I64_CONST,
  ZIR_I64_MUL,
  ZIR_LOCAL_GET,
  ZirModule,
  zb_finish,
  zb_new,
  zb_op,
  zb_op1,
};
import sections.{VAL_I32, VAL_I64};

local make_demo(cs: bool, bad_target: bool) -> ZirModule {
  f0 = zb_finish(
    "",
    [VAL_I64()],
    VAL_I64(),
    [],
    zb_op(zb_op1(zb_op1(zb_new(), ZIR_LOCAL_GET, 0), ZIR_I64_CONST, 10), ZIR_I64_ADD),
  );
  f1 = zb_finish(
    "",
    [VAL_I64()],
    VAL_I64(),
    [],
    zb_op(zb_op1(zb_op1(zb_new(), ZIR_LOCAL_GET, 0), ZIR_I64_CONST, 3), ZIR_I64_MUL),
  );
  tgt = if bad_target then 9 else 0;
  disp = zb_finish(
    "dispatch",
    [VAL_I32(), VAL_I64()],
    VAL_I64(),
    [],
    zb_op1(zb_op1(zb_op1(zb_new(), ZIR_LOCAL_GET, 1), ZIR_LOCAL_GET, 0), ZIR_CALL_INDIRECT, tgt),
  );
  ZirModule(
    funcs: [f0, f1, disp],
    use_gc: false,
    mem_pages: 0,
    data_bytes: [],
    br_tables: [],
    is_cryptosafe: cs,
  )
}

main() -> Utf8String {
  ok_bytes: [int] = match lower_zir_module(make_demo(false, false)) {
    #cryptosafeViolation -> [],
    #wasmGcRequired -> [],
    #wasmInvalidBrTable -> [],
    #wasmInvalidZirOp -> [],
    bs -> bs,
  };
  cs_rej = match lower_zir_module(make_demo(true, false)) {
    #cryptosafeViolation -> 1,
    _ -> 0,
  };
  oob_rej = match lower_zir_module(make_demo(false, true)) {
    #wasmInvalidZirOp -> 1,
    _ -> 0,
  };
  hex = loop i {
    initial .s = "";
    while i < ok_bytes.len;
    b = ok_bytes[i] else #outOfBounds -> 0;
    hi = (b div 16) mod 16;
    lo = b mod 16;
    d_hi = if hi < 10 then from_codepoint(48 + hi) else from_codepoint(87 + hi);
    d_lo = if lo < 10 then from_codepoint(48 + lo) else from_codepoint(87 + lo);
    s' = s ++ d_hi ++ d_lo;
  }.s;
  (if cs_rej == 1 then "cs=1" else "cs=0")
    ++ "|"
    ++ (if oob_rej == 1 then "oob=1" else "oob=0")
    ++ "|"
    ++ hex
}
"#;
    fs::write(&probe, src)?;
    let cw = compile_workspace_file(
        &probe,
        PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        },
    );
    let _ = fs::remove_file(&probe);
    let cw = cw?;
    assert!(
        !cw.has_errors(),
        "{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    let out = run_jit(cw.require_compiled()?, &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0);
    let surface = out.surface.trim_matches('"');
    let parts: Vec<&str> = surface.split('|').collect();
    assert_eq!(parts.len(), 3, "unexpected probe output: {surface}");
    assert_eq!(
        parts[0], "cs=1",
        "cryptosafe must reject secret call_indirect"
    );
    assert_eq!(
        parts[1], "oob=1",
        "out-of-bounds call_indirect target must fail"
    );
    let hex = parts[2];
    assert!(!hex.is_empty() && hex.len() % 2 == 0);
    let wasm: Vec<u8> = (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16))
        .collect::<Result<_, _>>()?;
    let p = tmp.path().join("zed_wasm_full_ci.wasm");
    fs::write(&p, &wasm)?;
    wasm_validate(&p)?;

    let invoke = |idx: &str, x: &str| -> TestRes<String> {
        let out = Command::new("wasmtime")
            .args(["run", "--invoke", "dispatch"])
            .arg(&p)
            .args([idx, x])
            .output()?;
        assert!(
            out.status.success(),
            "wasmtime invoke failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        Ok(String::from_utf8(out.stdout)?.trim().to_owned())
    };
    assert_eq!(invoke("0", "7")?, "17");
    assert_eq!(invoke("1", "7")?, "21");
    Ok(())
}

fn build_closure_chain_zir(n: usize) -> TestRes<(ZirModule, Interner, AtomTable)> {
    let mut names = Interner::new();
    let atoms = AtomTable::from_interner(&mut names);
    let (int_f, sp, mut b) = (
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
        ModuleBuilder::new(),
    );
    let (r, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, mut acc) = b.emit_const(r, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    for i in 0..n {
        let k_val = ConstVal::Int(Int::from((i as i64) + 1));
        let (_, k) = b.emit_const(r, k_val, int_f.clone(), sp)?;
        let pspec = [ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())];
        let (lr, lps) = b.create_region(RegionKind::Lambda, &pspec)?;
        let (_, sum) = b.emit_prim(lr, PrimOp::Add, &[lps[0], lps[1]], int_f.clone(), sp)?;
        b.set_region_results(lr, &[sum])?;
        let (_, lam) = b.emit_lambda(r, lr, 1, 1, &[k], int_f.clone(), sp)?;
        let res = std::slice::from_ref(&int_f);
        acc = b
            .emit_apply(r, ApplyTarget::Indirect, &[lam, acc], res, sp)?
            .1[0];
    }
    b.set_region_results(r, &[acc])?;
    let f = b.add_function(names.intern("main"), r, true, sp)?;
    b.set_entry(f);
    Ok((b.finish(), names, atoms))
}

#[test]
fn t04_wasm_closure_indirect_pmu_1x_to_8x_scaling_and_negative_control() -> TestRes {
    let input_1x = build_closure_chain_zir(32)?;
    let input_8x = build_closure_chain_zir(256)?;
    let rep = check_scaling(
        "wasm_closure_indirect_lower_wat",
        32,
        256,
        |n| if n == 32 { &input_1x } else { &input_8x },
        |(zir, names, atoms)| {
            let wat = zed_codegen::wasm::lower_wat(zir, names, *atoms, WasmHost::Wasi)
                .expect("lower_wat scaling");
            black_box(wat.len())
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    println!(
        "\n### Wasm Closure/Indirect Lowering PMU Scaling (32 -> 256 lambdas): work={:.2}x ({:?}), bytes={:.2}x\n",
        rep.work_ratio,
        rep.metric,
        rep.bytes_ratio.unwrap_or(0.0),
    );

    // Negative control: corrupted wasm magic must fail both wasm-validate and wasmtime.
    let tmp = TempDirGuard::new("scale_neg")?;
    let mut wasm = compile_wasm(&input_1x.0, &input_1x.1, input_1x.2, WasmHost::Wasi)?;
    let ok_path = tmp.path().join("chain_32.wasm");
    fs::write(&ok_path, &wasm)?;
    wasm_validate(&ok_path)?;
    let (code, out, err) = run_wasmtime(&ok_path, &[])?;
    assert_eq!(code, 0, "chain_32 failed: {err}");
    // 1 + sum(1..=32) = 1 + 528 = 529
    assert_eq!(out.trim(), "529");

    wasm[0] ^= 0xFF;
    let bad_path = tmp.path().join("corrupt_32.wasm");
    fs::write(&bad_path, &wasm)?;
    assert!(wasm_validate(&bad_path).is_err());
    let (bcode, _, _) = run_wasmtime(&bad_path, &[])?;
    assert_ne!(bcode, 0);
    Ok(())
}
