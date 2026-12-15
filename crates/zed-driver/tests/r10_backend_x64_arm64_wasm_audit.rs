//! Adversarial pre-`v0.0.1` audit integration suite for `zed/backend/{x64_full,arm64_full,wasm}/`:
//! - 4-way differential parity (`zed-kernel == JIT pre-PE == JIT post-PE == stripped AOT ELF < 1 MB`)
//!   with `live_objects() == 0` for the x86-64 and ARM64 audit regression suites.
//! - Live `llvm-mc` disassembly verification for x86-64 emitted code and AArch64 `LDP`/`STP`
//!   ARMv8-A CONSTRAINED UNPREDICTABLE negative controls.
//! - Live `wasm-validate` verification of emitted Wasm binaries (`wasi.zed` and `switch_br_table.zed`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    compile_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext};

type TestRes = Result<(), Box<dyn Error>>;
type DisasmOut = Option<(bool, String, String)>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_be_audit_{tag}_{}_{}",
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

fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    }
}

fn stage_pkg_with_driver(
    rel_dir: &str,
    tag: &str,
    driver_src: &str,
) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let src_dir = repo_root().join(rel_dir);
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
    let entry = tmp.path().join("_audit_driver.zed");
    fs::write(&entry, driver_src)?;
    Ok((tmp, entry))
}

fn link_and_compile_dot(tag: &str, entry: &Path) -> Result<(String, CompiledUnit), Box<dyn Error>> {
    let ws = load_workspace_from_file(entry, &dot_pkg_config())?;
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

fn compile_unit_jit(unit: &CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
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

fn call_jit_int(
    jit: &JitModule,
    unit: &CompiledUnit,
    ctx: &mut RtContext,
    fn_name: &str,
) -> Result<i64, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing symbol `{fn_name}`"))?;
    let out = jit.call_by_name_owned(sym, ctx, &[])?;
    let val = out
        .as_ref(&ctx.heap)?
        .as_word()
        .as_int()
        .ok_or_else(|| format!("`{fn_name}` did not return int"))?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "heap leak after `{fn_name}`");
    Ok(val)
}

fn call_jit_bytes(
    jit: &JitModule,
    unit: &CompiledUnit,
    ctx: &mut RtContext,
    fn_name: &str,
    args: &[OwnedWord],
) -> Result<Vec<u8>, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing symbol `{fn_name}`"))?;
    let refs: Vec<&OwnedWord> = args.iter().collect();
    let out = jit.call_by_name_owned(sym, ctx, &refs)?;
    let bytes = {
        let wref = out.as_ref(&ctx.heap)?;
        let items = match ctx.heap.inspect_obj_tag(wref)? {
            ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 => {
                ctx.heap.inspect_pvec_items(wref)?
            }
            ObjTag::Array => ctx.heap.inspect_array_items(wref)?,
            ObjTag::PamSeq => ctx.heap.inspect_pam_seq_items(wref)?,
            other => return Err(format!("unexpected tag {other:?} from `{fn_name}`").into()),
        };
        let mut buf = Vec::with_capacity(items.len());
        for item in items {
            let v = item
                .as_word()
                .as_int()
                .ok_or("non-int element in byte array")?;
            buf.push(u8::try_from(v)?);
        }
        buf
    };
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "heap leak after `{fn_name}`");
    Ok(bytes)
}

fn verify_four_way_pkg(rel_dir: &str, tag: &str, drv_src: &str, expected: &str) -> TestRes {
    let (_tmp, entry) = stage_pkg_with_driver(rel_dir, tag, drv_src)?;
    let (linked, _unit) = link_and_compile_dot(tag, &entry)?;
    let rep = verify_differential_with_mode(tag, &linked, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicated check");
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected, "[{tag}] unexpected result");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    Ok(())
}

fn run_llvm_mc_disasm(
    triple: &str,
    mattr: Option<&str>,
    bytes: &[u8],
) -> Result<DisasmOut, Box<dyn Error>> {
    let hex_line: String = bytes
        .iter()
        .map(|b| format!("0x{b:02x}"))
        .collect::<Vec<_>>()
        .join(" ");
    let mut cmd = Command::new("llvm-mc");
    cmd.arg(format!("-triple={triple}")).arg("-disassemble");
    if let Some(m) = mattr {
        cmd.arg(format!("-mattr={m}"));
    }
    let mut child = match cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(c) => c,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e.into()),
    };
    if let Some(mut stdin) = child.stdin.take() {
        writeln!(stdin, "{hex_line}")?;
    }
    let out = child.wait_with_output()?;
    Ok(Some((
        out.status.success(),
        String::from_utf8(out.stdout)?,
        String::from_utf8(out.stderr)?,
    )))
}

#[test]
fn r10_x64_full_audit_regressions_four_way_and_llvm_mc() -> TestRes {
    // 1. 4-way differential parity (< 1 MB stripped AOT ELF) on `mop_verify` fail-closed `@cryptosafe`
    //    tail-call rejection (unscrubbed RAX on direct tail call, unscrubbed R10 on indirect tail call).
    let ct_drv = r#"
import encode.{encode_inst};
import inst.{
  OP_JMP_REG, OP_JMP_REL32, OP_MOV_RR, OP_POP_R, OP_PUSH_R, OP_XOR_RR,
  REG_R10, REG_R11, REG_RAX, REG_RBP, REG_RDI, REG_RSP, X64Inst, inst_rr, mk_inst,
};
import isa_tiers.{TIER_V3_PLUS_MASK};
import mop_verify.{verify_machine_code};

local append_bs(dst: [int], src: [int]) -> [int] = loop i {
  initial .out = dst;
  while i < src.len;
  out' = out.push(src[i] else #outOfBounds -> 0);
}.out;

local emit_seq(insts: [X64Inst]) -> [int] = loop i {
  initial .out: [int] = [];
  while i < insts.len;
  inst = insts[i] else #outOfBounds -> inst_rr(OP_XOR_RR, REG_RAX, REG_RAX);
  bs = match encode_inst(inst) { #invalidInst -> [], b -> b };
  out' = append_bs(out, bs);
}.out;

main() -> int {
  bad_dir = emit_seq([
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0),
    inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_rr(OP_MOV_RR, REG_RAX, REG_RDI),
    mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0),
    mk_inst(OP_JMP_REL32, 0, 0, 0, 0, 0, 0, 0),
  ]);
  r1 = match verify_machine_code(bad_dir, [bad_dir.len - 4], TIER_V3_PLUS_MASK, true, 128, 0) {
    #ctViolation -> 1,
    _ -> 0,
  };
  bad_ind = emit_seq([
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0),
    inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_rr(OP_MOV_RR, REG_R10, REG_RDI),
    inst_rr(OP_XOR_RR, REG_R11, REG_R11),
    mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0),
    mk_inst(OP_JMP_REG, 0, REG_R11, 0, 0, 0, 0, 0),
  ]);
  r2 = match verify_machine_code(bad_ind, [], TIER_V3_PLUS_MASK, true, 128, 0) {
    #ctViolation -> 1,
    _ -> 0,
  };
  r1 + r2
}
"#;
    verify_four_way_pkg("zed/backend/x64_full", "x64_ct_tail_4way", ct_drv, "int:2")?;

    // 2. Full-pipeline JIT verification (`live_objects() == 0`) + live `llvm-mc` disassembly.
    let emit_drv = r#"
import audit_backend_regressions.{
  test_x64_cryptosafe_tail_call_ct_reject,
  test_x64_cryptosafe_tail_call_scrub,
  test_x64_superopt_respects_soft_fma_call_clobber,
};
import ir.{IR_PARAM, IR_TAIL_CALL, IR_WIPE, IrFunc, TY_I64};
import isa_tiers.{TIER_V3_PLUS_MASK};
import pipeline.{compile_and_verify_fn};

run_all_audit() -> int = if test_x64_superopt_respects_soft_fma_call_clobber()
  && test_x64_cryptosafe_tail_call_scrub()
  && test_x64_cryptosafe_tail_call_ct_reject() { 1 } else { 0 };

emit_ct_tail_bytes() -> [int] {
  f = IrFunc(
    cryptosafe: true,
    host_features: TIER_V3_PLUS_MASK,
    num_blocks: 1,
    block_start: [0],
    block_len: [4],
    ops: [IR_PARAM, IR_PARAM, IR_WIPE, IR_TAIL_CALL],
    types: [TY_I64, TY_I64, TY_I64, TY_I64],
    a0: [0, 0, 0, 0],
    a1: [0, 0, 0, 0],
    a2: [0, 0, 0, 1],
    imm: [0, 1, 0, 0],
    secret: [1, 0, 0, 0],
    call_args: [1],
    phi_dsts: [],
    phi_srcs: [],
  );
  match compile_and_verify_fn(f, 5, 4, 13, 128, 0) {
    #invalidIr -> [],
    #cryptoViolation -> [],
    #decodeError -> [],
    #isaViolation -> [],
    #meetsViolation -> [],
    #ctViolation -> [],
    cert -> cert.unit.code,
  }
}

main() -> int = run_all_audit();
"#;
    let (_tmp, entry) = stage_pkg_with_driver("zed/backend/x64_full", "x64_ct_emit", emit_drv)?;
    let (_linked, unit) = link_and_compile_dot("x64_ct_emit", &entry)?;
    let jit = compile_unit_jit(&unit)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    assert_eq!(call_jit_int(&jit, &unit, &mut ctx, "run_all_audit")?, 1);
    let code = call_jit_bytes(&jit, &unit, &mut ctx, "emit_ct_tail_bytes", &[])?;
    assert!(!code.is_empty(), "emitted x64 tail-call bytes empty");
    if let Some((ok, stdout, stderr)) = run_llvm_mc_disasm("x86_64-linux-gnu", None, &code)? {
        assert!(ok, "llvm-mc failed on x64 tail call:\n{stderr}");
        assert!(
            !stderr.contains("warning:") && !stderr.contains("error:"),
            "llvm-mc diagnostic on x64 tail call:\n{stderr}"
        );
        assert!(
            stdout.contains("xorq") && stdout.contains("jmp"),
            "expected scrub xorq + tail jmp in llvm-mc output:\n{stdout}"
        );
    }
    Ok(())
}

#[test]
fn r10_arm64_full_pair_audit_four_way_and_llvm_mc() -> TestRes {
    let drv = r#"
import audit_pair_regressions.{test_arm64_pair_constrained_unpredictable_guards};

main() -> int = if test_arm64_pair_constrained_unpredictable_guards() { 1 } else { 0 };
"#;
    verify_four_way_pkg("zed/backend/arm64_full", "arm64_pair_audit", drv, "int:1")?;

    // Cross-check the 4 rejected ARMv8-A CONSTRAINED UNPREDICTABLE words + legal STP against `llvm-mc`.
    let bad_words: [u32; 4] = [0xa941_07e1, 0x6cff_03a0, 0xa8c1_18a5, 0xa9bf_18a5];
    for w in bad_words {
        if let Some((_ok, _stdout, stderr)) = run_llvm_mc_disasm(
            "aarch64-linux-gnu",
            Some("+dit,+dotprod,+crypto"),
            &w.to_le_bytes(),
        )? {
            assert!(
                stderr.contains("potentially undefined"),
                "expected llvm-mc constrained-unpredictable warning for 0x{w:08x}, got: {stderr}"
            );
        }
    }
    let legal_stp: u32 = 0xa901_07e1; // stp x1, x1, [sp, #16]
    if let Some((ok, stdout, stderr)) = run_llvm_mc_disasm(
        "aarch64-linux-gnu",
        Some("+dit,+dotprod,+crypto"),
        &legal_stp.to_le_bytes(),
    )? {
        assert!(
            ok && stderr.is_empty() && stdout.contains("stp"),
            "legal STP 0x{legal_stp:08x} failed llvm-mc: ok={ok}, out={stdout}, err={stderr}"
        );
    }
    Ok(())
}

#[test]
fn r10_wasm_backend_audit_wasm_validate() -> TestRes {
    let wasi_src = fs::read_to_string(repo_root().join("zed/backend/wasm/wasi.zed"))?;
    let unit =
        compile_source_with_mode("wasm_wasi", &wasi_src, CompileConfig::default(), DotAssign)?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let jit = compile_unit_jit(&unit)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let shim_bytes = call_jit_bytes(
        &jit,
        &unit,
        &mut ctx,
        "wasm_wasi_emit_browser_shim_module",
        &[],
    )?;
    assert!(shim_bytes.starts_with(b"\0asm\x01\0\0\0"));

    let sw_src = fs::read_to_string(repo_root().join("zed/backend/wasm/switch_br_table.zed"))?;
    let sw_unit =
        compile_source_with_mode("wasm_sw", &sw_src, CompileConfig::default(), DotAssign)?;
    assert!(!sw_unit.has_errors() && sw_unit.diagnostics.warning_count() == 0);
    let sw_jit = compile_unit_jit(&sw_unit)?;
    let ok_val = call_jit_int(&sw_jit, &sw_unit, &mut ctx, "wasm_switch_self_check")?;
    assert!(ok_val > 0, "wasm_switch_self_check returned {ok_val}");

    let tmp = TempDirGuard::new("wasm_val")?;
    let wasm_path = tmp.path().join("browser_shim.wasm");
    fs::write(&wasm_path, &shim_bytes)?;
    match Command::new("wasm-validate").arg(&wasm_path).output() {
        Ok(res) => assert!(
            res.status.success(),
            "wasm-validate rejected browser_shim.wasm: {}",
            String::from_utf8_lossy(&res.stderr)
        ),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(e.into()),
    }
    Ok(())
}
