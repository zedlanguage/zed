//! End-to-end verification, 4-way differential parity, `llvm-mc` disassembly oracle, SEH binary audit,
//! and negative controls for `zed/backend/abi/` (6-Profile `AbiSpec`, `ArchRegModel` Wimmer-Franz SSA
//! Register Allocator, and `ArchSchedModel` List Scheduler).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::ast::Decl;
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_r10_abi_{tag}_{}_{seq}", std::process::id()));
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

fn abi_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/backend/abi")
}

fn sorted_zed_files(dir: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut out = Vec::new();
    for entry in fs::read_dir(dir)? {
        let p = entry?.path();
        if p.extension().is_some_and(|e| e == "zed") {
            out.push(p);
        }
    }
    out.sort();
    Ok(out)
}

fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    }
}

fn stage_with_driver(
    tag: &str,
    driver_src: &str,
) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    fs::copy(
        abi_dir().join("zed.manifest"),
        tmp.path().join("zed.manifest"),
    )?;
    for path in sorted_zed_files(&abi_dir())? {
        let fname = path.file_name().ok_or("missing file name")?;
        fs::copy(&path, tmp.path().join(fname))?;
    }
    let entry = tmp.path().join("_driver_entry.zed");
    fs::write(&entry, driver_src)?;
    Ok((tmp, entry))
}

fn link_and_compile(tag: &str, entry: &Path) -> Result<(String, CompiledUnit), Box<dyn Error>> {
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

struct AbiJit {
    unit: CompiledUnit,
    jit: JitModule,
    ctx: RtContext,
}

impl AbiJit {
    fn from_driver(tag: &str, drv: &str) -> Result<Self, Box<dyn Error>> {
        let (_tmp, entry) = stage_with_driver(tag, drv)?;
        let (_linked, unit) = link_and_compile(tag, &entry)?;
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self {
            unit,
            jit,
            ctx: RtContext::new(DEFAULT_STACK_LIMIT),
        })
    }

    fn call_int(&mut self, name: &str, args: &[OwnedWord]) -> Result<i64, Box<dyn Error>> {
        let sym = self
            .unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        let refs: Vec<&OwnedWord> = args.iter().collect();
        let out = self.jit.call_by_name_owned(sym, &mut self.ctx, &refs)?;
        let val = out
            .as_ref(&self.ctx.heap)?
            .as_word()
            .as_int()
            .ok_or_else(|| format!("`{name}` did not return int"))?;
        self.ctx.heap.release(out)?;
        assert_eq!(self.ctx.heap.live_objects(), 0, "heap leak after `{name}`");
        Ok(val)
    }

    fn call_ints(&mut self, name: &str, args: &[OwnedWord]) -> Result<Vec<i64>, Box<dyn Error>> {
        let sym = self
            .unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        let refs: Vec<&OwnedWord> = args.iter().collect();
        let out = self.jit.call_by_name_owned(sym, &mut self.ctx, &refs)?;
        let vals = {
            let wref = out.as_ref(&self.ctx.heap)?;
            let items = match self.ctx.heap.inspect_obj_tag(wref)? {
                ObjTag::PVecRoot => self.ctx.heap.inspect_pvec_items(wref)?,
                ObjTag::FlatI64 | ObjTag::FlatF64 => self.ctx.heap.inspect_flat_items(wref)?,
                ObjTag::Array => self.ctx.heap.inspect_array_items(wref)?,
                ObjTag::PamSeq => self.ctx.heap.inspect_pam_seq_items(wref)?,
                ObjTag::FlatI64 => self.ctx.heap.inspect_flat_items(wref)?,
                other => return Err(format!("unexpected tag {other:?} from `{name}`").into()),
            };
            items
                .iter()
                .map(|i| i.as_word().as_int().ok_or_else(|| "non-int item".into()))
                .collect::<Result<Vec<_>, Box<dyn Error>>>()?
        };
        self.ctx.heap.release(out)?;
        assert_eq!(self.ctx.heap.live_objects(), 0, "heap leak after `{name}`");
        Ok(vals)
    }
}

fn ints_to_u8(vals: &[i64]) -> Result<Vec<u8>, Box<dyn Error>> {
    vals.iter()
        .map(|&v| u8::try_from(v).map_err(|_| format!("byte out of range: {v}").into()))
        .collect()
}

fn read_u32_le(b: &[u8], off: usize) -> Result<u32, Box<dyn Error>> {
    Ok(u32::from_le_bytes(
        b.get(off..off + 4).ok_or("EOF u32")?.try_into()?,
    ))
}

fn disassemble_llvm_mc(args: &[&str], bytes: &[u8]) -> Result<String, Box<dyn Error>> {
    let hex_input: String = bytes
        .iter()
        .map(|b| format!("0x{b:02x}"))
        .collect::<Vec<_>>()
        .join(" ");
    let mut child = Command::new("/usr/bin/llvm-mc")
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin.write_all(hex_input.as_bytes())?;
    }
    let out = child.wait_with_output()?;
    assert!(
        out.status.success(),
        "llvm-mc failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        String::from_utf8(out.stderr)?.trim().is_empty(),
        "llvm-mc stderr not empty"
    );
    Ok(String::from_utf8(out.stdout)?)
}

#[test]
fn abi_modules_pass_canon_fmt_loc_col_and_function_size_hygiene() -> TestRes {
    assert!(abi_dir().join("zed.manifest").is_file());
    let files = sorted_zed_files(&abi_dir())?;
    assert!(
        files.len() >= 13,
        "expected >= 13 modular .zed files under zed/backend/abi/, found {}",
        files.len()
    );
    for (idx, path) in files.iter().enumerate() {
        let src = fs::read_to_string(path)?;
        let line_cnt = src.lines().count();
        assert!(
            line_cnt <= 500,
            "{} has {line_cnt} lines > 500",
            path.display()
        );
        for (lno, line) in src.lines().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "{}:{} exceeds 110 cols ({})",
                path.display(),
                lno + 1,
                line.chars().count()
            );
            assert!(
                !line.contains('\t')
                    && !line.contains("else _ ->")
                    && !(line.starts_with(' ') && line.trim_start().starts_with("local ")),
                "{}:{} violates DotAssign hygiene: {line}",
                path.display(),
                lno + 1
            );
        }
        let fid = FileId(u32::try_from(idx)?);
        let mut interner = zed_intern::Interner::new();
        let parsed = parse_module_with_mode(fid, &src, &mut interner, DotAssign);
        assert!(
            parsed.errors.is_empty(),
            "{}: {:?}",
            path.display(),
            parsed.errors
        );
        for decl_id in &parsed.top_decls {
            if let Some(Decl::Function { name, .. }) = parsed.arena.decl(*decl_id) {
                let sp = parsed.arena.decl_span(*decl_id).ok_or("missing span")?;
                let fn_lines = src[sp.start.as_usize()..sp.end.as_usize()].lines().count();
                assert!(
                    fn_lines <= 80,
                    "{} function `{}` has {fn_lines} lines > 80",
                    path.display(),
                    interner.resolve(*name).unwrap_or("?")
                );
            }
        }
        let fmt1 = format_source_canonical_with_mode(fid, &src, DotAssign)?;
        let fmt2 = format_source_canonical_with_mode(fid, &fmt1.formatted, DotAssign)?;
        assert_eq!(
            fmt1.formatted,
            fmt2.formatted,
            "{} fmt not idempotent",
            path.display()
        );
        assert_eq!(
            src,
            fmt1.formatted,
            "{} drifts from CanonFmt",
            path.display()
        );
    }
    Ok(())
}

const PARITY_ORACLE_DRIVER: &str = r#"
import bench.{
  extract_arm64_win_large_frame_bytes, extract_win64_seh_bundle, extract_win_arm64_seh_bundle,
  extract_x64_win64_large_frame_bytes, verify_cross_isa_par_copy, verify_pressure_throttling_workload,
};
import inst_arm64.{ARM_RET, ArmInst, arm64_decode_word, arm64_encode_word, arm64_inst_eq};
import inst_x64.{X64Inst, X64_SUB_RI, x64_decode_inst, x64_encode_and_verify, x64_inst_eq};
import reg_model.{OP_CLASS_ALU, arch_reg_model_from_abi};
import regalloc.{RaProgram, verify_ra_result, wimmer_franz_alloc};
import self_test.{
  verify_all_6_abi_profiles, verify_call_frames_and_roundtrips, verify_regalloc_and_par_copy,
  verify_sched_and_cryptosafe,
};
import spec.{TARGET_AARCH64_LINUX, TARGET_AARCH64_MACOS, TARGET_AARCH64_WINDOWS, abi_spec_for_target};
import util.{gi, si};

run_self_tests() -> int = verify_all_6_abi_profiles()
  + verify_call_frames_and_roundtrips()
  + verify_regalloc_and_par_copy()
  + verify_sched_and_cryptosafe();

run_cross_par_copy() -> int = verify_cross_isa_par_copy();
run_pressure_throttle() -> int = verify_pressure_throttling_workload();
run_x64_bytes() -> [int] = extract_x64_win64_large_frame_bytes();
run_arm64_bytes() -> [int] = extract_arm64_win_large_frame_bytes();
run_win64_seh() -> [int] = extract_win64_seh_bundle();
run_win_arm64_seh() -> [int] = extract_win_arm64_seh_bundle();

run_negative_controls() -> int {
  p_x18 = RaProgram(
    num_vregs: 1, start_pos: [0], end_pos: [4], is_vec: [0], fixed_reg: [18],
    op_class: [OP_CLASS_ALU], src0_vreg: [-1], src1_vreg: [-1],
    call_positions: [], clobber_pos: [], clobber_mask: [], out_arg_bytes: 0,
  );
  ok_lin_x18 = match abi_spec_for_target(TARGET_AARCH64_LINUX) {
    #invalidTarget -> false,
    s -> match wimmer_franz_alloc(arch_reg_model_from_abi(s), p_x18) {
      #reservedRegViolation -> false,
      r -> gi(r.vreg_phys, 0, -1) == 18 && verify_ra_result(arch_reg_model_from_abi(s), p_x18, r),
    },
  };
  ok_mac_rej = match abi_spec_for_target(TARGET_AARCH64_MACOS) {
    #invalidTarget -> false,
    s -> match wimmer_franz_alloc(arch_reg_model_from_abi(s), p_x18) {
      #reservedRegViolation -> true,
      _ -> false,
    },
  };
  ok_win_rej = match abi_spec_for_target(TARGET_AARCH64_WINDOWS) {
    #invalidTarget -> false,
    s -> match wimmer_franz_alloc(arch_reg_model_from_abi(s), p_x18) {
      #reservedRegViolation -> true,
      _ -> false,
    },
  };
  x_ins = X64Inst(op: X64_SUB_RI, dst: 4, src: 0, disp: 0, imm: 4096, cc: 0);
  (xb, xok) = x64_encode_and_verify([x_ins]);
  xb_bad = si(xb, 0, bitXor(gi(xb, 0, 0), 1));
  ok_x_flip = xok && match x64_decode_inst(xb_bad, 0) {
    #decodeError -> true,
    d -> !x64_inst_eq(d.inst, x_ins),
  };
  a_ins = ArmInst(op: ARM_RET, rd: 0, rn: 30, rm: 0, ra: 0, imm: 0, cond: 0, shift: 0);
  aw = arm64_encode_word(a_ins);
  ok_a_flip = match arm64_decode_word(bitXor(aw, 1)) {
    #decodeError -> true,
    d -> !arm64_inst_eq(d, a_ins),
  };
  if ok_lin_x18 && ok_mac_rej && ok_win_rej && ok_x_flip && ok_a_flip then 5 else -1
}

main() -> int = run_self_tests();
"#;

fn audit_llvm_mc_disassembly(j: &mut AbiJit) -> TestRes {
    let x64_bytes = ints_to_u8(&j.call_ints("run_x64_bytes", &[])?)?;
    let x64_asm = disassemble_llvm_mc(
        &[
            "--disassemble",
            "--triple=x86_64-pc-windows-msvc",
            "--output-asm-variant=1",
        ],
        &x64_bytes,
    )?;
    for needle in [
        "push\trbp",
        "push\trbx",
        "push\trsi",
        "push\trdi",
        "push\tr12",
        "mov\trbp, rsp",
        "sub\trsp, rax",
        "movaps\txmmword ptr [rsp + 32], xmm6",
        "movaps\txmm6, xmmword ptr [rsp + 32]",
        "sub\tr11, 4096",
        "test\tqword ptr [r11], r11",
        "cmp\tr11, r10",
        "ja",
        "ret",
    ] {
        assert!(
            x64_asm.contains(needle),
            "x86-64 llvm-mc missing `{needle}`:\n{x64_asm}"
        );
    }

    let a64_bytes = ints_to_u8(&j.call_ints("run_arm64_bytes", &[])?)?;
    let a64_asm = disassemble_llvm_mc(
        &[
            "--disassemble",
            "--triple=aarch64-pc-windows-msvc",
            "-mattr=+dit",
        ],
        &a64_bytes,
    )?;
    for needle in [
        "mov\tx15,",
        "bl\t",
        "sub\tsp, sp, x15, lsl #4",
        "stp\tx29, x30, [sp]",
        "mov\tx29, sp",
        "msr\tDIT, #1",
        "stp\tx19, x20, [sp, #16]",
        "stp\td8, d9, [sp, #48]",
        "eor\tx16, x16, x16",
        "msr\tDIT, #0",
        "ldr\txzr, [x16]",
        "subs\tx17, x17, #256",
        "b.hi\t",
        "ret",
    ] {
        assert!(
            a64_asm.contains(needle),
            "ARM64 llvm-mc missing `{needle}`:\n{a64_asm}"
        );
    }
    Ok(())
}

fn audit_seh_binary_tables(j: &mut AbiJit) -> TestRes {
    let w64_seh = j.call_ints("run_win64_seh", &[])?;
    let (p_len, x_len, code_len) = (
        usize::try_from(w64_seh[0])?,
        usize::try_from(w64_seh[1])?,
        u32::try_from(w64_seh[2])?,
    );
    assert_eq!(p_len, 12);
    assert!(x_len >= 12 && x_len % 4 == 0);
    let pdata = ints_to_u8(&w64_seh[3..3 + p_len])?;
    let xdata = ints_to_u8(&w64_seh[3 + p_len..3 + p_len + x_len])?;
    assert_eq!(read_u32_le(&pdata, 4)? - read_u32_le(&pdata, 0)?, code_len);
    assert_eq!(xdata[0] & 7, 1, "Win64 UNWIND_INFO version must be 1");
    let code_cnt = usize::from(xdata[2]);
    assert!(code_cnt >= 9, "expected pushes + alloc + 3 XMM saves");
    assert_eq!(xdata.len(), 4 + code_cnt.div_ceil(2) * 4);

    let a64_seh = j.call_ints("run_win_arm64_seh", &[])?;
    let (pp_len, p_code, fp_len, fx_len, f_code) = (
        usize::try_from(a64_seh[0])?,
        u32::try_from(a64_seh[1])?,
        usize::try_from(a64_seh[2])?,
        usize::try_from(a64_seh[3])?,
        u32::try_from(a64_seh[4])?,
    );
    assert_eq!((pp_len, fp_len), (8, 8));
    assert!(fx_len >= 8 && fx_len % 4 == 0);
    let p_bytes = ints_to_u8(&a64_seh[5..5 + pp_len])?;
    let fp_bytes = ints_to_u8(&a64_seh[5 + pp_len..5 + pp_len + fp_len])?;
    let fx_bytes = ints_to_u8(&a64_seh[5 + pp_len + fp_len..5 + pp_len + fp_len + fx_len])?;
    let packed_w1 = read_u32_le(&p_bytes, 4)?;
    assert_eq!(
        packed_w1 & 3,
        1,
        "ARM64 small frame must use Flag=1 packed unwind"
    );
    assert_eq!(((packed_w1 >> 2) & 0x7FF) * 4, p_code);
    assert_eq!(
        read_u32_le(&fp_bytes, 4)? & 3,
        0,
        "ARM64 __chkstk frame must reference .xdata"
    );
    assert_eq!((read_u32_le(&fx_bytes, 0)? & 0x3_FFFF) * 4, f_code);
    Ok(())
}

#[test]
fn abi_profiles_call_frames_seh_chkstk_llvm_mc_and_negative_controls() -> TestRes {
    let mut j = AbiJit::from_driver("parity_oracle", PARITY_ORACLE_DRIVER)?;
    assert_eq!(j.call_int("run_self_tests", &[])?, 400);
    assert_eq!(j.call_int("run_cross_par_copy", &[])?, 1);
    let p_thr = j.call_int("run_pressure_throttle", &[])?;
    assert!(
        p_thr >= 100 && (p_thr % 100) < 18,
        "pressure throttle failed: {p_thr}"
    );
    assert_eq!(j.call_int("run_negative_controls", &[])?, 5);
    audit_llvm_mc_disassembly(&mut j)?;
    audit_seh_binary_tables(&mut j)
}

fn verify_four_way_sub1mb(tag: &str, drv_src: &str, expected: &str) -> TestRes {
    let (_tmp_d, entry) = stage_with_driver(tag, drv_src)?;
    let (linked, unit) = link_and_compile(tag, &entry)?;
    let rep = verify_differential_with_mode(tag, &linked, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, expected);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.path().join(tag)))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(
        audit.debug_bytes, 0,
        "[{tag}] stripped AOT ELF must have 0 debug bytes"
    );
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let run = Command::new(&built.binary.path).output()?;
    assert!(
        run.status.success(),
        "[{tag}] AOT execution failed: {run:?}"
    );
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected);
    eprintln!(
        "[r10_abi_regalloc_sched_parity] 4-way parity OK ({tag}): {} ({} B stripped ELF < 1 MB)",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

const FOUR_WAY_CASES: [(&str, &str, &str); 4] = [
    (
        "abi_6profiles_call_lower",
        r#"
import call_lower.{ARG_F64, ARG_I16, ARG_I64, ARG_I8, ARG_WORD16, ArgLoc, CALL_CONV_C, CALL_CONV_FASTCC, LOC_GPR_PAIR, LOC_STACK, LOC_WASM_VAL, lower_call_signature};
import reg_model.{arch_reg_model_from_abi};
import spec.{TARGET_AARCH64_LINUX, TARGET_AARCH64_MACOS, TARGET_AARCH64_WINDOWS, TARGET_WASM32_WASI, TARGET_X86_64_LINUX, TARGET_X86_64_MACOS, TARGET_X86_64_WINDOWS, abi_apple_reloc_descriptors, abi_chkstk_arg_value, abi_effective_red_zone, abi_jit_hook_plan, abi_mangle_symbol, abi_spec_for_target};
import util.{mask_has};
main() -> int {
  ok0 = match abi_spec_for_target(TARGET_X86_64_LINUX) { #invalidTarget -> false, s -> abi_effective_red_zone(s, false) == 128 && abi_effective_red_zone(s, true) == 0 };
  ok1 = match abi_spec_for_target(TARGET_X86_64_MACOS) { #invalidTarget -> false, s -> abi_mangle_symbol(s, "fn") == "_fn" };
  ok2 = match abi_spec_for_target(TARGET_X86_64_WINDOWS) { #invalidTarget -> false, s -> lower_call_signature(s, CALL_CONV_C, [ARG_I64], ARG_WORD16, false, 1).uses_hidden_sret && lower_call_signature(s, CALL_CONV_FASTCC, [ARG_I64], ARG_WORD16, false, 1).ret_kind == LOC_GPR_PAIR };
  ok3 = match abi_spec_for_target(TARGET_AARCH64_LINUX) { #invalidTarget -> false, s -> mask_has(arch_reg_model_from_abi(s).abi_allocatable_gpr_mask, 18) };
  ok4 = match abi_spec_for_target(TARGET_AARCH64_MACOS) { #invalidTarget -> false, s -> !mask_has(arch_reg_model_from_abi(s).abi_allocatable_gpr_mask, 18) && abi_apple_reloc_descriptors(s).len == 5 && abi_jit_hook_plan(s).enabled && (lower_call_signature(s, CALL_CONV_C, [ARG_I64, ARG_I8, ARG_I16], ARG_I64, true, 1).arg_locs[2] else #outOfBounds -> ArgLoc(kind: -1, reg0: -1, reg1: -1, stack_off: -1, size_bytes: 0)).kind == LOC_STACK };
  ok5 = match abi_spec_for_target(TARGET_AARCH64_WINDOWS) { #invalidTarget -> false, s -> !mask_has(arch_reg_model_from_abi(s).abi_allocatable_gpr_mask, 18) && abi_chkstk_arg_value(s, 4096) == 256 };
  ok6 = match abi_spec_for_target(TARGET_WASM32_WASI) { #invalidTarget -> false, s -> lower_call_signature(s, CALL_CONV_FASTCC, [ARG_I64, ARG_F64], ARG_WORD16, false, 2).ret_kind == LOC_WASM_VAL };
  if ok0 && ok1 && ok2 && ok3 && ok4 && ok5 && ok6 then 106 else -1
}
"#,
        "int:106",
    ),
    (
        "abi_call_frame_seh_roundtrip",
        r#"
import call_frame.{synthesize_call_frame};
import spec.{TARGET_AARCH64_WINDOWS, TARGET_X86_64_LINUX, TARGET_X86_64_WINDOWS, abi_spec_for_target};
main() -> int {
  ok_sysv = match abi_spec_for_target(TARGET_X86_64_LINUX) { #invalidTarget -> false, s -> synthesize_call_frame(s, [], [], 64, 0, true, false).red_zone_used == 64 && synthesize_call_frame(s, [], [], 64, 0, true, true).red_zone_used == 0 };
  ok_w64 = match abi_spec_for_target(TARGET_X86_64_WINDOWS) { #invalidTarget -> false, s -> { f = synthesize_call_frame(s, [3, 6, 7], [6, 7], 4096, 32, false, false); f.roundtrip_ok && f.uses_chkstk && f.seh.pdata.len == 12 } };
  ok_wa64 = match abi_spec_for_target(TARGET_AARCH64_WINDOWS) { #invalidTarget -> false, s -> { fp = synthesize_call_frame(s, [19, 20], [8, 9], 64, 0, false, false); fb = synthesize_call_frame(s, [19, 20], [8, 9], 4096, 0, false, true); fp.roundtrip_ok && fp.seh.is_packed_arm64 && fb.roundtrip_ok && fb.uses_chkstk && !fb.seh.is_packed_arm64 } };
  if ok_sysv && ok_w64 && ok_wa64 then 203 else -2
}
"#,
        "int:203",
    ),
    (
        "abi_regalloc_par_copy",
        r#"
import reg_model.{OP_CLASS_ALU, OP_CLASS_CALL, OP_CLASS_IDIV, OP_CLASS_SHIFT_VAR, OP_CLASS_VEC_ALU, arch_reg_model_from_abi};
import regalloc.{RaProgram, verify_ra_result, wimmer_franz_alloc};
import regalloc_heap.{lower_par_copy, verify_par_copy_semantics};
import spec.{TARGET_AARCH64_MACOS, TARGET_X86_64_WINDOWS, abi_spec_for_target};
import util.{gi, si};
main() -> int {
  p = RaProgram(
    num_vregs: 6, start_pos: [4, 0, 1, 2, 3, 5], end_pos: [8, 9, 9, 6, 7, 9],
    is_vec: [0, 0, 1, 0, 0, 1], fixed_reg: [-1, -1, -1, -1, -1, -1],
    op_class: [OP_CLASS_IDIV, OP_CLASS_ALU, OP_CLASS_VEC_ALU, OP_CLASS_SHIFT_VAR, OP_CLASS_CALL, OP_CLASS_VEC_ALU],
    src0_vreg: [1, -1, -1, 1, -1, 2], src1_vreg: [-1, -1, -1, 0, -1, -1],
    call_positions: [3], clobber_pos: [4], clobber_mask: [5], out_arg_bytes: 16,
  );
  ok_w64 = match abi_spec_for_target(TARGET_X86_64_WINDOWS) { #invalidTarget -> false, s -> { m = arch_reg_model_from_abi(s); match wimmer_franz_alloc(m, p) { #reservedRegViolation -> false, r -> verify_ra_result(m, p, r) && r.two_addr_copies > 0 && gi(r.vreg_phys, 2, -1) >= 6 } } };
  ok_mac = match abi_spec_for_target(TARGET_AARCH64_MACOS) { #invalidTarget -> false, s -> { m = arch_reg_model_from_abi(s); ok1 = match wimmer_franz_alloc(m, p) { #reservedRegViolation -> false, r -> verify_ra_result(m, p, r) && r.two_addr_copies == 0 }; ok2 = match wimmer_franz_alloc(m, p with { fixed_reg = si(p.fixed_reg, 0, 18) }) { #reservedRegViolation -> true, _ -> false }; pc = lower_par_copy(m, [0, 1, 2], [1, 2, 0], false); ok1 && ok2 && pc.scratch_reg == 16 && verify_par_copy_semantics([0, 1, 2], [1, 2, 0], pc, [10, 20, 30, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 99]) } };
  if ok_w64 && ok_mac then 302 else -3
}
"#,
        "int:302",
    ),
    (
        "abi_sched_cryptosafe",
        r#"
import reg_model.{arch_reg_model_from_abi};
import sched.{schedule_block};
import sched_model.{SOP_ALU, SOP_BRANCH, SOP_CMP_TEST, SOP_CRYPTO_BARRIER, SOP_LOAD, SOP_MUL, SOP_SPECTRE_GUARD, SchedBlock, arch_sched_model_from_reg, verify_schedule};
import spec.{TARGET_AARCH64_MACOS, abi_spec_for_target};
main() -> int {
  b = SchedBlock(
    num_nodes: 7, cryptosafe: true,
    ops: [SOP_LOAD, SOP_LOAD, SOP_CMP_TEST, SOP_SPECTRE_GUARD, SOP_CRYPTO_BARRIER, SOP_MUL, SOP_ALU],
    is_vec: [0, 0, -1, 0, -1, 0, 0], is_secret: [1, 1, 1, 1, 0, 1, 1],
    dep0: [-1, -1, 0, 2, -1, 0, 3], dep1: [-1, -1, 1, 1, -1, 1, 5],
    ord_dep: [-1, -1, -1, -1, -1, -1, -1], base_reg: [29, 29, -1, -1, -1, -1, -1],
    mem_off: [16, 24, 0, 0, 0, 0, 0],
  );
  b2 = SchedBlock(
    num_nodes: 4, cryptosafe: false,
    ops: [SOP_LOAD, SOP_LOAD, SOP_CMP_TEST, SOP_BRANCH],
    is_vec: [0, 0, -1, -1], is_secret: [0, 0, 0, 0],
    dep0: [-1, -1, 0, 2], dep1: [-1, -1, 1, -1], ord_dep: [-1, -1, -1, -1],
    base_reg: [29, 29, -1, -1], mem_off: [16, 24, 0, 0],
  );
  match abi_spec_for_target(TARGET_AARCH64_MACOS) {
    #invalidTarget -> -4,
    s -> {
      sm = arch_sched_model_from_reg(arch_reg_model_from_abi(s));
      r1 = schedule_block(sm, b);
      r2 = schedule_block(sm, b2);
      if verify_schedule(b, r1.order) && r1.spectre_guards_intact == 1 && !verify_schedule(b, [0, 1, 2, 3, 5, 4, 6]) && verify_schedule(b2, r2.order) && r2.fused_cmp_branch == 1 && r2.paired_ldp_stp == 1 then 404 else -5
    },
  }
}
"#,
        "int:404",
    ),
];

#[test]
fn abi_regalloc_sched_four_way_differential_parity_and_sub1mb_elf() -> TestRes {
    for (tag, drv, expected) in FOUR_WAY_CASES {
        verify_four_way_sub1mb(tag, drv, expected)?;
    }
    let entry = abi_dir().join("self_test.zed");
    let (linked, _unit) = link_and_compile("r10_abi_composed", &entry)?;
    let full = verify_differential_with_mode(
        "r10_abi_composed",
        &linked,
        &OracleConfig {
            strip_aot: false,
            ..OracleConfig::default()
        },
        DotAssign,
    )?;
    assert_eq!(full.max_check_executions, 1);
    assert_eq!(full.kernel_canonical, "int:400");
    assert_eq!(full.kernel_canonical, full.jit_pre_pe_canonical);
    assert_eq!(full.jit_pre_pe_canonical, full.jit_post_pe_canonical);
    assert_eq!(full.jit_post_pe_canonical, full.aot_canonical);
    Ok(())
}
