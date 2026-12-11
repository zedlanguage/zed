//! Shared test harness, 4-way/ELF audit, V8 runner, Wasm opcode scanner, and
//! exact AArch64 instruction-word simulator for `r9_interval_sets_selfhost`.

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, SyntaxMode, build_aot, compile_source_with_mode,
    emit_module_ddg_ranks, format_source, format_source_verified, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    verify_differential_with_mode, word_to_kernel,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_stage::{executable_entry_roots, shake_residual_zir};
use zed_syntax::ast_eq::{ast_structurally_equal, check_modules_structurally_equal_with_mode};
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};
use zed_verify::{Grade, verify_trace_order_cert};

pub type TestRes = Result<(), Box<dyn Error>>;

pub const COMPILER_IS_FILES: [&str; 4] = [
    "zed/compiler/interval_set/algebra.zed",
    "zed/compiler/interval_set/plan.zed",
    "zed/compiler/interval_set/pe_fold.zed",
    "zed/compiler/interval_set.zed",
];

pub const STANDALONE_IS_FILES: [&str; 4] = [
    "zed/backend/x64/interval_set.zed",
    "zed/backend/arm64/interval_set.zed",
    "zed/backend/wasm/interval_set.zed",
    "zed/bootstrap_full/compiler/interval_set.zed",
];

pub struct TempDirGuard(PathBuf);

impl TempDirGuard {
    pub fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_is_selfhost_{label}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

pub fn read_rel(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

pub fn strip_main(src: &str) -> String {
    src.lines()
        .filter(|l| !l.trim_start().starts_with("main()"))
        .collect::<Vec<_>>()
        .join("\n")
}

pub fn detect_external_mode(src: &str) -> SyntaxMode {
    if src.contains("initial .") {
        return SyntaxMode::DotAssign;
    }
    let mut i = Interner::new();
    let p = parse_module_with_mode(FileId(0), src, &mut i, SyntaxMode::DotAssign);
    if p.errors.is_empty() && !src.contains("\n    local ") && !src.contains("\n  local ") {
        SyntaxMode::DotAssign
    } else {
        SyntaxMode::Legacy
    }
}

pub fn link_interval_set_src() -> Result<String, Box<dyn Error>> {
    let entry = repo_root().join("zed/compiler/interval_set.zed");
    let raw = fs::read_to_string(&entry)?;
    let cfg = PackageConfig {
        syntax_mode: detect_external_mode(&raw),
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

pub fn compile_checked_unit_with_mode(
    tag: &str,
    src: &str,
    mode: SyntaxMode,
) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), mode)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile error:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

pub fn compile_checked_unit(tag: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    compile_checked_unit_with_mode(tag, src, SyntaxMode::DotAssign)
}

pub fn compile_unit_jit(unit: &CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual ZIR")?;
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?)
}

pub fn run_jit_canonical_with_mode(
    tag: &str,
    src: &str,
    mode: SyntaxMode,
) -> Result<String, Box<dyn Error>> {
    let unit = compile_checked_unit_with_mode(tag, src, mode)?;
    let out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "[{tag}] JIT leaked RC objects");
    Ok(out.canonical)
}

pub fn run_jit_canonical(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    run_jit_canonical_with_mode(tag, src, SyntaxMode::DotAssign)
}

pub fn call_jit_byte_vec_args(
    unit: &CompiledUnit,
    jit: &JitModule,
    ctx: &mut RtContext,
    fn_name: &str,
    args: &[&OwnedWord],
) -> Result<Vec<u8>, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing symbol `{fn_name}`"))?;
    let out = jit.call_by_name_owned(sym, ctx, args)?;
    let val = word_to_kernel(ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
    let Value::Tuple(items) = &val else {
        return Err(format!("[{fn_name}] expected byte array tuple, got {val:?}").into());
    };
    let mut bytes = Vec::with_capacity(items.len());
    for (idx, item) in items.iter().enumerate() {
        let Value::Int(n) = item else {
            return Err(format!("[{fn_name}][{idx}] expected int byte").into());
        };
        let b = n
            .to_i64()
            .and_then(|v| u8::try_from(v).ok())
            .ok_or_else(|| format!("[{fn_name}][{idx}] out-of-range byte {n}"))?;
        bytes.push(b);
    }
    Ok(bytes)
}

pub fn call_jit_byte_vec(
    unit: &CompiledUnit,
    jit: &JitModule,
    ctx: &mut RtContext,
    fn_name: &str,
) -> Result<Vec<u8>, Box<dyn Error>> {
    let bytes = call_jit_byte_vec_args(unit, jit, ctx, fn_name, &[])?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{fn_name}] leaked RtHeap");
    Ok(bytes)
}

pub fn audit_stripped_elf_strict(tag: &str, elf_bytes: &[u8]) -> TestRes {
    let audit = check_standalone_elf(
        elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] ELF >= 1 MB"
    );
    assert_eq!(audit.debug_bytes, 0, "[{tag}] retained debug bytes");
    assert!(
        extract_elf_rpaths(elf_bytes)?.is_empty(),
        "[{tag}] unexpected RPATH"
    );
    let info = inspect_elf64(elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.to_ascii_lowercase().contains(&bad.to_ascii_lowercase()),
                "[{tag}] bad sym {sym}"
            );
        }
    }
    Ok(())
}

pub fn assert_4way_and_elf_with_mode(
    tag: &str,
    src: &str,
    expected: &str,
    mode: SyntaxMode,
) -> TestRes {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected, "[{tag}] output mismatch");
    assert!(rep.max_check_executions <= 1 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_checked_unit_with_mode(tag, src, mode)?;
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, expected, "[{tag}] JIT output mismatch");
    assert_eq!(jit_out.live_objects, 0, "[{tag}] JIT leaked RC objects");
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.path().join("aot_bin")))?;
    audit_stripped_elf_strict(tag, &fs::read(&built.binary.path)?)
}

pub fn verify_zed_file_hygiene(rel: &str) -> TestRes {
    let abs = repo_root().join(rel);
    let src = fs::read_to_string(&abs)?;
    let loc = src.lines().count();
    assert!(loc <= 500, "{rel} exceeds 500 LOC ceiling ({loc})");
    for (idx, line) in src.lines().enumerate() {
        let cols = line.chars().count();
        assert!(cols <= 110, "{rel}:{} exceeds 110 cols ({cols})", idx + 1);
    }
    let mode = if rel.starts_with("zed/backend/") {
        SyntaxMode::DotAssign
    } else {
        detect_external_mode(&src)
    };
    let mut i1 = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), &src, &mut i1, mode);
    assert!(p1.errors.is_empty(), "{rel} parse errors: {:?}", p1.errors);
    if mode == SyntaxMode::DotAssign {
        let out1 = format_source_canonical_with_mode(FileId(0), &src, mode)?;
        if rel.starts_with("zed/backend/") {
            assert!(!out1.changed, "{rel}: CanonFmt(DotAssign) drift");
        }
        let out2 = format_source_canonical_with_mode(FileId(1), &out1.formatted, mode)?;
        assert_eq!(out1.formatted, out2.formatted, "{rel} !idempotent");
        let mut i2 = Interner::new();
        let p2 = parse_module_with_mode(FileId(1), &out1.formatted, &mut i2, mode);
        assert!(p2.errors.is_empty(), "{rel} reparse errors");
        assert!(
            check_modules_structurally_equal_with_mode(
                &p1.arena,
                &i1,
                &p1.top_decls,
                &p2.arena,
                &i2,
                &p2.top_decls,
                mode,
            )
            .is_ok(),
            "{rel} formatter altered AST"
        );
    } else {
        let fmt1 = format_source_verified(rel, &src)?.formatted;
        let fmt2 = format_source(rel, &fmt1)?.formatted;
        assert_eq!(fmt1, fmt2, "{rel} formatter is not idempotent");
        let mut i2 = Interner::new();
        let p2 = parse_module_with_mode(FileId(1), &fmt1, &mut i2, mode);
        assert!(p2.errors.is_empty(), "{rel} reparse errors");
        assert!(
            ast_structurally_equal(&p1.arena, &i1, &p1.top_decls, &p2.arena, &i2, &p2.top_decls),
            "{rel} formatter altered AST"
        );
    }
    Ok(())
}

pub fn verify_exec_trace_order_proved_with_mode(tag: &str, src: &str, mode: SyntaxMode) -> TestRes {
    let unit = compile_checked_unit_with_mode(tag, src, mode)?;
    let res = unit.residual().ok_or("missing residual")?;
    let roots = executable_entry_roots(&res.residual_module, &[]);
    let (mut exec_res, _) = shake_residual_zir(res, &roots)?;
    let cert = emit_module_ddg_ranks(&mut exec_res.residual_module, &unit.interner)?;
    let rep = verify_trace_order_cert(&exec_res.residual_module, &cert, &unit.interner)?;
    assert_eq!(
        rep.grade,
        Grade::Proved,
        "[{tag}] TraceOrderCert not Proved"
    );
    Ok(())
}

pub fn bytes_to_js_array(bytes: &[u8]) -> String {
    let parts: Vec<String> = bytes.iter().map(u8::to_string).collect();
    format!("new Uint8Array([{}])", parts.join(","))
}

pub fn run_node_script(script: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new("v8_is")?;
    let js_path = tmp.path().join("verify.js");
    fs::write(&js_path, script)?;
    let out = Command::new("/usr/bin/node").arg(&js_path).output()?;
    if !out.status.success() {
        return Err(format!("node failed: {}", String::from_utf8_lossy(&out.stderr)).into());
    }
    Ok(String::from_utf8(out.stdout)?.trim().to_owned())
}

// --- Exact Wasm32 Code-Section Instruction Opcode Extractor ---

fn read_leb(bytes: &[u8], pos: &mut usize) -> Result<u64, String> {
    let (mut acc, mut shift) = (0u64, 0u32);
    loop {
        let b = *bytes.get(*pos).ok_or("unexpected EOF in LEB128")?;
        *pos += 1;
        acc |= u64::from(b & 0x7F) << shift.min(63);
        if (b & 0x80) == 0 {
            return Ok(acc);
        }
        shift += 7;
    }
}

/// Extracts exact instruction opcodes from function 0 of a Wasm32 binary module.
pub fn decode_wasm_func0_opcodes(wasm: &[u8]) -> Result<Vec<u8>, String> {
    if wasm.len() < 8 || &wasm[..8] != b"\0asm\x01\0\0\0" {
        return Err("invalid wasm magic/version".to_owned());
    }
    let mut pos = 8usize;
    while pos < wasm.len() {
        let sec_id = wasm[pos];
        pos += 1;
        let sec_len = read_leb(wasm, &mut pos)? as usize;
        let sec_end = pos + sec_len;
        if sec_id == 10 {
            let fn_cnt = read_leb(wasm, &mut pos)?;
            if fn_cnt < 1 {
                return Err("empty wasm code section".to_owned());
            }
            let body_len = read_leb(wasm, &mut pos)? as usize;
            let body_end = pos + body_len;
            let decl_cnt = read_leb(wasm, &mut pos)?;
            for _ in 0..decl_cnt {
                let _ = read_leb(wasm, &mut pos)?;
                pos += 1;
            }
            let mut ops = Vec::new();
            while pos < body_end {
                let op = wasm[pos];
                pos += 1;
                ops.push(op);
                match op {
                    0x04 => pos += 1,
                    0x20..=0x22 | 0x41 | 0x42 => {
                        let _ = read_leb(wasm, &mut pos)?;
                    }
                    0x28..=0x35 => {
                        let _ = read_leb(wasm, &mut pos)?;
                        let _ = read_leb(wasm, &mut pos)?;
                    }
                    0x05 | 0x0b | 0x1b | 0x51..=0x88 | 0xa7 => {}
                    _ => return Err(format!("unhandled wasm opcode 0x{op:02x}")),
                }
            }
            return Ok(ops);
        }
        pos = sec_end;
    }
    Err("missing wasm code section".to_owned())
}

// --- Exact AArch64 (ARMv8.4-A) 32-Bit Word Decoder & Simulator ---

#[derive(Default, Debug)]
pub struct Arm64TraceStats {
    pub adr: usize,
    pub ldrb: usize,
    pub lsr_shift: usize,
    pub b_cond: usize,
    pub b_uncond: usize,
    pub csel: usize,
    pub dit: usize,
    pub eor_wipe: usize,
}

#[derive(Default)]
struct Arm64Flags {
    n: bool,
    z: bool,
    c: bool,
    v: bool,
}

impl Arm64Flags {
    fn set_sub(&mut self, a: u64, b: u64) {
        let res = a.wrapping_sub(b);
        self.n = (res >> 63) != 0;
        self.z = res == 0;
        self.c = a >= b;
        let (sa, sb, sr) = (a as i64, b as i64, res as i64);
        self.v = ((sa ^ sb) & (sa ^ sr)) < 0;
    }

    fn holds(&self, cond: u32) -> bool {
        match cond {
            0 => self.z,
            1 => !self.z,
            2 => self.c,
            3 => !self.c,
            8 => self.c && !self.z,
            9 => !self.c || self.z,
            10 => self.n == self.v,
            11 => self.n != self.v,
            12 => !self.z && self.n == self.v,
            13 => self.z || self.n != self.v,
            _ => false,
        }
    }
}

fn sign_ext(val: u32, bits: u32) -> i64 {
    let shift = 64 - bits;
    ((i64::from(val)) << shift) >> shift
}

fn read_u32_le(code: &[u8], off: usize) -> Result<u32, String> {
    let sl = code
        .get(off..off + 4)
        .ok_or_else(|| format!("arm64 OOB read at {off}"))?;
    Ok(u32::from_le_bytes([sl[0], sl[1], sl[2], sl[3]]))
}

fn exec_arm64_alu_or_sys(
    w: u32,
    regs: &mut [u64; 32],
    flags: &mut Arm64Flags,
    stats: &mut Arm64TraceStats,
) -> Result<bool, String> {
    let (rd, rn, rm) = (
        (w & 31) as usize,
        ((w >> 5) & 31) as usize,
        ((w >> 16) & 31) as usize,
    );
    if w == 0xD503_415F || w == 0xD503_405F {
        stats.dit += 1;
        return Ok(true);
    }
    if (w & 0xFF80_0000) == 0xD280_0000 {
        let hw = ((w >> 21) & 3) * 16;
        regs[rd] = u64::from((w >> 5) & 0xFFFF) << hw;
    } else if (w & 0xFF80_0000) == 0xF280_0000 {
        let hw = ((w >> 21) & 3) * 16;
        regs[rd] = (regs[rd] & !(0xFFFF_u64 << hw)) | (u64::from((w >> 5) & 0xFFFF) << hw);
    } else if (w & 0xFFE0_FFE0) == 0xAA00_03E0 {
        regs[rd] = regs[rm];
    } else if (w & 0xFFE0_FC00) == 0xAA00_0000 {
        regs[rd] = regs[rn] | regs[rm];
    } else if (w & 0xFFE0_FC00) == 0xCB00_0000 {
        regs[rd] = regs[rn].wrapping_sub(regs[rm]);
    } else if (w & 0xFFE0_FC00) == 0x8A00_0000 {
        regs[rd] = regs[rn] & regs[rm];
    } else if (w & 0xFFE0_FC00) == 0xCA00_0000 {
        regs[rd] = regs[rn] ^ regs[rm];
        if rd == rn && rn == rm {
            stats.eor_wipe += 1;
        }
    } else if (w & 0xFFE0_FC00) == 0x9AC0_2400 {
        regs[rd] = regs[rn].wrapping_shr((regs[rm] & 63) as u32);
        stats.lsr_shift += 1;
    } else if (w & 0xFFFF_FC00) == 0xD343_FC00 {
        regs[rd] = regs[rn] >> 3;
        stats.lsr_shift += 1;
    } else if (w & 0xFFE0_FC1F) == 0xEB00_001F {
        flags.set_sub(regs[rn], regs[rm]);
    } else if (w & 0xFFFF_FFE0) == 0x9A9F_17E0 {
        regs[rd] = u64::from(flags.z);
    } else if (w & 0xFFFF_FFE0) == 0x9A9F_87E0 {
        regs[rd] = u64::from(!flags.c || flags.z);
    } else if (w & 0xFFE0_0C00) == 0x9A80_0000 {
        let cond = (w >> 12) & 0xF;
        regs[rd] = if flags.holds(cond) {
            regs[rn]
        } else {
            regs[rm]
        };
        stats.csel += 1;
    } else {
        return Ok(false);
    }
    Ok(true)
}

/// Decodes and executes AArch64 32-bit machine code emitted by `zed/backend/arm64/interval_set.zed`.
pub fn decode_and_run_arm64_is(
    code: &[u8],
    args: &[i64],
) -> Result<(i64, Arm64TraceStats), String> {
    if code.is_empty() || code.len() % 4 != 0 {
        return Err(format!("arm64 byte len {} not 4-byte aligned", code.len()));
    }
    let mut regs = [0u64; 32];
    for (i, &v) in args.iter().enumerate() {
        regs[i] = v as u64;
    }
    let (mut flags, mut stats, mut pc) =
        (Arm64Flags::default(), Arm64TraceStats::default(), 0usize);
    for _ in 0..4096 {
        let w = read_u32_le(code, pc)?;
        if w == 0xD65F_03C0 {
            return Ok((regs[0] as i64, stats));
        }
        if (w & 0x9F00_0000) == 0x1000_0000 {
            let rd = (w & 31) as usize;
            let delta = sign_ext((((w >> 5) & 0x7_FFFF) << 2) | ((w >> 29) & 3), 21);
            regs[rd] = (pc as i64).wrapping_add(delta) as u64;
            stats.adr += 1;
            pc += 4;
        } else if (w & 0xFFE0_FC00) == 0x3860_6800 {
            let (rt, rn, rm) = (
                (w & 31) as usize,
                ((w >> 5) & 31) as usize,
                ((w >> 16) & 31) as usize,
            );
            let addr = regs[rn].wrapping_add(regs[rm]) as usize;
            let byte = *code.get(addr).ok_or_else(|| format!("LDRB OOB {addr}"))?;
            regs[rt] = u64::from(byte);
            stats.ldrb += 1;
            pc += 4;
        } else if (w & 0xFF00_0010) == 0x5400_0000 {
            stats.b_cond += 1;
            let disp = sign_ext((w >> 5) & 0x7_FFFF, 19) * 4;
            pc = if flags.holds(w & 0xF) {
                (pc as i64).wrapping_add(disp) as usize
            } else {
                pc + 4
            };
        } else if (w & 0xFC00_0000) == 0x1400_0000 {
            stats.b_uncond += 1;
            pc = (pc as i64).wrapping_add(sign_ext(w & 0x03FF_FFFF, 26) * 4) as usize;
        } else if exec_arm64_alu_or_sys(w, &mut regs, &mut flags, &mut stats)? {
            pc += 4;
        } else {
            return Err(format!("unrecognized AArch64 word 0x{w:08X} at pc={pc}"));
        }
    }
    Err("arm64 simulator exceeded step budget".to_owned())
}
