//! Shared test harness, 4-way/ELF audit, V8 runner, Wasm opcode scanner (incl.
//! SIMD128 `0xfd`), and exact AArch64 4-byte word simulator for
//! `r9_target_intrinsics_selfhost`.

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

pub const COMPILER_TI_FILES: [&str; 4] = [
    "zed/compiler/intrinsics/catalog.zed",
    "zed/compiler/intrinsics/query_check.zed",
    "zed/compiler/intrinsics/stage.zed",
    "zed/compiler/intrinsics.zed",
];

pub const STANDALONE_TI_FILES: [&str; 7] = [
    "zed/bootstrap_full/compiler/intrinsics.zed",
    "zed/backend/x64/intrinsics.zed",
    "zed/backend/arm64/intrinsics.zed",
    "zed/backend/wasm/intrinsics.zed",
    "zed/backend/mlir_llvm/intrinsics.zed",
    "zed/backend/gpu_verify/intrinsics.zed",
    "zed/backend/hdl/intrinsics.zed",
];

pub struct TempDirGuard(PathBuf);

impl TempDirGuard {
    pub fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_ti_selfhost_{label}_{}_{id}",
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

pub fn link_intrinsics_src() -> Result<String, Box<dyn Error>> {
    let entry = repo_root().join("zed/compiler/intrinsics.zed");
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

pub fn call_jit_i64(
    unit: &CompiledUnit,
    jit: &JitModule,
    ctx: &mut RtContext,
    fn_name: &str,
    args: &[&OwnedWord],
) -> Result<i64, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing symbol `{fn_name}`"))?;
    let out = jit.call_by_name_owned(sym, ctx, args)?;
    let val = out
        .as_ref(&ctx.heap)?
        .as_int()
        .ok_or_else(|| format!("[{fn_name}] expected int return"))?;
    ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{fn_name}] leaked RtHeap");
    Ok(val)
}

pub fn call_jit_byte_vec(
    unit: &CompiledUnit,
    jit: &JitModule,
    ctx: &mut RtContext,
    fn_name: &str,
) -> Result<Vec<u8>, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing `{fn_name}`"))?;
    let out = jit.call_by_name_owned(sym, ctx, &[])?;
    let val = word_to_kernel(ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{fn_name}] leaked RtHeap");
    let Value::Tuple(items) = &val else {
        return Err(format!("[{fn_name}] expected byte tuple").into());
    };
    items
        .iter()
        .map(|it| match it {
            Value::Int(n) => n
                .to_i64()
                .and_then(|v| u8::try_from(v).ok())
                .ok_or_else(|| format!("[{fn_name}] bad byte {n}").into()),
            _ => Err(format!("[{fn_name}] non-int byte").into()),
        })
        .collect()
}

pub fn audit_stripped_elf_strict(tag: &str, elf_bytes: &[u8]) -> TestRes {
    let audit = check_standalone_elf(
        elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(elf_bytes)?.is_empty());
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
    let src = fs::read_to_string(repo_root().join(rel))?;
    assert!(src.lines().count() <= 500, "{rel} > 500 LOC");
    for (idx, line) in src.lines().enumerate() {
        assert!(line.chars().count() <= 110, "{rel}:{} > 110 cols", idx + 1);
    }
    let mode = if rel.starts_with("zed/backend/") {
        SyntaxMode::DotAssign
    } else {
        detect_external_mode(&src)
    };
    let mut i1 = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), &src, &mut i1, mode);
    assert!(p1.errors.is_empty(), "{rel} parse: {:?}", p1.errors);
    if mode == SyntaxMode::DotAssign {
        let out1 = format_source_canonical_with_mode(FileId(0), &src, mode)?;
        if rel.starts_with("zed/backend/") {
            assert!(!out1.changed, "{rel}: CanonFmt(DotAssign) drift");
        }
        let out2 = format_source_canonical_with_mode(FileId(1), &out1.formatted, mode)?;
        assert_eq!(out1.formatted, out2.formatted, "{rel} !idemp");
        let mut i2 = Interner::new();
        let p2 = parse_module_with_mode(FileId(1), &out1.formatted, &mut i2, mode);
        assert!(
            p2.errors.is_empty()
                && check_modules_structurally_equal_with_mode(
                    &p1.arena,
                    &i1,
                    &p1.top_decls,
                    &p2.arena,
                    &i2,
                    &p2.top_decls,
                    mode,
                )
                .is_ok(),
            "{rel} fmt altered AST"
        );
    } else {
        let fmt1 = format_source_verified(rel, &src)?.formatted;
        assert_eq!(fmt1, format_source(rel, &fmt1)?.formatted, "{rel} !idemp");
        let mut i2 = Interner::new();
        let p2 = parse_module_with_mode(FileId(1), &fmt1, &mut i2, mode);
        assert!(
            p2.errors.is_empty()
                && ast_structurally_equal(
                    &p1.arena,
                    &i1,
                    &p1.top_decls,
                    &p2.arena,
                    &i2,
                    &p2.top_decls
                ),
            "{rel} fmt altered AST"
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
    let tmp = TempDirGuard::new("v8_ti")?;
    let js_path = tmp.path().join("verify.js");
    fs::write(&js_path, script)?;
    let out = Command::new("/usr/bin/node").arg(&js_path).output()?;
    if !out.status.success() {
        return Err(format!("node failed: {}", String::from_utf8_lossy(&out.stderr)).into());
    }
    Ok(String::from_utf8(out.stdout)?.trim().to_owned())
}

// --- Exact Wasm32 + SIMD128 (`0xfd`) Code-Section Opcode Decoder ---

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
/// Standard opcodes return `0x0000..=0x00ff`; SIMD128 `0xfd` ops return `0xfd00 | subop`.
pub fn decode_wasm_func0_opcodes(wasm: &[u8]) -> Result<Vec<u16>, String> {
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
                if op == 0xfd {
                    let sub = read_leb(wasm, &mut pos)? as u16;
                    ops.push(0xfd00 | sub);
                    if sub == 0 || sub == 11 {
                        let _ = read_leb(wasm, &mut pos)?;
                        let _ = read_leb(wasm, &mut pos)?;
                    }
                    continue;
                }
                ops.push(u16::from(op));
                match op {
                    0x20..=0x22 | 0x41 | 0x42 => {
                        let _ = read_leb(wasm, &mut pos)?;
                    }
                    0x28..=0x35 => {
                        let _ = read_leb(wasm, &mut pos)?;
                        let _ = read_leb(wasm, &mut pos)?;
                    }
                    0x0b | 0x51..=0xa7 => {}
                    _ => return Err(format!("unhandled wasm opcode 0x{op:02x}")),
                }
            }
            return Ok(ops);
        }
        pos = sec_end;
    }
    Err("missing wasm code section".to_owned())
}

// --- Exact AArch64 (ARMv8.4-A) 4-Byte Word Decoder & Simulator ---

#[derive(Default, Debug)]
pub struct Arm64TiStats {
    pub popcnt_seq: usize,
    pub clz: usize,
    pub rbit: usize,
    pub rev: usize,
    pub fmadd: usize,
    pub fsqrt: usize,
    pub fabs: usize,
    pub aese: usize,
    pub pmull: usize,
    pub dit: usize,
    pub b_cond: usize,
}

#[derive(Default)]
struct Arm64SimState {
    regs: [u64; 32],
    dregs: [f64; 4],
    v0_lo: u64,
    v1_lo: u64,
    z_flag: bool,
    stats: Arm64TiStats,
}

fn clmul64_low(a: u64, b: u64) -> u64 {
    let mut acc = 0u64;
    for bit in 0..64 {
        if ((b >> bit) & 1) != 0 {
            acc ^= a << bit;
        }
    }
    acc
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

fn step_arm64_ti_word(w: u32, st: &mut Arm64SimState) -> bool {
    let (rd, rn, rm) = (
        (w & 31) as usize,
        ((w >> 5) & 31) as usize,
        ((w >> 16) & 31) as usize,
    );
    match w {
        0xD503_415F | 0xD503_405F => st.stats.dit += 1,
        0x9E67_0000 => st.v0_lo = st.regs[0],
        0x0E20_5800 => {
            st.v0_lo = (0..8).fold(0u64, |acc, i| {
                acc | (u64::from(((st.v0_lo >> (i * 8)) as u8).count_ones()) << (i * 8))
            });
        }
        0x0E31_B800 => {
            st.v0_lo =
                u64::from((0..8).fold(0u8, |acc, i| acc.wrapping_add((st.v0_lo >> (i * 8)) as u8)));
        }
        0x0E01_3C00 => {
            st.regs[0] = st.v0_lo & 0xFF;
            st.stats.popcnt_seq += 1;
        }
        0xDAC0_1000 => {
            st.regs[0] = u64::from(st.regs[0].leading_zeros());
            st.stats.clz += 1;
        }
        0xDAC0_0000 => {
            st.regs[0] = st.regs[0].reverse_bits();
            st.stats.rbit += 1;
        }
        0xDAC0_0C00 => {
            st.regs[0] = st.regs[0].swap_bytes();
            st.stats.rev += 1;
        }
        0x1F41_0800 => {
            st.dregs[0] = st.dregs[0].mul_add(st.dregs[1], st.dregs[2]);
            st.stats.fmadd += 1;
        }
        0x1E61_C000 => {
            st.dregs[0] = st.dregs[0].sqrt();
            st.stats.fsqrt += 1;
        }
        0x1E60_C000 => {
            st.dregs[0] = st.dregs[0].abs();
            st.stats.fabs += 1;
        }
        0x4E28_4820 => {
            st.v0_lo ^= st.v1_lo;
            st.regs[0] = st.v0_lo;
            st.stats.aese += 1;
        }
        0x0EE1_E000 => {
            st.v0_lo = clmul64_low(st.v0_lo, st.v1_lo);
            st.regs[0] = st.v0_lo;
            st.stats.pmull += 1;
        }
        _ if (w & 0xFF80_0000) == 0xD280_0000 => {
            st.regs[rd] = u64::from((w >> 5) & 0xFFFF) << (((w >> 21) & 3) * 16);
        }
        _ if (w & 0xFF80_0000) == 0xF280_0000 => {
            let hw = ((w >> 21) & 3) * 16;
            st.regs[rd] =
                (st.regs[rd] & !(0xFFFF_u64 << hw)) | (u64::from((w >> 5) & 0xFFFF) << hw);
        }
        _ if (w & 0xFFE0_FC00) == 0x8A00_0000 => st.regs[rd] = st.regs[rn] & st.regs[rm],
        _ if (w & 0xFFE0_FC1F) == 0xEB00_001F => st.z_flag = st.regs[rn] == st.regs[rm],
        _ => return false,
    }
    true
}

/// Decodes and simulates AArch64 machine code emitted by `zed/backend/arm64/intrinsics.zed`.
pub fn decode_and_run_arm64_ti(
    code: &[u8],
    x_args: &[u64],
    d_args: &[f64],
) -> Result<(u64, f64, Arm64TiStats), String> {
    if code.is_empty() || code.len() % 4 != 0 {
        return Err(format!("arm64 len {} not 4-byte aligned", code.len()));
    }
    let mut st = Arm64SimState::default();
    for (i, &v) in x_args.iter().enumerate() {
        st.regs[i] = v;
    }
    st.v0_lo = x_args.first().copied().unwrap_or(0);
    st.v1_lo = x_args.get(1).copied().unwrap_or(0);
    for (i, &d) in d_args.iter().enumerate() {
        st.dregs[i] = d;
    }
    let mut pc = 0usize;
    for _ in 0..1024 {
        let w = read_u32_le(code, pc)?;
        if w == 0xD65F_03C0 {
            return Ok((st.regs[0], st.dregs[0], st.stats));
        }
        if (w & 0xFF00_001F) == 0x5400_0001 {
            st.stats.b_cond += 1;
            let disp = sign_ext((w >> 5) & 0x7_FFFF, 19) * 4;
            pc = if !st.z_flag {
                (pc as i64).wrapping_add(disp) as usize
            } else {
                pc + 4
            };
        } else if step_arm64_ti_word(w, &mut st) {
            pc += 4;
        } else {
            return Err(format!("unrecognized AArch64 word 0x{w:08X} at pc={pc}"));
        }
    }
    Err("arm64 simulator exceeded step budget".to_owned())
}
