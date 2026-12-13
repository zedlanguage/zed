//! Pre-release 7-platform cross-target codegen, ABI, and linker audit & negative controls:
//! ELF64/Mach-O 64/PE32+/Wasm32-WASI parsing, `objdump` x86-64 disassembly, cross-OS import
//! rejection, PE SEH bounds, Win64 `FASTCC` `ARG_WORD16` layout, and x64 SEH CodeOffset ordering.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, DiagFormat, PackageConfig, compile_source_with_mode, format_word_surface,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_r10_7plat_{tag}_{}_{seq}", std::process::id()));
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
    let m = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    m.parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .unwrap_or(m)
}

fn eval_pkg_surface(rel_dir: &str, tag: &str, main_body: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    for entry in fs::read_dir(repo_root().join(rel_dir))? {
        let p = entry?.path();
        if p.is_file()
            && let Some(name) = p.file_name()
        {
            fs::copy(&p, tmp.0.join(name))?;
        }
    }
    let entry_path = tmp.0.join("audit_driver.zed");
    fs::write(&entry_path, main_body)?;
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry_path, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    let linked = link_workspace_to_source(&ws);
    let unit = compile_source_with_mode(tag, &linked, CompileConfig::default(), DotAssign)?;
    if unit.has_errors() {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
    let res = unit.residual().ok_or("missing residual")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let owned = jit.call_entry_owned(&mut ctx)?;
    let rendered = format_word_surface(&ctx, owned.as_ref(&ctx.heap)?, &unit.interner);
    ctx.heap.release(owned)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] leaked live objects");
    Ok(rendered)
}

fn parse_byte_array(tag: &str, raw: &str) -> Result<Vec<u8>, Box<dyn Error>> {
    let inner = raw
        .trim()
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or("bad array")?
        .trim();
    if inner.is_empty() {
        return Ok(Vec::new());
    }
    inner
        .split(',')
        .map(|t| Ok(u8::try_from(t.trim().parse::<i64>()?)?))
        .collect::<Result<_, Box<dyn Error>>>()
        .map_err(|e| format!("[{tag}] {e}").into())
}

fn parse_byte_matrix(tag: &str, rendered: &str) -> Result<Vec<Vec<u8>>, Box<dyn Error>> {
    let outer = rendered
        .trim()
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or("bad matrix")?
        .trim();
    let (mut rows, mut depth, mut start) = (Vec::new(), 0usize, None);
    for (i, ch) in outer.char_indices() {
        if ch == '[' {
            if depth == 0 {
                start = Some(i);
            }
            depth += 1;
        } else if ch == ']' {
            depth = depth.saturating_sub(1);
            if depth == 0
                && let Some(s) = start.take()
            {
                rows.push(parse_byte_array(tag, &outer[s..=i])?);
            }
        }
    }
    Ok(rows)
}

fn u16_le(b: &[u8], o: usize) -> u16 {
    u16::from_le_bytes([b[o], b[o + 1]])
}
fn u32_le(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}
fn u32_be(b: &[u8], o: usize) -> u32 {
    u32::from_be_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}
fn u64_le(b: &[u8], o: usize) -> u64 {
    let mut a = [0u8; 8];
    a.copy_from_slice(&b[o..o + 8]);
    u64::from_le_bytes(a)
}

fn verify_x64_objdump(tag: &str, code: &[u8]) -> TestRes {
    assert!(!code.is_empty(), "[{tag}] empty x86-64 code buffer");
    let tmp = TempDirGuard::new("objdump")?;
    let bin = tmp.0.join("code.bin");
    fs::write(&bin, code)?;
    let out = Command::new("/usr/bin/objdump")
        .args(["-D", "-b", "binary", "-m", "i386:x86-64"])
        .arg(&bin)
        .output()?;
    assert!(out.status.success(), "[{tag}] objdump failed");
    let disasm = String::from_utf8_lossy(&out.stdout);
    assert!(!disasm.contains("(bad)"), "[{tag}] invalid x86-64");
    assert!(
        disasm.contains("ret") || disasm.contains("syscall") || disasm.contains("call"),
        "[{tag}] no cf"
    );
    Ok(())
}

fn verify_elf64(tag: &str, b: &[u8], machine: u16, page: u64) -> Result<Vec<u8>, Box<dyn Error>> {
    assert!(b.len() >= 64 && &b[0..4] == b"\x7fELF", "[{tag}] ELF");
    assert_eq!((b[4], b[5], u16_le(b, 18)), (2, 1, machine), "[{tag}] hdr");
    let (e_entry, phoff) = (u64_le(b, 24), usize::try_from(u64_le(b, 32))?);
    let (phentsize, phnum) = (usize::from(u16_le(b, 54)), usize::from(u16_le(b, 56)));
    let (mut entry_rx, mut nx_stack, mut rx_code) = (false, false, Vec::new());
    for i in 0..phnum {
        let p = phoff + i * phentsize;
        let (pt, pf, off, va) = (
            u32_le(b, p),
            u32_le(b, p + 4),
            u64_le(b, p + 8),
            u64_le(b, p + 16),
        );
        let (fsz, msz) = (u64_le(b, p + 32), u64_le(b, p + 40));
        if pt == 1 {
            assert_eq!(off % page, va % page, "[{tag}] PT_LOAD page congruence");
            assert!(fsz <= msz, "[{tag}] PT_LOAD filesz > memsz");
            if (pf & 1) != 0 && e_entry >= va && e_entry < va + fsz {
                entry_rx = true;
                let s = usize::try_from(off + (e_entry - va))?;
                rx_code = b[s..usize::try_from(off + fsz)?].to_vec();
            }
        } else if pt == 0x6474_e551 {
            assert_eq!(pf, 6, "[{tag}] PT_GNU_STACK must be RW (NX=6)");
            nx_stack = true;
        }
    }
    assert!(entry_rx && nx_stack, "[{tag}] missing RX entry or NX stack");
    Ok(rx_code)
}

fn verify_macho64(tag: &str, b: &[u8], cpu: u32) -> Result<Vec<u8>, Box<dyn Error>> {
    assert!(b.len() >= 32 && u32_le(b, 0) == 0xfeed_facf, "[{tag}] MH64");
    assert_eq!(u32_le(b, 4), cpu, "[{tag}] wrong Mach-O cputype");
    let mut off = 32usize;
    let (mut segs, mut has_main, mut has_dylib, mut has_sig) = (Vec::new(), false, false, false);
    let mut text_code = Vec::new();
    for _ in 0..usize::try_from(u32_le(b, 16))? {
        let (cmd, sz) = (u32_le(b, off), usize::try_from(u32_le(b, off + 4))?);
        assert!(sz >= 8 && off + sz <= b.len(), "[{tag}] load command OOB");
        if cmd == 0x19 {
            let name = std::str::from_utf8(&b[off + 8..off + 24])?.trim_end_matches('\0');
            assert!(
                u64_le(b, off + 48) <= u64_le(b, off + 32),
                "[{tag}] {name} filesz > vmsz"
            );
            if name == "__TEXT" && u32_le(b, off + 64) > 0 {
                let (s_sz, s_off) = (
                    usize::try_from(u64_le(b, off + 112))?,
                    usize::try_from(u32_le(b, off + 120))?,
                );
                text_code = b[s_off..s_off + s_sz].to_vec();
            }
            segs.push(name.to_string());
        } else if cmd == 0x8000_0028 {
            has_main = true;
        } else if cmd == 0x0c {
            let s = usize::try_from(u32_le(b, off + 8))?;
            assert_eq!(
                std::str::from_utf8(&b[off + s..off + sz])?.trim_end_matches('\0'),
                "/usr/lib/libSystem.B.dylib"
            );
            has_dylib = true;
        } else if cmd == 0x1d {
            let d_off = usize::try_from(u32_le(b, off + 8))?;
            assert_eq!(u32_be(b, d_off), 0xfade_0cc0, "[{tag}] bad SuperBlob magic");
            let cd = d_off + usize::try_from(u32_be(b, d_off + 16))?;
            assert_eq!(
                u32_be(b, cd),
                0xfade_0c02,
                "[{tag}] bad CodeDirectory magic"
            );
            has_sig = true;
        }
        off += sz;
    }
    assert_eq!(
        segs,
        [
            "__PAGEZERO",
            "__TEXT",
            "__DATA_CONST",
            "__DATA",
            "__LINKEDIT"
        ]
    );
    assert!(
        has_main && has_dylib && has_sig,
        "[{tag}] LC_MAIN/DYLIB/SIG"
    );
    Ok(text_code)
}

fn verify_pe32_plus(tag: &str, b: &[u8], machine: u16) -> Result<Vec<u8>, Box<dyn Error>> {
    assert!(b.len() >= 0x200 && &b[0..2] == b"MZ", "[{tag}] MZ");
    let pe = usize::try_from(u32_le(b, 0x3c))?;
    assert_eq!(&b[pe..pe + 4], b"PE\0\0", "[{tag}] bad PE\\0\\0");
    assert_eq!(u16_le(b, pe + 4), machine, "[{tag}] wrong PE Machine");
    let (nsecs, opt_sz, opt) = (
        usize::from(u16_le(b, pe + 6)),
        usize::from(u16_le(b, pe + 20)),
        pe + 24,
    );
    assert_eq!(u16_le(b, opt), 0x020b, "[{tag}] not PE32+");
    assert!(
        u32_le(b, opt + 120) > 0 && u32_le(b, opt + 136) > 0,
        "[{tag}] IDT/SEH"
    );
    let mut text_code = Vec::new();
    for i in 0..nsecs {
        let s = opt + opt_sz + i * 40;
        if std::str::from_utf8(&b[s..s + 8])?.trim_end_matches('\0') == ".text" {
            let (vsz, raw) = (
                usize::try_from(u32_le(b, s + 8))?,
                usize::try_from(u32_le(b, s + 20))?,
            );
            text_code = b[raw..raw + vsz].to_vec();
        }
    }
    assert!(!text_code.is_empty(), "[{tag}] empty PE .text");
    Ok(text_code)
}

fn read_uleb(b: &[u8], pos: &mut usize) -> u64 {
    let (mut out, mut shift) = (0u64, 0u32);
    loop {
        let byte = b[*pos];
        *pos += 1;
        out |= u64::from(byte & 0x7f) << shift;
        if (byte & 0x80) == 0 {
            return out;
        }
        shift += 7;
    }
}

fn verify_wasm32_wasi(tag: &str, b: &[u8]) -> TestRes {
    assert!(
        b.len() >= 8 && &b[0..8] == b"\0asm\x01\0\0\0",
        "[{tag}] Wasm"
    );
    let (mut pos, mut prev, mut wasi, mut mem, mut start) = (8usize, 0u8, false, false, false);
    while pos < b.len() {
        let id = b[pos];
        pos += 1;
        assert!(id > prev, "[{tag}] Wasm sections not ascending");
        prev = id;
        let sz = usize::try_from(read_uleb(b, &mut pos))?;
        assert!(pos + sz <= b.len(), "[{tag}] Wasm section {id} OOB");
        let text = String::from_utf8_lossy(&b[pos..pos + sz]);
        if id == 2 {
            wasi = text.contains("wasi_snapshot_preview1");
        } else if id == 7 {
            mem = text.contains("memory");
            start = text.contains("_start");
        }
        pos += sz;
    }
    assert!(wasi && mem && start, "[{tag}] WASI/memory/_start");
    Ok(())
}

#[test]
fn audit_all_7_targets_end_to_end_headers_abi_and_objdump() -> TestRes {
    let main_body = r#"
import dispatch.{link_demo_by_index};

local unwrap_bytes(res: [int] | #linkError) -> [int] = match res {
  #linkError -> [],
  bs -> bs,
};

main() -> [[int]] {
  [
    unwrap_bytes(link_demo_by_index(0)),
    unwrap_bytes(link_demo_by_index(1)),
    unwrap_bytes(link_demo_by_index(2)),
    unwrap_bytes(link_demo_by_index(3)),
    unwrap_bytes(link_demo_by_index(4)),
    unwrap_bytes(link_demo_by_index(5)),
    unwrap_bytes(link_demo_by_index(6)),
  ]
}
"#;
    let rendered = eval_pkg_surface("zed/backend/link", "all7", main_body)?;
    let bins = parse_byte_matrix("all7", &rendered)?;
    assert_eq!(bins.len(), 7, "expected 7 linked target binaries");

    let lx64 = verify_elf64("x86_64-linux", &bins[0], 0x003e, 0x1000)?;
    let _la64 = verify_elf64("aarch64-linux", &bins[1], 0x00b7, 0x10000)?;
    let mx64 = verify_macho64("x86_64-macos", &bins[2], 0x0100_0007)?;
    let _ma64 = verify_macho64("aarch64-macos", &bins[3], 0x0100_000c)?;
    let wx64 = verify_pe32_plus("x86_64-windows", &bins[4], 0x8664)?;
    let _wa64 = verify_pe32_plus("aarch64-windows", &bins[5], 0xaa64)?;
    verify_wasm32_wasi("wasm32-wasi", &bins[6])?;

    verify_x64_objdump("x86_64-linux", &lx64)?;
    verify_x64_objdump("x86_64-macos", &mx64)?;
    verify_x64_objdump("x86_64-windows", &wx64)?;
    Ok(())
}

#[test]
fn audit_fix1_and_fix2_cross_os_imports_and_pe_unwind_negative_controls() -> TestRes {
    let main_body = r#"
import link_demos.{demo_a64_macos};
import link_demos_win.{demo_a64_windows, demo_x64_windows};
import macho64_link.{macho64_link};
import pe_coff_link.{pe_coff_link};
import unit_image.{LIB_KERNEL32, LIB_LIBSYSTEM, LIB_WASI, UnitImage};

local is_err(r: [int] | #linkError) -> int = match r { #linkError -> 1, _ -> 0 };
local is_ok(r: [int] | #linkError) -> int = match r { #linkError -> 0, bs -> if bs.len > 0 then 1 else 0 };

local patch_img(img: UnitImage, imp_lib: [int], imp_name: [Utf8String], unw_frame: [int], unw_prolog: [int]) -> UnitImage = UnitImage(
  isa: img.isa, entry: img.entry, roots: img.roots, bytes: img.bytes, atom_name: img.atom_name,
  atom_sect: img.atom_sect, atom_align: img.atom_align, atom_start: img.atom_start, atom_size: img.atom_size,
  atom_wasm_type: img.atom_wasm_type, imp_lib:, imp_name:, imp_wasm_type: img.imp_wasm_type,
  rel_atom: img.rel_atom, rel_off: img.rel_off, rel_kind: img.rel_kind, rel_ext: img.rel_ext,
  rel_tgt: img.rel_tgt, rel_add: img.rel_add, unw_atom: img.unw_atom, unw_frame:, unw_fp: img.unw_fp, unw_prolog:,
);
local with_imp(img: UnitImage, l: [int], n: [Utf8String]) -> UnitImage = patch_img(img, l, n, img.unw_frame, img.unw_prolog);
local with_unw(img: UnitImage, f: [int], p: [int]) -> UnitImage = patch_img(img, img.imp_lib, img.imp_name, f, p);

main() -> int {
  m = demo_a64_macos();
  px = demo_x64_windows();
  pa = demo_a64_windows();
  is_ok(macho64_link(m, "com.zed.audit"))
    + is_err(macho64_link(m, ""))
    + is_err(macho64_link(with_imp(m, [LIB_KERNEL32], m.imp_name), "com.zed.audit"))
    + is_err(macho64_link(with_imp(m, [LIB_WASI], m.imp_name), "com.zed.audit"))
    + is_err(macho64_link(with_imp(m, m.imp_lib, [""]), "com.zed.audit"))
    + is_ok(pe_coff_link(px))
    + is_ok(pe_coff_link(pa))
    + is_err(pe_coff_link(with_imp(px, [LIB_LIBSYSTEM, LIB_LIBSYSTEM], px.imp_name)))
    + is_err(pe_coff_link(with_imp(px, [LIB_WASI, LIB_KERNEL32], px.imp_name)))
    + is_err(pe_coff_link(with_imp(px, px.imp_lib, ["", "ExitProcess"])))
    + is_err(pe_coff_link(with_unw(px, px.unw_frame, [300, 4])))
    + is_err(pe_coff_link(with_unw(px, [4, 0], px.unw_prolog)))
    + is_err(pe_coff_link(with_unw(pa, [8, 0], pa.unw_prolog)))
}
"#;
    let rendered = eval_pkg_surface("zed/backend/link", "fix1_2", main_body)?;
    assert_eq!(rendered.trim(), "13", "Fix 1+2: {rendered}");
    Ok(())
}

#[test]
fn audit_fix3_and_fix4_win64_fastcc_word16_seh_and_x64_frame_objdump() -> TestRes {
    let main_body = r#"
import call_frame.{synthesize_call_frame};
import call_lower.{
  ARG_I64, ARG_WORD16, ArgLoc, CALL_CONV_C, CALL_CONV_FASTCC, LOC_BY_PTR_GPR, LOC_GPR_PAIR,
  LOC_STACK, lower_call_signature,
};
import seh_cfi.{SehUnwindData, emit_win64_seh, verify_seh_unwind};
import spec.{ABI_APPLE_ARM64, ABI_WIN64_X64, ABI_WINDOWS_ARM64, AbiSpec, abi_spec_for_profile};
import util.{mask_has};

local b2i(v: bool) -> int = if v then 1 else 0;
local bad_loc() -> ArgLoc = ArgLoc(kind: -1, reg0: -1, reg1: -1, stack_off: -1, size_bytes: 0);
local gl(xs: [ArgLoc], i: int) -> ArgLoc = xs[i] else #outOfBounds -> bad_loc();

local check_all(win: AbiSpec, a_mac: AbiSpec, a_win: AbiSpec) -> int {
  p1 = lower_call_signature(win, CALL_CONV_FASTCC, [ARG_WORD16, ARG_WORD16, ARG_WORD16, ARG_I64], ARG_I64, false, 4);
  l0 = gl(p1.arg_locs, 0);
  l1 = gl(p1.arg_locs, 1);
  l2 = gl(p1.arg_locs, 2);
  l3 = gl(p1.arg_locs, 3);
  ok_fast = l0.kind == LOC_GPR_PAIR && l0.reg0 == 1 && l0.reg1 == 2 && l0.size_bytes == 16
    && l1.kind == LOC_GPR_PAIR && l1.reg0 == 8 && l1.reg1 == 9 && l1.size_bytes == 16
    && l2.kind == LOC_STACK && l2.stack_off == 32 && l2.size_bytes == 16
    && l3.kind == LOC_STACK && l3.stack_off == 48;
  p2 = lower_call_signature(win, CALL_CONV_FASTCC, [ARG_I64, ARG_I64, ARG_I64, ARG_WORD16, ARG_I64], ARG_I64, false, 5);
  m3 = gl(p2.arg_locs, 3);
  m4 = gl(p2.arg_locs, 4);
  ok_split = m3.kind == LOC_STACK && m3.stack_off == 32 && m3.size_bytes == 16
    && m4.kind == LOC_STACK && m4.stack_off == 48;
  pc = lower_call_signature(win, CALL_CONV_C, [ARG_WORD16], ARG_I64, false, 1);
  c0 = gl(pc.arg_locs, 0);
  ok_c = c0.kind == LOC_BY_PTR_GPR && c0.reg0 == 1;
  fp_big = synthesize_call_frame(win, [6, 7], [6, 7], 4096, 32, false, true);
  ok_abi = mask_has(a_mac.reserved_gpr_mask, 18)
    && mask_has(a_win.reserved_gpr_mask, 18)
    && win.shadow_space_bytes == 32
    && mask_has(win.callee_saved_gpr_mask, 6)
    && mask_has(win.callee_saved_gpr_mask, 7)
    && fp_big.uses_chkstk;
  seh = emit_win64_seh(4096, 64, 8192, 16, 48, [3, 6], [1, 2], 6, [6], [32], [11]);
  ok_seh_valid = verify_seh_unwind(win, seh, 64);
  bad_gt = SehUnwindData(enabled: true, is_packed_arm64: false, prolog_bytes: 16, unwind_code_count: 5,
    pdata: seh.pdata, xdata: [1, 16, 5, 0, 20, 104, 2, 0, 6, 82, 2, 96, 1, 48, 0, 0]);
  bad_asc = SehUnwindData(enabled: true, is_packed_arm64: false, prolog_bytes: 16, unwind_code_count: 5,
    pdata: seh.pdata, xdata: [1, 16, 5, 0, 4, 104, 2, 0, 10, 82, 2, 96, 1, 48, 0, 0]);
  ok_seh_neg = !verify_seh_unwind(win, bad_gt, 64)
    && !verify_seh_unwind(win, bad_asc, 64) && !verify_seh_unwind(win, seh, 8);
  b2i(ok_fast) + b2i(ok_split) + b2i(ok_c) + b2i(ok_abi) + b2i(ok_seh_valid) + b2i(ok_seh_neg)
}

main() -> int = match abi_spec_for_profile(ABI_WIN64_X64) {
  #invalidAbi -> -1,
  win -> match abi_spec_for_profile(ABI_APPLE_ARM64) {
    #invalidAbi -> -2,
    a_mac -> match abi_spec_for_profile(ABI_WINDOWS_ARM64) {
      #invalidAbi -> -3,
      a_win -> check_all(win, a_mac, a_win),
    },
  },
};
"#;
    let rendered = eval_pkg_surface("zed/backend/abi", "fix3_4", main_body)?;
    assert_eq!(rendered.trim(), "6", "Fix 3+4: {rendered}");

    let frame_body = r#"
import call_frame.{synthesize_call_frame};
import spec.{ABI_WIN64_X64, abi_spec_for_profile};
import util.{append_i};

main() -> [int] = match abi_spec_for_profile(ABI_WIN64_X64) {
  #invalidAbi -> [],
  win -> {
    ef = synthesize_call_frame(win, [3, 6, 7], [6, 7], 64, 32, false, true);
    append_i(ef.prologue_bytes, ef.epilogue_bytes)
  },
};
"#;
    let frame_rendered = eval_pkg_surface("zed/backend/abi", "win64_frame", frame_body)?;
    let frame_bytes = parse_byte_array("win64_frame", &frame_rendered)?;
    verify_x64_objdump("win64_frame_prologue_epilogue", &frame_bytes)?;
    Ok(())
}
