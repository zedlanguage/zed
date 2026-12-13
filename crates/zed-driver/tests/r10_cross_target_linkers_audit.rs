//! Adversarial audit regression tests for the pure-Zed 7-target zero-external-SDK
//! linkers (`zed/backend/link/`). Every test fails before the corresponding fix and
//! passes after the fix.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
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
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_audit_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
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

fn link_dir() -> PathBuf {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .unwrap_or(manifest)
        .join("zed/backend/link")
}

fn jit_eval_surface(tag_name: &str, main_body: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag_name)?;
    for entry in fs::read_dir(link_dir())? {
        let p = entry?.path();
        if p.is_file()
            && let Some(name) = p.file_name()
        {
            fs::copy(&p, tmp.path().join(name))?;
        }
    }
    let entry_path = tmp.path().join("driver_main.zed");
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
    let unit = compile_source_with_mode(tag_name, &linked, CompileConfig::default(), DotAssign)?;
    if unit.has_errors() {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let owned = jit.call_entry_owned(&mut ctx)?;
    let rendered = format_word_surface(&ctx, owned.as_ref(&ctx.heap)?, &unit.interner);
    ctx.heap.release(owned)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag_name}] leaked objects");
    Ok(rendered)
}

fn parse_i64_array(tag: &str, raw: &str) -> Result<Vec<i64>, Box<dyn Error>> {
    let inner = raw
        .trim()
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or_else(|| format!("[{tag}] expected array, got `{raw}`"))?
        .trim();
    if inner.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for tok in inner.split(',') {
        out.push(tok.trim().parse()?);
    }
    Ok(out)
}

fn parse_bytes(tag: &str, raw: &str) -> Result<Vec<u8>, Box<dyn Error>> {
    parse_i64_array(tag, raw)?
        .into_iter()
        .map(|v| u8::try_from(v).map_err(Into::into))
        .collect()
}

fn u16_le(b: &[u8], o: usize) -> u16 {
    u16::from_le_bytes([b[o], b[o + 1]])
}

fn u32_le(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}

fn u64_le(b: &[u8], o: usize) -> u64 {
    u64::from_le_bytes([
        b[o],
        b[o + 1],
        b[o + 2],
        b[o + 3],
        b[o + 4],
        b[o + 5],
        b[o + 6],
        b[o + 7],
    ])
}

/// Bug L1: `ui_validate` must reject negative `atom_start`, relocations inside
/// `SEC_BSS`, non-`SEC_TEXT` entry, invalid `rel_ext`, and mismatched parallel arrays.
#[test]
fn l01_ui_validate_rejects_malformed_images() -> TestRes {
    let src = r#"
import unit_image.{
  R_X64_ABS64, R_X64_PC32, SEC_BSS, SEC_DATA, SEC_TEXT, TGT_ATOM,
  UnitImage, ui_add_atom, ui_add_reloc, ui_set_entry, ui_validate, unit_image_new
};
is_bad(img: UnitImage) -> int = match ui_validate(img) {
  #ok -> 0,
  #invalidImage -> 1,
};
main() -> [int] {
  base = ui_set_entry(ui_add_atom(unit_image_new(#x86_64), "e", SEC_TEXT, [195, 0, 0, 0], 4, 0), 0);
  neg_start = base with { atom_start = [-4], bytes = [] };
  bss_rel = ui_add_reloc(
    ui_add_atom(base, "b", SEC_BSS, [0, 0, 0, 0, 0, 0, 0, 0], 8, 0),
    1, 0, R_X64_ABS64, 0, TGT_ATOM, 0
  );
  non_text_entry = ui_set_entry(
    ui_add_atom(unit_image_new(#x86_64), "d", SEC_DATA, [0, 0, 0, 0], 4, 0), 0
  );
  bad_ext = ui_add_reloc(base, 0, 0, R_X64_PC32, 0, 99, 0);
  trunc_rel = ui_add_reloc(base, 0, 0, R_X64_PC32, 0, TGT_ATOM, 0) with { rel_atom = [] };
  [is_bad(neg_start), is_bad(bss_rel), is_bad(non_text_entry), is_bad(bad_ext), is_bad(trunc_rel)]
}
"#;
    let vals = parse_i64_array("l01", &jit_eval_surface("l01_ui_validate", src)?)?;
    assert_eq!(
        vals,
        vec![1, 1, 1, 1, 1],
        "all 5 malformed images must fail"
    );
    Ok(())
}

/// Bug L2: `ui_layout_section` must align atoms by virtual address (`base + off`),
/// not section-relative offset (`off`), so `atom_align = 32` is 32-byte aligned.
#[test]
fn l02_layout_section_aligns_virtual_address_gt_16() -> TestRes {
    let src = r#"
import link_bytes.{append, gb};
import unit_image.{
  SEC_DATA, SEC_RODATA, SEC_TEXT, ui_add_atom, ui_add_root, ui_gc_sections,
  ui_layout_section, ui_set_entry, unit_image_new
};
main() -> [int] {
  i0 = ui_set_entry(ui_add_atom(unit_image_new(#x86_64), "e", SEC_TEXT, [195], 4, 0), 0);
  i1 = ui_add_root(ui_add_atom(i0, "d", SEC_DATA, [1, 2, 3, 4], 32, 0), 1);
  gc = ui_gc_sections(i1);
  lay = ui_layout_section(i1, gc, SEC_DATA, 65552, [0, 0]);
  addr = gb(lay.addr, 1);
  [addr, addr mod 32]
}
"#;
    let vals = parse_i64_array("l02", &jit_eval_surface("l02_align_va", src)?)?;
    assert_eq!(
        vals[1], 0,
        "32-byte aligned atom placed at misaligned VA {}",
        vals[0]
    );
    assert_eq!(vals[0], 65568);
    Ok(())
}

/// Bug L3: `veneer_bytes` and `import_stub` must propagate `#relocOverflow` as
/// `#linkError` instead of silently emitting broken `adrp x16, #0` or empty stubs.
#[test]
fn l03_veneer_overflow_fails_closed_instead_of_emitting_corrupt_code() -> TestRes {
    let src = r#"
import elf64_link.{elf64_link};
import unit_image.{
  R_A64_CALL26, SEC_TEXT, TGT_ATOM, ui_add_atom, ui_add_reloc, ui_set_entry, unit_image_new
};
main() -> [int] {
  i0 = ui_set_entry(ui_add_atom(unit_image_new(#aarch64), "e", SEC_TEXT, [0, 0, 0, 148], 4, 0), 0);
  i1 = ui_add_reloc(i0, 0, 0, R_A64_CALL26, 0, TGT_ATOM, 4294967296);
  out = elf64_link(i1) else #linkError -> [1];
  [if out.len == 1 then 1 else 0]
}
"#;
    let vals = parse_i64_array("l03", &jit_eval_surface("l03_veneer_overflow", src)?)?;
    assert_eq!(
        vals,
        vec![1],
        "AArch64 veneer > 4 GiB must fail closed with #linkError"
    );
    Ok(())
}

/// Bug L4: `R_A64_GOTPAGE21` / `R_A64_GOTPAGEOFF12` must reject non-zero `rel_add`
/// instead of silently adding `rel_add` to the GOT slot address (loading wrong symbol).
#[test]
fn l04_a64_got_reloc_rejects_nonzero_addend() -> TestRes {
    let src = r#"
import elf64_link.{elf64_link};
import unit_image.{
  R_A64_GOTPAGEOFF12, SEC_DATA, SEC_TEXT, TGT_ATOM,
  ui_add_atom, ui_add_reloc, ui_set_entry, unit_image_new
};
main() -> [int] {
  i0 = ui_set_entry(ui_add_atom(unit_image_new(#aarch64), "e", SEC_TEXT, [0, 0, 64, 249], 4, 0), 0);
  i1 = ui_add_atom(i0, "d1", SEC_DATA, [1, 0, 0, 0, 0, 0, 0, 0], 8, 0);
  i2 = ui_add_reloc(i1, 0, 0, R_A64_GOTPAGEOFF12, 1, TGT_ATOM, 8);
  out = elf64_link(i2) else #linkError -> [1];
  [if out.len == 1 then 1 else 0]
}
"#;
    let vals = parse_i64_array("l04", &jit_eval_surface("l04_a64_got_addend", src)?)?;
    assert_eq!(
        vals,
        vec![1],
        "R_A64_GOTPAGEOFF12 with non-zero addend must return #linkError"
    );
    Ok(())
}

/// Bug L5: `par_copy_sequentialize` in Wasm32 `#locals` mode must not clobber local 0
/// during a cycle, and `sched_critical_path` must handle unsorted `dep_src` edges.
#[test]
fn l05_reg_sched_wasm_cycle_and_unsorted_critical_path() -> TestRes {
    let src = r#"
import abi_spec.{abi_spec_for};
import link_bytes.{append, gb};
import reg_sched_model.{
  OPC_ALU, arch_reg_model, arch_sched_model, par_copy_sequentialize, sched_critical_path
};
main() -> [int] {
  rm = arch_reg_model(abi_spec_for(#wasm32Wasi));
  moves = par_copy_sequentialize(rm, [0, 1, 2], [1, 2, 0]);
  sm = arch_sched_model(abi_spec_for(#x86_64Linux));
  cp = sched_critical_path(sm, [OPC_ALU, OPC_ALU, OPC_ALU], [1, 0], [2, 1]);
  [gb(moves, 1), gb(cp, 0), gb(cp, 1), gb(cp, 2)]
}
"#;
    let vals = parse_i64_array("l05", &jit_eval_surface("l05_reg_sched", src)?)?;
    assert!(
        vals[0] >= 3,
        "Wasm32 #locals cycle must use a fresh scratch local >= 3, got {}",
        vals[0]
    );
    assert_eq!(
        &vals[1..4],
        &[3, 2, 1],
        "critical path on 0->1->2 must be [3, 2, 1]"
    );
    Ok(())
}

/// Bug L6: Mach-O64 `__DATA` segment must satisfy `filesize <= vmsize` even when
/// `__data` and `__bss` are empty (`dl.size == 0, bl.size == 0`).
#[test]
fn l06_macho_empty_data_segment_filesize_le_vmsize() -> TestRes {
    let src = r#"
import macho64_link.{macho64_link};
import unit_image.{SEC_TEXT, ui_add_atom, ui_set_entry, unit_image_new};
main() -> [int] {
  img = ui_set_entry(ui_add_atom(unit_image_new(#aarch64), "e", SEC_TEXT, [192, 3, 95, 214], 4, 0), 0);
  macho64_link(img, "org.zedlang.empty") else #linkError -> []
}
"#;
    let m = parse_bytes("l06", &jit_eval_surface("l06_macho_data_vm", src)?)?;
    assert!(!m.is_empty(), "minimal Mach-O64 must link");
    let ncmds = u32_le(&m, 16) as usize;
    let mut off = 32usize;
    let mut checked_data = false;
    for _ in 0..ncmds {
        let cmd = u32_le(&m, off);
        let cmdsize = u32_le(&m, off + 4) as usize;
        if cmd == 0x19 {
            let name = &m[off + 8..off + 24];
            let vmsize = u64_le(&m, off + 32);
            let filesize = u64_le(&m, off + 48);
            assert!(
                filesize <= vmsize,
                "Mach-O segment {:?} has filesize ({filesize:#x}) > vmsize ({vmsize:#x})",
                String::from_utf8_lossy(name)
            );
            if name.starts_with(b"__DATA\0") {
                checked_data = true;
            }
        }
        off += cmdsize;
    }
    assert!(checked_data, "missing __DATA segment");
    Ok(())
}

/// Bug L7: Mach-O64 `__LINKEDIT.vmaddr` must be `>= __DATA.vmaddr + __DATA.vmsize`
/// when `__bss` expands `__DATA.vmsize > __DATA.filesize`.
#[test]
fn l07_macho_linkedit_vmaddr_does_not_overlap_bss() -> TestRes {
    let src = r#"
import link_bytes.{fill};
import macho64_link.{macho64_link};
import unit_image.{SEC_BSS, SEC_TEXT, ui_add_atom, ui_add_root, ui_set_entry, unit_image_new};
main() -> [int] {
  i0 = ui_set_entry(ui_add_atom(unit_image_new(#aarch64), "e", SEC_TEXT, [192, 3, 95, 214], 4, 0), 0);
  i1 = ui_add_root(ui_add_atom(i0, "bigbss", SEC_BSS, fill(16385, 0), 16, 0), 1);
  macho64_link(i1, "org.zedlang.bss") else #linkError -> []
}
"#;
    let m = parse_bytes("l07", &jit_eval_surface("l07_macho_linkedit", src)?)?;
    assert!(!m.is_empty(), "Mach-O64 with >16KiB BSS must link");
    let ncmds = u32_le(&m, 16) as usize;
    let mut off = 32usize;
    let (mut data_end, mut linkedit_va) = (0u64, 0u64);
    for _ in 0..ncmds {
        let cmd = u32_le(&m, off);
        let cmdsize = u32_le(&m, off + 4) as usize;
        if cmd == 0x19 {
            let name = &m[off + 8..off + 24];
            let vmaddr = u64_le(&m, off + 24);
            let vmsize = u64_le(&m, off + 32);
            if name.starts_with(b"__DATA\0") {
                data_end = vmaddr + vmsize;
            } else if name.starts_with(b"__LINKEDIT\0") {
                linkedit_va = vmaddr;
            }
        }
        off += cmdsize;
    }
    assert!(
        linkedit_va >= data_end && data_end > 0,
        "__LINKEDIT vmaddr ({linkedit_va:#x}) overlaps __DATA end ({data_end:#x})"
    );
    Ok(())
}

/// Bug L8: Mach-O64 `DYLD_CHAINED_PTR_64_BIND` must encode `rel_add` in bits 24..31
/// and reject unaligned / page-straddling chained fixups with `#linkError`.
#[test]
fn l08_macho_chained_bind_addend_and_alignment_validation() -> TestRes {
    let src = r#"
import link_bytes.{append, gb};
import macho64_link.{macho64_link};
import unit_image.{
  LIB_LIBSYSTEM, R_A64_ABS64, SEC_DATA, SEC_TEXT, TGT_IMPORT,
  ui_add_atom, ui_add_import, ui_add_reloc, ui_add_root, ui_set_entry, unit_image_new
};
main() -> [int] {
  i0 = ui_set_entry(ui_add_atom(unit_image_new(#aarch64), "e", SEC_TEXT, [192, 3, 95, 214], 4, 0), 0);
  i1 = ui_add_import(i0, LIB_LIBSYSTEM, "exit", 0);
  i2 = ui_add_root(ui_add_atom(i1, "p", SEC_DATA, [0, 0, 0, 0, 0, 0, 0, 0], 8, 0), 1);
  i3 = ui_add_reloc(i2, 1, 0, R_A64_ABS64, 0, TGT_IMPORT, 8);
  m_ok = macho64_link(i3, "org.zedlang.bind") else #linkError -> [];

  u0 = ui_add_root(ui_add_atom(i1, "unaligned", SEC_DATA, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 1, 0), 1);
  u1 = ui_add_reloc(u0, 1, 2, R_A64_ABS64, 0, TGT_IMPORT, 0);
  m_bad = macho64_link(u1, "org.zedlang.bad") else #linkError -> [1];
  // Extract byte 3 (bits 24..31 = addend) of __DATA[0..8] at fileoff 0x8000
  [gb(m_ok, 32768 + 3), if m_bad.len == 1 then 1 else 0]
}
"#;
    let vals = parse_i64_array("l08", &jit_eval_surface("l08_macho_fixups", src)?)?;
    assert_eq!(
        vals[0], 8,
        "DYLD_CHAINED_PTR_64_BIND addend byte must be 8, got {}",
        vals[0]
    );
    assert_eq!(
        vals[1], 1,
        "unaligned __DATA chained fixup must return #linkError"
    );
    Ok(())
}

/// Bug L9: PE32+ must not overlap `.text`/`.rdata` RVAs when `.text` is empty, must set
/// `PointerToRawData == 0` when `SizeOfRawData == 0`, must zero empty `DataDirectory` RVAs,
/// and must 8-byte align the 64-bit ILT (`OriginalFirstThunk`).
#[test]
fn l09_pe32_plus_section_dir_and_ilt_alignment_invariants() -> TestRes {
    let src_empty = r#"
import pe_coff_link.{pe_coff_link};
import unit_image.{SEC_TEXT, ui_add_atom, ui_set_entry, unit_image_new};
main() -> [int] {
  img = ui_set_entry(ui_add_atom(unit_image_new(#x86_64), "e", SEC_TEXT, [], 1, 0), 0);
  pe_coff_link(img) else #linkError -> []
}
"#;
    let pe = parse_bytes("l09_empty", &jit_eval_surface("l09_pe_empty", src_empty)?)?;
    assert!(!pe.is_empty());
    let lfanew = u32_le(&pe, 60) as usize;
    let nsec = u16_le(&pe, lfanew + 6) as usize;
    let opt_sz = u16_le(&pe, lfanew + 20) as usize;
    let opt = lfanew + 24;
    // Every DataDirectory with Size == 0 must have VirtualAddress == 0.
    for d in 0..16 {
        let rva = u32_le(&pe, opt + 112 + d * 8);
        let sz = u32_le(&pe, opt + 112 + d * 8 + 4);
        if sz == 0 {
            assert_eq!(
                rva, 0,
                "DataDirectory[{d}] has Size=0 but VirtualAddress={rva:#x}"
            );
        }
    }
    let sec_off = opt + opt_sz;
    let mut prev_va = 0u32;
    for s in 0..nsec {
        let sh = sec_off + s * 40;
        let va = u32_le(&pe, sh + 12);
        let raw_sz = u32_le(&pe, sh + 16);
        let raw_ptr = u32_le(&pe, sh + 20);
        assert!(
            va > prev_va,
            "section {s} VA {va:#x} overlaps previous VA {prev_va:#x}"
        );
        prev_va = va;
        if raw_sz == 0 {
            assert_eq!(
                raw_ptr, 0,
                "section {s} has SizeOfRawData=0 but PointerToRawData={raw_ptr:#x}"
            );
        }
    }

    // Check 8-byte ILT alignment on demo_a64_windows()
    let src_a64 = r#"
import link_demos_win.{demo_a64_windows};
import pe_coff_link.{pe_coff_link};
main() -> [int] = pe_coff_link(demo_a64_windows()) else #linkError -> [];
"#;
    let pe_a64 = parse_bytes("l09_a64", &jit_eval_surface("l09_pe_a64", src_a64)?)?;
    let lfanew2 = u32_le(&pe_a64, 60) as usize;
    let opt2 = lfanew2 + 24;
    let idt_rva = u32_le(&pe_a64, opt2 + 112 + 8) as usize;
    // .rdata is section 1
    let rdata_sh = opt2 + u16_le(&pe_a64, lfanew2 + 20) as usize + 40;
    let rdata_va = u32_le(&pe_a64, rdata_sh + 12) as usize;
    let rdata_raw = u32_le(&pe_a64, rdata_sh + 20) as usize;
    let idt_off = rdata_raw + (idt_rva - rdata_va);
    let ilt_rva = u32_le(&pe_a64, idt_off);
    assert_eq!(
        ilt_rva % 8,
        0,
        "64-bit ILT RVA {ilt_rva:#x} is not 8-byte aligned"
    );
    Ok(())
}

/// Bug L10: x64 `pe_unwind_x64` must not truncate stack frames > 524,280 bytes, and
/// ARM64 `pe_unwind_arm64` must not truncate frames >= 512 bytes or pad with `0x00`.
#[test]
fn l10_pe_seh_unwind_large_frames_and_arm64_nop_padding() -> TestRes {
    let src = r#"
import link_bytes.{fill};
import pe_coff_link.{pe_coff_link};
import unit_image.{SEC_TEXT, ui_add_atom, ui_add_unwind, ui_set_entry, unit_image_new};
main() -> [int] {
  x0 = ui_set_entry(ui_add_atom(unit_image_new(#x86_64), "e", SEC_TEXT, fill(16, 195), 4, 0), 0);
  x1 = ui_add_unwind(x0, 0, 11, 524288, 1);
  pe_x64 = pe_coff_link(x1) else #linkError -> [];
  pe_x64
}
"#;
    let pe_x64 = parse_bytes("l10_x64", &jit_eval_surface("l10_pe_x64_unwind", src)?)?;
    // Locate .xdata via .pdata[0].UnwindInfoAddress
    let lfanew = u32_le(&pe_x64, 60) as usize;
    let opt = lfanew + 24;
    let sec0 = opt + u16_le(&pe_x64, lfanew + 20) as usize;
    let rdata_va = u32_le(&pe_x64, sec0 + 40 + 12) as usize;
    let rdata_raw = u32_le(&pe_x64, sec0 + 40 + 20) as usize;
    let pdata_raw = u32_le(&pe_x64, sec0 + 80 + 20) as usize;
    let unw_rva = u32_le(&pe_x64, pdata_raw + 8) as usize;
    let xdata = rdata_raw + (unw_rva - rdata_va);
    // OpInfo must be 1 (byte 5 == 0x11 = UWOP_ALLOC_LARGE | (1 << 4)) with u32 524288
    assert_eq!(
        pe_x64[xdata + 5],
        0x11,
        "x64 512KiB frame must use UWOP_ALLOC_LARGE OpInfo=1"
    );
    assert_eq!(u32_le(&pe_x64, xdata + 6), 524_288);

    let src_a64 = r#"
import link_bytes.{fill};
import pe_coff_link.{pe_coff_link};
import unit_image.{SEC_TEXT, ui_add_atom, ui_add_unwind, ui_set_entry, unit_image_new};
main() -> [int] {
  a0 = ui_set_entry(ui_add_atom(unit_image_new(#aarch64), "e", SEC_TEXT, fill(16, 0), 4, 0), 0);
  a1 = ui_add_unwind(a0, 0, 12, 528, 1);
  pe_coff_link(a1) else #linkError -> []
}
"#;
    let pe_a64 = parse_bytes("l10_a64", &jit_eval_surface("l10_pe_a64_unwind", src_a64)?)?;
    let lfanew2 = u32_le(&pe_a64, 60) as usize;
    let opt2 = lfanew2 + 24;
    let sec02 = opt2 + u16_le(&pe_a64, lfanew2 + 20) as usize;
    let rdata_va2 = u32_le(&pe_a64, sec02 + 40 + 12) as usize;
    let rdata_raw2 = u32_le(&pe_a64, sec02 + 40 + 20) as usize;
    let pdata_raw2 = u32_le(&pe_a64, sec02 + 80 + 20) as usize;
    let unw_rva2 = u32_le(&pe_a64, pdata_raw2 + 4) as usize;
    let xdata2 = rdata_raw2 + (unw_rva2 - rdata_va2);
    // extra = 512 -> alloc_m [0xC0, 0x20], NOT truncated alloc_s 0x00!
    assert_eq!(
        &pe_a64[xdata2 + 4..xdata2 + 6],
        &[0xC0, 0x20],
        "ARM64 528B frame must emit alloc_m"
    );
    // Check padding byte is 0xE3 (nop), never 0x00
    let code_words = ((u32_le(&pe_a64, xdata2) >> 27) & 31) as usize;
    let codes = &pe_a64[xdata2 + 4..xdata2 + 4 + code_words * 4];
    assert!(
        !codes.contains(&0x00),
        "ARM64 .xdata codes must not contain 0x00 padding: {codes:02x?}"
    );
    Ok(())
}

/// Bug L11: Wasm32 `patch_sleb5` must sign-wrap linear addresses `>= 2^31` into valid
/// 5-byte `s32` SLEB128 (5th byte `0x78`, not `0x08`) and reject `>= 2^32`.
#[test]
fn l11_wasm32_sleb5_sign_wrap_and_overflow_check() -> TestRes {
    let src = r#"
import link_bytes.{append, gb};
import unit_image.{
  R_WASM_MEM_ADDR, SEC_DATA, SEC_TEXT, TGT_ATOM,
  ui_add_atom, ui_add_reloc, ui_set_entry, unit_image_new
};
import wasm32_wasi_link.{wasm32_wasi_link};
main() -> [int] {
  // Code body: 0 locals, i32.const <5-byte sleb>, drop, end
  body = [0, 65, 128, 128, 128, 128, 0, 26, 11];
  i0 = ui_set_entry(ui_add_atom(unit_image_new(#wasm32), "_start", SEC_TEXT, body, 1, 0), 0);
  i1 = ui_add_atom(i0, "d", SEC_DATA, [1, 2, 3, 4], 4, 0);
  // 0x10000 + 0x7FFF0000 = 0x80000000 (2^31)
  i2 = ui_add_reloc(i1, 0, 2, R_WASM_MEM_ADDR, 1, TGT_ATOM, 2147418112);
  w_ok = wasm32_wasi_link(i2) else #linkError -> [];
  // 0x10000 + 0xFFFF0000 = 0x100000000 (2^32 -> must fail!)
  i3 = ui_add_reloc(i1, 0, 2, R_WASM_MEM_ADDR, 1, TGT_ATOM, 4294901760);
  w_bad = wasm32_wasi_link(i3) else #linkError -> [1];
  // Find the 5-byte SLEB inside w_ok by returning w_ok with a trailing marker
  append(w_ok, [if w_bad.len == 1 then 1 else 0])
}
"#;
    let out = parse_bytes("l11", &jit_eval_surface("l11_wasm_sleb5", src)?)?;
    assert!(out.len() > 8);
    let bad_rejected = *out.last().unwrap_or(&0);
    let wasm = &out[..out.len() - 1];
    assert!(
        wasm.windows(6)
            .any(|w| w == [0x41, 0x80, 0x80, 0x80, 0x80, 0x78]),
        "0x80000000 must encode as s32 [80, 80, 80, 80, 78]"
    );
    assert_eq!(
        bad_rejected, 1,
        "2^32 Wasm32 address must fail with #linkError"
    );
    Ok(())
}

/// Bug L12: Wasm32 linker must reject `R_WASM_MEM_ADDR` targeting `SEC_TEXT`,
/// `mem_pages > 65536`, negative `wasm_type` keys, and non-`() -> ()` `_start`.
#[test]
fn l12_wasm32_rejects_text_mem_reloc_huge_mem_and_bad_wasm_types() -> TestRes {
    let src = r#"
import link_bytes.{fill};
import unit_image.{
  R_WASM_MEM_ADDR, SEC_BSS, SEC_TEXT, TGT_ATOM,
  UnitImage, ui_add_atom, ui_add_reloc, ui_add_root, ui_set_entry, unit_image_new
};
import wasm32_wasi_link.{wasm32_wasi_link};
fails(img: UnitImage) -> int {
  out = wasm32_wasi_link(img) else #linkError -> [1];
  if out.len == 1 then 1 else 0
}
main() -> [int] {
  body = [0, 65, 128, 128, 128, 128, 0, 26, 11];
  base = ui_set_entry(ui_add_atom(unit_image_new(#wasm32), "_start", SEC_TEXT, body, 1, 0), 0);
  text_mem = ui_add_reloc(base, 0, 2, R_WASM_MEM_ADDR, 0, TGT_ATOM, 0);
  huge_bss = ui_add_root(
    base with {
      atom_name = base.atom_name.push("big"),
      atom_sect = base.atom_sect.push(SEC_BSS),
      atom_start = base.atom_start.push(0),
      atom_size = base.atom_size.push(4294967296),
      atom_align = base.atom_align.push(16),
      atom_wasm_type = base.atom_wasm_type.push(0),
    },
    1
  );
  neg_ty = base with { atom_wasm_type = [-1] };
  bad_entry_ty = base with { atom_wasm_type = [4] };
  [fails(text_mem), fails(huge_bss), fails(neg_ty), fails(bad_entry_ty)]
}
"#;
    let vals = parse_i64_array("l12", &jit_eval_surface("l12_wasm_validate", src)?)?;
    assert_eq!(
        vals,
        vec![1, 1, 1, 1],
        "all 4 invalid Wasm32 inputs must fail with #linkError"
    );
    Ok(())
}
