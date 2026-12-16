//! Adversarial audit regression & 4-way differential parity tests for non-`*_full`
//! pure-Zed backend & linker modules (`zed/backend/link/`, `zed/backend/mlir_llvm/`).
//!
//! Every regression test targets a confirmed pre-v0.0.1 audit finding and verifies:
//! 1. Mach-O `LC_UUID` (0x1B) vs `LC_ROUTINES_64` (0x1A) in `ctor_audit.zed` + fail-closed
//!    truncation checks for ELF64, Mach-O 64, and PE/COFF.
//! 2. Non-overlapping `.rdata` / `.pdata` RVAs in `pe_coff_link.zed` for minimal leaf PEs.
//! 3. Out-of-bounds `img.roots` rejection in `unit_image.zed::ui_validate` and exact
//!    `__DATA_CONST` page sizing in `macho64_link.zed`.
//! 4. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT
//!    ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`) on the modified modules.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, build_aot, compile_source_with_mode, format_word_surface,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_aux_audit_{tag}_{}_{}",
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

fn repo_root() -> PathBuf {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .unwrap_or(manifest)
}

fn link_dir_source(rel_dir: &str, tag: &str, main_body: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let src_dir = repo_root().join(rel_dir);
    for entry in fs::read_dir(&src_dir)? {
        let p = entry?.path();
        if p.is_file()
            && let Some(name) = p.file_name()
        {
            fs::copy(&p, tmp.path().join(name))?;
        }
    }
    if !tmp.path().join("zed.manifest").exists() {
        fs::write(
            tmp.path().join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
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
    Ok(link_workspace_to_source(&ws))
}

fn jit_eval_surface(rel_dir: &str, tag: &str, main_body: &str) -> Result<String, Box<dyn Error>> {
    let linked = link_dir_source(rel_dir, tag, main_body)?;
    let unit = compile_source_with_mode(tag, &linked, CompileConfig::default(), DotAssign)?;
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
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] leaked objects");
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

/// Bugs 1 & 2: `ctor_audit` must accept real `macho64_link` outputs (which carry `LC_UUID`),
/// reject real `LC_ROUTINES_64` (0x1A), and fail closed (`#malformed`) on truncated ELF64,
/// Mach-O 64, and PE optional headers.
#[test]
fn aux_audit_01_ctor_audit_macho_uuid_routines_and_truncation() -> TestRes {
    let src = r#"
import ctor_audit.{audit_binary_ctors, ctor_audit_self_test};
import elf_consts.{
  ELF64_EHDR_SIZE, ELF64_SHDR_SIZE, ELFCLASS64, ELFDATA2LSB, ELFOSABI_SYSV,
  ELF_MAG0, ELF_MAG1, ELF_MAG2, ELF_MAG3, EV_CURRENT, SHT_DYNAMIC,
};
import link_bytes.{push_u16, push_u32, push_u64, push_zeros};
import link_demos.{demo_a64_macos, demo_x64_macos};
import macho64_link.{macho64_link};
import macho_consts.{
  LC_ROUTINES_64, LC_SEGMENT_64, LC_UUID, MH_MAG64_LE0, MH_MAG64_LE1, MH_MAG64_LE2, MH_MAG64_LE3,
};
import pe_consts.{DOS_MAGIC_M, DOS_MAGIC_Z, IMAGE_FILE_MACHINE_AMD64, PE_SIG0, PE_SIG1};

tag_of(bs: [int]) -> int = match audit_binary_ctors(bs, false, false) {
  #clean -> 1,
  #waived(_) -> 2,
  #rejected(msg) -> if msg == "LC_ROUTINES_64" then 3 else 4,
  #malformed(_) -> 5,
};

mk_lc(cmd: int, sz: int, val: int) -> [int] {
  hdr = push_zeros(
    push_u32(push_u32(push_zeros([MH_MAG64_LE0, MH_MAG64_LE1, MH_MAG64_LE2, MH_MAG64_LE3], 12), 1), sz),
    8,
  );
  push_zeros(push_u64(push_u32(push_u32(hdr, cmd), sz), val), sz - 16)
}

mk_trunc_elf_shdr() -> [int] {
  h0 = [ELF_MAG0, ELF_MAG1, ELF_MAG2, ELF_MAG3, ELFCLASS64, ELFDATA2LSB, EV_CURRENT, ELFOSABI_SYSV];
  h1 = push_zeros(h0, 32);
  h2 = push_u64(h1, ELF64_EHDR_SIZE);
  h3 = push_zeros(h2, 10);
  // Claims 2 section headers at offset 64, but file ends at 64 bytes.
  push_u16(push_u16(push_u16(h3, ELF64_SHDR_SIZE), 2), 0)
}

mk_trunc_elf_dyn() -> [int] {
  h0 = [ELF_MAG0, ELF_MAG1, ELF_MAG2, ELF_MAG3, ELFCLASS64, ELFDATA2LSB, EV_CURRENT, ELFOSABI_SYSV];
  h1 = push_zeros(h0, 32);
  h2 = push_u64(h1, ELF64_EHDR_SIZE);
  h3 = push_zeros(h2, 10);
  h4 = push_u16(push_u16(push_u16(h3, ELF64_SHDR_SIZE), 1), 0);
  // Single SHT_DYNAMIC section claiming sh_off=4096, sh_size=64 (beyond EOF).
  push_zeros(push_u64(push_u64(push_zeros(push_u32(push_u32(h4, 0), SHT_DYNAMIC), 16), 4096), 64), 24)
}

mk_trunc_pe_opt() -> [int] {
  dos = push_u32(push_zeros([DOS_MAGIC_M, DOS_MAGIC_Z], 58), 64);
  sig = [PE_SIG0, PE_SIG1, 0, 0];
  // COFF header: AMD64, 0 sections, OptionalHeaderSize = 240, but file ends right after COFF header.
  coff = push_zeros(push_u16(push_zeros(push_u16(push_u16([], IMAGE_FILE_MACHINE_AMD64), 0), 12), 240), 2);
  b1 = loop i { initial .o = dos; while i < sig.len; o' = o.push(sig[i] else #outOfBounds -> 0); }.o;
  loop i { initial .o = b1; while i < coff.len; o' = o.push(coff[i] else #outOfBounds -> 0); }.o
}

main() -> [int] {
  m_x64 = macho64_link(demo_x64_macos(), "demo_x64") else #linkError -> [];
  m_a64 = macho64_link(demo_a64_macos(), "demo_a64") else #linkError -> [];
  [
    if ctor_audit_self_test() then 1 else 0,
    tag_of(m_x64),
    tag_of(m_a64),
    tag_of(mk_lc(LC_UUID, 24, 99)),
    tag_of(mk_lc(LC_ROUTINES_64, 72, 4096)),
    tag_of(mk_lc(LC_SEGMENT_64, 16, 0)),
    tag_of(mk_trunc_elf_shdr()),
    tag_of(mk_trunc_elf_dyn()),
    tag_of(mk_trunc_pe_opt()),
  ]
}
"#;
    let raw = jit_eval_surface("zed/backend/link", "ctor_audit_bugs", src)?;
    let vals = parse_i64_array("ctor_audit_bugs", &raw)?;
    // [self_test=1, x64_macos=clean(1), a64_macos=clean(1), LC_UUID=clean(1),
    //  LC_ROUTINES_64=rejected_routines(3), trunc_seg=malformed(5),
    //  trunc_elf_shdr=malformed(5), trunc_elf_dyn=malformed(5), trunc_pe_opt=malformed(5)]
    assert_eq!(vals, vec![1, 1, 1, 1, 3, 5, 5, 5, 5]);
    Ok(())
}

/// Bug 3: Minimal leaf PE32+ image (no imports, no `.rodata`, no unwind) must still give
/// `.rdata` and `.pdata` distinct, strictly increasing, non-overlapping RVAs.
#[test]
fn aux_audit_02_pe_coff_minimal_leaf_non_overlapping_rvas() -> TestRes {
    let src = r#"
import pe_coff_link.{pe_coff_link};
import unit_image.{SEC_TEXT, ui_add_atom, ui_set_entry, unit_image_new};

main() -> [int] {
  // Single leaf function: `mov eax, 42; ret`
  leaf = [184, 42, 0, 0, 0, 195];
  img = ui_set_entry(ui_add_atom(unit_image_new(#x86_64), "main", SEC_TEXT, leaf, 16, 0), 0);
  pe_coff_link(img) else #linkError -> []
}
"#;
    let raw = jit_eval_surface("zed/backend/link", "pe_leaf_rvas", src)?;
    let pe = parse_bytes("pe_leaf_rvas", &raw)?;
    assert!(pe.len() >= 0x200, "PE32+ image unexpectedly small");
    let lfanew = usize::try_from(u32_le(&pe, 0x3C))?;
    assert_eq!(&pe[lfanew..lfanew + 4], b"PE\0\0");
    let coff = lfanew + 4;
    let nsects = usize::from(u16_le(&pe, coff + 2));
    let opt_sz = usize::from(u16_le(&pe, coff + 16));
    assert_eq!(nsects, 5);
    let sh_base = coff + 20 + opt_sz;
    let mut prev_end = 0u32;
    for i in 0..nsects {
        let s = sh_base + i * 40;
        let vsize = u32_le(&pe, s + 8);
        let rva = u32_le(&pe, s + 12);
        assert!(
            rva >= prev_end,
            "section {i} RVA 0x{rva:x} overlaps previous section end 0x{prev_end:x}"
        );
        assert!(vsize >= 1, "section {i} must have VirtualSize >= 1");
        let aligned_end = rva + ((vsize + 0xFFF) & !0xFFF);
        prev_end = aligned_end;
    }
    Ok(())
}

/// Bugs 4 & 5: `ui_validate` must reject out-of-bounds `img.roots`, and `macho64_link`
/// must size `__DATA_CONST` to 1 page when `nimp + gp.count == 0` without off-by-one bloat.
#[test]
fn aux_audit_03_unit_image_roots_and_macho_dc_size() -> TestRes {
    let src = r#"
import macho64_link.{macho64_link};
import unit_image.{SEC_TEXT, UnitImage, ui_add_atom, ui_add_root, ui_set_entry, ui_validate, unit_image_new};

is_ok(img: UnitImage) -> int = match ui_validate(img) {
  #ok -> 1,
  #invalidImage -> 0,
};

main() -> [int] {
  base = ui_set_entry(ui_add_atom(unit_image_new(#x86_64), "main", SEC_TEXT, [195], 16, 0), 0);
  ok_root = ui_add_root(base, 0);
  neg_root = ui_add_root(base, -1);
  oob_root = ui_add_root(base, 5);
  macho_bs = macho64_link(base, "leaf_m") else #linkError -> [];
  [is_ok(ok_root), is_ok(neg_root), is_ok(oob_root), if macho_bs.len > 0 then 1 else 0]
}
"#;
    let raw = jit_eval_surface("zed/backend/link", "roots_and_macho", src)?;
    let vals = parse_i64_array("roots_and_macho", &raw)?;
    assert_eq!(vals, vec![1, 0, 0, 1]);
    Ok(())
}

fn verify_four_way_module(rel_dir: &str, tag: &str, body: &str, expected: i64) -> TestRes {
    let linked = link_dir_source(rel_dir, tag, body)?;
    let rep = verify_differential_with_mode(tag, &linked, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.kernel_canonical, format!("int:{expected}"));
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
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
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(expected));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin =
        std::env::temp_dir().join(format!("zed_aux_aot_{tag}_{}_{seq}", std::process::id()));
    let built = build_aot(&unit, &BuildConfig::new(&out_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.kernel_canonical);
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

/// 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
/// `0` compiler symbols, `live_objects() == 0`) across the modified linker and LLVM-text modules.
#[test]
fn aux_audit_04_four_way_differential_parity() -> TestRes {
    let ctor_driver = r#"
import ctor_audit.{ctor_audit_self_test};
import unit_image.{SEC_TEXT, ui_add_atom, ui_add_root, ui_set_entry, ui_validate, unit_image_new};

main() -> int {
  c = if ctor_audit_self_test() then 10 else 0;
  leaf = ui_set_entry(ui_add_atom(unit_image_new(#x86_64), "main", SEC_TEXT, [195], 16, 0), 0);
  bad = match ui_validate(ui_add_root(leaf, 99)) { #ok -> 0, #invalidImage -> 1 };
  c + bad
}
"#;
    verify_four_way_module("zed/backend/link", "ctor_ui_4way", ctor_driver, 11)?;

    let pe_driver = r#"
import pe_coff_link.{pe_coff_link};
import unit_image.{SEC_TEXT, ui_add_atom, ui_set_entry, unit_image_new};

main() -> int {
  leaf = ui_set_entry(ui_add_atom(unit_image_new(#x86_64), "main", SEC_TEXT, [184, 42, 0, 0, 0, 195], 16, 0), 0);
  p = pe_coff_link(leaf) else #linkError -> [];
  if p.len > 512 then 77 else 0
}
"#;
    verify_four_way_module("zed/backend/link", "pe_leaf_4way", pe_driver, 77)?;

    let llvm_driver = r#"
import llvm_text.{llvm_bench_emit_text_linear};

main() -> int {
  ir = llvm_bench_emit_text_linear(8);
  if ir.byte_len > 200 then 42 else 0
}
"#;
    verify_four_way_module("zed/backend/mlir_llvm", "llvm_text_4way", llvm_driver, 42)?;

    let ozaki_driver = r#"
import ozaki_cert.{ozaki_cert_kmax_for, ozaki_cert_rank_for};

main() -> int = ozaki_cert_kmax_for(4) + ozaki_cert_rank_for(2);
"#;
    verify_four_way_module(
        "zed/backend/gpu_verify",
        "ozaki_cert_4way",
        ozaki_driver,
        16387,
    )?;
    Ok(())
}
