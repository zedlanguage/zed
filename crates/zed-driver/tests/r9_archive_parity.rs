//! Four-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`) for
//! archive and compression codecs, cross-checking CRC-32 IEEE/bzip2 digests and
//! proving linking `zed-rt` with `codec_archive` keeps standalone AOT ELFs
//! strictly `< 1 MB`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    check_standalone_elf, emit_module_object, find_disallowed_symbols, link_executable,
};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source, format_word_surface,
    inspect_elf64, verify_differential,
};
use zed_rt::codec_archive::{
    ArchiveEntry, ArchiveLimits, RarMethod, ZipMethod, bzip2_decode, bzip2_encode, crc32_bzip2,
    crc32_ieee, gzip_decode, gzip_encode, rar_decode, rar5_encode, tar_decode_auto, tar_encode,
    xz_decode, xz_encode, zip_decode, zip_encode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_archive_parity_{tag}_{}_{}",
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

#[test]
fn r9_archive_codecs_four_way_parity_and_standalone_elf_under_1mb() -> TestRes {
    // Verify Rust codec_archive digests and container round-trips first.
    let payload = b"123456789";
    let expected_ieee = crc32_ieee(payload);
    let expected_bz2 = crc32_bzip2(payload);
    assert_eq!(expected_ieee, 0xcbf4_3926);
    assert_eq!(expected_bz2, 0xfc89_1918);

    let limits = ArchiveLimits::default();
    assert_eq!(gzip_decode(&gzip_encode(payload), &limits)?, payload);
    assert_eq!(bzip2_decode(&bzip2_encode(payload), &limits)?, payload);
    assert_eq!(xz_decode(&xz_encode(payload), &limits)?, payload);
    let entries = vec![ArchiveEntry::file("v.txt", payload.to_vec())];
    assert_eq!(
        tar_decode_auto(&gzip_encode(&tar_encode(&entries)?), &limits)?,
        entries
    );
    assert_eq!(
        zip_decode(&zip_encode(&entries, ZipMethod::Deflate)?, &limits)?,
        entries
    );
    assert_eq!(
        rar_decode(&rar5_encode(&entries, RarMethod::LzssHuffman)?, &limits)?,
        entries
    );

    // Pure-Zed IEEE CRC-32 & bzip2 CRC-32 parity program compiled through all 4 engines.
    let src = format!(
        r#"
local u32_mask() -> int = 4294967295;

crc32_ieee_zed(bs: [int]) -> int = {{
    local c = loop {{
        initial i = 0;
        initial crc = u32_mask();
        while i < bs.len;
        local b = bs[i] else #outOfBounds -> 0;
        local step = loop {{
            initial bit = 0;
            initial x = bitXor(crc, bitAnd(b, 255));
            while bit < 8;
            x' = if bitAnd(x, 1) != 0 {{ bitXor(shr(x, 1), 3988292384) }} else {{ shr(x, 1) }};
            bit' = bit + 1;
        }}.x;
        crc' = step;
        i' = i + 1;
    }}.crc;
    bitAnd(bitXor(c, u32_mask()), u32_mask())
}};

crc32_bzip2_zed(bs: [int]) -> int = {{
    local c = loop {{
        initial i = 0;
        initial crc = u32_mask();
        while i < bs.len;
        local b = bs[i] else #outOfBounds -> 0;
        local step = loop {{
            initial bit = 0;
            initial x = bitXor(crc, shl(bitAnd(b, 255), 24));
            while bit < 8;
            local hi = bitAnd(x, 2147483648) != 0;
            local s = bitAnd(shl(x, 1), u32_mask());
            x' = if hi {{ bitXor(s, 79764919) }} else {{ s }};
            bit' = bit + 1;
        }}.x;
        crc' = step;
        i' = i + 1;
    }}.crc;
    bitAnd(bitXor(c, u32_mask()), u32_mask())
}};

main() -> int = {{
    local msg = [49, 50, 51, 52, 53, 54, 55, 56, 57];
    if crc32_ieee_zed(msg) == {expected_ieee} && crc32_bzip2_zed(msg) == {expected_bz2} {{ 1 }} else {{ 0 }}
}};
"#
    );

    let unit = compile_source("r9_archive_parity.zed", &src, CompileConfig::default())?;
    assert!(!unit.has_errors() && unit.diagnostics.as_slice().is_empty());
    let rep = verify_differential("r9_archive_parity", &src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, "int:1");
    assert_eq!(rep.jit_pre_pe_canonical, "int:1");
    assert_eq!(rep.jit_post_pe_canonical, "int:1");
    assert_eq!(rep.aot_canonical, "int:1");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let residual = unit.residual().ok_or("missing residual ZIR")?;
    let obj = emit_module_object(
        &residual.residual_module,
        &residual.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());

    let tmp = TempDirGuard::new("elf")?;
    let exe_path = tmp.path().join("r9_archive_parity");
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    let elf_bytes = fs::read(&linked.path)?;
    let summary = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(summary.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(find_disallowed_symbols(&elf_bytes, COMPILER_SYMBOL_DENYLIST)?.is_empty());
    let info = inspect_elf64(&elf_bytes)?;
    for sym_name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(!sym_name.to_ascii_lowercase().contains(bad));
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success());
    assert_eq!(String::from_utf8(out.stdout)?.trim(), "int:1");

    let elab = unit.elaborated().ok_or("missing elaborated unit")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let res = jit.call_entry_owned(&mut ctx)?;
    let surf = {
        let w = res.as_ref(&ctx.heap)?;
        format_word_surface(&ctx, w, &unit.interner)
    };
    ctx.heap.release(res)?;
    assert_eq!(surf, "1");
    assert_eq!(ctx.heap.live_objects(), 0);
    eprintln!(
        "[r9_archive_parity] 4-way + ELF OK: {} B < 1 MB, 0 compiler syms, live=0",
        summary.total_bytes
    );
    Ok(())
}
