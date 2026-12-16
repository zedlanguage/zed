//! Fail-closed binary-level static constructor/destructor auditor for imported
//! `@foreign` native libraries (ELF64, Mach-O 64, PE/COFF, and Unix `ar` archives).
//!
//! Blocks load-time capability escapes in `.init_array`, `.preinit_array`, `.ctors`,
//! `.fini_array`, `.dtors`, `DT_INIT*`, Mach-O `__mod_init_func`/`__mod_term_func`/
//! `LC_ROUTINES_64`, and PE/COFF `.CRT$XC*`/`.CRT$XI*`/TLS callback directories
//! unless explicitly isolated (`isolate: true`) or waived in `zed.manifest`.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use crate::ffi_call::FfiCallError;

#[path = "ctor_audit_formats.rs"]
mod formats;
use formats::{is_macho_fat, is_pe_or_coff, scan_macho_fat, scan_macho64, scan_pe_coff};

/// Detected binary container format of an audited native library.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryFormat {
    /// 64-bit ELF object, shared library, or executable.
    Elf64,
    /// 64-bit Mach-O object, dylib, or executable.
    MachO64,
    /// Windows PE32/PE32+ image or COFF object file.
    PeCoff,
    /// Unix `!<arch>\n` static library archive.
    UnixArchive,
}

/// Specific category of static constructor/destructor hook found in a native binary.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CtorHookKind {
    /// ELF static constructor/destructor section (`.init_array`, `.preinit_array`, `.ctors`, `.fini_array`, `.dtors`).
    ElfSection,
    /// ELF `PT_DYNAMIC` / `SHT_DYNAMIC` entry (`DT_INIT`, `DT_FINI`, `DT_INIT_ARRAY`, `DT_FINI_ARRAY`, `DT_PREINIT_ARRAY`).
    ElfDynamicTag,
    /// Mach-O 64 `__mod_init_func` / `__mod_term_func` section or init/term section type.
    MachOSection,
    /// Mach-O 64 `LC_ROUTINES_64` load command with non-zero initializer address.
    MachORoutines,
    /// PE/COFF `.CRT$XC*`, `.CRT$XI*`, `.ctors`, `.dtors`, or `.tls` section.
    PeCoffSection,
    /// PE32/PE32+ `IMAGE_DIRECTORY_ENTRY_TLS` non-empty callback directory.
    PeTlsDirectory,
}

/// One detected static constructor/destructor finding inside a native library.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CtorFinding {
    /// Optional archive member name when found inside a `.a` archive.
    pub member: Option<String>,
    /// Hook classification.
    pub kind: CtorHookKind,
    /// Section, dynamic tag, load command, or directory identifier.
    pub detail: String,
    /// Non-zero byte size or value witnessing the hook.
    pub size_or_value: u64,
}

/// Policy controlling whether static constructors/destructors are rejected or waived.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CtorAuditPolicy {
    /// `true` when the `@foreign` binding runs inside an out-of-process sandbox (`isolate: true`).
    pub isolated: bool,
    /// Explicitly waived library names declared in `zed.manifest`.
    pub waived_libs: BTreeSet<String>,
}

impl CtorAuditPolicy {
    /// Strict fail-closed policy rejecting any non-empty static constructor/destructor hook.
    #[must_use]
    pub fn strict() -> Self {
        Self::default()
    }

    /// Out-of-process isolated policy (`isolate: true`), permitting waived static hooks.
    #[must_use]
    pub fn isolated() -> Self {
        Self {
            isolated: true,
            waived_libs: BTreeSet::new(),
        }
    }

    /// Returns `true` when `lib_name` is permitted to carry static constructors/destructors.
    #[must_use]
    pub fn allows_library(&self, lib_name: &str) -> bool {
        self.isolated || self.waived_libs.contains(lib_name)
    }
}

/// Structured result returned by [`audit_ffi_library_bytes`] and [`audit_ffi_library_path`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CtorAuditReport {
    /// Audited library name or path label.
    pub library: String,
    /// Top-level container format detected.
    pub format: BinaryFormat,
    /// Number of object/image members inspected (`1` for non-archives).
    pub members_audited: usize,
    /// All static constructor/destructor hooks found (empty for clean binaries).
    pub findings: Vec<CtorFinding>,
    /// `true` when non-empty findings were explicitly permitted via `isolate: true` or manifest waiver.
    pub waived: bool,
}

/// Audits a native library on disk under `policy`, failing closed on any disallowed
/// static constructor/destructor hook or malformed binary.
pub fn audit_ffi_library_path(
    path: &Path,
    policy: &CtorAuditPolicy,
) -> Result<CtorAuditReport, FfiCallError> {
    let lib_name = path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or_default();
    let bytes = fs::read(path).map_err(|e| {
        FfiCallError::StaticCtorAuditError(format!(
            "failed reading native library `{}`: {e}",
            path.display()
        ))
    })?;
    audit_ffi_library_bytes(lib_name, &bytes, policy)
}

/// Audits raw native library bytes (`ELF64`, `Mach-O 64`, `PE/COFF`, or Unix `ar` archive)
/// under `policy`, failing closed on any disallowed static constructor/destructor hook.
pub fn audit_ffi_library_bytes(
    lib_name: &str,
    bytes: &[u8],
    policy: &CtorAuditPolicy,
) -> Result<CtorAuditReport, FfiCallError> {
    let mut findings = Vec::new();
    let (format, members_audited) = if bytes.starts_with(b"!<arch>\n") {
        let count = scan_unix_archive(bytes, &mut findings)?;
        (BinaryFormat::UnixArchive, count)
    } else {
        let fmt = scan_single_binary(bytes, None, &mut findings)?;
        (fmt, 1)
    };
    let waived = !findings.is_empty() && policy.allows_library(lib_name);
    if !findings.is_empty() && !waived {
        let summary = findings
            .iter()
            .map(format_finding)
            .collect::<Vec<_>>()
            .join("; ");
        return Err(FfiCallError::StaticCtorViolation {
            library: lib_name.to_owned(),
            findings: summary,
        });
    }
    Ok(CtorAuditReport {
        library: lib_name.to_owned(),
        format,
        members_audited,
        findings,
        waived,
    })
}

fn format_finding(f: &CtorFinding) -> String {
    match &f.member {
        Some(m) => format!("{m}:{} ({})", f.detail, f.size_or_value),
        None => format!("{} ({})", f.detail, f.size_or_value),
    }
}

fn scan_unix_archive(bytes: &[u8], out: &mut Vec<CtorFinding>) -> Result<usize, FfiCallError> {
    let mut off = 8usize;
    let mut members = 0usize;
    while off < bytes.len() {
        let hdr = bytes.get(off..off + 60).ok_or_else(|| {
            FfiCallError::StaticCtorAuditError("truncated ar member header".to_owned())
        })?;
        if hdr[58] != 0x60 || hdr[59] != 0x0A {
            return Err(FfiCallError::StaticCtorAuditError(
                "invalid ar member magic".to_owned(),
            ));
        }
        let raw_name = std::str::from_utf8(&hdr[0..16])
            .map_err(|_| FfiCallError::StaticCtorAuditError("non-UTF8 ar member name".to_owned()))?
            .trim();
        let size_str = std::str::from_utf8(&hdr[48..58])
            .map_err(|_| FfiCallError::StaticCtorAuditError("non-UTF8 ar member size".to_owned()))?
            .trim();
        let size = size_str.parse::<usize>().map_err(|_| {
            FfiCallError::StaticCtorAuditError(format!("invalid ar member size `{size_str}`"))
        })?;
        let data_start = off + 60;
        let data_end = data_start.checked_add(size).ok_or_else(|| {
            FfiCallError::StaticCtorAuditError("ar member size overflow".to_owned())
        })?;
        let payload = bytes.get(data_start..data_end).ok_or_else(|| {
            FfiCallError::StaticCtorAuditError("truncated ar member payload".to_owned())
        })?;
        let (member_name, member_bytes) = decode_ar_member(raw_name, payload)?;
        let is_meta =
            matches!(member_name, "/" | "//" | "/SYM64/") || member_name.starts_with("__.SYMDEF");
        if !is_meta && !member_bytes.is_empty() {
            let member = member_name.trim_end_matches('/').to_owned();
            let _ = scan_single_binary(member_bytes, Some(&member), out)?;
            members += 1;
        }
        off = data_end.saturating_add(size & 1);
    }
    Ok(members)
}

fn decode_ar_member<'a>(
    raw_name: &'a str,
    payload: &'a [u8],
) -> Result<(&'a str, &'a [u8]), FfiCallError> {
    if let Some(len_str) = raw_name.strip_prefix("#1/") {
        let name_len = len_str.trim().parse::<usize>().map_err(|_| {
            FfiCallError::StaticCtorAuditError(format!("invalid BSD ar name length `{raw_name}`"))
        })?;
        let name_bytes = slice_at(payload, 0, name_len, "truncated BSD ar extended name")?;
        let name = read_cstr(name_bytes, 0);
        return Ok((name, &payload[name_len..]));
    }
    Ok((raw_name, payload))
}

pub(super) fn checked_table_off(
    base: usize,
    idx: usize,
    stride: usize,
    msg: &str,
) -> Result<usize, FfiCallError> {
    idx.checked_mul(stride)
        .and_then(|delta| base.checked_add(delta))
        .ok_or_else(|| FfiCallError::StaticCtorAuditError(msg.to_owned()))
}

fn scan_single_binary(
    bytes: &[u8],
    member: Option<&str>,
    out: &mut Vec<CtorFinding>,
) -> Result<BinaryFormat, FfiCallError> {
    if bytes.starts_with(b"\x7fELF") {
        scan_elf64(bytes, member, out)?;
        return Ok(BinaryFormat::Elf64);
    }
    if bytes.len() >= 4
        && (bytes[0..4] == [0xCF, 0xFA, 0xED, 0xFE] || bytes[0..4] == [0xFE, 0xED, 0xFA, 0xCF])
    {
        scan_macho64(bytes, member, out)?;
        return Ok(BinaryFormat::MachO64);
    }
    if is_macho_fat(bytes) {
        scan_macho_fat(bytes, member, out)?;
        return Ok(BinaryFormat::MachO64);
    }
    if is_pe_or_coff(bytes) {
        scan_pe_coff(bytes, member, out)?;
        return Ok(BinaryFormat::PeCoff);
    }
    Err(FfiCallError::StaticCtorAuditError(
        "unrecognized or unsupported native binary format".to_owned(),
    ))
}

pub(super) fn slice_at<'a>(
    bytes: &'a [u8],
    off: usize,
    len: usize,
    msg: &str,
) -> Result<&'a [u8], FfiCallError> {
    let end = off
        .checked_add(len)
        .ok_or_else(|| FfiCallError::StaticCtorAuditError(msg.to_owned()))?;
    bytes
        .get(off..end)
        .ok_or_else(|| FfiCallError::StaticCtorAuditError(msg.to_owned()))
}

pub(super) fn u16_at(s: &[u8], off: usize, le: bool) -> u16 {
    let a = [s[off], s[off + 1]];
    if le {
        u16::from_le_bytes(a)
    } else {
        u16::from_be_bytes(a)
    }
}

pub(super) fn u32_at(s: &[u8], off: usize, le: bool) -> u32 {
    let a = [s[off], s[off + 1], s[off + 2], s[off + 3]];
    if le {
        u32::from_le_bytes(a)
    } else {
        u32::from_be_bytes(a)
    }
}

pub(super) fn u64_at(s: &[u8], off: usize, le: bool) -> u64 {
    let a = [
        s[off],
        s[off + 1],
        s[off + 2],
        s[off + 3],
        s[off + 4],
        s[off + 5],
        s[off + 6],
        s[off + 7],
    ];
    if le {
        u64::from_le_bytes(a)
    } else {
        u64::from_be_bytes(a)
    }
}

pub(super) fn read_cstr(table: &[u8], off: usize) -> &str {
    let Some(slice) = table.get(off..) else {
        return "";
    };
    let end = slice.iter().position(|&b| b == 0).unwrap_or(slice.len());
    std::str::from_utf8(&slice[..end]).unwrap_or("")
}

fn is_elf_ctor_section_name(name: &str) -> bool {
    const PREFIXES: &[&str] = &[
        ".init_array",
        ".preinit_array",
        ".ctors",
        ".fini_array",
        ".dtors",
    ];
    PREFIXES
        .iter()
        .any(|p| name == *p || name.starts_with(&format!("{p}.")))
}

fn scan_elf64(
    bytes: &[u8],
    member: Option<&str>,
    out: &mut Vec<CtorFinding>,
) -> Result<(), FfiCallError> {
    if bytes.len() < 64 || bytes[4] != 2 {
        return Err(FfiCallError::StaticCtorAuditError(
            "expected valid ELF64 header".to_owned(),
        ));
    }
    let le = match bytes[5] {
        1 => true,
        2 => false,
        _ => {
            return Err(FfiCallError::StaticCtorAuditError(
                "invalid ELF64 endianness".to_owned(),
            ));
        }
    };
    let e_phoff = u64_at(bytes, 32, le) as usize;
    let e_shoff = u64_at(bytes, 40, le) as usize;
    let e_phentsize = u16_at(bytes, 54, le) as usize;
    let e_phnum = u16_at(bytes, 56, le) as usize;
    let e_shentsize = u16_at(bytes, 58, le) as usize;
    let e_shnum = u16_at(bytes, 60, le) as usize;
    let e_shstrndx = u16_at(bytes, 62, le) as usize;
    let mut scanned_dyn: Vec<(usize, usize)> = Vec::new();
    if e_shoff != 0 && e_shnum > 0 {
        if e_shentsize < 64 {
            return Err(FfiCallError::StaticCtorAuditError(
                "invalid ELF64 section header size".to_owned(),
            ));
        }
        let shstrtab = elf64_shstrtab(bytes, e_shoff, e_shentsize, e_shnum, e_shstrndx, le)?;
        for idx in 0..e_shnum {
            let sh = slice_at(
                bytes,
                checked_table_off(e_shoff, idx, e_shentsize, "ELF64 shdr offset overflow")?,
                64,
                "truncated ELF64 shdr",
            )?;
            let sh_name = u32_at(sh, 0, le) as usize;
            let sh_type = u32_at(sh, 4, le);
            let sh_offset = u64_at(sh, 24, le) as usize;
            let sh_size = u64_at(sh, 32, le);
            let name = read_cstr(shstrtab, sh_name);
            let is_ctor_type = matches!(sh_type, 14..=16);
            if sh_size > 0 && (is_ctor_type || is_elf_ctor_section_name(name)) {
                out.push(CtorFinding {
                    member: member.map(str::to_owned),
                    kind: CtorHookKind::ElfSection,
                    detail: if name.is_empty() {
                        format!("SHT({sh_type})")
                    } else {
                        name.to_owned()
                    },
                    size_or_value: sh_size,
                });
            }
            if sh_type == 6 && sh_size > 0 {
                let sz = sh_size as usize;
                scan_elf64_dynamic(bytes, sh_offset, sz, le, member, out)?;
                scanned_dyn.push((sh_offset, sz));
            }
        }
    }
    if e_phoff != 0 && e_phnum > 0 && e_phentsize >= 56 {
        for idx in 0..e_phnum {
            let ph = slice_at(
                bytes,
                checked_table_off(e_phoff, idx, e_phentsize, "ELF64 phdr offset overflow")?,
                56,
                "truncated ELF64 phdr",
            )?;
            if u32_at(ph, 0, le) == 2 {
                let p_off = u64_at(ph, 8, le) as usize;
                let p_filesz = u64_at(ph, 32, le) as usize;
                if !scanned_dyn.contains(&(p_off, p_filesz)) {
                    scan_elf64_dynamic(bytes, p_off, p_filesz, le, member, out)?;
                }
            }
        }
    }
    Ok(())
}

fn elf64_shstrtab(
    bytes: &[u8],
    shoff: usize,
    shentsize: usize,
    shnum: usize,
    shstrndx: usize,
    le: bool,
) -> Result<&[u8], FfiCallError> {
    const SHN_UNDEF: usize = 0;
    const SHN_XINDEX: usize = 0xFFFF;
    let resolved = if shstrndx == SHN_XINDEX {
        let sh0 = slice_at(bytes, shoff, 64, "truncated ELF64 shdr[0]")?;
        u32_at(sh0, 40, le) as usize
    } else {
        shstrndx
    };
    if resolved == SHN_UNDEF || resolved >= shnum {
        return Ok(&[]);
    }
    let sh = slice_at(
        bytes,
        checked_table_off(shoff, resolved, shentsize, "ELF64 shstrtab offset overflow")?,
        64,
        "truncated ELF64 shstrtab shdr",
    )?;
    let off = u64_at(sh, 24, le) as usize;
    let size = u64_at(sh, 32, le) as usize;
    slice_at(bytes, off, size, "truncated ELF64 shstrtab")
}

fn scan_elf64_dynamic(
    bytes: &[u8],
    off: usize,
    size: usize,
    le: bool,
    member: Option<&str>,
    out: &mut Vec<CtorFinding>,
) -> Result<(), FfiCallError> {
    let dyn_bytes = slice_at(bytes, off, size, "truncated ELF64 dynamic")?;
    let mut cur = 0usize;
    while cur + 16 <= dyn_bytes.len() {
        let tag = u64_at(dyn_bytes, cur, le);
        let val = u64_at(dyn_bytes, cur + 8, le);
        if tag == 0 {
            break;
        }
        let label = match tag {
            12 => Some("DT_INIT"),
            13 => Some("DT_FINI"),
            25 => Some("DT_INIT_ARRAY"),
            26 => Some("DT_FINI_ARRAY"),
            32 => Some("DT_PREINIT_ARRAY"),
            _ => None,
        };
        if let Some(name) = label
            && val != 0
        {
            out.push(CtorFinding {
                member: member.map(str::to_owned),
                kind: CtorHookKind::ElfDynamicTag,
                detail: name.to_owned(),
                size_or_value: val,
            });
        }
        cur += 16;
    }
    Ok(())
}

#[cfg(test)]
#[path = "ctor_audit_tests.rs"]
mod tests;
