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
use formats::{is_pe_or_coff, scan_macho64, scan_pe_coff};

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
        let is_meta = raw_name == "/"
            || raw_name == "//"
            || raw_name == "/SYM64/"
            || raw_name.starts_with("__.SYMDEF");
        if !is_meta && !payload.is_empty() {
            let member = raw_name.trim_end_matches('/').to_owned();
            let _ = scan_single_binary(payload, Some(&member), out)?;
            members += 1;
        }
        off = data_end + (size & 1);
    }
    Ok(members)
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
    if is_pe_or_coff(bytes) {
        scan_pe_coff(bytes, member, out)?;
        return Ok(BinaryFormat::PeCoff);
    }
    Err(FfiCallError::StaticCtorAuditError(
        "unrecognized or unsupported native binary format".to_owned(),
    ))
}

pub(super) fn r_u16(bytes: &[u8], off: usize, le: bool) -> Result<u16, FfiCallError> {
    let s = bytes
        .get(off..off + 2)
        .ok_or_else(|| FfiCallError::StaticCtorAuditError("truncated u16 field".to_owned()))?;
    Ok(if le {
        u16::from_le_bytes([s[0], s[1]])
    } else {
        u16::from_be_bytes([s[0], s[1]])
    })
}

pub(super) fn r_u32(bytes: &[u8], off: usize, le: bool) -> Result<u32, FfiCallError> {
    let s = bytes
        .get(off..off + 4)
        .ok_or_else(|| FfiCallError::StaticCtorAuditError("truncated u32 field".to_owned()))?;
    Ok(if le {
        u32::from_le_bytes([s[0], s[1], s[2], s[3]])
    } else {
        u32::from_be_bytes([s[0], s[1], s[2], s[3]])
    })
}

pub(super) fn r_u64(bytes: &[u8], off: usize, le: bool) -> Result<u64, FfiCallError> {
    let s = bytes
        .get(off..off + 8)
        .ok_or_else(|| FfiCallError::StaticCtorAuditError("truncated u64 field".to_owned()))?;
    let arr = [s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]];
    Ok(if le {
        u64::from_le_bytes(arr)
    } else {
        u64::from_be_bytes(arr)
    })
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
    let e_phoff = r_u64(bytes, 32, le)? as usize;
    let e_shoff = r_u64(bytes, 40, le)? as usize;
    let e_phentsize = r_u16(bytes, 54, le)? as usize;
    let e_phnum = r_u16(bytes, 56, le)? as usize;
    let e_shentsize = r_u16(bytes, 58, le)? as usize;
    let e_shnum = r_u16(bytes, 60, le)? as usize;
    let e_shstrndx = r_u16(bytes, 62, le)? as usize;
    let mut scanned_dyn = false;
    if e_shoff != 0 && e_shnum > 0 {
        if e_shentsize < 64 {
            return Err(FfiCallError::StaticCtorAuditError(
                "invalid ELF64 section header size".to_owned(),
            ));
        }
        let shstrtab = elf64_shstrtab(bytes, e_shoff, e_shentsize, e_shnum, e_shstrndx, le)?;
        for idx in 0..e_shnum {
            let sh = e_shoff + idx * e_shentsize;
            let sh_name = r_u32(bytes, sh, le)? as usize;
            let sh_type = r_u32(bytes, sh + 4, le)?;
            let sh_offset = r_u64(bytes, sh + 24, le)? as usize;
            let sh_size = r_u64(bytes, sh + 32, le)?;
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
                scan_elf64_dynamic(bytes, sh_offset, sh_size as usize, le, member, out)?;
                scanned_dyn = true;
            }
        }
    }
    if !scanned_dyn && e_phoff != 0 && e_phnum > 0 && e_phentsize >= 56 {
        for idx in 0..e_phnum {
            let ph = e_phoff + idx * e_phentsize;
            if r_u32(bytes, ph, le)? == 2 {
                let p_off = r_u64(bytes, ph + 8, le)? as usize;
                let p_filesz = r_u64(bytes, ph + 32, le)? as usize;
                scan_elf64_dynamic(bytes, p_off, p_filesz, le, member, out)?;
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
    if shstrndx >= shnum {
        return Ok(&[]);
    }
    let sh = shoff + shstrndx * shentsize;
    let off = r_u64(bytes, sh + 24, le)? as usize;
    let size = r_u64(bytes, sh + 32, le)? as usize;
    let end = off.checked_add(size).ok_or_else(|| {
        FfiCallError::StaticCtorAuditError("ELF64 shstrtab range overflow".to_owned())
    })?;
    bytes
        .get(off..end)
        .ok_or_else(|| FfiCallError::StaticCtorAuditError("truncated ELF64 shstrtab".to_owned()))
}

fn scan_elf64_dynamic(
    bytes: &[u8],
    off: usize,
    size: usize,
    le: bool,
    member: Option<&str>,
    out: &mut Vec<CtorFinding>,
) -> Result<(), FfiCallError> {
    let end = off.checked_add(size).ok_or_else(|| {
        FfiCallError::StaticCtorAuditError("ELF64 dynamic range overflow".to_owned())
    })?;
    let dyn_bytes = bytes
        .get(off..end)
        .ok_or_else(|| FfiCallError::StaticCtorAuditError("truncated ELF64 dynamic".to_owned()))?;
    let mut cur = 0usize;
    while cur + 16 <= dyn_bytes.len() {
        let tag = r_u64(dyn_bytes, cur, le)?;
        let val = r_u64(dyn_bytes, cur + 8, le)?;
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
