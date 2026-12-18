//! Standalone AOT ELF64 section/symbol footprint analyzer and linker GC hardening (`§9.5`).
//!
//! Provides zero-unsafe auditing of ELF64 section sizes (`.text`, `.rodata`, `.data`,
//! `.eh_frame`, `.strtab`, `.symtab`, `.debug_*`), unused runtime symbol detection,
//! tier-based stripped-binary size budgets, and deterministic linker GC flag verification.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use object::{Object as _, ObjectSection as _, ObjectSymbol as _, SectionKind};

use crate::obj_emit::COMPILER_SYMBOL_DENYLIST;
use crate::{CodegenError, backend_err};

mod linker_flags;
pub use linker_flags::{
    LinkerFlagAudit, LinkerGcProfile, audit_linker_flags, optimize_linker_flags,
};

#[cfg(test)]
mod tests;

/// Substrings identifying unexpected panic/unwind/backtrace bloat symbols in slim ELFs.
pub const BLOAT_SYMBOL_PATTERNS: &[&str] = &[
    "rust_begin_unwind",
    "12backtrace_rs",
    "9addr2line",
    "5gimli4read",
    "14rustc_demangle",
    "11miniz_oxide",
];

/// Binary footprint tier with strict stripped-ELF size and unwind metadata budgets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryTier {
    /// Tier-0 static-syscall Linux ELF64 (`< 4 KB`, zero `PT_INTERP` / `PT_DYNAMIC`).
    Tier0StaticSyscall,
    /// Stripped pure-scalar hello-world AOT executable (`< 256 KB`).
    ScalarHelloWorld,
    /// Stripped pure-arithmetic loop AOT executable (`< 256 KB`).
    ArithmeticLoop,
    /// Stripped collection/allocation AOT executable (`< 512 KB`).
    CollectionProgram,
    /// General standalone stripped AOT executable (`< 1 MB`).
    StandaloneDefault,
}

/// Enforced footprint and hygiene budget for [`TinyElfReport`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TinyElfBudget {
    /// Maximum allowed total ELF file size in bytes (strictly `< max_total_bytes`).
    pub max_total_bytes: u64,
    /// Maximum allowed unwind metadata bytes (`.eh_frame` + `.eh_frame_hdr` + `.gcc_except_table*`).
    pub max_eh_frame_bytes: u64,
    /// Require `debug_bytes == 0`.
    pub require_zero_debug: bool,
    /// Require zero `DT_RPATH` / `DT_RUNPATH` entries.
    pub require_zero_rpaths: bool,
    /// Require zero [`COMPILER_SYMBOL_DENYLIST`] symbol hits.
    pub require_zero_denylist: bool,
    /// Require zero `PT_INTERP` and zero `PT_DYNAMIC` program headers (pure static ELF).
    pub forbid_dynamic: bool,
    /// Optional cap on detected unused `zed_rt_*` symbols.
    pub max_unused_rt_symbols: Option<usize>,
}

impl TinyElfBudget {
    /// Returns the strict default budget for `tier`.
    #[must_use]
    pub const fn for_tier(tier: BinaryTier) -> Self {
        match tier {
            BinaryTier::Tier0StaticSyscall => Self {
                max_total_bytes: 4_096,
                max_eh_frame_bytes: 0,
                require_zero_debug: true,
                require_zero_rpaths: true,
                require_zero_denylist: true,
                forbid_dynamic: true,
                max_unused_rt_symbols: Some(0),
            },
            BinaryTier::ScalarHelloWorld | BinaryTier::ArithmeticLoop => Self {
                max_total_bytes: 256 * 1024,
                max_eh_frame_bytes: 32 * 1024,
                require_zero_debug: true,
                require_zero_rpaths: true,
                require_zero_denylist: true,
                forbid_dynamic: false,
                max_unused_rt_symbols: None,
            },
            BinaryTier::CollectionProgram => Self {
                max_total_bytes: 512 * 1024,
                max_eh_frame_bytes: 64 * 1024,
                require_zero_debug: true,
                require_zero_rpaths: true,
                require_zero_denylist: true,
                forbid_dynamic: false,
                max_unused_rt_symbols: None,
            },
            BinaryTier::StandaloneDefault => Self {
                max_total_bytes: 1_048_576,
                max_eh_frame_bytes: 128 * 1024,
                require_zero_debug: true,
                require_zero_rpaths: true,
                require_zero_denylist: true,
                forbid_dynamic: false,
                max_unused_rt_symbols: None,
            },
        }
    }

    /// Verifies `report` against every enabled constraint in this budget.
    pub fn check(&self, report: &TinyElfReport) -> Result<(), CodegenError> {
        if report.total_bytes >= self.max_total_bytes {
            return Err(CodegenError::Backend(format!(
                "ELF size {} B >= budget {} B",
                report.total_bytes, self.max_total_bytes
            )));
        }
        if report.sections.eh_frame_bytes > self.max_eh_frame_bytes {
            return Err(CodegenError::Backend(format!(
                "ELF .eh_frame {} B > budget {} B",
                report.sections.eh_frame_bytes, self.max_eh_frame_bytes
            )));
        }
        if self.require_zero_debug && report.sections.debug_bytes != 0 {
            return Err(CodegenError::Backend(format!(
                "ELF contains {} debug bytes (expected 0)",
                report.sections.debug_bytes
            )));
        }
        if self.require_zero_rpaths && !report.rpaths.is_empty() {
            return Err(CodegenError::Backend(format!(
                "ELF leaked DT_RPATH/DT_RUNPATH: {}",
                report.rpaths.join(", ")
            )));
        }
        if self.require_zero_denylist && !report.denylist_hits.is_empty() {
            return Err(CodegenError::Backend(format!(
                "ELF contains disallowed compiler symbols: {}",
                report.denylist_hits.join(", ")
            )));
        }
        if self.forbid_dynamic && (report.has_pt_interp || report.has_pt_dynamic) {
            return Err(CodegenError::Backend(
                "Tier-0 static ELF unexpectedly contains PT_INTERP or PT_DYNAMIC".to_owned(),
            ));
        }
        if let Some(cap) = self.max_unused_rt_symbols
            && report.unused_rt_symbols.len() > cap
        {
            return Err(CodegenError::Backend(format!(
                "ELF contains {} unused runtime symbols (cap {cap}): {}",
                report.unused_rt_symbols.len(),
                report.unused_rt_symbols.join(", ")
            )));
        }
        Ok(())
    }
}

/// Per-section byte breakdown of an ELF64 image.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SectionFootprint {
    /// Bytes in executable code sections (`.text`, `.text.*`).
    pub text_bytes: u64,
    /// Bytes in read-only data sections (`.rodata`, `.rodata.*`).
    pub rodata_bytes: u64,
    /// Bytes in writable data/BSS/relro sections (`.data*`, `.bss`).
    pub data_bytes: u64,
    /// Bytes in unwind metadata (`.eh_frame`, `.eh_frame_hdr`, `.gcc_except_table*`).
    pub eh_frame_bytes: u64,
    /// Bytes in string tables (`.strtab`, `.shstrtab`, `.dynstr`).
    pub strtab_bytes: u64,
    /// Bytes in symbol tables (`.symtab`, `.dynsym`).
    pub symtab_bytes: u64,
    /// Bytes in DWARF debug sections (`.debug_*`, `.zdebug_*`).
    pub debug_bytes: u64,
    /// Bytes in all remaining sections.
    pub other_bytes: u64,
    /// Total number of ELF sections.
    pub section_count: usize,
    /// Top sections sorted deterministically by size descending, then name ascending.
    pub largest_sections: Vec<(String, u64)>,
}

/// Full section, symbol, and hygiene footprint report for a standalone ELF64 binary.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TinyElfReport {
    /// Total ELF binary size in bytes.
    pub total_bytes: u64,
    /// Per-section byte breakdown.
    pub sections: SectionFootprint,
    /// Total static + dynamic symbols present.
    pub symbol_count: usize,
    /// Sorted unique runtime symbols (`zed_rt_*` / `__zed_rt_*`) defined in the binary.
    pub defined_rt_symbols: Vec<String>,
    /// Sorted unique runtime symbols present in the binary but absent from the expected set.
    pub unused_rt_symbols: Vec<String>,
    /// Sorted unique symbols matching [`BLOAT_SYMBOL_PATTERNS`].
    pub bloat_symbol_hits: Vec<String>,
    /// Sorted unique symbols matching [`COMPILER_SYMBOL_DENYLIST`].
    pub denylist_hits: Vec<String>,
    /// `DT_RPATH` / `DT_RUNPATH` entries extracted from the dynamic table.
    pub rpaths: Vec<String>,
    /// Whether the ELF program header table contains `PT_INTERP` (`3`).
    pub has_pt_interp: bool,
    /// Whether the ELF program header table contains `PT_DYNAMIC` (`2`).
    pub has_pt_dynamic: bool,
}

impl TinyElfReport {
    /// Returns `true` when the ELF has zero debug bytes, zero RPATHs, and zero denylist hits.
    #[must_use]
    pub fn is_clean_standalone(&self) -> bool {
        self.sections.debug_bytes == 0 && self.rpaths.is_empty() && self.denylist_hits.is_empty()
    }

    /// Returns total non-code metadata overhead (`.eh_frame` + `.strtab` + `.symtab` + `.debug_*`).
    #[must_use]
    pub const fn metadata_overhead_bytes(&self) -> u64 {
        self.sections
            .eh_frame_bytes
            .saturating_add(self.sections.strtab_bytes)
            .saturating_add(self.sections.symtab_bytes)
            .saturating_add(self.sections.debug_bytes)
    }
}

/// Audits an ELF64 binary with no expected-runtime-symbol allowlist.
pub fn audit_tiny_elf(elf_bytes: &[u8]) -> Result<TinyElfReport, CodegenError> {
    audit_tiny_elf_with_expected(elf_bytes, None)
}

/// Audits an ELF64 binary, optionally flagging defined `zed_rt_*` symbols absent from `expected_rt`.
pub fn audit_tiny_elf_with_expected(
    elf_bytes: &[u8],
    expected_rt: Option<&[&str]>,
) -> Result<TinyElfReport, CodegenError> {
    let file = object::File::parse(elf_bytes).map_err(backend_err)?;
    let total_bytes = u64::try_from(elf_bytes.len()).map_err(backend_err)?;
    let sections = collect_section_footprint(&file);
    let (symbol_count, defined_rt, unused_rt, bloat, denylist) =
        collect_symbol_audit(&file, expected_rt);
    let rpaths = if matches!(file, object::File::Elf64(_) | object::File::Elf32(_)) {
        crate::ffi_call::extract_elf_rpaths(elf_bytes).map_err(backend_err)?
    } else {
        Vec::new()
    };
    let (has_pt_interp, has_pt_dynamic) = scan_elf64_phdr_flags(elf_bytes);
    Ok(TinyElfReport {
        total_bytes,
        sections,
        symbol_count,
        defined_rt_symbols: defined_rt,
        unused_rt_symbols: unused_rt,
        bloat_symbol_hits: bloat,
        denylist_hits: denylist,
        rpaths,
        has_pt_interp,
        has_pt_dynamic,
    })
}

/// Detects defined `zed_rt_*` / `__zed_rt_*` symbols in `elf_bytes` not listed in `expected_rt`.
pub fn detect_unused_runtime_symbols(
    elf_bytes: &[u8],
    expected_rt: &[&str],
) -> Result<Vec<String>, CodegenError> {
    Ok(audit_tiny_elf_with_expected(elf_bytes, Some(expected_rt))?.unused_rt_symbols)
}

/// Audits `elf_bytes` and checks it against `budget`, returning the full [`TinyElfReport`] on pass.
pub fn verify_tiny_elf_budget(
    elf_bytes: &[u8],
    budget: TinyElfBudget,
    expected_rt: Option<&[&str]>,
) -> Result<TinyElfReport, CodegenError> {
    let report = audit_tiny_elf_with_expected(elf_bytes, expected_rt)?;
    budget.check(&report)?;
    Ok(report)
}

fn collect_section_footprint(file: &object::File<'_>) -> SectionFootprint {
    let mut fp = SectionFootprint::default();
    let mut ranked: Vec<(String, u64)> = Vec::new();
    for sec in file.sections() {
        fp.section_count += 1;
        let len = sec.size();
        let name = sec.name().unwrap_or("");
        if !name.is_empty() && len > 0 {
            ranked.push((name.to_owned(), len));
        }
        classify_section(&mut fp, name, sec.kind(), len);
    }
    ranked.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    ranked.truncate(8);
    fp.largest_sections = ranked;
    fp
}

fn classify_section(fp: &mut SectionFootprint, name: &str, kind: SectionKind, len: u64) {
    if name.starts_with(".debug_") || name.starts_with(".zdebug_") {
        fp.debug_bytes = fp.debug_bytes.saturating_add(len);
    } else if name == ".eh_frame"
        || name == ".eh_frame_hdr"
        || name.starts_with(".gcc_except_table")
    {
        fp.eh_frame_bytes = fp.eh_frame_bytes.saturating_add(len);
    } else if matches!(name, ".strtab" | ".shstrtab" | ".dynstr") {
        fp.strtab_bytes = fp.strtab_bytes.saturating_add(len);
    } else if matches!(name, ".symtab" | ".dynsym") {
        fp.symtab_bytes = fp.symtab_bytes.saturating_add(len);
    } else if name == ".text" || name.starts_with(".text.") || kind == SectionKind::Text {
        fp.text_bytes = fp.text_bytes.saturating_add(len);
    } else if name == ".rodata"
        || name.starts_with(".rodata.")
        || matches!(
            kind,
            SectionKind::ReadOnlyData
                | SectionKind::ReadOnlyDataWithRel
                | SectionKind::ReadOnlyString
        )
    {
        fp.rodata_bytes = fp.rodata_bytes.saturating_add(len);
    } else if name == ".data"
        || name.starts_with(".data.")
        || name == ".bss"
        || matches!(
            kind,
            SectionKind::Data | SectionKind::UninitializedData | SectionKind::Tls
        )
    {
        fp.data_bytes = fp.data_bytes.saturating_add(len);
    } else {
        fp.other_bytes = fp.other_bytes.saturating_add(len);
    }
}

type SymbolAuditTuple = (usize, Vec<String>, Vec<String>, Vec<String>, Vec<String>);

fn collect_symbol_audit(file: &object::File<'_>, expected_rt: Option<&[&str]>) -> SymbolAuditTuple {
    let mut count = 0usize;
    let mut defined_rt = BTreeSet::new();
    let mut bloat = BTreeSet::new();
    let mut denylist = BTreeSet::new();
    for sym in file.symbols().chain(file.dynamic_symbols()) {
        count += 1;
        let Ok(name) = sym.name() else {
            continue;
        };
        if name.is_empty() {
            continue;
        }
        if is_runtime_symbol(name) && !sym.is_undefined() {
            defined_rt.insert(name.to_owned());
        }
        if BLOAT_SYMBOL_PATTERNS.iter().any(|p| name.contains(p)) {
            bloat.insert(name.to_owned());
        }
        if COMPILER_SYMBOL_DENYLIST.iter().any(|p| name.contains(p)) {
            denylist.insert(name.to_owned());
        }
    }
    let unused_rt = match expected_rt {
        Some(allowed) => defined_rt
            .iter()
            .filter(|s| !allowed.contains(&s.as_str()))
            .cloned()
            .collect(),
        None => Vec::new(),
    };
    (
        count,
        defined_rt.into_iter().collect(),
        unused_rt,
        bloat.into_iter().collect(),
        denylist.into_iter().collect(),
    )
}

fn is_runtime_symbol(name: &str) -> bool {
    name.starts_with("zed_rt_") || name.starts_with("__zed_rt_")
}

fn scan_elf64_phdr_flags(bytes: &[u8]) -> (bool, bool) {
    if bytes.get(0..5) != Some(b"\x7fELF\x02".as_slice()) {
        return (false, false);
    }
    let (Some(phoff_b), Some(phent_b), Some(phnum_b)) = (
        bytes.get(32..40).and_then(|s| <[u8; 8]>::try_from(s).ok()),
        bytes.get(54..56).and_then(|s| <[u8; 2]>::try_from(s).ok()),
        bytes.get(56..58).and_then(|s| <[u8; 2]>::try_from(s).ok()),
    ) else {
        return (false, false);
    };
    let phoff = usize::try_from(u64::from_le_bytes(phoff_b)).unwrap_or(usize::MAX);
    let phentsize = usize::from(u16::from_le_bytes(phent_b));
    let phnum = usize::from(u16::from_le_bytes(phnum_b));
    if phentsize < 4 {
        return (false, false);
    }
    let (mut has_interp, mut has_dynamic) = (false, false);
    for i in 0..phnum {
        let Some(off) = i.checked_mul(phentsize).and_then(|d| phoff.checked_add(d)) else {
            break;
        };
        let Some(pt_b) = bytes
            .get(off..off + 4)
            .and_then(|s| <[u8; 4]>::try_from(s).ok())
        else {
            break;
        };
        match u32::from_le_bytes(pt_b) {
            2 => has_dynamic = true,
            3 => has_interp = true,
            _ => {}
        }
    }
    (has_interp, has_dynamic)
}
