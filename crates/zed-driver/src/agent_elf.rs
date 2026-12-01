//! Safe, zero-dependency ELF64 little-endian section and symbol-table reader
//! backing `zedc size` (`#![forbid(unsafe_code)]`).

use crate::DriverError;

const ELF_MAGIC: &[u8; 4] = b"\x7fELF";
const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const SHT_SYMTAB: u32 = 2;
const SHT_DYNSYM: u32 = 11;
const SHT_NOBITS: u32 = 8;
const SHF_EXECINSTR: u64 = 0x4;
const SHF_ALLOC: u64 = 0x2;
const SHF_WRITE: u64 = 0x1;

/// Single defined symbol extracted from an ELF64 `.symtab` or `.dynsym` table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElfSymEntry {
    /// Raw symbol name.
    pub name: String,
    /// Symbol size in bytes (`st_size`).
    pub size: u64,
    /// ELF symbol type nibble (`STT_FUNC == 2`, `STT_OBJECT == 1`, etc.).
    pub sym_type: u8,
    /// Owning section name, if available.
    pub section: String,
}

/// Section-level and symbol-level summary extracted from an ELF64 image.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ElfInspect {
    /// Total file size in bytes.
    pub total_bytes: u64,
    /// Bytes across executable `.text*` sections.
    pub text_bytes: u64,
    /// Bytes across read-only alloc sections (`.rodata*`).
    pub rodata_bytes: u64,
    /// Bytes across writable alloc data sections (`.data*`, `.got*`).
    pub data_bytes: u64,
    /// Bytes across DWARF `.debug_*` sections.
    pub debug_bytes: u64,
    /// Defined non-empty symbols with exact byte sizes.
    pub defined: Vec<ElfSymEntry>,
    /// Undefined imported symbol names (`SHN_UNDEF`).
    pub undefined: Vec<String>,
}

struct SectionHdr {
    name_off: u32,
    sh_type: u32,
    flags: u64,
    offset: usize,
    size: u64,
    link: u32,
    entsize: usize,
}

/// Returns `true` when `bytes` begins with the 4-byte ELF magic header.
#[must_use]
pub fn is_elf_magic(bytes: &[u8]) -> bool {
    bytes.len() >= 4 && &bytes[..4] == ELF_MAGIC
}

/// Parses an ELF64 little-endian relocatable object or executable cleanly without `unsafe`.
pub fn inspect_elf64(bytes: &[u8]) -> Result<ElfInspect, DriverError> {
    let Some(hdr) = bytes.get(..64) else {
        return Err(DriverError::Runtime(
            "input is not a valid ELF file".to_owned(),
        ));
    };
    if !is_elf_magic(hdr) {
        return Err(DriverError::Runtime(
            "input is not a valid ELF file".to_owned(),
        ));
    }
    if hdr[4] != ELFCLASS64 || hdr[5] != ELFDATA2LSB {
        return Err(DriverError::Runtime(
            "only little-endian ELF64 images are supported".to_owned(),
        ));
    }
    let shoff = le_u64(hdr, 40) as usize;
    let shentsize = usize::from(le_u16(hdr, 58));
    let shnum = usize::from(le_u16(hdr, 60));
    let shstrndx = usize::from(le_u16(hdr, 62));
    if shentsize < 64 && shnum > 0 {
        return Err(DriverError::Runtime(
            "truncated ELF64 section header entry".to_owned(),
        ));
    }

    let sections = parse_section_headers(bytes, shoff, shentsize, shnum)?;
    let shstr = sections
        .get(shstrndx)
        .and_then(|s| slice_section(bytes, s))
        .unwrap_or(&[]);
    let sec_names: Vec<String> = sections
        .iter()
        .map(|s| read_cstr(shstr, s.name_off as usize).to_owned())
        .collect();

    let mut report = ElfInspect {
        total_bytes: bytes.len() as u64,
        ..ElfInspect::default()
    };

    for (idx, sec) in sections.iter().enumerate() {
        let name = sec_names.get(idx).map_or("", String::as_str);
        if name.starts_with(".debug_") {
            report.debug_bytes = report.debug_bytes.saturating_add(sec.size);
        } else if sec.sh_type != SHT_NOBITS && (sec.flags & SHF_ALLOC) != 0 {
            if (sec.flags & SHF_EXECINSTR) != 0 {
                report.text_bytes = report.text_bytes.saturating_add(sec.size);
            } else if (sec.flags & SHF_WRITE) != 0 {
                report.data_bytes = report.data_bytes.saturating_add(sec.size);
            } else {
                report.rodata_bytes = report.rodata_bytes.saturating_add(sec.size);
            }
        }
        if sec.sh_type == SHT_SYMTAB || sec.sh_type == SHT_DYNSYM {
            parse_symtab(bytes, sec, &sections, &sec_names, &mut report);
        }
    }

    report.undefined.sort();
    report.undefined.dedup();
    report.defined.sort_by(|a, b| {
        b.size
            .cmp(&a.size)
            .then_with(|| a.name.cmp(&b.name))
            .then_with(|| a.section.cmp(&b.section))
    });
    Ok(report)
}

fn parse_section_headers(
    bytes: &[u8],
    shoff: usize,
    shentsize: usize,
    shnum: usize,
) -> Result<Vec<SectionHdr>, DriverError> {
    let mut sections = Vec::with_capacity(shnum);
    for idx in 0..shnum {
        let Some(base) = idx
            .checked_mul(shentsize)
            .and_then(|o| shoff.checked_add(o))
        else {
            return Err(elf_err());
        };
        let Some(sh) = base.checked_add(64).and_then(|end| bytes.get(base..end)) else {
            return Err(elf_err());
        };
        sections.push(SectionHdr {
            name_off: le_u32(sh, 0),
            sh_type: le_u32(sh, 4),
            flags: le_u64(sh, 8),
            offset: le_u64(sh, 24) as usize,
            size: le_u64(sh, 32),
            link: le_u32(sh, 40),
            entsize: le_u64(sh, 56) as usize,
        });
    }
    Ok(sections)
}

fn parse_symtab(
    bytes: &[u8],
    sec: &SectionHdr,
    sections: &[SectionHdr],
    sec_names: &[String],
    out: &mut ElfInspect,
) {
    let Some(table) = slice_section(bytes, sec) else {
        return;
    };
    let strtab = sections
        .get(sec.link as usize)
        .and_then(|s| slice_section(bytes, s))
        .unwrap_or(&[]);
    let stride = sec.entsize.max(24);
    let count = table.len() / stride;
    for i in 0..count {
        let base = i * stride;
        let Some(ent) = table.get(base..base + 24) else {
            break;
        };
        let st_name = le_u32(ent, 0) as usize;
        let st_info = ent[4];
        let st_shndx = le_u16(ent, 6);
        let st_size = le_u64(ent, 16);
        let name = read_cstr(strtab, st_name);
        if name.is_empty() {
            continue;
        }
        if st_shndx == 0 {
            out.undefined.push(name.to_owned());
        } else {
            let section = sec_names
                .get(usize::from(st_shndx))
                .cloned()
                .unwrap_or_default();
            out.defined.push(ElfSymEntry {
                name: name.to_owned(),
                size: st_size,
                sym_type: st_info & 0x0f,
                section,
            });
        }
    }
}

fn slice_section<'a>(bytes: &'a [u8], sec: &SectionHdr) -> Option<&'a [u8]> {
    let len = usize::try_from(sec.size).ok()?;
    let end = sec.offset.checked_add(len)?;
    bytes.get(sec.offset..end)
}

fn read_cstr(strtab: &[u8], offset: usize) -> &str {
    let Some(tail) = strtab.get(offset..) else {
        return "";
    };
    let len = tail.iter().position(|&b| b == 0).unwrap_or(tail.len());
    std::str::from_utf8(&tail[..len]).unwrap_or("")
}

fn le_u16(slice: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([slice[off], slice[off + 1]])
}

fn le_u32(slice: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([slice[off], slice[off + 1], slice[off + 2], slice[off + 3]])
}

fn le_u64(slice: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        slice[off],
        slice[off + 1],
        slice[off + 2],
        slice[off + 3],
        slice[off + 4],
        slice[off + 5],
        slice[off + 6],
        slice[off + 7],
    ])
}

fn elf_err() -> DriverError {
    DriverError::Runtime("malformed or truncated ELF64 image".to_owned())
}
