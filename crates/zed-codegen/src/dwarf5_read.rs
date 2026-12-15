//! DWARF Version 5 `.debug_line` inspection for relocatable ELF `.o` files and
//! linked executables.

use gimli::{LittleEndian, SectionId as GimliSection};
use object::{
    Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationTarget, SectionIndex, SectionKind,
    SymbolKind,
};
use zed_hash::FastHashMap;

use crate::dwarf5::DecodedLineEntry;
use crate::{CodegenError, dwarf_err};

/// Parses an ELF relocatable `.o` or linked executable with `gimli::read` and
/// returns every DWARF5 `.debug_line` entry (verifying DWARF version 5).
pub fn inspect_dwarf5_lines(elf_bytes: &[u8]) -> Result<Vec<DecodedLineEntry>, CodegenError> {
    let file = object::File::parse(elf_bytes).map_err(dwarf_err)?;
    let is_reloc = file.kind() == ObjectKind::Relocatable;
    let (text_bases, live_text_ranges) = if is_reloc {
        (build_text_section_bases(&file), Vec::new())
    } else {
        (FastHashMap::default(), collect_live_text_ranges(&file))
    };

    let load_sec = |id: GimliSection| -> Result<Vec<u8>, CodegenError> {
        let Some(sec) = file.section_by_name(id.name()) else {
            return Ok(Vec::new());
        };
        let mut data = sec
            .uncompressed_data()
            .map(std::borrow::Cow::into_owned)
            .unwrap_or_default();
        if is_reloc {
            apply_debug_section_relocs(&file, &sec, &text_bases, &mut data);
        }
        Ok(data)
    };

    let dwarf_sections = gimli::DwarfSections::load(load_sec)?;
    let dwarf = dwarf_sections.borrow(|s| gimli::EndianSlice::new(s, LittleEndian));
    let mut entries = Vec::new();
    let mut v5_units = 0usize;
    let mut first_non_v5: Option<u16> = None;
    let mut units = dwarf.units();
    while let Some(header) = units.next().map_err(dwarf_err)? {
        if header.version() != 5 {
            first_non_v5 = first_non_v5.or_else(|| Some(header.version()));
            continue;
        }
        v5_units += 1;
        let unit = dwarf.unit(header).map_err(dwarf_err)?;
        let Some(ref lp) = unit.line_program else {
            continue;
        };
        let mut rows = lp.clone().rows();
        while let Some((lh, row)) = rows.next_row().map_err(dwarf_err)? {
            if row.end_sequence() {
                continue;
            }
            let addr = row.address();
            if !is_reloc
                && !live_text_ranges.is_empty()
                && !live_text_ranges
                    .iter()
                    .any(|&(lo, hi)| addr >= lo && addr < hi)
            {
                continue;
            }
            let file_name = lh
                .file(row.file_index())
                .and_then(|fe| dwarf.attr_string(&unit, fe.path_name()).ok())
                .and_then(|s| s.to_string().ok().map(str::to_owned))
                .unwrap_or_default();
            let line = row.line().map_or(0, |nz| nz.get() as u32);
            let column = match row.column() {
                gimli::ColumnType::LeftEdge => 0,
                gimli::ColumnType::Column(nz) => nz.get() as u32,
            };
            entries.push(DecodedLineEntry {
                file: file_name,
                line,
                column,
                address: addr,
            });
        }
    }
    if v5_units == 0
        && let Some(ver) = first_non_v5
    {
        return Err(CodegenError::Dwarf(format!(
            "expected DWARF version 5, found {ver}"
        )));
    }
    Ok(entries)
}

fn collect_live_text_ranges(file: &object::File<'_>) -> Vec<(u64, u64)> {
    file.sections()
        .filter(|s| s.kind() == SectionKind::Text && s.size() > 0 && s.address() > 0)
        .map(|s| (s.address(), s.address().saturating_add(s.size())))
        .collect()
}

fn build_text_section_bases(file: &object::File<'_>) -> FastHashMap<SectionIndex, u64> {
    let mut bases: FastHashMap<SectionIndex, u64> = FastHashMap::default();
    let mut next_base: u64 = 0x1000;
    for sec in file.sections() {
        if sec.kind() == SectionKind::Text {
            bases.insert(sec.index(), next_base);
            next_base = (next_base + sec.size().max(1) + 15) & !15;
        }
    }
    bases
}

fn apply_debug_section_relocs(
    file: &object::File<'_>,
    sec: &object::Section<'_, '_>,
    text_bases: &FastHashMap<SectionIndex, u64>,
    data: &mut [u8],
) {
    for (off, rel) in sec.relocations() {
        if let RelocationTarget::Symbol(sym_idx) = rel.target()
            && let Ok(sym) = file.symbol_by_index(sym_idx)
        {
            let base = sym
                .section_index()
                .and_then(|si| text_bases.get(&si).copied())
                .unwrap_or(0);
            let val = match sym.kind() {
                SymbolKind::Section => base.wrapping_add_signed(rel.addend()),
                SymbolKind::Text => base
                    .wrapping_add(sym.address())
                    .wrapping_add_signed(rel.addend()),
                _ => continue,
            };
            let off = off as usize;
            if rel.size() == 32 && off + 4 <= data.len() {
                data[off..off + 4].copy_from_slice(&(val as u32).to_le_bytes());
            } else if rel.size() == 64 && off + 8 <= data.len() {
                data[off..off + 8].copy_from_slice(&val.to_le_bytes());
            }
        }
    }
}
