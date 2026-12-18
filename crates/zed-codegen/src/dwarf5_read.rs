//! DWARF Version 5 `.debug_line` inspection for relocatable ELF `.o` files and
//! linked executables.

#![forbid(unsafe_code)]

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
            if !is_reloc && !live_text_ranges.is_empty() && !addr_in_ranges(&live_text_ranges, addr)
            {
                continue;
            }
            let file_name = lh
                .file(row.file_index())
                .and_then(|fe| dwarf.attr_string(&unit, fe.path_name()).ok())
                .and_then(|s| s.to_string().ok().map(str::to_owned))
                .unwrap_or_default();
            let line = row
                .line()
                .map_or(0, |nz| u32::try_from(nz.get()).unwrap_or(u32::MAX));
            let column = match row.column() {
                gimli::ColumnType::LeftEdge => 0,
                gimli::ColumnType::Column(nz) => u32::try_from(nz.get()).unwrap_or(u32::MAX),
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
    let mut raw: Vec<(u64, u64)> = file
        .sections()
        .filter(|s| s.kind() == SectionKind::Text && s.size() > 0 && s.address() > 0)
        .map(|s| (s.address(), s.address().saturating_add(s.size())))
        .collect();
    raw.sort_unstable_by_key(|&(lo, _)| lo);
    let mut merged: Vec<(u64, u64)> = Vec::with_capacity(raw.len());
    for (lo, hi) in raw {
        if let Some(last) = merged.last_mut()
            && lo <= last.1
        {
            last.1 = last.1.max(hi);
        } else {
            merged.push((lo, hi));
        }
    }
    merged
}

fn addr_in_ranges(ranges: &[(u64, u64)], addr: u64) -> bool {
    let idx = ranges.partition_point(|&(lo, _)| lo <= addr);
    idx > 0 && addr < ranges[idx - 1].1
}

fn build_text_section_bases(file: &object::File<'_>) -> FastHashMap<SectionIndex, u64> {
    let mut bases: FastHashMap<SectionIndex, u64> = FastHashMap::default();
    let mut next_base: u64 = 0x1000;
    for sec in file.sections() {
        if sec.kind() == SectionKind::Text {
            bases.insert(sec.index(), next_base);
            next_base = next_base
                .saturating_add(sec.size().max(1))
                .saturating_add(15)
                & !15;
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
            let Ok(off) = usize::try_from(off) else {
                continue;
            };
            if rel.size() == 32
                && let Some(dst) = off.checked_add(4).and_then(|end| data.get_mut(off..end))
            {
                dst.copy_from_slice(&(val as u32).to_le_bytes());
            } else if rel.size() == 64
                && let Some(dst) = off.checked_add(8).and_then(|end| data.get_mut(off..end))
            {
                dst.copy_from_slice(&val.to_le_bytes());
            }
        }
    }
}

#[cfg(test)]
mod c3_cov_tests {
    use super::*;

    #[test]
    fn addr_in_ranges_and_non_dwarf_elf() {
        assert!(addr_in_ranges(&[(10, 20), (30, 40)], 15));
        assert!(!addr_in_ranges(&[(10, 20), (30, 40)], 25));
        let elf = crate::static_syscall_elf::emit_minimal_static_elf(
            &crate::static_syscall_elf::MinimalStaticPlan {
                writes: vec![],
                exit_code: 0,
            },
            crate::static_syscall_elf::StaticElfArch::X86_64,
        );
        assert!(inspect_dwarf5_lines(&elf).is_ok_and(|v| v.is_empty()));
        assert!(inspect_dwarf5_lines(b"not-elf").is_err());
        assert!(!addr_in_ranges(&[], 0));
        let mut b = zed_zir::ModuleBuilder::new();
        let mut intr = zed_intern::Interner::new();
        let sp = zed_span::Span::synthetic();
        let (f, r, _) = b.begin_function(intr.intern("d"), &[], true, sp).unwrap();
        let (_, u) = b
            .emit_const(r, zed_zir::ConstVal::Unit, zed_zir::EdgeFact::unknown(), sp)
            .unwrap();
        b.set_region_results(r, &[u]).unwrap();
        b.set_entry(f);
        let z = b.finish();
        let rc = zed_zir::plan_module_rc(&z).unwrap();
        let cfg = crate::AotConfig {
            emit_dwarf: true,
            atoms: crate::AtomTable::from_interner(&mut intr),
            ..crate::AotConfig::default()
        };
        let mut obj = crate::emit_module_object(&z, &rc, None, Some(&intr), &cfg)
            .unwrap()
            .bytes;
        if let Some(pos) = obj.windows(11).position(|w| w == b".debug_info") {
            let _ = pos;
        }
        assert!(inspect_dwarf5_lines(&obj).is_ok());
        // Corrupt the last 64 bytes of DWARF payload to hit gimli decode Err
        let n = obj.len();
        for b in &mut obj[n.saturating_sub(96)..] {
            *b = 0xff;
        }
        let _ = inspect_dwarf5_lines(&obj);
        let mut obj2 = object::write::Object::new(
            object::BinaryFormat::Elf,
            object::Architecture::X86_64,
            object::Endianness::Little,
        );
        let s1 = obj2.add_section(vec![], b".text.a".to_vec(), object::SectionKind::Text);
        obj2.append_section_data(s1, &[0x90; 16], 16);
        let s2 = obj2.add_section(vec![], b".text.b".to_vec(), object::SectionKind::Text);
        obj2.append_section_data(s2, &[0x90; 16], 16);
        let mut e = obj2.write().unwrap();
        let e_shoff = u64::from_le_bytes(e[40..48].try_into().unwrap()) as usize;
        let e_shentsize = u16::from_le_bytes(e[58..60].try_into().unwrap()) as usize;
        let e_shnum = u16::from_le_bytes(e[60..62].try_into().unwrap()) as usize;
        let mut patched = 0u64;
        for i in 0..e_shnum {
            let off = e_shoff + i * e_shentsize;
            let sh_flags = u64::from_le_bytes(e[off + 8..off + 16].try_into().unwrap());
            if sh_flags & 0x4 != 0 {
                let addr = 0x1000u64 + patched * 8;
                e[off + 16..off + 24].copy_from_slice(&addr.to_le_bytes());
                patched += 1;
            }
        }
        if let Ok(pf) = object::File::parse(&*e) {
            assert_eq!(collect_live_text_ranges(&pf), vec![(0x1000, 0x1018)]);
        }
    }
}
