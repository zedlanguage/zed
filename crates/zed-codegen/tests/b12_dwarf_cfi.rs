//! Regression tests verifying DWARF5 Call Frame Information (`.debug_frame`)
//! and `DW_AT_frame_base = DW_OP_call_frame_cfa` emission in AOT ELF objects.

#![forbid(unsafe_code)]

use std::error::Error;

use gimli::{
    AttributeValue, BaseAddresses, CieOrFde, DebugFrame, DwarfSections, EndianSlice, LittleEndian,
    Operation, SectionId as GimliSection, UnwindSection,
};
use object::{
    Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationTarget, SectionIndex, SectionKind,
    SymbolKind,
};
use zed_codegen::{AotConfig, AtomTable, OptLevel, emit_module_object};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_span::SourceMap;

type TestRes = Result<(), Box<dyn Error>>;

fn build_text_bases(file: &object::File<'_>) -> FastHashMap<SectionIndex, u64> {
    let mut bases = FastHashMap::default();
    let mut next_base: u64 = 0x1000;
    for sec in file.sections() {
        if sec.kind() == SectionKind::Text {
            bases.insert(sec.index(), next_base);
            next_base = (next_base + sec.size().max(1) + 15) & !15;
        }
    }
    bases
}

fn apply_relocs(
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

fn verify_debug_frame_section(
    file: &object::File<'_>,
    is_reloc: bool,
    text_bases: &FastHashMap<object::SectionIndex, u64>,
    expected_funcs: usize,
) -> TestRes {
    let df_sec = file
        .section_by_name(".debug_frame")
        .ok_or("missing .debug_frame section in DWARF5 AOT object")?;
    let mut df_bytes = df_sec.uncompressed_data()?.into_owned();
    assert!(!df_bytes.is_empty(), ".debug_frame must be non-empty");
    if is_reloc {
        apply_relocs(file, &df_sec, text_bases, &mut df_bytes);
    }
    let mut debug_frame = DebugFrame::new(&df_bytes, LittleEndian);
    debug_frame.set_address_size(8);
    let bases = BaseAddresses::default();
    let mut entries = debug_frame.entries(&bases);
    let (mut cie_count, mut fde_count) = (0usize, 0usize);
    while let Some(entry) = entries.next()? {
        match entry {
            CieOrFde::Cie(_) => cie_count += 1,
            CieOrFde::Fde(partial) => {
                let fde = partial.parse(|_, b, off| debug_frame.cie_from_offset(b, off))?;
                assert!(fde.len() > 0, "FDE must span non-zero machine code length");
                fde_count += 1;
            }
        }
    }
    assert_eq!(cie_count, 1, "expected exactly 1 System V CIE");
    assert_eq!(
        fde_count, expected_funcs,
        "FDE count must match DWARF subprogram count"
    );
    Ok(())
}

fn verify_subprogram_frame_bases(
    file: &object::File<'_>,
    is_reloc: bool,
    text_bases: &FastHashMap<object::SectionIndex, u64>,
    expected_funcs: usize,
) -> TestRes {
    let load_sec = |id: GimliSection| -> Result<Vec<u8>, Box<dyn Error>> {
        let Some(sec) = file.section_by_name(id.name()) else {
            return Ok(Vec::new());
        };
        let mut data = sec.uncompressed_data()?.into_owned();
        if is_reloc {
            apply_relocs(file, &sec, text_bases, &mut data);
        }
        Ok(data)
    };
    let dwarf_secs = DwarfSections::load(load_sec)?;
    let dwarf = dwarf_secs.borrow(|s| EndianSlice::new(s, LittleEndian));
    let mut units = dwarf.units();
    let mut subprogram_count = 0usize;
    while let Some(header) = units.next()? {
        let unit = dwarf.unit(header)?;
        let mut entries = unit.entries();
        while let Some(die) = entries.next_dfs()? {
            if die.tag() != gimli::DW_TAG_subprogram {
                continue;
            }
            subprogram_count += 1;
            let attr = die
                .attr(gimli::DW_AT_frame_base)
                .ok_or("DW_TAG_subprogram missing DW_AT_frame_base")?;
            let AttributeValue::Exprloc(expr) = attr.value() else {
                return Err(format!("expected Exprloc, got {:?}", attr.value()).into());
            };
            let mut ops = expr.operations(unit.encoding());
            let mut decoded = Vec::new();
            while let Some(op) = ops.next()? {
                decoded.push(op);
            }
            assert_eq!(decoded, vec![Operation::CallFrameCFA]);
        }
    }
    assert_eq!(subprogram_count, expected_funcs);
    Ok(())
}

#[test]
fn aot_dwarf_emits_debug_frame_and_cfa_frame_base_for_every_subprogram() -> TestRes {
    let src = "helper(x: int) -> int = x * 3 + 1;\nfact(n: int) -> int = if n <= 1 { 1 } else { n * fact(n - 1) };\nmain() -> int = helper(fact(5));\n";
    let mut sources = SourceMap::new();
    let fid = sources.add_file("cfi_sample.zed".to_owned(), src.to_owned())?;
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
    assert!(p.errors.is_empty() && !r.has_errors() && !t.has_errors());
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;

    let obj = emit_module_object(
        &elab.module,
        &elab.rc_plan,
        Some(&sources),
        Some(&interner),
        &AotConfig {
            opt_level: OptLevel::Speed,
            atoms,
            emit_dwarf: true,
            emit_main: true,
            comp_dir: ".".to_owned(),
            module_name: "cfi_sample".to_owned(),
            ..AotConfig::default()
        },
    )?;
    assert!(obj.debug_summary.functions >= 4);

    let file = object::File::parse(&*obj.bytes)?;
    let is_reloc = file.kind() == ObjectKind::Relocatable;
    let text_bases = if is_reloc {
        build_text_bases(&file)
    } else {
        FastHashMap::default()
    };
    verify_debug_frame_section(&file, is_reloc, &text_bases, obj.debug_summary.functions)?;
    verify_subprogram_frame_bases(&file, is_reloc, &text_bases, obj.debug_summary.functions)?;

    let no_dbg = emit_module_object(
        &elab.module,
        &elab.rc_plan,
        Some(&sources),
        Some(&interner),
        &AotConfig {
            opt_level: OptLevel::Fast,
            atoms,
            emit_dwarf: false,
            emit_main: true,
            ..AotConfig::default()
        },
    )?;
    let no_dbg_file = object::File::parse(&*no_dbg.bytes)?;
    assert!(no_dbg_file.section_by_name(".debug_frame").is_none());
    Ok(())
}
