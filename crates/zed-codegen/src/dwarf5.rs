//! DWARF Version 5 debug information emission (`.debug_info`, `.debug_abbrev`,
//! `.debug_line`, `.debug_str`, `.debug_line_str`) and programmatic ELF/DWARF5
//! line-table inspection (`R1-08b` `dwarf5`).

use std::borrow::Cow;

use cranelift_object::ObjectProduct;
use gimli::write::{
    Address, AttributeValue, DwarfUnit, EndianVec, FileId as DwarfFileId, LineProgram, LineString,
    Sections, Writer,
};
use gimli::{Encoding, Format, LineEncoding, LittleEndian, SectionId as GimliSection};
use object::write::{Relocation, RelocationEncoding, RelocationFlags, RelocationKind, SymbolId};
use object::{
    Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationTarget, SectionKind, SymbolKind,
};
use zed_hash::FastHashMap;
use zed_span::{FileId, SourceMap, Span};

use crate::ssa_lower::FuncDebugInfo;
use crate::{CodegenError, dwarf_err};

/// Summary counts of emitted DWARF5 debug entries for one AOT object.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DwarfSummary {
    /// Number of `DW_TAG_subprogram` entries written.
    pub functions: usize,
    /// Number of `.debug_line` rows generated.
    pub line_rows: usize,
    /// Number of source files registered in the DWARF5 file table.
    pub files: usize,
}

/// One decoded DWARF5 `.debug_line` mapping from machine PC to source location.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecodedLineEntry {
    /// Source file path from the DWARF5 `.debug_line` file table.
    pub file: String,
    /// One-based source line number.
    pub line: u32,
    /// One-based source column number (`0` when unspecified).
    pub column: u32,
    /// Relocated machine-code address (or function-relative offset in `.o`).
    pub address: u64,
}

#[derive(Clone, Copy, Debug)]
enum DwarfRelocTarget {
    Sym(usize),
    Section(GimliSection),
}

#[derive(Clone, Copy, Debug)]
struct DwarfReloc {
    offset: u64,
    target: DwarfRelocTarget,
    size: u8,
    addend: i64,
}

#[derive(Clone, Debug)]
pub(crate) struct ElfDwarfWriter {
    buf: EndianVec<LittleEndian>,
    relocs: Vec<DwarfReloc>,
}

impl ElfDwarfWriter {
    pub(crate) fn new() -> Self {
        Self {
            buf: EndianVec::new(LittleEndian),
            relocs: Vec::new(),
        }
    }
}

impl Writer for ElfDwarfWriter {
    type Endian = LittleEndian;

    fn endian(&self) -> Self::Endian {
        LittleEndian
    }

    fn len(&self) -> usize {
        self.buf.len()
    }

    fn write(&mut self, bytes: &[u8]) -> gimli::write::Result<()> {
        self.buf.write(bytes)
    }

    fn write_at(&mut self, offset: usize, bytes: &[u8]) -> gimli::write::Result<()> {
        self.buf.write_at(offset, bytes)
    }

    fn write_address(&mut self, address: Address, size: u8) -> gimli::write::Result<()> {
        match address {
            Address::Constant(val) => self.write_udata(val, size),
            Address::Symbol { symbol, addend } => {
                let offset = self.len() as u64;
                self.relocs.push(DwarfReloc {
                    offset,
                    target: DwarfRelocTarget::Sym(symbol),
                    size,
                    addend,
                });
                self.write_udata(0, size)
            }
        }
    }

    fn write_offset(
        &mut self,
        val: usize,
        section: GimliSection,
        size: u8,
    ) -> gimli::write::Result<()> {
        let offset = self.len() as u64;
        self.relocs.push(DwarfReloc {
            offset,
            target: DwarfRelocTarget::Section(section),
            size,
            addend: val as i64,
        });
        self.write_udata(0, size)
    }

    fn write_offset_at(
        &mut self,
        offset: usize,
        val: usize,
        section: GimliSection,
        size: u8,
    ) -> gimli::write::Result<()> {
        self.relocs.push(DwarfReloc {
            offset: offset as u64,
            target: DwarfRelocTarget::Section(section),
            size,
            addend: val as i64,
        });
        self.write_udata_at(offset, 0, size)
    }
}

fn sanitize_dwarf_str(s: &str, fallback: &str) -> String {
    let cleaned: String = s.chars().filter(|&c| c != '\0').collect();
    if cleaned.is_empty() {
        fallback.to_owned()
    } else {
        cleaned
    }
}

/// Emits DWARF5 `.debug_info`, `.debug_abbrev`, `.debug_line`, `.debug_str`, and
/// `.debug_line_str` sections with ELF relocations into `product`.
pub fn emit_dwarf5_sections(
    product: &mut ObjectProduct,
    funcs: &[FuncDebugInfo],
    sources: Option<&SourceMap>,
    comp_dir: &str,
    module_name: &str,
) -> Result<DwarfSummary, CodegenError> {
    let encoding = Encoding {
        format: Format::Dwarf32,
        version: 5,
        address_size: 8,
    };
    let dir_clean = sanitize_dwarf_str(comp_dir, ".");
    let primary_name = sources
        .and_then(|sm| sm.files().first())
        .map_or(module_name, |f| f.name());
    let file_clean = sanitize_dwarf_str(primary_name, "<zed>");

    let mut dwarf = init_dwarf_unit(encoding, &dir_clean, &file_clean);
    let root = dwarf.unit.root();
    let (file_map, fallback_dfid) =
        register_dwarf_files(&mut dwarf, encoding, sources, &file_clean);

    let mut sym_table: Vec<SymbolId> = Vec::with_capacity(funcs.len());
    let mut summary = DwarfSummary {
        functions: 0,
        line_rows: 0,
        files: file_map.len().max(1),
    };

    for fdbg in funcs {
        if fdbg.code_size == 0 {
            continue;
        }
        let sym_idx = sym_table.len();
        sym_table.push(product.function_symbol(fdbg.clif_id));
        emit_subprogram_and_lines(
            &mut dwarf,
            root,
            fdbg,
            sym_idx,
            sources,
            &file_map,
            fallback_dfid,
            &mut summary,
        );
    }

    write_sections_to_object(product, &mut dwarf, &sym_table)?;
    Ok(summary)
}

fn init_dwarf_unit(encoding: Encoding, dir_clean: &str, file_clean: &str) -> DwarfUnit {
    let mut dwarf = DwarfUnit::new(encoding);
    let dir_ls = LineString::new(dir_clean.as_bytes(), encoding, &mut dwarf.line_strings);
    let file_ls = LineString::new(file_clean.as_bytes(), encoding, &mut dwarf.line_strings);
    dwarf.unit.line_program = LineProgram::new(
        encoding,
        LineEncoding::default(),
        dir_ls,
        None,
        file_ls,
        None,
    );
    let root = dwarf.unit.root();
    let prod_id = dwarf.strings.add("zedc");
    let name_id = dwarf.strings.add(file_clean.as_bytes());
    let dir_id = dwarf.strings.add(dir_clean.as_bytes());
    let root_entry = dwarf.unit.get_mut(root);
    root_entry.set(gimli::DW_AT_producer, AttributeValue::StringRef(prod_id));
    root_entry.set(
        gimli::DW_AT_language,
        AttributeValue::Language(gimli::DW_LANG_Rust),
    );
    root_entry.set(gimli::DW_AT_name, AttributeValue::StringRef(name_id));
    root_entry.set(gimli::DW_AT_comp_dir, AttributeValue::StringRef(dir_id));
    dwarf
}

fn register_dwarf_files(
    dwarf: &mut DwarfUnit,
    encoding: Encoding,
    sources: Option<&SourceMap>,
    file_clean: &str,
) -> (FastHashMap<FileId, DwarfFileId>, DwarfFileId) {
    let mut file_map: FastHashMap<FileId, DwarfFileId> = FastHashMap::default();
    let default_dir = dwarf.unit.line_program.default_directory();
    if let Some(sm) = sources {
        for sf in sm.files() {
            let clean = sanitize_dwarf_str(sf.name(), "<zed>");
            let ls = LineString::new(clean.as_bytes(), encoding, &mut dwarf.line_strings);
            let dfid = dwarf.unit.line_program.add_file(ls, default_dir, None);
            file_map.insert(sf.id(), dfid);
        }
    }
    let fallback_dfid = dwarf.unit.line_program.add_file(
        LineString::new(file_clean.as_bytes(), encoding, &mut dwarf.line_strings),
        default_dir,
        None,
    );
    (file_map, fallback_dfid)
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits one DW_TAG_subprogram DIE and its DWARF5 line-program sequence"
)]
fn emit_subprogram_and_lines(
    dwarf: &mut DwarfUnit,
    root: gimli::write::UnitEntryId,
    fdbg: &FuncDebugInfo,
    sym_idx: usize,
    sources: Option<&SourceMap>,
    file_map: &FastHashMap<FileId, DwarfFileId>,
    fallback_dfid: DwarfFileId,
    summary: &mut DwarfSummary,
) {
    let sub_id = dwarf.unit.add(root, gimli::DW_TAG_subprogram);
    let fname_id = dwarf.strings.add(fdbg.name.as_bytes());
    let sub = dwarf.unit.get_mut(sub_id);
    sub.set(gimli::DW_AT_name, AttributeValue::StringRef(fname_id));
    sub.set(
        gimli::DW_AT_low_pc,
        AttributeValue::Address(Address::Symbol {
            symbol: sym_idx,
            addend: 0,
        }),
    );
    sub.set(
        gimli::DW_AT_high_pc,
        AttributeValue::Udata(u64::from(fdbg.code_size)),
    );
    if let Some((dfid, line, _)) = resolve_span(fdbg.span, sources, file_map) {
        sub.set(
            gimli::DW_AT_decl_file,
            AttributeValue::FileIndex(Some(dfid)),
        );
        sub.set(
            gimli::DW_AT_decl_line,
            AttributeValue::Udata(u64::from(line)),
        );
    }
    summary.functions += 1;

    let mut rows: Vec<(u32, DwarfFileId, u32, u32)> = Vec::new();
    for &(off, sp) in &fdbg.line_locs {
        if let Some((dfid, line, col)) = resolve_span(sp, sources, file_map) {
            rows.push((off, dfid, line, col));
        }
    }
    if rows.is_empty()
        && let Some((dfid, line, col)) = resolve_span(fdbg.span, sources, file_map)
    {
        rows.push((0, dfid, line, col));
    }
    if rows.is_empty() {
        rows.push((0, fallback_dfid, 1, 1));
    }

    let lp = &mut dwarf.unit.line_program;
    lp.begin_sequence(Some(Address::Symbol {
        symbol: sym_idx,
        addend: 0,
    }));
    let mut prev: Option<(DwarfFileId, u32, u32)> = None;
    for (off, dfid, line, col) in rows {
        if prev == Some((dfid, line, col)) {
            continue;
        }
        prev = Some((dfid, line, col));
        let row = lp.row();
        row.address_offset = u64::from(off);
        row.file = dfid;
        row.line = u64::from(line);
        row.column = u64::from(col);
        lp.generate_row();
        summary.line_rows += 1;
    }
    lp.end_sequence(u64::from(fdbg.code_size));
}

fn resolve_span(
    span: Span,
    sources: Option<&SourceMap>,
    file_map: &FastHashMap<FileId, DwarfFileId>,
) -> Option<(DwarfFileId, u32, u32)> {
    let sm = sources?;
    let lc = sm.line_col(span.file, span.start)?;
    let &dfid = file_map.get(&span.file)?;
    Some((dfid, lc.line, lc.col))
}

fn write_sections_to_object(
    product: &mut ObjectProduct,
    dwarf: &mut DwarfUnit,
    sym_table: &[SymbolId],
) -> Result<(), CodegenError> {
    let mut sections = Sections::new(ElfDwarfWriter::new());
    dwarf.write(&mut sections).map_err(dwarf_err)?;

    let mut sec_syms: FastHashMap<GimliSection, SymbolId> = FastHashMap::default();
    let mut pending: Vec<(object::write::SectionId, Vec<DwarfReloc>)> = Vec::new();

    sections.for_each(|sec_id, writer| -> Result<(), CodegenError> {
        let data = writer.buf.slice();
        if data.is_empty() {
            return Ok(());
        }
        let elf_sec = product.object.add_section(
            Vec::new(),
            sec_id.name().as_bytes().to_vec(),
            SectionKind::Debug,
        );
        product.object.append_section_data(elf_sec, data, 1);
        let ssym = product.object.section_symbol(elf_sec);
        sec_syms.insert(sec_id, ssym);
        pending.push((elf_sec, writer.relocs.clone()));
        Ok(())
    })?;

    for (elf_sec, relocs) in pending {
        for r in relocs {
            let symbol = match r.target {
                DwarfRelocTarget::Sym(idx) => sym_table[idx],
                DwarfRelocTarget::Section(target_sec) => {
                    let Some(&ssym) = sec_syms.get(&target_sec) else {
                        continue;
                    };
                    ssym
                }
            };
            product
                .object
                .add_relocation(
                    elf_sec,
                    Relocation {
                        offset: r.offset,
                        symbol,
                        addend: r.addend,
                        flags: RelocationFlags::Generic {
                            kind: RelocationKind::Absolute,
                            encoding: RelocationEncoding::Generic,
                            size: r.size * 8,
                        },
                    },
                )
                .map_err(dwarf_err)?;
        }
    }
    Ok(())
}

/// Parses an ELF relocatable `.o` or linked executable with `gimli::read` and
/// returns every DWARF5 `.debug_line` entry (verifying DWARF version 5).
pub fn inspect_dwarf5_lines(elf_bytes: &[u8]) -> Result<Vec<DecodedLineEntry>, CodegenError> {
    let file = object::File::parse(elf_bytes).map_err(dwarf_err)?;
    let is_reloc = file.kind() == ObjectKind::Relocatable;

    let load_sec = |id: GimliSection| -> Result<Vec<u8>, CodegenError> {
        let Some(sec) = file.section_by_name(id.name()) else {
            return Ok(Vec::new());
        };
        let mut data = sec
            .uncompressed_data()
            .map_or_else(|_| Vec::new(), Cow::into_owned);
        if is_reloc {
            apply_debug_section_relocs(&file, &sec, &mut data);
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
                address: row.address(),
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

fn apply_debug_section_relocs(
    file: &object::File<'_>,
    sec: &object::Section<'_, '_>,
    data: &mut [u8],
) {
    for (off, rel) in sec.relocations() {
        if let RelocationTarget::Symbol(sym_idx) = rel.target()
            && file
                .symbol_by_index(sym_idx)
                .is_ok_and(|s| s.kind() == SymbolKind::Section)
        {
            let off = off as usize;
            let addend = rel.addend() as u32;
            if rel.size() == 32 && off + 4 <= data.len() {
                data[off..off + 4].copy_from_slice(&addend.to_le_bytes());
            }
        }
    }
}
