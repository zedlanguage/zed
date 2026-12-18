//! DWARF Version 5 debug information emission (`.debug_info`, `.debug_abbrev`,
//! `.debug_line`, `.debug_str`, `.debug_line_str`) and programmatic ELF/DWARF5
//! line-table inspection (`R1-08b` `dwarf5`).

#![forbid(unsafe_code)]

pub(crate) mod frame;

use cranelift_codegen::isa::unwind::systemv::UnwindInfo as SysVUnwindInfo;
use cranelift_module::FuncId as ClifFuncId;
use cranelift_object::ObjectProduct;
use gimli::write::{
    Address, AttributeValue, CommonInformationEntry, DwarfUnit, EndianVec, FileId as DwarfFileId,
    FrameTable, LineProgram, LineString, Range, RangeList, Sections, Writer,
};
use gimli::{Encoding, Format, LineEncoding, LittleEndian, SectionId as GimliSection};
use object::SectionKind;
use object::write::{Relocation, RelocationEncoding, RelocationFlags, RelocationKind, SymbolId};
use zed_hash::FastHashMap;
use zed_span::{FileId, SourceMap, Span};

pub use crate::dwarf5_read::inspect_dwarf5_lines;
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
pub(crate) enum DwarfRelocTarget {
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
                let Ok(offset) = u64::try_from(self.len()) else {
                    return Err(gimli::write::Error::OffsetOutOfBounds);
                };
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
        let offset =
            u64::try_from(self.len()).map_err(|_| gimli::write::Error::OffsetOutOfBounds)?;
        let addend = i64::try_from(val).map_err(|_| gimli::write::Error::OffsetOutOfBounds)?;
        self.relocs.push(DwarfReloc {
            offset,
            target: DwarfRelocTarget::Section(section),
            size,
            addend,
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
        let off = u64::try_from(offset).map_err(|_| gimli::write::Error::OffsetOutOfBounds)?;
        let addend = i64::try_from(val).map_err(|_| gimli::write::Error::OffsetOutOfBounds)?;
        self.relocs.push(DwarfReloc {
            offset: off,
            target: DwarfRelocTarget::Section(section),
            size,
            addend,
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
    emit_dwarf5_sections_with_cfi(
        product,
        funcs,
        sources,
        comp_dir,
        module_name,
        None,
        &FastHashMap::default(),
    )
}

/// Emits DWARF5 debug sections plus optional `.debug_frame` Call Frame
/// Information from `cie` and per-function System V unwind records.
pub fn emit_dwarf5_sections_with_cfi(
    product: &mut ObjectProduct,
    funcs: &[FuncDebugInfo],
    sources: Option<&SourceMap>,
    comp_dir: &str,
    module_name: &str,
    cie: Option<CommonInformationEntry>,
    unwinds: &FastHashMap<ClifFuncId, SysVUnwindInfo>,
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
        register_dwarf_files(&mut dwarf, encoding, sources, &dir_clean, &file_clean);

    let mut sym_table: Vec<SymbolId> = Vec::with_capacity(funcs.len());
    let mut frame_entries: Vec<(ClifFuncId, usize)> = Vec::with_capacity(funcs.len());
    let mut cu_ranges: Vec<Range> = Vec::with_capacity(funcs.len());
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
        frame_entries.push((fdbg.clif_id, sym_idx));
        cu_ranges.push(Range::StartLength {
            begin: Address::Symbol {
                symbol: sym_idx,
                addend: 0,
            },
            length: u64::from(fdbg.code_size),
        });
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

    if !cu_ranges.is_empty() {
        let range_list_id = dwarf.unit.ranges.add(RangeList(cu_ranges));
        let root_entry = dwarf.unit.get_mut(root);
        root_entry.set(
            gimli::DW_AT_low_pc,
            AttributeValue::Address(Address::Constant(0)),
        );
        root_entry.set(
            gimli::DW_AT_ranges,
            AttributeValue::RangeListRef(range_list_id),
        );
    }

    let frames = frame::build_frame_table(cie, &frame_entries, unwinds);
    write_sections_to_object(product, &mut dwarf, frames.as_ref(), &sym_table)?;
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
    dir_clean: &str,
    file_clean: &str,
) -> (FastHashMap<FileId, DwarfFileId>, DwarfFileId) {
    let mut file_map: FastHashMap<FileId, DwarfFileId> = FastHashMap::default();
    // DWARF5 §6.2.2 initializes the line-program `file` register to `1` on
    // sequence start/end; adding a secondary relative directory entry ensures
    // single-file units populate file table Entry 1 alongside Entry 0 so GNU
    // binutils `addr2line`, `llvm-symbolizer`, and `eu-addr2line` all resolve
    // cleanly without `bad file number` errors.
    let entry_dir_bytes: &[u8] = if dir_clean == "." { b"./" } else { b"." };
    let entry_dir = dwarf.unit.line_program.add_directory(LineString::new(
        entry_dir_bytes,
        encoding,
        &mut dwarf.line_strings,
    ));
    if let Some(sm) = sources {
        for sf in sm.files() {
            let clean = sanitize_dwarf_str(sf.name(), "<zed>");
            let ls = LineString::new(clean.as_bytes(), encoding, &mut dwarf.line_strings);
            let dfid = dwarf.unit.line_program.add_file(ls, entry_dir, None);
            file_map.insert(sf.id(), dfid);
        }
    }
    let fallback_dfid = dwarf.unit.line_program.add_file(
        LineString::new(file_clean.as_bytes(), encoding, &mut dwarf.line_strings),
        entry_dir,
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
    let fname_clean = sanitize_dwarf_str(&fdbg.name, "<zed_fn>");
    let fname_id = dwarf.strings.add(fname_clean.as_bytes());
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
    sub.set(
        gimli::DW_AT_frame_base,
        AttributeValue::Exprloc(frame::frame_base_cfa_expr()),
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
        if off < fdbg.code_size
            && let Some((dfid, line, col)) = resolve_span(sp, sources, file_map)
        {
            rows.push((off, dfid, line, col));
        }
    }
    rows.sort_by_key(|r| r.0);
    if rows.first().is_none_or(|r| r.0 > 0) {
        let entry = resolve_span(fdbg.span, sources, file_map)
            .or_else(|| rows.first().map(|r| (r.1, r.2, r.3)))
            .unwrap_or((fallback_dfid, 1, 1));
        rows.insert(0, (0, entry.0, entry.1, entry.2));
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
    frames: Option<&FrameTable>,
    sym_table: &[SymbolId],
) -> Result<(), CodegenError> {
    let mut sections = Sections::new(ElfDwarfWriter::new());
    dwarf.write(&mut sections).map_err(dwarf_err)?;
    if let Some(ft) = frames {
        ft.write_debug_frame(&mut sections.debug_frame)
            .map_err(dwarf_err)?;
    }

    let mut sec_syms: FastHashMap<GimliSection, SymbolId> = FastHashMap::default();
    let mut pending: Vec<(object::write::SectionId, Vec<DwarfReloc>)> = Vec::new();

    sections.for_each_mut(|sec_id, writer| -> Result<(), CodegenError> {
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
        pending.push((elf_sec, std::mem::take(&mut writer.relocs)));
        Ok(())
    })?;

    for (elf_sec, relocs) in pending {
        for r in relocs {
            let symbol = resolve_reloc_symbol(r.target, sym_table, &sec_syms)?;
            let Some(bit_size) = r.size.checked_mul(8) else {
                return Err(CodegenError::Dwarf(format!(
                    "invalid DWARF relocation width {}",
                    r.size
                )));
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
                            size: bit_size,
                        },
                    },
                )
                .map_err(dwarf_err)?;
        }
    }
    Ok(())
}

pub(crate) fn resolve_reloc_symbol(
    target: DwarfRelocTarget,
    sym_table: &[SymbolId],
    sec_syms: &FastHashMap<GimliSection, SymbolId>,
) -> Result<SymbolId, CodegenError> {
    match target {
        DwarfRelocTarget::Sym(idx) => sym_table
            .get(idx)
            .copied()
            .ok_or_else(|| CodegenError::Dwarf(format!("missing DWARF symbol index {idx}"))),
        DwarfRelocTarget::Section(sec) => sec_syms.get(&sec).copied().ok_or_else(|| {
            CodegenError::Dwarf(format!("missing target DWARF section {}", sec.name()))
        }),
    }
}
