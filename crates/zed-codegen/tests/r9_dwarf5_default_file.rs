//! Regression test for the DWARF 5 default line-table file register.
//!
//! The DWARF 5 line-number state machine starts every sequence with
//! `file = 1` (DWARF 5 section 6.2.2). A unit with one source file must
//! therefore still carry file-table entry 1: GNU `addr2line` from binutils
//! 2.47 and earlier resolves that entry at the start of each sequence and
//! otherwise prints `DWARF error: mangled line number section (bad file
//! number)` once per sequence.

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, LinkConfig, OptLevel, emit_module_object,
    inspect_dwarf5_lines, link_executable,
};
use zed_intern::Interner;
use zed_rt::PortCaps;
use zed_span::SourceMap;

type TestRes = Result<(), Box<dyn Error>>;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!("zed-dwarf5-{tag}-{}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Links an unstripped executable from a one-file program whose `helper` is
/// on source line 2, with the given `DW_AT_comp_dir`.
fn link_single_source_exe(dir: &Path, comp_dir: &str) -> Result<PathBuf, Box<dyn Error>> {
    let src = "\nhelper(x: int) -> int = x * 3 + 1;\n\nmain() -> int = helper(10);\n";
    let mut sources = SourceMap::new();
    let fid = sources.add_file("prog.zed".to_owned(), src.to_owned())?;
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
    assert!(p.errors.is_empty() && !r.has_errors() && !t.has_errors());
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let cfg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
        emit_dwarf: true,
        emit_main: true,
        stack_limit: 1024,
        port_caps: PortCaps::default(),
        main_limits: zed_rt::MainLimits::unbounded(),
        output_mode: AotOutputMode::PrintResult,
        comp_dir: comp_dir.to_owned(),
        module_name: "prog".to_owned(),
        target: zed_codegen::strategy::TargetSpec::default(),
    };
    let obj = emit_module_object(
        &elab.module,
        &elab.rc_plan,
        Some(&sources),
        Some(&interner),
        &cfg,
    )?;
    assert_eq!(obj.debug_summary.files, 1);
    let mut link_cfg = LinkConfig::new(dir.join("prog_debug"));
    link_cfg.strip = false;
    Ok(link_executable(&obj, &link_cfg)?.path)
}

/// File-name tables (index order) of every DWARF 5 unit in a linked ELF.
fn dwarf5_file_tables(elf: &[u8]) -> Result<Vec<Vec<String>>, Box<dyn Error>> {
    use object::{Object, ObjectSection};
    let file = object::File::parse(elf)?;
    let load = |id: gimli::SectionId| -> Result<Vec<u8>, gimli::Error> {
        Ok(file
            .section_by_name(id.name())
            .and_then(|s| s.uncompressed_data().ok())
            .map(std::borrow::Cow::into_owned)
            .unwrap_or_default())
    };
    let sections = gimli::DwarfSections::load(load)?;
    let dwarf = sections.borrow(|s| gimli::EndianSlice::new(s, gimli::LittleEndian));
    let mut tables = Vec::new();
    let mut units = dwarf.units();
    while let Some(header) = units.next()? {
        if header.version() != 5 {
            continue;
        }
        let unit = dwarf.unit(header)?;
        let Some(lp) = unit.line_program.as_ref() else {
            continue;
        };
        let mut names = Vec::new();
        for fe in lp.header().file_names() {
            let name = dwarf.attr_string(&unit, fe.path_name())?;
            names.push(name.to_string()?.to_owned());
        }
        tables.push(names);
    }
    Ok(tables)
}

fn check_default_file_entry(tag: &str, comp_dir: &str) -> TestRes {
    let tmp = TempDirGuard::new(tag)?;
    let exe = link_single_source_exe(&tmp.0, comp_dir)?;
    let bytes = fs::read(&exe)?;

    let tables = dwarf5_file_tables(&bytes)?;
    let zed_table = tables
        .iter()
        .find(|names| names.first().is_some_and(|n| n == "prog.zed"))
        .ok_or_else(|| format!("no DWARF 5 unit for prog.zed: {tables:?}"))?;
    assert_eq!(
        zed_table.get(1).map(String::as_str),
        Some("prog.zed"),
        "comp_dir `{comp_dir}`: file-table entry 1 (the line program's initial `file` register) \
         must name the primary source file: {zed_table:?}"
    );

    let rows = inspect_dwarf5_lines(&bytes)?;
    let helper = rows
        .iter()
        .find(|e| e.file == "prog.zed" && e.line == 2)
        .ok_or_else(|| format!("missing helper line 2: {rows:?}"))?;
    let out = Command::new("addr2line")
        .arg("-e")
        .arg(&exe)
        .arg(format!("{:#x}", helper.address))
        .output()?;
    let stdout = String::from_utf8(out.stdout)?;
    let stderr = String::from_utf8(out.stderr)?;
    assert!(out.status.success(), "addr2line failed: {stderr}");
    assert!(
        !stderr.contains("DWARF error"),
        "comp_dir `{comp_dir}`: addr2line reported a DWARF error:\n{stderr}"
    );
    assert!(
        stdout.trim_end().ends_with("prog.zed:2"),
        "comp_dir `{comp_dir}`: addr2line did not resolve helper to prog.zed:2: {stdout}"
    );
    Ok(())
}

#[test]
fn single_source_unit_has_file_entry_one_with_relative_comp_dir() -> TestRes {
    check_default_file_entry("rel", ".")
}

#[test]
fn single_source_unit_has_file_entry_one_with_absolute_comp_dir() -> TestRes {
    check_default_file_entry("abs", "/zed/src")
}
