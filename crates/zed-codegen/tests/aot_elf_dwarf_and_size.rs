//! Standalone ELF binary size (`< 1 MB`), zero-compiler-symbol audit, DWARF5
//! verification (`gimli::read` + `readelf`), and `R1-08b` error/edge-case tests.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use gimli::{Encoding, Format, LineEncoding};
use zed_codegen::{
    AotConfig, AotObject, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, CodegenError,
    LinkConfig, LinkerKind, OptLevel, RuntimeArchiveConfig, check_standalone_elf,
    emit_module_object, encode_port_caps, ensure_runtime_archive, find_disallowed_symbols,
    inspect_dwarf5_lines, inspect_elf_summary, link_executable, list_elf_symbols, rt_arith, rt_cmp,
};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_rt::{PortCaps, RtContext, Word};
use zed_span::{SourceMap, Span};
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ZirType, plan_module_rc};

type TestRes = Result<(), Box<dyn Error>>;

static DIR_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-aot-elf-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn assert_no_banned_symbols(label: &str, names: impl IntoIterator<Item = String>) {
    for sym in names {
        let lower = sym.to_ascii_lowercase();
        for banned in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !lower.contains(banned),
                "{label}: forbidden compiler/kernel symbol `{sym}` (matched `{banned}`)"
            );
        }
    }
}

#[test]
fn stripped_lld_binary_under_1mb_and_unstripped_has_zero_compiler_symbols_and_valid_dwarf5()
-> TestRes {
    // Multi-function + closure Zed program with well-known 1-based source line numbers:
    // line 1: empty
    // line 2: helper(x: int) -> int = x * 3 + 1;
    // line 3: empty
    // line 4: main() -> int = {
    // line 5:     f = (y: int) -> helper(y) + 2;
    // line 6:     f(10)
    // line 7: };
    let src = "\nhelper(x: int) -> int = x * 3 + 1;\n\nmain() -> int = {\n    f = (y: int) -> helper(y) + 2;\n    f(10)\n};\n";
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
        comp_dir: "/zed/src".to_owned(),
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
    assert!(obj.debug_summary.functions >= 3, "{:?}", obj.debug_summary);
    assert!(obj.debug_summary.line_rows >= 3, "{:?}", obj.debug_summary);
    assert_eq!(obj.debug_summary.files, 1);

    // 1. Verify DWARF5 directly on relocatable `.o` across BOTH `helper` (line 2) AND `main` (lines 4-6),
    //    including distinct non-zero relocated PCs and zero `.text*` perturbation vs `emit_dwarf: false`.
    let mut no_dbg_cfg = cfg.clone();
    no_dbg_cfg.emit_dwarf = false;
    let obj_no_dbg = emit_module_object(
        &elab.module,
        &elab.rc_plan,
        Some(&sources),
        Some(&interner),
        &no_dbg_cfg,
    )?;
    assert_text_sections_identical(&obj.bytes, &obj_no_dbg.bytes)?;

    let obj_lines = inspect_dwarf5_lines(&obj.bytes)?;
    let helper_row = obj_lines
        .iter()
        .find(|e| e.file == "prog.zed" && e.line == 2)
        .ok_or_else(|| format!("missing helper line 2 in .o DWARF5: {obj_lines:?}"))?;
    let main_row = obj_lines
        .iter()
        .find(|e| e.file == "prog.zed" && (4..=6).contains(&e.line))
        .ok_or_else(|| format!("missing main lines 4..=6 in .o DWARF5: {obj_lines:?}"))?;
    assert!(
        helper_row.address > 0 && main_row.address > 0 && helper_row.address != main_row.address,
        "expected distinct non-zero .o PCs for helper ({helper_row:?}) vs main ({main_row:?})"
    );

    let tmp = TempDirGuard::new("size_dwarf")?;

    // 2. Link stripped standalone binary with LLD and prove `< 1 MB`
    let stripped_path = tmp.0.join("nested/dir/prog_stripped");
    let stripped_bin = link_executable(&obj, &LinkConfig::new(&stripped_path))?;
    eprintln!(
        "[R1-08b] stripped standalone ELF size = {} bytes ({:.1} KiB), linker = {:?}",
        stripped_bin.size_bytes,
        stripped_bin.size_bytes as f64 / 1024.0,
        stripped_bin.linker_used
    );
    assert!(stripped_bin.stripped);
    assert!(
        stripped_bin.size_bytes < 1_000_000,
        "stripped binary {} bytes >= 1 MB",
        stripped_bin.size_bytes
    );
    let stripped_run = Command::new(&stripped_bin.path).output()?;
    assert_eq!(stripped_run.status.code(), Some(0));
    assert_eq!(String::from_utf8(stripped_run.stdout)?.trim(), "int:33");

    // Stripped binary has no .debug_info -> inspect_dwarf5_lines returns Ok([])
    let stripped_bytes = fs::read(&stripped_bin.path)?;
    assert!(inspect_dwarf5_lines(&stripped_bytes)?.is_empty());

    // 3. Link unstripped executable, audit ALL symbols, and verify DWARF5 via gimli + readelf
    let debug_path = tmp.0.join("prog_debug");
    let mut debug_link_cfg = LinkConfig::new(&debug_path);
    debug_link_cfg.strip = false;
    let debug_bin = link_executable(&obj, &debug_link_cfg)?;
    assert!(!debug_bin.stripped);

    let debug_bytes = fs::read(&debug_bin.path)?;
    assert!(!list_elf_symbols(&obj.bytes)?.is_empty());
    let sym_names = list_elf_symbols(&debug_bytes)?;
    assert!(!sym_names.is_empty());
    let dbg_sum = check_standalone_elf(&debug_bytes, COMPILER_SYMBOL_DENYLIST, None)?;
    let strip_sum =
        check_standalone_elf(&stripped_bytes, COMPILER_SYMBOL_DENYLIST, Some(1_000_000))?;
    assert!(dbg_sum.text_bytes > 0 && dbg_sum.rodata_bytes > 0 && dbg_sum.debug_bytes > 0);
    assert!(dbg_sum.symbol_count > 0 && strip_sum.debug_bytes == 0);
    assert!(check_standalone_elf(&obj.bytes, COMPILER_SYMBOL_DENYLIST, None)?.debug_bytes > 0);
    assert!(inspect_elf_summary(&obj.bytes)?.debug_bytes > 0);
    assert!(!find_disallowed_symbols(&debug_bytes, &["main"])?.is_empty());
    assert!(matches!(
        check_standalone_elf(&stripped_bytes, COMPILER_SYMBOL_DENYLIST, Some(16)),
        Err(CodegenError::Backend(_))
    ));
    assert!(matches!(
        check_standalone_elf(
            &stripped_bytes,
            COMPILER_SYMBOL_DENYLIST,
            Some(stripped_bytes.len() as u64)
        ),
        Err(CodegenError::Backend(_))
    ));
    assert!(matches!(
        check_standalone_elf(&debug_bytes, &["main"], None),
        Err(CodegenError::Backend(_))
    ));
    assert!(matches!(
        check_standalone_elf(b"not-an-elf", COMPILER_SYMBOL_DENYLIST, None),
        Err(CodegenError::Backend(_))
    ));
    assert!(matches!(
        find_disallowed_symbols(b"not-an-elf", COMPILER_SYMBOL_DENYLIST),
        Err(CodegenError::Backend(_))
    ));
    assert!(matches!(
        inspect_elf_summary(b"not-an-elf"),
        Err(CodegenError::Backend(_))
    ));

    // Also audit unstripped executable AND libzed_aot_rt.a with `/usr/bin/nm`
    let archive = ensure_runtime_archive(&RuntimeArchiveConfig::default())?;
    for (label, target) in [
        ("unstripped exe (nm)", debug_bin.path.as_path()),
        ("libzed_aot_rt.a (nm)", archive.archive_path.as_path()),
    ] {
        let nm = Command::new("nm")
            .arg("--defined-only")
            .arg(target)
            .output()?;
        assert!(nm.status.success(), "nm failed on {label}");
        let nm_text = String::from_utf8(nm.stdout)?;
        let nm_syms: Vec<String> = nm_text
            .lines()
            .filter_map(|l| l.split_whitespace().last().map(str::to_owned))
            .collect();
        assert_no_banned_symbols(label, nm_syms);
    }

    // DWARF5 in linked ELF executable via `gimli::read`
    let exe_lines = inspect_dwarf5_lines(&debug_bytes)?;
    assert!(
        exe_lines
            .iter()
            .any(|e| e.file == "prog.zed" && e.line == 2 && e.address > 0),
        "missing relocated helper line 2 in linked exe DWARF5: {exe_lines:?}"
    );
    assert!(
        exe_lines
            .iter()
            .any(|e| e.file == "prog.zed" && (4..=6).contains(&e.line) && e.address > 0),
        "missing relocated main lines in linked exe DWARF5: {exe_lines:?}"
    );

    // Independent external verification via `/usr/bin/readelf`
    let re_line = Command::new("readelf")
        .args(["--debug-dump=decodedline"])
        .arg(&debug_bin.path)
        .output()?;
    assert!(re_line.status.success(), "readelf decodedline failed");
    let re_line_out = String::from_utf8(re_line.stdout)?;
    assert!(
        re_line_out.contains("prog.zed"),
        "readelf decodedline missing prog.zed:\n{re_line_out}"
    );
    let re_info = Command::new("readelf")
        .args(["--debug-dump=info"])
        .arg(&debug_bin.path)
        .output()?;
    assert!(re_info.status.success(), "readelf info failed");
    let re_info_out = String::from_utf8(re_info.stdout)?;
    assert!(
        re_info_out.contains("Version:") && re_info_out.contains("5"),
        "readelf info missing DWARF Version 5:\n{re_info_out}"
    );
    assert!(
        re_info_out.contains("helper") && re_info_out.contains("main"),
        "readelf info missing subprogram names:\n{re_info_out}"
    );
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn aot_config_variants_error_paths_system_linker_and_archive_cache() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();
        let (fid, rid, _) = b.begin_function(interner.intern("f"), &[], true, sp)?;
        let (_, c) = b.emit_const(
            rid,
            ConstVal::Int(Int::from(9)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        b.set_region_results(rid, &[c])?;
        let no_entry_mod = b.finish();
        let no_entry_rc = plan_module_rc(&no_entry_mod)?;

        // 1. MissingEntry error when emit_main == true and module.entry == None
        let err = emit_module_object(
            &no_entry_mod,
            &no_entry_rc,
            None,
            None,
            &AotConfig::default(),
        );
        assert!(matches!(err, Err(CodegenError::MissingEntry)));

        // 2. emit_main == false + emit_dwarf == false succeeds
        let no_dbg = emit_module_object(
            &no_entry_mod,
            &no_entry_rc,
            None,
            None,
            &AotConfig {
                emit_dwarf: false,
                emit_main: false,
                enable_proof_opts: false,
                opt_level: OptLevel::Fast,
                atoms,
                ..AotConfig::default()
            },
        )?;
        assert_eq!(no_dbg.debug_summary.functions, 0);
        assert!(inspect_dwarf5_lines(&no_dbg.bytes)?.is_empty());

        // 3. InvalidRcPlan rejected before lowering
        let empty_rc = plan_module_rc(&ModuleBuilder::new().finish())?;
        let bad_rc =
            emit_module_object(&no_entry_mod, &empty_rc, None, None, &AotConfig::default());
        assert!(matches!(bad_rc, Err(CodegenError::InvalidRcPlan(_))));

        // 4. Synthetic spans + sources: None + NUL/empty comp_dir & module_name exercises fallbacks
        let mut b2 = ModuleBuilder::new();
        let (f2, r2, _) = b2.begin_function(interner.intern("entry_only"), &[], true, sp)?;
        b2.set_entry(f2);
        let (_, c2) = b2.emit_const(
            r2,
            ConstVal::Int(Int::from(7)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        b2.set_region_results(r2, &[c2])?;
        let syn_mod = b2.finish();
        let syn_rc = plan_module_rc(&syn_mod)?;
        let syn_obj = emit_module_object(
            &syn_mod,
            &syn_rc,
            None,
            None,
            &AotConfig {
                atoms,
                comp_dir: "\0".to_owned(),
                module_name: String::new(),
                ..AotConfig::default()
            },
        )?;
        let syn_lines = inspect_dwarf5_lines(&syn_obj.bytes)?;
        assert!(
            syn_lines.iter().any(|e| e.file == "<zed>" && e.line == 1),
            "expected fallback <zed>:1 in {syn_lines:?}"
        );

        // 5. LinkerKind::SystemDriver succeeds AND bad `.o` bytes yield CodegenError::Link
        let tmp = TempDirGuard::new("err_paths")?;
        let sys_exe = tmp.0.join("sys_exe");
        let mut sys_cfg = LinkConfig::new(&sys_exe);
        sys_cfg.linker = LinkerKind::SystemDriver;
        let sys_linked = link_executable(&syn_obj, &sys_cfg)?;
        assert_eq!(sys_linked.linker_used, LinkerKind::SystemDriver);
        let sys_out = Command::new(&sys_linked.path).output()?;
        assert_eq!(sys_out.status.code(), Some(0));
        assert_eq!(String::from_utf8(sys_out.stdout)?.trim(), "int:7");

        let bad_obj = AotObject {
            bytes: b"not-an-elf-object".to_vec(),
            opt_stats: syn_obj.opt_stats,
            debug_summary: syn_obj.debug_summary,
            share_stats: syn_obj.share_stats,
        };
        let bad_link = link_executable(&bad_obj, &LinkConfig::new(tmp.0.join("bad_exe")));
        assert!(matches!(bad_link, Err(CodegenError::Link(_))));

        // 6. inspect_dwarf5_lines rejects corrupt ELF AND rejects DWARF version 4
        assert!(matches!(
            inspect_dwarf5_lines(b"not-elf"),
            Err(CodegenError::Dwarf(_))
        ));
        let dwarf4_elf = build_minimal_dwarf4_elf()?;
        let d4_res = inspect_dwarf5_lines(&dwarf4_elf);
        assert!(
            matches!(d4_res, Err(CodegenError::Dwarf(ref m)) if m.contains("expected DWARF version 5")),
            "expected DWARF4 rejection, got {d4_res:?}"
        );

        // 7. RuntimeArchiveConfig custom cache_dir cold miss -> warm hit + invalid workspace_root error
        let ws_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(|p| p.parent())
            .ok_or("missing ws root")?
            .to_path_buf();
        let custom_cache = tmp.0.join("rt_cache");
        let rt_cfg = RuntimeArchiveConfig {
            cache_dir: Some(custom_cache),
            workspace_root: Some(ws_root),
        };
        let cold = ensure_runtime_archive(&rt_cfg)?;
        assert!(!cold.cached_hit);
        let warm = ensure_runtime_archive(&rt_cfg)?;
        assert!(warm.cached_hit);
        assert_eq!(cold.cache_key, warm.cache_key);

        let bad_ws = ensure_runtime_archive(&RuntimeArchiveConfig {
            cache_dir: Some(tmp.0.join("bad_cache")),
            workspace_root: Some(tmp.0.join("does_not_exist")),
        });
        assert!(matches!(bad_ws, Err(CodegenError::Io(_))));

        // 8. encode_port_caps + AtomTable::to_le_bytes + exhaustive format_word_canonical
        let all_caps = PortCaps {
            stdin: true,
            stdout: true,
            stderr: true,
            clock: true,
            ..PortCaps::default()
        };
        assert_eq!(encode_port_caps(&PortCaps::default()), 0);
        assert_eq!(encode_port_caps(&all_caps), 0b1111);
        let atom_bytes = atoms.to_le_bytes();
        assert_eq!(
            u32::from_le_bytes([atom_bytes[0], atom_bytes[1], atom_bytes[2], atom_bytes[3]]),
            atoms.div_by_zero
        );
        assert_eq!(
            u32::from_le_bytes([
                atom_bytes[36],
                atom_bytes[37],
                atom_bytes[38],
                atom_bytes[39]
            ]),
            atoms.stderr_port
        );

        let mut rt = RtContext::default();
        let big = rt_arith::int_to_word(&mut rt, &Int::from(i128::from(i64::MAX) + 5));
        let rat = rt_arith::rat_to_word(&mut rt, &Rat::new(Int::from(3), Int::from(4))?);
        let s = rt.heap.alloc_rope_str("a\"b\\c\n")?;
        let raw = rt.heap.alloc_array(&[Word::int(65), Word::int(66)])?;
        let bytes_w = rt
            .heap
            .alloc_atom_payload(zed_codegen::abi_map::INTERNAL_BYTES_TAG, raw)?;
        rt.heap.dec_rc(raw)?;
        let pay_atom = rt.heap.alloc_atom_payload(99, Word::int(5))?;
        let tup = rt.heap.alloc_tuple(&[Word::int(1), Word::bool(false)])?;
        let arr = rt.heap.alloc_array(&[Word::int(2), Word::bool(true)])?;
        let clo = rt.heap.alloc_closure(0x1234, 1, &[])?;

        for (w, expected) in [
            (Word::unit(), "unit"),
            (Word::bool(true), "bool:true"),
            (Word::int(-4), "int:-4"),
            (Word::f64(-0.0), "f64:0x8000000000000000"),
            (Word::atom(7), "atom:7"),
            (big, "int:9223372036854775812"),
            (rat, "rat:3/4"),
            (s, "str:\"a\\\"b\\\\c\\n\""),
            (bytes_w, "bytes:[65,66]"),
            (pay_atom, "atom:99(int:5)"),
            (tup, "tuple:(int:1,bool:false)"),
            (arr, "array:[int:2,bool:true]"),
            (clo, "closure"),
        ] {
            assert_eq!(rt_cmp::format_word_canonical(&rt, w), expected);
        }

        for w in [big, rat, s, bytes_w, pay_atom, tup, arr, clo] {
            rt.heap.dec_rc(w)?;
        }
        assert_eq!(rt.heap.live_objects(), 0);
        let _ = fid;
        Ok(())
    }
}

type TextSectionSig = (String, Vec<u8>, Vec<(u64, String)>);

fn assert_text_sections_identical(with_dbg: &[u8], no_dbg: &[u8]) -> TestRes {
    use object::{Object, ObjectSection, SectionKind};

    let f_dbg = object::File::parse(with_dbg)?;
    let f_no = object::File::parse(no_dbg)?;
    let extract = |f: &object::File<'_>| -> Result<Vec<TextSectionSig>, Box<dyn Error>> {
        let mut out = Vec::new();
        for s in f.sections() {
            if s.kind() == SectionKind::Text {
                let name = s.name()?.to_owned();
                let data = s.data()?.to_vec();
                let relocs: Vec<(u64, String)> = s
                    .relocations()
                    .map(|(off, rel)| {
                        (
                            off,
                            format!("{:?}:{}:{}", rel.kind(), rel.size(), rel.addend()),
                        )
                    })
                    .collect();
                out.push((name, data, relocs));
            }
        }
        out.sort_by(|a, b| a.0.cmp(&b.0));
        Ok(out)
    };
    assert_eq!(
        extract(&f_dbg)?,
        extract(&f_no)?,
        "emit_dwarf: true perturbed .text* machine code or relocations"
    );
    Ok(())
}

fn build_minimal_dwarf4_elf() -> Result<Vec<u8>, Box<dyn Error>> {
    use gimli::write::{DwarfUnit, EndianVec, LineProgram, LineString, Sections};
    use object::write::Object as WriteObj;
    use object::{Architecture, BinaryFormat, Endianness, SectionKind};

    let enc = Encoding {
        format: Format::Dwarf32,
        version: 4,
        address_size: 8,
    };
    let mut unit = DwarfUnit::new(enc);
    unit.unit.line_program = LineProgram::new(
        enc,
        LineEncoding::default(),
        LineString::new(b".", enc, &mut unit.line_strings),
        None,
        LineString::new(b"v4.zed", enc, &mut unit.line_strings),
        None,
    );
    let mut sections = Sections::new(EndianVec::new(gimli::LittleEndian));
    unit.write(&mut sections)?;

    let mut obj = WriteObj::new(BinaryFormat::Elf, Architecture::X86_64, Endianness::Little);
    sections.for_each(|id, buf| -> Result<(), Box<dyn Error>> {
        if !buf.slice().is_empty() {
            let sid = obj.add_section(
                Vec::new(),
                id.name().as_bytes().to_vec(),
                SectionKind::Debug,
            );
            obj.append_section_data(sid, buf.slice(), 1);
        }
        Ok(())
    })?;
    Ok(obj.write()?)
}
