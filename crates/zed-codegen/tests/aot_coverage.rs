//! Additional `R1-08b` edge-case and completeness tests: AOT Theta loops,
//! `LoadParam`, CSE, empty-blob `.rodata`, `emit_main && !emit_dwarf`,
//! DWARF5 `LeftEdge`/no-line-program units, `decode_port_caps`, and failed
//! runtime archive builds.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use gimli::{Encoding, Format, LineEncoding};
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, CodegenError, LinkConfig, RuntimeArchiveConfig,
    decode_port_caps, emit_module_object, encode_port_caps, ensure_runtime_archive,
    inspect_dwarf5_lines, link_executable,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

static COV_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = COV_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-aot-cov-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn bounded_int(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
fn aot_theta_cse_load_param_empty_str_and_main_without_dwarf_execute_cleanly() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();

    // Helper with LoadParam + identical pure CSE ops + Theta loop + Return
    let (h_fid, h_rid, _) = b.begin_function(
        interner.intern("sum_n"),
        &[ParamSpec::new(bounded_int(1, 20))],
        true,
        sp,
    )?;
    let (_, n_param) = b.emit_load_param(h_rid, 0, bounded_int(1, 20), sp)?;
    let (_, c1) = b.emit_const(h_rid, ConstVal::Int(Int::from(1)), bounded_int(1, 1), sp)?;
    let (_, a1) = b.emit_prim(h_rid, PrimOp::Add, &[n_param, c1], bounded_int(2, 21), sp)?;
    let (_, a2) = b.emit_prim(h_rid, PrimOp::Add, &[n_param, c1], bounded_int(2, 21), sp)?;
    let (_, c0) = b.emit_const(h_rid, ConstVal::Int(Int::from(0)), bounded_int(0, 0), sp)?;

    let (tb_rid, tb_p) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(bounded_int(0, 21)),
            ParamSpec::new(bounded_int(0, 500)),
        ],
    )?;
    let (_, one) = b.emit_const(tb_rid, ConstVal::Int(Int::from(1)), bounded_int(1, 1), sp)?;
    let (_, zero) = b.emit_const(tb_rid, ConstVal::Int(Int::from(0)), bounded_int(0, 0), sp)?;
    let (_, acc_n) = b.emit_prim(
        tb_rid,
        PrimOp::Add,
        &[tb_p[1], tb_p[0]],
        bounded_int(0, 500),
        sp,
    )?;
    let (_, i_n) = b.emit_prim(
        tb_rid,
        PrimOp::Sub,
        &[tb_p[0], one],
        bounded_int(-1, 21),
        sp,
    )?;
    let (_, cont) = b.emit_prim(
        tb_rid,
        PrimOp::Gt,
        &[i_n, zero],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(tb_rid, &[cont, i_n, acc_n])?;
    let (_, outs) = b.emit_theta(
        h_rid,
        tb_rid,
        &[a1, c0],
        &[bounded_int(-1, 21), bounded_int(0, 500)],
        sp,
    )?;
    let (_, total) = b.emit_prim(h_rid, PrimOp::Add, &[outs[1], a2], bounded_int(0, 600), sp)?;
    b.set_region_results(h_rid, &[total])?;

    // Entry calling `sum_n(5)` and allocating an empty string `""` (empty blob path)
    let (m_fid, m_rid, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(m_fid);
    let (_, arg5) = b.emit_const(m_rid, ConstVal::Int(Int::from(5)), bounded_int(5, 5), sp)?;
    let (_, res) = b.emit_apply(
        m_rid,
        ApplyTarget::Direct(h_fid),
        &[arg5],
        &[bounded_int(0, 600)],
        sp,
    )?;
    let (_, empty_s) = b.emit_const(
        m_rid,
        ConstVal::Str(String::new()),
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    let (_, slen) = b.emit_prim(
        m_rid,
        PrimOp::ArrayLen,
        &[empty_s],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, fin) = b.emit_prim(
        m_rid,
        PrimOp::Add,
        &[res[0], slen],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(m_rid, &[fin])?;

    let module = b.finish();
    let rc_plan = plan_module_rc(&module)?;

    // Exercise emit_main == true && emit_dwarf == false
    let obj = emit_module_object(
        &module,
        &rc_plan,
        None,
        Some(&interner),
        &AotConfig {
            atoms,
            emit_dwarf: false,
            emit_main: true,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;
    assert_eq!(obj.debug_summary.functions, 0);

    let tmp = TempDirGuard::new("theta_nodwarf")?;
    let linked = link_executable(&obj, &LinkConfig::new(tmp.0.join("theta_bin")))?;
    let run = Command::new(&linked.path).output()?;
    assert_eq!(run.status.code(), Some(0));
    // a1 = a2 = 5 + 1 = 6; sum(1..=6) = 21; 21 + 6 + 0 = 27
    assert_eq!(String::from_utf8(run.stdout)?.trim(), "int:27");
    Ok(())
}

#[test]
fn dwarf5_left_edge_and_no_lp_units_port_caps_roundtrip_and_failed_archive_build() -> TestRes {
    // 1. decode_port_caps <-> encode_port_caps round-trip
    for bits in 0..16 {
        let caps = decode_port_caps(bits);
        assert_eq!(encode_port_caps(&caps), bits);
    }

    // 2. DWARF5 unit with column = 0 (ColumnType::LeftEdge) and unit with no line program
    let elf_left = build_dwarf5_left_edge_elf()?;
    let rows = inspect_dwarf5_lines(&elf_left)?;
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].line, 9);
    assert_eq!(rows[0].column, 0);

    let elf_no_lp = build_dwarf5_no_line_program_elf()?;
    assert!(inspect_dwarf5_lines(&elf_no_lp)?.is_empty());

    // 3. Runtime archive error paths: missing rt_shims.rs, bad.rs dir, file as cache_dir, missing Cargo.lock, failed build
    let tmp = TempDirGuard::new("bad_archive")?;
    let fake_ws = tmp.0.join("fake_ws");
    fs::create_dir_all(fake_ws.join("crates/zed-rt/src"))?;
    fs::create_dir_all(fake_ws.join("crates/zed-num/src"))?;
    fs::create_dir_all(fake_ws.join("crates/zed-codegen/src"))?;
    fs::write(fake_ws.join("crates/zed-num/src/lib.rs"), "")?;

    // 3a. Nested .rs directory traversal succeeds and missing Cargo.lock / Cargo.toml / rt_shims fails
    let nested_dir = fake_ws.join("crates/zed-rt/src/nested");
    fs::create_dir_all(&nested_dir)?;
    fs::write(nested_dir.join("helper.rs"), "// nested")?;
    fs::write(fake_ws.join("crates/zed-rt/src/lib.rs"), "")?;

    // 3b. Missing Cargo.lock / Cargo.toml / rt_shims.rs fails during archive key hashing
    assert!(matches!(
        ensure_runtime_archive(&RuntimeArchiveConfig {
            cache_dir: Some(tmp.0.join("cache")),
            workspace_root: Some(fake_ws.clone()),
        }),
        Err(CodegenError::Io(_))
    ));
    for f in [
        "rt_shims.rs",
        "rt_atoms.rs",
        "rt_atoms_hole.rs",
        "rt_arith.rs",
        "rt_cmp.rs",
        "rt_coll.rs",
        "rt_coll_seq.rs",
        "rt_coll_map.rs",
        "rt_discard.rs",
        "rt_restitute.rs",
        "rt_join_seq.rs",
        "rt_join_seq_ops.rs",
        "rt_join_seq_slice.rs",
        "rt_join_summary.rs",
        "rt_join_scan.rs",
        "rt_join_scan_par.rs",
        "rt_join_scan_par_tuple.rs",
        "rt_join_ops.rs",
        "rt_join_nway.rs",
        "rt_remap.rs",
        "rt_cli.rs",
        "rt_str.rs",
        "rt_cast_str.rs",
    ] {
        fs::write(fake_ws.join("crates/zed-codegen/src").join(f), "")?;
    }

    // 3c. Missing Cargo.lock fails during archive key hashing
    assert!(matches!(
        ensure_runtime_archive(&RuntimeArchiveConfig {
            cache_dir: Some(tmp.0.join("cache")),
            workspace_root: Some(fake_ws.clone()),
        }),
        Err(CodegenError::Io(_))
    ));
    fs::write(fake_ws.join("Cargo.lock"), "")?;
    fs::write(fake_ws.join("crates/zed-rt/Cargo.toml"), "invalid = [")?;
    fs::write(fake_ws.join("crates/zed-num/Cargo.toml"), "invalid = [")?;

    // 3d. Existing regular file passed as cache_dir fails on create_dir_all(stage/src)
    let blocker_file = tmp.0.join("not_a_dir");
    fs::write(&blocker_file, "x")?;
    assert!(matches!(
        ensure_runtime_archive(&RuntimeArchiveConfig {
            cache_dir: Some(blocker_file.clone()),
            workspace_root: Some(fake_ws.clone()),
        }),
        Err(CodegenError::Io(_))
    ));

    // 3e. Broken Cargo.toml fails cargo build cleanly and removes stage dir
    let fail = ensure_runtime_archive(&RuntimeArchiveConfig {
        cache_dir: Some(tmp.0.join("cache")),
        workspace_root: Some(fake_ws),
    });
    assert!(
        matches!(fail, Err(CodegenError::Link(ref msg)) if msg.contains("runtime archive build failed")),
        "expected Link error on broken archive build, got {fail:?}"
    );

    // 4. lld_link error paths: bad archive config, file as parent dir, read-only output dir
    let dummy_obj = zed_codegen::AotObject {
        bytes: Vec::new(),
        opt_stats: Default::default(),
        debug_summary: Default::default(),
        share_stats: Default::default(),
    };
    let mut bad_arch_cfg = LinkConfig::new(tmp.0.join("never_created"));
    bad_arch_cfg.archive.workspace_root = Some(tmp.0.join("no_such_ws"));
    assert!(matches!(
        link_executable(&dummy_obj, &bad_arch_cfg),
        Err(CodegenError::Io(_))
    ));
    assert!(matches!(
        link_executable(&dummy_obj, &LinkConfig::new(blocker_file.join("child/exe"))),
        Err(CodegenError::Io(_))
    ));

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let ro_dir = tmp.0.join("ro_dir");
        fs::create_dir_all(&ro_dir)?;
        fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o555))?;
        let ro_res = link_executable(&dummy_obj, &LinkConfig::new(ro_dir.join("out_exe")));
        let _ = fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o755));
        assert!(matches!(ro_res, Err(CodegenError::Io(_))));
    }
    Ok(())
}

fn build_dwarf5_left_edge_elf() -> Result<Vec<u8>, Box<dyn Error>> {
    use gimli::write::{Address, DwarfUnit, EndianVec, LineProgram, LineString, Sections};
    use object::write::Object as WriteObj;
    use object::{Architecture, BinaryFormat, Endianness, SectionKind};

    let enc = Encoding {
        format: Format::Dwarf32,
        version: 5,
        address_size: 8,
    };
    let mut unit = DwarfUnit::new(enc);
    let dir = LineString::new(b".", enc, &mut unit.line_strings);
    let file = LineString::new(b"le.zed", enc, &mut unit.line_strings);
    unit.unit.line_program = LineProgram::new(enc, LineEncoding::default(), dir, None, file, None);
    let ddir = unit.unit.line_program.default_directory();
    let f = unit.unit.line_program.add_file(
        LineString::new(b"le.zed", enc, &mut unit.line_strings),
        ddir,
        None,
    );
    unit.unit
        .line_program
        .begin_sequence(Some(Address::Constant(0x1000)));
    let row = unit.unit.line_program.row();
    row.address_offset = 0;
    row.file = f;
    row.line = 9;
    row.column = 0;
    unit.unit.line_program.generate_row();
    unit.unit.line_program.end_sequence(4);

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

fn build_dwarf5_no_line_program_elf() -> Result<Vec<u8>, Box<dyn Error>> {
    use gimli::write::{DwarfUnit, EndianVec, Sections};
    use object::write::Object as WriteObj;
    use object::{Architecture, BinaryFormat, Endianness, SectionKind};

    let enc = Encoding {
        format: Format::Dwarf32,
        version: 5,
        address_size: 8,
    };
    let mut unit = DwarfUnit::new(enc);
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

#[test]
fn aot_atoms_table_alignment_and_odd_length_rodata_blobs() -> TestRes {
    use object::{Object, ObjectSection, ObjectSymbol};
    use zed_span::SourceMap;

    let src = r#"
main() -> (int, Utf8String) = {
    local s = "a" ++ "bcd" ++ "efghi";
    local n = (7 div 0) else #divByZero -> 99;
    (n, s)
};
"#;
    let mut sources = SourceMap::new();
    let fid = sources.add_file("align.zed".to_owned(), src.to_owned())?;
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
            atoms,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;

    let parsed = object::File::parse(&*obj.bytes)?;
    let atom_sym = parsed
        .symbols()
        .find(|s| s.name().is_ok_and(|n| n == "zed_atoms_table"))
        .ok_or("missing zed_atoms_table symbol in .o")?;
    let sec_idx = atom_sym
        .section_index()
        .ok_or("zed_atoms_table missing section index")?;
    let sec = parsed.section_by_index(sec_idx)?;
    let need_align = std::mem::align_of::<AtomTable>() as u64;
    assert!(
        sec.align() >= need_align,
        "zed_atoms_table section align {} < {need_align}",
        sec.align()
    );
    assert_eq!(
        atom_sym.address() % need_align,
        0,
        "zed_atoms_table symbol offset {} not aligned to {need_align}",
        atom_sym.address()
    );

    let tmp = TempDirGuard::new("atoms_align")?;
    let linked = link_executable(&obj, &LinkConfig::new(tmp.0.join("align_bin")))?;
    let run = Command::new(&linked.path).output()?;
    assert_eq!(run.status.code(), Some(0));
    assert_eq!(
        String::from_utf8(run.stdout)?.trim(),
        "tuple:(int:99,str:\"abcdefghi\")"
    );
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn format_word_canonical_handles_deep_nesting_without_stack_overflow() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        use zed_codegen::rt_cmp;
        use zed_rt::{RtContext, Word};

        let mut rt = RtContext::default();
        let depth = 10_000usize;
        let mut cur = Word::int(42);
        for i in 0..depth {
            let next = match i % 3 {
                0 => rt.heap.alloc_tuple(&[cur])?,
                1 => rt.heap.alloc_array(&[cur])?,
                _ => rt.heap.alloc_atom_payload(7, cur)?,
            };
            rt.heap.dec_rc(cur)?;
            cur = next;
        }

        let formatted = rt_cmp::format_word_canonical(&rt, cur);
        assert!(formatted.starts_with("tuple:(atom:7(array:["));
        assert!(formatted.contains("int:42"));
        assert!(formatted.ends_with("]))"));
        // Every wrapper adds 8 chars ("tuple:()", "array:[]", "atom:7()") + "int:42" (6 chars)
        let expected_len = depth * 8 + 6;
        assert_eq!(formatted.len(), expected_len);

        rt.heap.dec_rc(cur)?;
        assert_eq!(rt.heap.live_objects(), 0);
        Ok(())
    }
}
