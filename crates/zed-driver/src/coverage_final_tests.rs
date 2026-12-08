use std::collections::BTreeMap;
use std::fs;

use zed_codegen::{AotOutputMode, AtomTable};
use zed_diag::DiagBag;
use zed_intern::Interner;
use zed_rt::PortCaps;
use zed_span::{BytePos, FileId, SourceMap, Span};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, PortOp, PrimOp, RegionKind, ZirType, plan_module_rc,
};

use crate::agent_edit::{EditOp, EditOptions, edit_source};
use crate::agent_edit_ops::plan_replace_decl;
use crate::agent_elf::{inspect_elf64, verify_standalone_aot_hygiene};
use crate::agent_handles::DeclEntry;
use crate::agent_json::hash_source_hex;
use crate::agent_size::{classify_object_sym, size_elf_bytes, size_path, size_source};
use crate::oracle::{
    OracleConfig, TempDirGuard, extract_main_return_type, verify_differential, verify_native_parity,
};
use crate::oracle_port::{
    PortAotSpec, run_port_aot, verify_port_replay_outputs, verify_port_replay_parity,
    verify_print_stdout_tail,
};
use crate::pipeline::{
    BuildConfig, CompileConfig, RunConfig, build_aot, compile_source, emit_aot_object,
    format_source, replay_zir, run_zir_jit, run_zir_recorded,
};
use crate::unit_link::compile_workspace_file;
use crate::unit_link_shims::{find_method_header_end, find_struct_import_span};
use crate::workspace_fs::{find_ident_offset, load_root_manifest, record_dependency_package};
use crate::workspace_loader::PackageConfig;

#[test]
fn cov_final_oracle_port_oracle_and_pipeline_edges() {
    // 1. oracle_port error branches: outputs, print tail UTF-8, bad tag, bad AOT, clock divergence.
    assert!(verify_port_replay_outputs("int:1", "int:2", b"", b"", b"", b"").is_err());
    assert!(verify_port_replay_outputs("int:1", "int:1", b"", b"", b"a", b"b").is_err());
    assert!(verify_print_stdout_tail(b"ok\xff", b"ok", "int:1", true).is_err());
    assert!(verify_print_stdout_tail(b"ok\nint:2\n", b"ok\n", "int:1", true).is_err());

    let ok_u = compile_source("ok.zed", "main() -> int = 1;\n", CompileConfig::default()).unwrap();
    let ok_res = ok_u.residual().unwrap();
    assert!(
        verify_port_replay_parity(
            "bad\0tag",
            &ok_res.residual_module,
            &ok_res.residual_rc_plan,
            ok_u.atoms,
            &ok_u.interner,
            PortCaps::stdio(),
        )
        .is_err()
    );

    let tmp = TempDirGuard::new("cov_port_final").unwrap();
    let empty_mod = ModuleBuilder::new().finish();
    let empty_rc = plan_module_rc(&empty_mod).unwrap();
    let no_main = compile_source(
        "nm.zed",
        "f(x: int) -> int = x;\n",
        CompileConfig::default(),
    )
    .unwrap();
    let bad_spec = PortAotSpec {
        module: &empty_mod,
        rc_plan: &empty_rc,
        atoms: no_main.atoms,
        interner: &no_main.interner,
        caps: PortCaps::stdio(),
    };
    assert!(run_port_aot(&tmp, &bad_spec, "nm_exe", AotOutputMode::Silent, false).is_err());
    let ok_spec = PortAotSpec {
        module: &ok_res.residual_module,
        rc_plan: &ok_res.residual_rc_plan,
        atoms: ok_u.atoms,
        interner: &ok_u.interner,
        caps: PortCaps::stdio(),
    };
    let blocker = tmp.dir.join("blocker");
    fs::write(&blocker, b"x").unwrap();
    assert!(run_port_aot(&tmp, &ok_spec, "blocker/exe", AotOutputMode::Silent, false).is_err());

    // Build a ZIR module that reads monotonic clock and writes it to stdout so synthetic JIT
    // host clock (42_000) diverges from real OS AOT clock at `verify_port_replay_outputs?`.
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let clock_sym = interner.intern("clock");
    let stdout_sym = interner.intern("stdout");
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, rid, _) = b
        .begin_function(interner.intern("main"), &[], true, sp)
        .unwrap();
    b.set_entry(fid);
    let (_, st0) = b
        .emit_const(rid, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)
        .unwrap();
    let (_, clk) = b
        .emit_port_call(
            rid,
            clock_sym,
            PortOp::Sync,
            &[st0],
            &[
                EdgeFact::typed(ZirType::State(clock_sym)),
                EdgeFact::typed(ZirType::Int),
            ],
            sp,
        )
        .unwrap();
    let (_, exp_clk) = b
        .emit_const(
            rid,
            ConstVal::Int(zed_num::Int::from(42_000)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .unwrap();
    let (_, is_sim) = b
        .emit_prim(
            rid,
            PrimOp::Eq,
            &[clk[1], exp_clk],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .unwrap();
    let (b_false, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let (_, real_s) = b
        .emit_const(
            b_false,
            ConstVal::Str("real\n".to_owned()),
            EdgeFact::typed(ZirType::Str),
            sp,
        )
        .unwrap();
    b.set_region_results(b_false, &[real_s]).unwrap();
    let (b_true, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let (_, sim_s) = b
        .emit_const(
            b_true,
            ConstVal::Str("sim\n".to_owned()),
            EdgeFact::typed(ZirType::Str),
            sp,
        )
        .unwrap();
    b.set_region_results(b_true, &[sim_s]).unwrap();
    let (_, chosen) = b
        .emit_gamma(
            rid,
            is_sim,
            &[],
            &[b_false, b_true],
            &[EdgeFact::typed(ZirType::Str)],
            sp,
        )
        .unwrap();
    let (_, s2) = b
        .emit_port_call(
            rid,
            stdout_sym,
            PortOp::Push,
            &[st0, chosen[0]],
            &[EdgeFact::typed(ZirType::State(stdout_sym))],
            sp,
        )
        .unwrap();
    let _ = s2;
    b.set_region_results(rid, &[clk[1]]).unwrap();
    let clk_mod = b.finish();
    let clk_rc = plan_module_rc(&clk_mod).unwrap();
    let caps = PortCaps {
        stdout: true,
        clock: true,
        ..PortCaps::default()
    };
    assert!(
        verify_port_replay_parity("clk_div", &clk_mod, &clk_rc, atoms, &interner, caps).is_err()
    );

    // 2. oracle::extract_main_return_type non-function & missing main + R1-unsupported compile err.
    assert!(extract_main_return_type(&no_main).is_none());
    let bind_main = compile_source("bm.zed", "main = 42;\n", CompileConfig::default()).unwrap();
    assert!(extract_main_return_type(&bind_main).is_none());

    let r1_unsup = "f(m: int) -> int = { _ = m::stdout else _ -> 0; 1 };\nmain() -> int = f(0);\n";
    assert!(compile_source("u.zed", r1_unsup, CompileConfig::default()).is_err());
    assert!(verify_differential("u_diff", r1_unsup, &OracleConfig::default()).is_err());
    assert!(verify_native_parity("u_nat", r1_unsup, &OracleConfig::default()).is_err());

    // 3. pipeline error edges: bad format, emit_aot_object on errored unit, empty ZIR JIT/replay.
    assert!(format_source("bad_fmt.zed", "main( -> ;").is_err());
    let err_u = compile_source(
        "err.zed",
        "main() -> int = true;\n",
        CompileConfig::default(),
    )
    .unwrap();
    assert!(emit_aot_object(&err_u, &BuildConfig::new(tmp.dir.join("err_o"))).is_err());
    let rcfg = RunConfig::default();
    assert!(run_zir_jit(&empty_mod, &empty_rc, atoms, &interner, &rcfg, None).is_err());
    let mem_host = zed_rt::MemoryPortHost::new(PortCaps::default());
    assert!(run_zir_recorded(&empty_mod, &empty_rc, atoms, &interner, &rcfg, mem_host).is_err());
    let empty_log = zed_rt::ReplayLog::new();
    assert!(replay_zir(&empty_mod, &empty_rc, atoms, &interner, empty_log, &rcfg).is_err());
}

#[test]
fn cov_final_elf_size_and_workspace_fs_edges() {
    let tmp = TempDirGuard::new("cov_elf_fs").unwrap();

    // 1. Synthetic ELF64 error paths (OOB shstrndx, SHT_NOBITS shstrndx, OOB symtab link, entsize<24)
    //    and zero-size `.text` symbol for `agent_size::report_from_elf_only`.
    let push_s = |b: &mut Vec<u8>, h: (u32, u32, u64), sp: (u64, u64, u32, u64)| {
        b.extend_from_slice(&h.0.to_le_bytes());
        b.extend_from_slice(&h.1.to_le_bytes());
        b.extend_from_slice(&h.2.to_le_bytes());
        b.extend_from_slice(&0u64.to_le_bytes());
        b.extend_from_slice(&sp.0.to_le_bytes());
        b.extend_from_slice(&sp.1.to_le_bytes());
        b.extend_from_slice(&sp.2.to_le_bytes());
        b.extend_from_slice(&0u32.to_le_bytes());
        b.extend_from_slice(&1u64.to_le_bytes());
        b.extend_from_slice(&sp.3.to_le_bytes());
    };
    let mut base_hdr = vec![0u8; 64];
    base_hdr[0..4].copy_from_slice(b"\x7fELF");
    base_hdr[4] = 2;
    base_hdr[5] = 1;

    // OOB shstrndx = 99
    let mut bad_shstr = base_hdr.clone();
    bad_shstr[40..48].copy_from_slice(&64u64.to_le_bytes());
    bad_shstr[58..60].copy_from_slice(&64u16.to_le_bytes());
    bad_shstr[60..62].copy_from_slice(&1u16.to_le_bytes());
    bad_shstr[62..64].copy_from_slice(&99u16.to_le_bytes());
    push_s(&mut bad_shstr, (0, 0, 0), (0, 0, 0, 0));
    assert!(inspect_elf64(&bad_shstr).is_err());

    // SHT_NOBITS shstrndx with huge size (triggers slice_section failure on shstr)
    let mut nobits_shstr = base_hdr.clone();
    nobits_shstr[40..48].copy_from_slice(&64u64.to_le_bytes());
    nobits_shstr[58..60].copy_from_slice(&64u16.to_le_bytes());
    nobits_shstr[60..62].copy_from_slice(&2u16.to_le_bytes());
    nobits_shstr[62..64].copy_from_slice(&1u16.to_le_bytes());
    push_s(&mut nobits_shstr, (0, 0, 0), (0, 0, 0, 0));
    push_s(&mut nobits_shstr, (0, 8, 0), (64, 9999, 0, 0));
    assert!(inspect_elf64(&nobits_shstr).is_err());

    // SHT_SYMTAB with OOB link = 99 and with entsize = 8 (< 24)
    for (link, entsize) in [(99u32, 24u64), (1u32, 8u64)] {
        let mut img = base_hdr.clone();
        img.extend_from_slice(b"\0.str\0");
        let sym_off = img.len() as u64;
        img.extend_from_slice(&[0u8; 24]);
        let shoff = img.len() as u64;
        img[40..48].copy_from_slice(&shoff.to_le_bytes());
        img[58..60].copy_from_slice(&64u16.to_le_bytes());
        img[60..62].copy_from_slice(&3u16.to_le_bytes());
        img[62..64].copy_from_slice(&1u16.to_le_bytes());
        push_s(&mut img, (0, 0, 0), (0, 0, 0, 0));
        push_s(&mut img, (1, 3, 0), (64, 6, 0, 0));
        push_s(&mut img, (1, 2, 0), (sym_off, 24, link, entsize));
        assert!(inspect_elf64(&img).is_err());
    }

    // Valid ELF with one zero-size defined symbol so `size_elf_bytes` hits `if sym.size == 0`.
    let mut zsym = base_hdr;
    let strtab = b"\0.text\0zero_sym\0";
    zsym.extend_from_slice(strtab);
    let sym_off = zsym.len() as u64;
    let mut ent = [0u8; 24];
    ent[0..4].copy_from_slice(&7u32.to_le_bytes());
    ent[4] = 0x12;
    ent[6..8].copy_from_slice(&2u16.to_le_bytes());
    zsym.extend_from_slice(&ent);
    let shoff = zsym.len() as u64;
    zsym[40..48].copy_from_slice(&shoff.to_le_bytes());
    zsym[58..60].copy_from_slice(&64u16.to_le_bytes());
    zsym[60..62].copy_from_slice(&4u16.to_le_bytes());
    zsym[62..64].copy_from_slice(&1u16.to_le_bytes());
    push_s(&mut zsym, (0, 0, 0), (0, 0, 0, 0));
    push_s(&mut zsym, (1, 3, 0), (64, strtab.len() as u64, 0, 0));
    push_s(&mut zsym, (1, 1, 0x6), (64, 4, 0, 0));
    push_s(&mut zsym, (1, 2, 0), (sym_off, 24, 1, 24));
    let rep = size_elf_bytes("zero.o", &zsym).unwrap();
    assert!(rep.items.is_empty());

    // 2. agent_elf::verify_standalone_aot_hygiene + agent_size::size_path/size_source/classify edges.
    let ok_u = compile_source("sz2.zed", "main() -> int = 7;\n", CompileConfig::default()).unwrap();
    let exe_p = tmp.dir.join("sz2_bin");
    let built = build_aot(&ok_u, &BuildConfig::new(&exe_p)).unwrap();
    assert_eq!(
        size_path(&built.binary.path).unwrap().input_kind,
        "elf_binary"
    );
    assert!(size_path(&tmp.dir.join("missing_file.zed")).is_err());
    let bad_utf8 = tmp.dir.join("bad_utf8.zed");
    fs::write(&bad_utf8, [0xFFu8, 0xFE, 0x00, 0x01]).unwrap();
    assert!(size_path(&bad_utf8).is_err());
    assert!(size_source("bad_sz.zed", "main() -> int = true;\n").is_err());
    assert!(
        size_source(
            "unsup_sz.zed",
            "f(m: int) -> int = { _ = m::stdout else _ -> 0; 1 };\nmain() -> int = f(0);\n"
        )
        .is_err()
    );
    let obj = emit_aot_object(&ok_u, &BuildConfig::new(tmp.dir.join("unused"))).unwrap();
    assert!(verify_standalone_aot_hygiene(b"bad", &built.binary.path, true).is_err());
    assert!(verify_standalone_aot_hygiene(&obj.bytes, &tmp.dir.join("missing"), true).is_err());
    assert!(verify_standalone_aot_hygiene(&obj.bytes, &bad_utf8, true).is_err());
    let non_num = classify_object_sym(
        "zed_fn_abc",
        4,
        &ok_u.residual().unwrap().residual_module,
        &ok_u.interner,
        &BTreeMap::new(),
    );
    assert_eq!(non_num.category, "other");

    // 3. workspace_fs: load_root_manifest (bad/missing), record_dependency_package, find_ident_offset.
    let pkg = tmp.dir.join("fs_pkg");
    let sub_dep = pkg.join("sub_dep");
    let bad_dep = pkg.join("bad_dep");
    fs::create_dir_all(&sub_dep).unwrap();
    fs::create_dir_all(&bad_dep).unwrap();
    fs::write(sub_dep.join("zed.manifest"), "version = \"0.1.0\";\n").unwrap();
    fs::write(bad_dep.join("zed.manifest"), "broken === ???\n").unwrap();
    let mut sources = SourceMap::new();
    let mut diags = DiagBag::new();
    let (m_none, _, _) = load_root_manifest(None, &mut sources, &mut diags).unwrap();
    assert!(m_none.is_none());
    let (m_bad, _, _) = load_root_manifest(Some(&bad_dep), &mut sources, &mut diags).unwrap();
    assert!(m_bad.is_none());
    assert!(diags.has_errors());

    let mut dep_roots = BTreeMap::new();
    let mut dep_manifests = BTreeMap::new();
    record_dependency_package(
        Some(&pkg),
        &sub_dep,
        &mut dep_roots,
        &mut dep_manifests,
        &mut sources,
        &mut diags,
    )
    .unwrap();
    // Second call hits `dep_manifests.contains_key == true`; root==unit hits `dep_key.is_empty()`.
    record_dependency_package(
        Some(&sub_dep),
        &sub_dep,
        &mut dep_roots,
        &mut dep_manifests,
        &mut sources,
        &mut diags,
    )
    .unwrap();
    // `root_pkg = None` + malformed manifest records diagnostics.
    record_dependency_package(
        None,
        &bad_dep,
        &mut dep_roots,
        &mut dep_manifests,
        &mut sources,
        &mut diags,
    )
    .unwrap();
    // Missing `zed.manifest` returns Io error.
    assert!(
        record_dependency_package(
            Some(&pkg),
            &pkg,
            &mut dep_roots,
            &mut dep_manifests,
            &mut sources,
            &mut diags,
        )
        .is_err()
    );
    assert_eq!(find_ident_offset("afoo foob", "foo"), None);
    assert_eq!(find_ident_offset("afoo foo", "foo"), Some(5));
}

#[test]
fn cov_final_shims_edit_query_and_test_runner_edges() {
    let tmp = TempDirGuard::new("cov_final_ws").unwrap();

    // 1. unit_link_shims helpers + multi-unit wildcard bind & selective struct import method.
    assert_eq!(find_method_header_end("Box.m()", "Box", "m"), Some(5));
    assert_eq!(find_method_header_end("Other.m()", "Box", "m"), None);
    assert_eq!(find_method_header_end("Box m()", "Box", "m"), None);
    assert_eq!(find_method_header_end("Box.other()", "Box", "m"), None);
    let sp_ok = Span::new(FileId(0), BytePos(0), BytePos(11));
    assert_eq!(
        find_struct_import_span("import Base", sp_ok, false),
        Some((7, 11))
    );
    assert_eq!(
        find_struct_import_span(
            "import Base(1)",
            Span::new(FileId(0), BytePos(0), BytePos(14)),
            true
        ),
        Some((7, 11))
    );
    assert_eq!(find_struct_import_span("short", sp_ok, false), None);
    assert_eq!(find_struct_import_span("field  Base", sp_ok, false), None);

    let ws_dir = tmp.dir.join("shim_ws");
    fs::create_dir_all(&ws_dir).unwrap();
    fs::write(ws_dir.join("zed.manifest"), "version = \"0.1.0\";\n").unwrap();
    fs::write(
        ws_dir.join("base.zed"),
        "struct Base { x: int }\nkeep, _ = (10, 20);\n",
    )
    .unwrap();
    let main_p = ws_dir.join("main.zed");
    fs::write(
        &main_p,
        "import base.{Base, keep};\nBase.scale(k: int) -> int = this.x * k;\nmain() -> int = Base(x: 3).scale(4) + keep;\n",
    )
    .unwrap();
    let ws = compile_workspace_file(&main_p, PackageConfig::default()).unwrap();
    let compiled = ws.require_compiled().unwrap();
    assert!(!compiled.has_errors());

    // 2. agent_edit_ops & agent_edit_verify edges.
    let mk_decl = |span| DeclEntry {
        decl_id: zed_syntax::ast::DeclId(0),
        kind: "function",
        name: "f".to_owned(),
        local: false,
        span,
        line_start: 1,
        line_end: 1,
        signature: "f()".to_owned(),
        doc_first_line: None,
        full_hash: "0".repeat(64),
        short_handle: "#0000".to_owned(),
        interface_fingerprint: "0".repeat(64),
    };
    assert!(plan_replace_decl(&[mk_decl(Span::synthetic())], "f", "f() -> int = 1;", 20).is_err());
    let sp_15 = Span::new(FileId(0), BytePos(0), BytePos(15));
    assert!(plan_replace_decl(&[mk_decl(sp_15)], "f", "   ", 20).is_err());

    let ufcs_src = "struct Obj { inc2: int }\ninc(x: int) -> int = x + 1;\nuse_obj() -> int = { local o = Obj(inc2: 5); o.inc2 };\nmain() -> int = inc(1) + use_obj();\n";
    let ufcs_ed = edit_source(
        "ufcs.zed",
        ufcs_src,
        &EditOptions {
            expect_hash: hash_source_hex(ufcs_src),
            op: EditOp::Rename {
                old: "inc".to_owned(),
                new: "inc2".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )
    .unwrap();
    assert!(ufcs_ed.formatted.contains("inc2(1)"));
}
