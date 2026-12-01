use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::os::unix::fs::PermissionsExt;

use zed_intern::Interner;
use zed_resolve::DefId;
use zed_span::{BytePos, FileId, Span};

use crate::agent_edit_param::find_param_list_close;
use crate::agent_edit_sib::{plan_sibling_add_param, plan_sibling_rename};
use crate::agent_edit_verify::{RenameSite, RenameVerifyInput, verify_rename_capture_safe};
use crate::agent_elf::verify_standalone_aot_hygiene;
use crate::oracle::TempDirGuard;
use crate::oracle_port::{verify_port_replay_outputs, verify_print_stdout_tail};
use crate::pipeline::{
    BuildConfig, CompileConfig, RunConfig, build_aot, compile_source, replay_jit, run_jit,
    run_jit_recorded,
};
use crate::unit_link_shims::{
    OverloadShimRegistry, map_orig_to_out, slice_mapped, slice_method_receiver,
};
use crate::unit_link_ufcs::decl_header_parts;
use crate::workspace_fs::{atomic_write_file, discover_all_zed_units};
use crate::workspace_loader::{PackageConfig, load_workspace_from_file};

#[test]
fn extra_unit_coverage_for_shims_verify_param_elf_fs_and_pipeline() {
    // 1. agent_edit_param::find_param_list_close error branches.
    let bad_sp = Span::new(FileId(0), BytePos(50), BytePos(60));
    assert!(find_param_list_close("f()", bad_sp, "f", &[]).is_err());
    let no_close = Span::new(FileId(0), BytePos(0), BytePos(5));
    assert!(find_param_list_close("f(x: ", no_close, "f", &[]).is_err());

    // 2. unit_link_shims helpers: empty emit_shims, slice_mapped, map_orig_to_out, slice_method_receiver.
    let tmp = TempDirGuard::new("cov_ext").unwrap();
    fs::write(tmp.dir.join("zed.manifest"), "version = \"0.1.0\";\n").unwrap();
    let base_p = tmp.dir.join("base.zed");
    fs::write(&base_p, "k() -> int = 1;\n").unwrap();
    let loaded = load_workspace_from_file(&base_p, &PackageConfig::default()).unwrap();
    let empty_reg = OverloadShimRegistry::default();
    assert!(
        empty_reg
            .emit_shims(
                &loaded,
                loaded.resolved.as_ref().unwrap(),
                &BTreeMap::new(),
                &BTreeMap::new(),
            )
            .is_empty()
    );

    let runs = vec![(0, 5, 0, 5, false), (5, 10, 5, 12, true)];
    assert!(slice_mapped("hello world!", &runs, Span::synthetic()).is_none());
    assert_eq!(map_orig_to_out(&runs, 10, true), Some(12));
    assert_eq!(map_orig_to_out(&runs, 99, false), None);
    let rev_runs = vec![(0, 5, 10, 15, false), (5, 10, 0, 5, false)];
    assert!(
        slice_mapped(
            "0123456789abcde",
            &rev_runs,
            Span::new(FileId(0), BytePos(1), BytePos(9)),
        )
        .is_none()
    );
    let mut interner = Interner::new();
    let parsed_m = zed_syntax::parse_module(FileId(0), "Box.m() -> int = 1;\n", &mut interner);
    let m_did = parsed_m.top_decls[0];
    let dot_runs = vec![(0, 20, 0, 6, true)];
    assert_eq!(
        slice_method_receiver(&parsed_m.arena, m_did, "Box", ".m()  ", &dot_runs),
        Some("Box".to_owned())
    );

    // 3. unit_link_ufcs::decl_header_parts on `x = 1;`.
    let parsed_b = zed_syntax::parse_module(FileId(0), "x = 1;\n", &mut interner);
    let hdr = decl_header_parts(&parsed_b.arena, parsed_b.top_decls[0], &interner);
    assert_eq!(hdr, Some(("", "x".to_owned())));

    // 4. agent_edit_verify::verify_rename_capture_safe edge errors & branches.
    let src_v = "f(x: int) -> int = { match x { v -> v } };\n";
    let u_v = compile_source("v.zed", src_v, CompileConfig::default()).unwrap();
    let err_missing = verify_rename_capture_safe(&RenameVerifyInput {
        source: "main() -> int = 1;\n",
        orig_resolved: &u_v.staged.resolved,
        orig_interner: &u_v.interner,
        targets: &BTreeSet::from([DefId(0)]),
        old: "f",
        new: "g",
        edits: &[],
        sites: &[RenameSite {
            start: 0,
            end: 1,
            is_def: true,
            is_pun: false,
        }],
    });
    assert!(err_missing.is_err());

    let dup_src = "g = 1;\nf = 2;\n";
    let u_d = compile_source("d.zed", dup_src, CompileConfig::default()).unwrap();
    let err_dup = verify_rename_capture_safe(&RenameVerifyInput {
        source: dup_src,
        orig_resolved: &u_d.staged.resolved,
        orig_interner: &u_d.interner,
        targets: &BTreeSet::new(),
        old: "f",
        new: "g",
        edits: &[(7, 8, "g".to_owned())],
        sites: &[RenameSite {
            start: 7,
            end: 8,
            is_def: true,
            is_pun: false,
        }],
    });
    assert!(err_dup.is_err());

    // 5. agent_edit_sib early-return branches (cycle error, missing target unit, missing symbol).
    let cyc_a = tmp.dir.join("ca.zed");
    let cyc_b = tmp.dir.join("cb.zed");
    fs::write(&cyc_a, "import cb.{b};\na() -> int = b();\n").unwrap();
    fs::write(&cyc_b, "import ca.{a};\nb() -> int = a();\n").unwrap();
    assert!(
        plan_sibling_rename(&cyc_a, "cb", "b", "b2")
            .unwrap()
            .is_empty()
    );
    assert!(
        plan_sibling_add_param(&cyc_a, "cb", "b", None, "0")
            .unwrap()
            .is_empty()
    );
    let sib_ok = tmp.dir.join("sib_ok.zed");
    fs::write(&sib_ok, "import base.{k};\nm() -> int = k();\n").unwrap();
    assert!(
        plan_sibling_rename(&sib_ok, "no_unit", "k", "k2")
            .unwrap()
            .is_empty()
    );
    assert!(
        plan_sibling_add_param(&sib_ok, "no_unit", "k", None, "0")
            .unwrap()
            .is_empty()
    );
    assert!(
        plan_sibling_rename(&sib_ok, "base", "no_sym", "k2")
            .unwrap()
            .is_empty()
    );
    assert!(
        plan_sibling_add_param(&sib_ok, "base", "no_sym", None, "0")
            .unwrap()
            .is_empty()
    );

    // 6. oracle_port mismatch arms.
    assert!(verify_port_replay_outputs("int:1", "int:2", b"", b"", b"", b"").is_err());
    assert!(verify_port_replay_outputs("int:1", "int:1", b"", b"", b"e1", b"e2").is_err());
    assert!(verify_print_stdout_tail(b"int:2\n", b"", "int:1", true).is_err());
    assert!(verify_print_stdout_tail(b"bool:true\n", b"", "int:1", false).is_err());

    // 7. pipeline & agent_elf error paths on compile-error unit / missing linked binary.
    let bad_u = compile_source(
        "bad.zed",
        "main() -> int = true;\n",
        CompileConfig::default(),
    )
    .unwrap();
    assert!(run_jit(&bad_u, &RunConfig::default(), None).is_err());
    assert!(build_aot(&bad_u, &BuildConfig::new(tmp.dir.join("no_bin"))).is_err());
    let host = zed_rt::MemoryPortHost::new(zed_rt::PortCaps::stdio());
    assert!(run_jit_recorded(&bad_u, &RunConfig::default(), host).is_err());
    let empty_log = zed_rt::ReplayLog::new();
    assert!(replay_jit(&bad_u, empty_log, &RunConfig::default()).is_err());

    let ok_u = compile_source("ok.zed", "main() -> int = 1;\n", CompileConfig::default()).unwrap();
    let ok_obj =
        crate::pipeline::emit_aot_object(&ok_u, &BuildConfig::new(tmp.dir.join("x"))).unwrap();
    assert!(
        verify_standalone_aot_hygiene(&ok_obj.bytes, &tmp.dir.join("missing.bin"), true).is_err()
    );

    // 8. workspace_fs read-only dir error in create_unique_sibling_temp & non-zed file discovery.
    let sub = tmp.dir.join("sub_misc");
    fs::create_dir_all(&sub).unwrap();
    fs::write(sub.join("notes.txt"), "ignore").unwrap();
    let _ = discover_all_zed_units(&tmp.dir);
    let ro_dir = tmp.dir.join("ro_dir");
    fs::create_dir_all(&ro_dir).unwrap();
    fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o555)).unwrap();
    let res_ro = atomic_write_file(&ro_dir.join("out.zed"), b"x");
    fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o755)).unwrap();
    assert!(res_ro.is_err());

    // 9. Final surgical branches across param, ops, pipeline, elf, oracle, oracle_port,
    // size, query_ws, sib, verify, ws, workspace_fs, and shims.
    let bad_param = zed_syntax::ast::Param {
        positional: false,
        name: interner.intern("p"),
        ty: None,
        default: None,
        span: Span::new(FileId(0), BytePos(0), BytePos(20)),
    };
    assert!(
        find_param_list_close(
            "f()",
            Span::new(FileId(0), BytePos(0), BytePos(3)),
            "f",
            std::slice::from_ref(&bad_param),
        )
        .is_err()
    );

    // unit_link_shims: format_rewritten_params fallback (named & empty), emit_one_shim
    // (prelude, non-fn struct, unknown def, method with empty runs).
    let empty_sym = zed_intern::SymId(999_999);
    let syn_p1 = zed_syntax::ast::Param {
        positional: false,
        name: interner.intern("a"),
        ty: None,
        default: None,
        span: Span::synthetic(),
    };
    let syn_p2 = zed_syntax::ast::Param {
        positional: false,
        name: empty_sym,
        ty: None,
        default: None,
        span: Span::synthetic(),
    };
    assert_eq!(
        crate::unit_link_shims::format_rewritten_params(&[syn_p1, syn_p2], "", &[], &interner),
        "a, __p1"
    );
    let shim_p = tmp.dir.join("sh_u.zed");
    fs::write(
        &shim_p,
        "struct S { x: int }\nS.m() -> int = this.x;\nmain() -> int = clamp(1, 0, 2);\n",
    )
    .unwrap();
    let ws_sh = load_workspace_from_file(&shim_p, &PackageConfig::default()).unwrap();
    let res_sh = ws_sh.resolved.as_ref().unwrap();
    let mut rewrites = BTreeMap::new();
    for u in &ws_sh.units {
        rewrites.insert(u.id, (u.source.clone(), Vec::new()));
    }
    for (did, info) in res_sh.defs.iter_enumerated() {
        let nm = ws_sh.interner.resolve_or_empty(info.name);
        if matches!(info.kind, zed_resolve::DefKind::Prelude { is_func: true }) && nm == "clamp" {
            let s = crate::unit_link_shims::emit_one_shim(
                "__zed_ov0_clamp",
                did,
                &ws_sh,
                res_sh,
                &BTreeMap::new(),
                &rewrites,
            );
            assert_eq!(s.len(), 2);
        } else if matches!(info.kind, zed_resolve::DefKind::Struct) && nm == "S" {
            assert!(
                crate::unit_link_shims::emit_one_shim(
                    "__zed_ov0_S",
                    did,
                    &ws_sh,
                    res_sh,
                    &BTreeMap::new(),
                    &rewrites,
                )
                .is_empty()
            );
        } else if matches!(info.kind, zed_resolve::DefKind::Method { .. }) && nm == "m" {
            let s = crate::unit_link_shims::emit_one_shim(
                "__zed_ov0_m",
                did,
                &ws_sh,
                res_sh,
                &BTreeMap::new(),
                &rewrites,
            );
            assert_eq!(s.len(), 1);
        }
    }
    assert!(
        crate::unit_link_shims::emit_one_shim(
            "__zed_ov0_x",
            DefId(999_999),
            &ws_sh,
            res_sh,
            &BTreeMap::new(),
            &rewrites,
        )
        .is_empty()
    );

    // agent_edit_verify helpers: type_last_matches, pat_last_matches, map_orig_span, expr_ident_span_exact.
    let parsed_tp = zed_syntax::parse_module(
        FileId(0),
        "f(x: (int, int)) -> int = match x { (_, v) -> v };\n",
        &mut interner,
    );
    for raw in 0..parsed_tp.arena.type_count() {
        let _ = crate::agent_edit_verify::type_last_matches(
            &parsed_tp.arena,
            zed_syntax::ast::TypeId(raw as u32),
            &interner,
            "int",
        );
    }
    for raw in 0..parsed_tp.arena.pat_count() {
        let _ = crate::agent_edit_verify::pat_last_matches(
            &parsed_tp.arena,
            zed_syntax::ast::PatId(raw as u32),
            &interner,
            "v",
        );
    }
    assert_eq!(
        crate::agent_edit_verify::map_orig_span(&[(10, 20, 10, 20, false)], 5, 5),
        (5, 5)
    );
    assert_eq!(
        crate::agent_edit_verify::expr_ident_span_exact(
            "1",
            &parsed_tp.arena,
            zed_syntax::ast::ExprId(9999),
            &interner,
            "x",
        ),
        None
    );

    // agent_query_ws::strip_unit_mangle & agent_edit_sib::build_orig_selected_map.
    assert_eq!(
        crate::agent_query_ws::strip_unit_mangle("__zed_u0_other"),
        "__zed_u0_other"
    );
    assert!(crate::agent_edit_sel::build_orig_selected_map(None, None, FileId(0)).is_empty());

    // agent_edit_ws::verify_sibling_rename_capture edge paths (cycle & missing target_dotted).
    let ov_empty = BTreeMap::new();
    assert!(
        crate::agent_edit_ws::verify_sibling_rename_capture(
            &crate::agent_edit_ws::SibCaptureCheck {
                sib: &cyc_a,
                target_dotted: "cb",
                old: "b",
                new: "b2",
                rewritten: "import cb.{b2};\na() -> int = b2();\n",
                edits: &[],
                runs: &[],
            },
            &ov_empty,
        )
        .is_ok()
    );
    assert!(
        crate::agent_edit_ws::verify_sibling_rename_capture(
            &crate::agent_edit_ws::SibCaptureCheck {
                sib: &sib_ok,
                target_dotted: "no_such_unit",
                old: "k",
                new: "k2",
                rewritten: "import base.{k};\nm() -> int = k();\n",
                edits: &[],
                runs: &[],
            },
            &ov_empty,
        )
        .is_ok()
    );

    // agent_elf & agent_size synthetic ELF edge cases (big-endian, short shentsize, SHT_NOBITS,
    // .debug_, SHF_WRITE, rodata, undefined non-zed symbol).
    let mut be_elf = vec![0u8; 64];
    be_elf[0..4].copy_from_slice(b"\x7fELF");
    be_elf[4] = 2;
    be_elf[5] = 2; // big-endian
    assert!(crate::agent_elf::inspect_elf64(&be_elf).is_err());
    let mut short_ent = be_elf.clone();
    short_ent[5] = 1;
    short_ent[58..60].copy_from_slice(&32u16.to_le_bytes());
    short_ent[60..62].copy_from_slice(&1u16.to_le_bytes());
    assert!(crate::agent_elf::inspect_elf64(&short_ent).is_err());

    let mut rich = vec![0u8; 64];
    rich[0..4].copy_from_slice(b"\x7fELF");
    rich[4] = 2;
    rich[5] = 1;
    let st = b"\0.strtab\0.debug_info\0.data\0.rodata\0.bss\0.symtab\0puts\0zed_rt_x\0";
    rich.extend_from_slice(st);
    let sym_off = rich.len() as u64;
    // Undefined symbol `puts` (off=47) + `zed_rt_x` (off=52) + zero-size defined `.data` sym
    for (noff, shndx, sz) in [(47u32, 0u16, 0u64), (52, 0, 0), (52, 3, 0)] {
        let mut ent = [0u8; 24];
        ent[0..4].copy_from_slice(&noff.to_le_bytes());
        ent[4] = 0x12;
        ent[6..8].copy_from_slice(&shndx.to_le_bytes());
        ent[16..24].copy_from_slice(&sz.to_le_bytes());
        rich.extend_from_slice(&ent);
    }
    let shoff_r = rich.len() as u64;
    rich[40..48].copy_from_slice(&shoff_r.to_le_bytes());
    rich[58..60].copy_from_slice(&64u16.to_le_bytes());
    rich[60..62].copy_from_slice(&7u16.to_le_bytes());
    rich[62..64].copy_from_slice(&1u16.to_le_bytes());
    let push_h = |b: &mut Vec<u8>, h: (u32, u32, u64), sp: (u64, u64, u32, u64)| {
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
    push_h(&mut rich, (0, 0, 0), (0, 0, 0, 0));
    push_h(&mut rich, (1, 3, 0), (64, st.len() as u64, 0, 0));
    push_h(&mut rich, (9, 1, 0), (64, 8, 0, 0)); // .debug_info
    push_h(&mut rich, (21, 1, 0x3), (64, 8, 0, 0)); // .data (ALLOC|WRITE)
    push_h(&mut rich, (27, 1, 0x2), (64, 8, 0, 0)); // .rodata (ALLOC)
    push_h(&mut rich, (35, 8, 0x3), (64, 16, 0, 0)); // .bss (SHT_NOBITS)
    push_h(&mut rich, (40, 2, 0), (sym_off, 72, 1, 24));
    let sz_rich = crate::agent_size::size_elf_bytes("rich.elf", &rich).unwrap();
    assert!(sz_rich.debug_bytes > 0 && sz_rich.data_bytes > 0 && sz_rich.rodata_bytes > 0);

    // oracle, oracle_port, pipeline, and workspace_fs remaining error branches.
    assert!(crate::oracle::verify_oracle_invariants(2, None, None, "1", "1", "1").is_err());
    assert!(crate::oracle::verify_oracle_invariants(1, None, None, "1", "2", "1").is_err());
    assert!(crate::oracle::verify_oracle_invariants(1, None, None, "1", "1", "2").is_err());
    let boom_u = compile_source(
        "boom.zed",
        "main() -> int | #boom = #boom;\n",
        CompileConfig::default(),
    )
    .unwrap();
    let res_boom = boom_u.residual().unwrap();
    let port_spec = crate::oracle_port::PortAotSpec {
        module: &res_boom.residual_module,
        rc_plan: &res_boom.residual_rc_plan,
        atoms: boom_u.atoms,
        interner: &boom_u.interner,
        caps: zed_rt::PortCaps::stdio(),
    };
    let dir_out = tmp.dir.join("dir_as_bin");
    fs::create_dir_all(&dir_out).unwrap();
    assert!(
        crate::oracle_port::run_port_aot(
            &tmp,
            &port_spec,
            "dir_as_bin",
            zed_codegen::AotOutputMode::Silent,
            true,
        )
        .is_err()
    );
    let empty_mod = zed_zir::ZirModule::new();
    let empty_rc = zed_zir::ModuleRcPlan::default();
    let bad_spec = crate::oracle_port::PortAotSpec {
        module: &empty_mod,
        rc_plan: &empty_rc,
        atoms: boom_u.atoms,
        interner: &boom_u.interner,
        caps: zed_rt::PortCaps::stdio(),
    };
    assert!(
        crate::oracle_port::run_port_aot(
            &tmp,
            &bad_spec,
            "bad_exe",
            zed_codegen::AotOutputMode::Silent,
            true,
        )
        .is_err()
    );
    assert!(crate::pipeline::format_source("bad.zed", "f( = @;").is_err());
    assert!(build_aot(&ok_u, &BuildConfig::new(dir_out)).is_err());

    // workspace_fs::record_dependency_package with malformed nested manifest & outside root.
    let bad_dep = tmp.dir.join("bad_dep");
    fs::create_dir_all(&bad_dep).unwrap();
    fs::write(bad_dep.join("zed.manifest"), "grants = 123;\n").unwrap();
    let mut dep_roots = BTreeMap::new();
    let mut dep_manifests = BTreeMap::new();
    let mut srcs = zed_span::SourceMap::new();
    let mut diags = zed_diag::DiagBag::new();
    crate::workspace_fs::record_dependency_package(
        Some(&tmp.dir),
        &bad_dep,
        &mut dep_roots,
        &mut dep_manifests,
        &mut srcs,
        &mut diags,
    )
    .unwrap();
    assert!(diags.has_errors());
}
