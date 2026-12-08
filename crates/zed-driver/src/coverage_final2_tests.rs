use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;

use zed_diag::DiagBag;
use zed_intern::Interner;
use zed_resolve::Resolution;
use zed_rt::ReplayLog;
use zed_span::{BytePos, FileId, SourceMap, Span};
use zed_syntax::ast::ExprId;
use zed_zir::{ModuleBuilder, plan_module_rc};

use crate::agent_edit::{EditOp, EditOptions, edit_source};
use crate::agent_edit_ops::{find_ident_span_in, find_method_def_ident_span};
use crate::agent_edit_sib::{plan_sibling_add_param, plan_sibling_rename};
use crate::agent_edit_verify::{
    check_res_targets, expr_ident_span_exact, last_path_ident_span, map_orig_span,
};
use crate::agent_edit_ws::{
    SibCaptureCheck, edit_package_file, plan_local_unit_edits, stage_sibling_updates,
    verify_sibling_rename_capture, verify_sibling_workspaces,
};
use crate::agent_json::hash_source_hex;
use crate::agent_query::{QueryMode, query_file};
use crate::agent_query_ws::query_workspace_file;
use crate::agent_size::{size_compiled_unit, size_elf_bytes, size_path};
use crate::oracle::TempDirGuard;
use crate::oracle_port::{replay_encoded_log, verify_print_mode_outputs};
use crate::pipeline::{CompileConfig, RunConfig, compile_source};
use crate::test_runner::{run_tests_file, run_tests_source};
use crate::workspace_fs::{
    atomic_write_file, compute_entry_unit_path, discover_package_root, find_ident_offset,
    load_root_manifest, resolve_unit_file, unit_path_from_file,
};

#[test]
fn cov_final2_oracle_port_size_fs_query_and_tests() {
    let tmp = TempDirGuard::new("cov_f2_a").unwrap();

    // 1. oracle_port: replay_encoded_log (decode err + replay_zir err) & verify_print_mode_outputs.
    let ok_u = compile_source("op.zed", "main() -> int = 1;\n", CompileConfig::default()).unwrap();
    let ok_res = ok_u.residual().unwrap();
    let rcfg = RunConfig::default();
    assert!(
        replay_encoded_log(
            b"bad-rlog",
            &ok_res.residual_module,
            &ok_res.residual_rc_plan,
            ok_u.atoms,
            &ok_u.interner,
            &rcfg,
        )
        .is_err()
    );
    let empty_mod = ModuleBuilder::new().finish();
    let empty_rc = plan_module_rc(&empty_mod).unwrap();
    let empty_enc = ReplayLog::new().encode();
    assert!(
        replay_encoded_log(
            &empty_enc,
            &empty_mod,
            &empty_rc,
            ok_u.atoms,
            &ok_u.interner,
            &rcfg,
        )
        .is_err()
    );
    assert!(verify_print_mode_outputs(b"int:1\n", b"bad", b"", b"ok", "int:1", true).is_err());
    assert!(verify_print_mode_outputs(b"int:2\n", b"ok", b"", b"ok", "int:1", true).is_err());

    // 2. agent_size: size_elf_bytes err, size_compiled_unit err, size_path pkg errors.
    assert!(size_elf_bytes("bad.o", b"not-an-elf").is_err());
    let err_u = compile_source(
        "se.zed",
        "main() -> int = true;\n",
        CompileConfig::default(),
    )
    .unwrap();
    assert!(size_compiled_unit("se.zed", &err_u).is_err());
    let sz_pkg = tmp.dir.join("sz_pkg");
    fs::create_dir_all(&sz_pkg).unwrap();
    fs::write(sz_pkg.join("zed.manifest"), "version = \"0.1.0\";\n").unwrap();
    let bad_p = sz_pkg.join("bad.zed");
    fs::write(&bad_p, "main() -> int = true;\n").unwrap();
    assert!(size_path(&bad_p).is_err());
    let unsup_p = sz_pkg.join("unsup.zed");
    fs::write(
        &unsup_p,
        "f(m: int) -> int = { _ = m::stdout else _ -> 0; 1 };\nmain() -> int = f(0);\n",
    )
    .unwrap();
    assert!(size_path(&unsup_p).is_err());

    // 3. workspace_fs: empty parent, read-only dir temp err, dir manifest err, path helpers.
    assert!(discover_package_root(Path::new("")).is_none());
    assert!(atomic_write_file(Path::new("/"), b"x").is_err());
    let ro_dir = tmp.dir.join("ro_dir");
    fs::create_dir_all(&ro_dir).unwrap();
    fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o555)).unwrap();
    let ro_res = atomic_write_file(&ro_dir.join("out.zed"), b"x");
    fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o755)).unwrap();
    assert!(ro_res.is_err());

    let dir_man = tmp.dir.join("dir_man");
    fs::create_dir_all(dir_man.join("zed.manifest")).unwrap();
    let mut sm = SourceMap::new();
    let mut diags = DiagBag::new();
    assert!(load_root_manifest(Some(&dir_man), &mut sm, &mut diags).is_err());
    assert_eq!(
        compute_entry_unit_path(None, Path::new("/")),
        vec!["main".to_owned()]
    );
    assert!(unit_path_from_file(Path::new("/a"), Path::new("/a")).is_err());
    assert!(unit_path_from_file(Path::new("/a"), Path::new("/a/1bad.zed")).is_err());
    assert_eq!(
        resolve_unit_file(Path::new("/a"), &["sub".to_owned(), "m".to_owned()]),
        Path::new("/a/sub/m.zed")
    );
    assert_eq!(find_ident_offset("a_", "_"), None);

    // 4. agent_query_ws: missing path + unknown handle in workspace.
    assert!(
        query_workspace_file(
            &tmp.dir.join("no_such_q.zed"),
            "",
            &QueryMode::Refs("x".to_owned()),
        )
        .is_err()
    );
    let ok_p = sz_pkg.join("ok.zed");
    fs::write(&ok_p, "main() -> int = 1;\n").unwrap();
    assert!(query_file(&ok_p, &QueryMode::Handle("#deadbeef".to_owned())).is_err());

    // 5. test_runner: standalone file with imports, workspace broken test row, R1-unsupported.
    let solo_imp = tmp.dir.join("solo_imp.zed");
    fs::write(&solo_imp, "import missing_unit;\nmain() -> int = 1;\n").unwrap();
    assert!(run_tests_file(&solo_imp, &rcfg).is_err());
    let bad_row_p = sz_pkg.join("bad_row.zed");
    fs::write(&bad_row_p, "f(x: int) -> int = x;\ntest f { 1 -> true }\n").unwrap();
    assert!(run_tests_file(&bad_row_p, &rcfg).is_err());
    assert!(
        run_tests_source(
            "unsup_t.zed",
            "f(m: int) -> int = { _ = m::stdout else _ -> 0; 1 };\nmain() -> int = f(0);\n",
            &rcfg,
        )
        .is_err()
    );
}

fn mk_opts(hash: &str, op: EditOp, dry_run: bool) -> EditOptions {
    EditOptions {
        expect_hash: hash.to_owned(),
        op,
        dry_run,
        force: false,
    }
}

#[test]
fn cov_final2_edit_ops_verify_sib_ws_and_shims() {
    let tmp = TempDirGuard::new("cov_f2_b").unwrap();

    // 1. agent_edit_ops pure span helpers.
    let sp_ok = Span::new(FileId(0), BytePos(0), BytePos(5));
    assert!(find_ident_span_in("ab", Span::synthetic(), "a").is_none());
    assert!(find_ident_span_in("ab", sp_ok, "a").is_none());
    assert!(find_ident_span_in("hello", sp_ok, "zzz").is_none());
    assert!(find_method_def_ident_span("ab", sp_ok, "m").is_none());
    assert!(find_method_def_ident_span("nodot", sp_ok, "m").is_none());
    assert!(find_method_def_ident_span("a.xyz", sp_ok, "m").is_none());

    // 2. agent_edit_verify: collision, dup, capture, check_res_targets, infix & span helpers.
    let col_src = "f() -> int = 1;\ng() -> int = 2;\n";
    let ren_fg = EditOp::Rename {
        old: "f".to_owned(),
        new: "g".to_owned(),
    };
    assert!(
        edit_source(
            "col.zed",
            col_src,
            &mk_opts(&hash_source_hex(col_src), ren_fg, true)
        )
        .is_err()
    );
    let cap_src = "f() -> int = 1;\ng(x: int) -> int = f() + x;\n";
    let ren_fx = EditOp::Rename {
        old: "f".to_owned(),
        new: "x".to_owned(),
    };
    assert!(
        edit_source(
            "cap.zed",
            cap_src,
            &mk_opts(&hash_source_hex(cap_src), ren_fx, true)
        )
        .is_err()
    );
    let dup_u = compile_source("d.zed", "f() -> int = 1;\n", CompileConfig::default()).unwrap();
    assert!(
        check_res_targets(
            &Resolution::Error,
            &dup_u.staged.resolved,
            &BTreeSet::new(),
            "a",
            "b",
        )
        .is_ok()
    );
    let mut interner = Interner::new();
    let mut arena = zed_syntax::ast::AstArena::default();
    let op_sym = interner.intern("add");
    let lhs = arena.alloc_expr(
        zed_syntax::ast::Expr::Name(op_sym),
        Span::new(FileId(0), BytePos(0), BytePos(1)),
    );
    let rhs = arena.alloc_expr(
        zed_syntax::ast::Expr::Name(op_sym),
        Span::new(FileId(0), BytePos(6), BytePos(7)),
    );
    let inf_ok = arena.alloc_expr(
        zed_syntax::ast::Expr::InfixCall {
            op: op_sym,
            lhs,
            rhs,
        },
        Span::new(FileId(0), BytePos(0), BytePos(7)),
    );
    let inf_bad_lhs = arena.alloc_expr(
        zed_syntax::ast::Expr::InfixCall {
            op: op_sym,
            lhs: ExprId(99),
            rhs,
        },
        Span::new(FileId(0), BytePos(0), BytePos(7)),
    );
    let inf_bad_rhs = arena.alloc_expr(
        zed_syntax::ast::Expr::InfixCall {
            op: op_sym,
            lhs,
            rhs: ExprId(99),
        },
        Span::new(FileId(0), BytePos(0), BytePos(7)),
    );
    let inf_rev = arena.alloc_expr(
        zed_syntax::ast::Expr::InfixCall {
            op: op_sym,
            lhs: rhs,
            rhs: lhs,
        },
        Span::new(FileId(0), BytePos(0), BytePos(7)),
    );
    assert!(expr_ident_span_exact("a", &arena, ExprId(999), &interner, "a").is_none());
    assert!(expr_ident_span_exact("a add b", &arena, inf_ok, &interner, "other").is_none());
    assert!(expr_ident_span_exact("a add b", &arena, inf_ok, &interner, "add").is_some());
    assert!(expr_ident_span_exact("a zzz b", &arena, inf_ok, &interner, "add").is_none());
    assert!(expr_ident_span_exact("a add b", &arena, inf_bad_lhs, &interner, "add").is_none());
    assert!(expr_ident_span_exact("a add b", &arena, inf_bad_rhs, &interner, "add").is_none());
    assert!(expr_ident_span_exact("a add b", &arena, inf_rev, &interner, "add").is_none());
    assert!(last_path_ident_span("a", 0, 99, "a").is_none());
    assert_eq!(map_orig_span(&[(0, 5, 0, 7, true)], 0, 5), (0, 7));

    // 3. agent_edit_sib: missing path errors + sibling pun & struct-import & dep-call map.
    assert!(plan_sibling_rename(&tmp.dir.join("no_sib.zed"), "base", "x", "y").is_err());
    assert!(plan_sibling_add_param(&tmp.dir.join("no_sib.zed"), "base", "x", None, "0").is_err());
    let sib_pkg = tmp.dir.join("sib_pkg");
    fs::create_dir_all(&sib_pkg).unwrap();
    fs::write(sib_pkg.join("zed.manifest"), "version = \"0.1.0\";\n").unwrap();
    let base_p = sib_pkg.join("base.zed");
    fs::write(
        &base_p,
        "struct Base { x: int }\nhelper() -> int = 1;\nval = helper();\n",
    )
    .unwrap();
    let user_p = sib_pkg.join("user.zed");
    fs::write(
        &user_p,
        "\
import base.{Base, val};
struct Sub { import Base, y: int }
take(val: int) -> int = val;
main() -> int = {
    r = { val: };
    s = Sub(x: 1, y: 2);
    r.val + take(val:) + s.x
};
",
    )
    .unwrap();
    let re_val = plan_sibling_rename(&user_p, "base", "val", "val2").unwrap();
    assert!(re_val.len() >= 3);
    let re_base = plan_sibling_rename(&user_p, "base", "Base", "Base2").unwrap();
    assert!(re_base.len() >= 2);

    // 4. agent_edit_ws: canonicalize err, format err, plan_local errs, sibling verify/stage/capture errs, RO write err.
    let ren_ab = EditOp::Rename {
        old: "a".to_owned(),
        new: "b".to_owned(),
    };
    assert!(
        edit_package_file(
            &sib_pkg.join("missing.zed"),
            &sib_pkg,
            &mk_opts("", ren_ab, true)
        )
        .is_err()
    );
    let base_src = fs::read_to_string(&base_p).unwrap();
    let base_hash = hash_source_hex(&base_src);
    assert!(
        edit_package_file(
            &base_p,
            &sib_pkg,
            &mk_opts(
                &base_hash,
                EditOp::ReplaceDecl {
                    name: "helper".to_owned(),
                    body: "helper( -> ;".to_owned()
                },
                true
            )
        )
        .is_err()
    );
    assert!(
        edit_package_file(
            &base_p,
            &sib_pkg,
            &mk_opts(
                &base_hash,
                EditOp::ReplaceDecl {
                    name: "no_such".to_owned(),
                    body: "x() -> int = 1;".to_owned()
                },
                true
            )
        )
        .is_err()
    );
    assert!(
        edit_package_file(
            &base_p,
            &sib_pkg,
            &mk_opts(
                &base_hash,
                EditOp::Rename {
                    old: "no_such".to_owned(),
                    new: "other".to_owned()
                },
                true
            )
        )
        .is_err()
    );
    let r1_unsup = "f(m: int) -> int = { _ = m::stdout else _ -> 0; 1 };\nmain() -> int = f(0);\n";
    assert!(
        plan_local_unit_edits(
            "u.zed",
            r1_unsup,
            &EditOp::Rename {
                old: "f".to_owned(),
                new: "g".to_owned(),
            },
        )
        .is_err()
    );
    let mut bad_ov = BTreeMap::new();
    bad_ov.insert(fs::canonicalize(&user_p).unwrap(), r1_unsup.to_owned());
    assert!(verify_sibling_workspaces(std::slice::from_ref(&user_p), &bad_ov).is_err());

    let (base_decls, _, _) = plan_local_unit_edits(
        "base.zed",
        &base_src,
        &EditOp::Rename {
            old: "val".to_owned(),
            new: "val2".to_owned(),
        },
    )
    .unwrap();
    let mut ov = BTreeMap::new();
    let missing_sib = sib_pkg.join("missing_sib.zed");
    assert!(
        stage_sibling_updates(
            std::slice::from_ref(&missing_sib),
            "base",
            &base_decls,
            &EditOp::Rename {
                old: "val".to_owned(),
                new: "val2".to_owned(),
            },
            &mut ov,
        )
        .is_err()
    );
    assert!(
        stage_sibling_updates(
            std::slice::from_ref(&missing_sib),
            "base",
            &base_decls,
            &EditOp::AddParam {
                func: "no_such_decl".to_owned(),
                param_name: "k".to_owned(),
                param_type: "int".to_owned(),
                default_expr: "0".to_owned(),
            },
            &mut ov,
        )
        .is_err()
    );
    let bad_cap_man = tmp.dir.join("bad_cap_man");
    fs::create_dir_all(&bad_cap_man).unwrap();
    let bad_mf = bad_cap_man.join("zed.manifest");
    fs::write(&bad_mf, "version = \"0.1.0\";\n").unwrap();
    fs::set_permissions(&bad_mf, fs::Permissions::from_mode(0o000)).unwrap();
    let cap_err = verify_sibling_rename_capture(
        &SibCaptureCheck {
            sib: &bad_cap_man.join("s.zed"),
            target_dotted: "base",
            old: "val",
            new: "val2",
            rewritten: "",
            edits: &[],
            runs: &[],
        },
        &ov,
    );
    fs::set_permissions(&bad_mf, fs::Permissions::from_mode(0o644)).unwrap();
    assert!(cap_err.is_err());

    // Read-only dir triggers `atomic_write_file?` Err in `edit_package_file`.
    let ro_pkg = tmp.dir.join("ro_edit_pkg");
    fs::create_dir_all(&ro_pkg).unwrap();
    fs::write(ro_pkg.join("zed.manifest"), "version = \"0.1.0\";\n").unwrap();
    let ro_file = ro_pkg.join("m.zed");
    let ro_src = "main() -> int = 1;\n";
    fs::write(&ro_file, ro_src).unwrap();
    fs::set_permissions(&ro_pkg, fs::Permissions::from_mode(0o555)).unwrap();
    let ro_edit = edit_package_file(
        &ro_file,
        &ro_pkg,
        &EditOptions {
            expect_hash: hash_source_hex(ro_src),
            op: EditOp::ReplaceDecl {
                name: "main".to_owned(),
                body: "main() -> int = 2;".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    );
    fs::set_permissions(&ro_pkg, fs::Permissions::from_mode(0o755)).unwrap();
    assert!(ro_edit.is_err());
}
