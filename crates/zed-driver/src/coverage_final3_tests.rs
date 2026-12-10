use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::sync::atomic::AtomicU64;

use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_resolve::{DefId, DefKind};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{BindTarget, DeclId, StructField};

use crate::agent_edit::{EditOp, EditOptions, edit_file, edit_source};
use crate::agent_edit_verify::{expr_ident_span_exact, last_path_ident_span};
use crate::agent_edit_ws::{
    discover_own_package_zed_files, find_importing_siblings, format_and_stage_sibling,
    plan_local_unit_edits, read_sibling_source, stage_sibling_updates,
};
use crate::agent_json::hash_source_hex;
use crate::agent_query::{QueryMode, query_file};
use crate::oracle::TempDirGuard;
use crate::pipeline::RunConfig;
use crate::test_runner::{run_tests_file, run_tests_source};
use crate::unit_link::compile_workspace_file;
use crate::unit_link_shims::{
    OverloadShimRegistry, collect_bind_rename_edits, collect_method_header_edit,
    collect_struct_import_edits, emit_one_shim, slice_mapped, slice_method_receiver,
};
use crate::unit_link_ufcs::LinkCtx;
use crate::workspace_fs::create_unique_sibling_temp_with;
use crate::workspace_loader::{PackageConfig, load_workspace_from_file};

#[test]
fn cov_final3_ws_fs_edit_ws_and_shim_branches() {
    let tmp = TempDirGuard::new("cov_f3").unwrap();

    // 1. workspace_fs temp collision retry and exhaustion.
    let probe = tmp.dir.join("probe_tmp.zed");
    let pid = std::process::id();
    let pre = tmp
        .dir
        .join(format!(".zedc-tmp-{pid}-0000000000000000.tmp"));
    fs::write(&pre, b"taken").unwrap();
    let seq = AtomicU64::new(0);
    assert!(create_unique_sibling_temp_with(&probe, 1, &seq).is_err());

    // 2. agent_edit_ws: read_sibling_source error + sibling format/add-param errors.
    assert!(read_sibling_source(&tmp.dir.join("missing_sib.zed")).is_err());
    let e2_dir = tmp.dir.join("e2_ws");
    fs::create_dir_all(&e2_dir).unwrap();
    fs::write(e2_dir.join("zed.manifest"), "version = \"0.1.0\";\n").unwrap();
    let b2_p = e2_dir.join("b.zed");
    let b2_src = "struct Base { x: int }\nv = 1;\nf(x: int) -> int = x;\n";
    fs::write(&b2_p, b2_src).unwrap();
    let u2_p = e2_dir.join("u.zed");
    fs::write(
        &u2_p,
        "import b.{Base, v, f};\nstruct Sub { import Base, y: int }\nPair.sum() -> int = this.first + this.second;\nmain() -> int = f(v) + Pair(first: 1, second: 2).sum();\n",
    )
    .unwrap();
    let (b2_decls, _, _) = plan_local_unit_edits(
        "b.zed",
        b2_src,
        &EditOp::Rename {
            old: "v".to_owned(),
            new: "v2".to_owned(),
        },
    )
    .unwrap();
    let mut ov = BTreeMap::new();
    let _ = stage_sibling_updates(
        std::slice::from_ref(&u2_p),
        "b",
        &b2_decls,
        &EditOp::Rename {
            old: "v".to_owned(),
            new: "1bad((".to_owned(),
        },
        &mut ov,
    );
    assert!(
        stage_sibling_updates(
            std::slice::from_ref(&u2_p),
            "b",
            &b2_decls,
            &EditOp::AddParam {
                func: "f".to_owned(),
                param_name: "k".to_owned(),
                param_type: "int".to_owned(),
                default_expr: "(((".to_owned(),
            },
            &mut ov,
        )
        .is_err()
    );
    assert!(
        stage_sibling_updates(
            &[e2_dir.join("no_sib.zed")],
            "b",
            &b2_decls,
            &EditOp::AddParam {
                func: "f".to_owned(),
                param_name: "k".to_owned(),
                param_type: "int".to_owned(),
                default_expr: "0".to_owned(),
            },
            &mut ov,
        )
        .is_err()
    );

    // 3. unit_link_shims: bind fallback/wildcard-miss/unmangled, prelude receiver lookup,
    //    and struct-import bad span on real `Sub` declaration.
    let loaded_b = load_workspace_from_file(&b2_p, &PackageConfig::default()).unwrap();
    let res_b = loaded_b.resolved.as_ref().unwrap();
    let ub = &loaded_b.units[loaded_b.entry_unit.index()];
    let urb = res_b.units.get(loaded_b.entry_unit).unwrap();
    let sym_v = loaded_b.interner.get("v").unwrap();
    let sym_f = loaded_b.interner.get("f").unwrap();
    let empty_m = BTreeMap::new();
    let empty_u = FastHashSet::default();
    let lctx_b = LinkCtx {
        resolved: res_b,
        graph: &loaded_b.graph,
        interner: &loaded_b.interner,
        mangled: &empty_m,
        unary_mangled: &empty_u,
    };
    let mut b_edits = Vec::new();
    collect_bind_rename_edits(
        (ub.parsed.top_decls[1], ub.parsed.top_decls[1]),
        &[
            BindTarget::Wild,
            BindTarget::Name(sym_v),
            BindTarget::Name(sym_f),
        ],
        ub,
        urb,
        &lctx_b,
        &mut b_edits,
    );
    assert!(b_edits.is_empty());

    let loaded_u = load_workspace_from_file(&u2_p, &PackageConfig::default()).unwrap();
    let res_u = loaded_u.resolved.as_ref().unwrap();
    let uu = &loaded_u.units[loaded_u.entry_unit.index()];
    let uru = res_u.units.get(loaded_u.entry_unit).unwrap();
    let mut mangled_u = BTreeMap::new();
    for (did, info) in res_u.defs.iter_enumerated() {
        if matches!(
            info.kind,
            DefKind::Struct | DefKind::Prelude { is_func: false }
        ) {
            let nm = loaded_u.interner.resolve_or_empty(info.name);
            mangled_u.insert(did, format!("__zed_prel_{nm}"));
        }
    }
    let lctx_u = LinkCtx {
        resolved: res_u,
        graph: &loaded_u.graph,
        interner: &loaded_u.interner,
        mangled: &mangled_u,
        unary_mangled: &empty_u,
    };
    let sym_pair = loaded_u.interner.get("Pair").unwrap();
    let sym_sum = loaded_u.interner.get("sum").unwrap();
    let sym_base = loaded_u.interner.get("Base").unwrap();
    let mut u_edits = Vec::new();
    collect_method_header_edit(
        uu,
        (DeclId(999), DeclId(999)),
        (false, false),
        (sym_pair, sym_sum),
        uru,
        &lctx_u,
        &mut u_edits,
    );
    // Real `Sub` decl with synthetic out-of-bounds `StructField::Import` span triggers None.
    let sub_did = uu.parsed.top_decls[1];
    let bad_imp = vec![StructField::Import {
        path: vec![sym_base],
        args: Vec::new(),
        span: Span::new(FileId(0), BytePos(999), BytePos(1000)),
    }];
    collect_struct_import_edits(DeclId(999), &bad_imp, "short", uru, &lctx_u, &mut u_edits);
    collect_struct_import_edits(sub_did, &bad_imp, "short", uru, &lctx_u, &mut u_edits);
    assert!(u_edits.is_empty());

    // Cover `format_rewritten_params` empty/named fallback, `map_orig_to_out` edit start,
    // and `emit_one_shim` on a 0-param method (`Pair.sum`).
    let mut loc_int = zed_intern::Interner::new();
    let empty_s = loc_int.intern("");
    let named_s = loc_int.intern("arg");
    let synth_params = vec![
        zed_syntax::ast::Param {
            name: empty_s,
            ty: None,
            default: None,
            span: Span::synthetic(),
        },
        zed_syntax::ast::Param {
            name: named_s,
            ty: None,
            default: None,
            span: Span::synthetic(),
        },
    ];
    assert_eq!(
        crate::unit_link_shims::format_rewritten_params(&synth_params, "", &[], &loc_int),
        "__p0, arg"
    );
    assert_eq!(
        crate::unit_link_shims::map_orig_to_out(&[(0, 5, 10, 15, true)], 2, false),
        Some(10)
    );
    let mut rw_u = BTreeMap::new();
    rw_u.insert(
        loaded_u.entry_unit,
        (
            uu.source.clone(),
            vec![(0, uu.source.len(), 0, uu.source.len(), false)],
        ),
    );
    if let Some((mdid, _)) = res_u
        .defs
        .iter_enumerated()
        .find(|(_, i)| matches!(i.kind, DefKind::Method { .. }) && i.unit == loaded_u.entry_unit)
    {
        let shim = crate::unit_link_shims::emit_one_shim(
            "__zed_ov0_sum",
            mdid,
            &loaded_u,
            res_u,
            &mangled_u,
            &rw_u,
        );
        assert!(!shim.is_empty());
    }
}

#[test]
fn cov_final3_shims_and_edit_query_test_edges() {
    let tmp = TempDirGuard::new("cov_f3_b").unwrap();

    // 1. unit_link_shims miss paths, slice helpers, format_and_stage_sibling err, DeclId(999) guards.
    let shim_pkg = tmp.dir.join("shim2_pkg");
    fs::create_dir_all(&shim_pkg).unwrap();
    fs::write(shim_pkg.join("zed.manifest"), "version = \"0.1.0\";\n").unwrap();
    fs::write(shim_pkg.join("b.zed"), "struct Base { x: int }\n").unwrap();
    let shim_main = shim_pkg.join("main.zed");
    fs::write(
        &shim_main,
        "\
import b.{Base};
struct LocalS { y: int }
LocalS.m() -> int = this.y;
local Base.extra(p: int) -> int = this.x + p;
main() -> int = Base(x: 3).extra(4) + LocalS(y: 1).m();
",
    )
    .unwrap();
    let ws = compile_workspace_file(&shim_main, PackageConfig::default()).unwrap();
    assert!(!ws.has_errors());

    let loaded = load_workspace_from_file(&shim_main, &PackageConfig::default()).unwrap();
    let resolved = loaded.resolved.as_ref().unwrap();
    let empty_m = BTreeMap::new();
    let empty_rw = BTreeMap::new();
    assert!(emit_one_shim("s", DefId(9999), &loaded, resolved, &empty_m, &empty_rw).is_empty());
    let (mut param_def, mut fn_def, mut struct_def) = (None, None, None);
    for (did, info) in resolved.defs.iter_enumerated() {
        if info.unit == loaded.entry_unit {
            if matches!(info.kind, DefKind::Param) {
                param_def = Some(did);
            } else if matches!(info.kind, DefKind::Struct) {
                struct_def = Some(did);
            } else if info.is_top && loaded.interner.resolve_or_empty(info.name) == "main" {
                fn_def = Some(did);
            }
        }
    }
    let mut rw = BTreeMap::new();
    rw.insert(
        loaded.entry_unit,
        (
            loaded.units[loaded.entry_unit.index()].source.clone(),
            Vec::new(),
        ),
    );
    if let Some(pd) = param_def {
        assert!(emit_one_shim("s", pd, &loaded, resolved, &empty_m, &rw).is_empty());
    }
    if let Some(fd) = fn_def {
        assert!(emit_one_shim("s", fd, &loaded, resolved, &empty_m, &empty_rw).is_empty());
    }
    if let Some(sd) = struct_def {
        assert!(emit_one_shim("s", sd, &loaded, resolved, &empty_m, &rw).is_empty());
    }
    let runs = vec![(0, 5, 0, 5, false)];
    assert!(
        slice_mapped(
            "hello",
            &runs,
            Span::new(FileId(0), BytePos(9), BytePos(10))
        )
        .is_none()
    );
    assert!(slice_mapped("hello", &runs, Span::new(FileId(0), BytePos(0), BytePos(9))).is_none());
    let entry_arena = &loaded.units[loaded.entry_unit.index()].parsed.arena;
    assert!(slice_method_receiver(entry_arena, DeclId(999), "X", "X.m()", &runs).is_none());
    let first_decl = loaded.units[loaded.entry_unit.index()].parsed.top_decls[0];
    assert!(slice_method_receiver(entry_arena, first_decl, "X", "nodot", &[]).is_none());
    assert!(
        slice_method_receiver(
            entry_arena,
            first_decl,
            "X",
            "nodot",
            &[(0, 50, 0, 5, true)]
        )
        .is_none()
    );
    let mut dummy_ov = BTreeMap::new();
    assert!(format_and_stage_sibling(&shim_main, "bad( -> ;", &mut dummy_ov).is_err());
    let ures = resolved.units.get(loaded.entry_unit).unwrap();
    let sym_b = loaded.interner.get("Base").unwrap();
    let sym_m = loaded.interner.get("extra").unwrap();
    let mut mangled = BTreeMap::new();
    for (did, info) in resolved.defs.iter_enumerated() {
        if matches!(info.kind, DefKind::Struct) {
            mangled.insert(did, "__zed_u1_pub_Base".to_owned());
        }
    }
    let empty_u = FastHashSet::default();
    let lctx = LinkCtx {
        resolved,
        graph: &loaded.graph,
        interner: &loaded.interner,
        mangled: &mangled,
        unary_mangled: &empty_u,
    };
    let mut dummy_edits = Vec::new();
    let eu = &loaded.units[loaded.entry_unit.index()];
    collect_bind_rename_edits(
        (DeclId(999), DeclId(999)),
        &[],
        eu,
        ures,
        &lctx,
        &mut dummy_edits,
    );
    collect_method_header_edit(
        eu,
        (DeclId(999), DeclId(999)),
        (false, false),
        (sym_b, sym_m),
        ures,
        &lctx,
        &mut dummy_edits,
    );
    let mut reg_none = OverloadShimRegistry::default();
    let _ = reg_none.intern("bad", &[DefId(9999)], &mut BTreeSet::new());
    assert!(
        reg_none
            .emit_shims(&loaded, resolved, &mangled, &empty_rw)
            .is_empty()
    );
    assert!(dummy_edits.is_empty());

    // 2. edit_source/edit_file/agent_edit_ws/agent_query_ws/test_runner error edges.
    let bad_call_src = "f(x: int) -> int = x;\nbad() -> int = f(\"nope\");\n";
    let _ = edit_source(
        "bc.zed",
        bad_call_src,
        &EditOptions {
            expect_hash: hash_source_hex(bad_call_src),
            op: EditOp::Rename {
                old: "f".to_owned(),
                new: "f2".to_owned(),
            },
            dry_run: true,
            force: true,
        },
    );
    let mut interner = Interner::new();
    let parsed = zed_syntax::parse_module(FileId(0), "main() -> int = x;\n", &mut interner);
    let eid = zed_syntax::ast::ExprId(0);
    assert!(expr_ident_span_exact("", &parsed.arena, eid, &interner, "x").is_none());
    assert!(last_path_ident_span("a.b", 0, 3, "zzz").is_none());
    assert!(discover_own_package_zed_files(&tmp.dir.join("no_such_pkg_dir")).is_empty());
    assert!(
        find_importing_siblings(&[tmp.dir.join("no_such_sib.zed")], &shim_main, "b").is_empty()
    );
    let main_src = fs::read_to_string(&shim_main).unwrap();
    assert!(
        edit_file(
            &shim_main,
            &EditOptions {
                expect_hash: hash_source_hex(&main_src),
                op: EditOp::AddParam {
                    func: "no_such_fn".to_owned(),
                    param_name: "z".to_owned(),
                    param_type: "int".to_owned(),
                    default_expr: "0".to_owned(),
                },
                dry_run: true,
                force: false,
            },
        )
        .is_err()
    );
    let q_dir = tmp.dir.join("query_ws");
    fs::create_dir_all(&q_dir).unwrap();
    fs::write(q_dir.join("zed.manifest"), "version = \"0.1.0\";\n").unwrap();
    fs::write(
        q_dir.join("lib.zed"),
        "ov(x: int) -> int = x;\nov(x: bool) -> int = 1;\n",
    )
    .unwrap();
    let q_main = q_dir.join("main.zed");
    fs::write(
        &q_main,
        "import lib;\nmain() -> int = lib.ov(\"bad\") + lib.missing();\n",
    )
    .unwrap();
    let _ = query_file(&q_main, &QueryMode::Calls("main".to_owned()));
    let _ = query_file(&q_main, &QueryMode::Refs("ov".to_owned()));
    assert!(run_tests_file(&tmp.dir.join("missing_test.zed"), &RunConfig::default()).is_err());
    let err_main = q_dir.join("bad_main.zed");
    fs::write(&err_main, "bad() -> int = true;\n").unwrap();
    assert!(run_tests_file(&err_main, &RunConfig::default()).is_err());
    assert!(
        run_tests_source(
            "bad_row.zed",
            "f(x: int) -> int = x;\ntest f { 1 -> true }\n",
            &RunConfig::default(),
        )
        .is_err()
    );

    // 3. agent_edit_sel & unit_link_shims::format_source_params edge branches.
    assert!(crate::agent_edit_sel::build_orig_selected_map(None, None, FileId(0)).is_empty());
    let mut loc_i = Interner::new();
    let p_sym = loc_i.intern("x");
    let synth_p = zed_syntax::ast::Param {
        name: p_sym,
        ty: None,
        default: None,
        span: Span::synthetic(),
    };
    assert_eq!(
        crate::unit_link_shims::format_source_params(&[synth_p], "", &loc_i),
        "x"
    );
    // Pattern-only reverse capture in sibling rename (`verify_sibling_rename_capture`).
    let pat_dir = tmp.dir.join("pat_revcap");
    fs::create_dir_all(&pat_dir).unwrap();
    fs::write(pat_dir.join("zed.manifest"), "version = \"0.1.0\";\n").unwrap();
    let p_lib = pat_dir.join("lib.zed");
    fs::write(&p_lib, "struct Beta { a: int }\n").unwrap();
    let p_main = pat_dir.join("main.zed");
    let p_orig = "import lib.{Beta};\nf(x: Any) -> int = match x { Pair(first:, second:) -> first + second, _ -> 0 };\nmain() -> int = Beta(a: 1).a;\n";
    fs::write(&p_main, p_orig).unwrap();
    let mut p_ov = BTreeMap::new();
    p_ov.insert(
        fs::canonicalize(&p_lib).unwrap(),
        "struct Pair { a: int }\n".to_owned(),
    );
    let b1 = p_orig.find("Beta").unwrap();
    let b2 = p_orig.rfind("Beta").unwrap();
    let p_edits = vec![
        (b1, b1 + 4, "Pair".to_owned()),
        (b2, b2 + 4, "Pair".to_owned()),
    ];
    let (p_rew, _, p_runs) =
        crate::unit_link_map::apply_edits_tracked(p_orig, p_edits.clone(), &[]);
    let p_res = crate::agent_edit_sel::verify_sibling_rename_capture(
        &crate::agent_edit_sel::SibCaptureCheck {
            sib: &p_main,
            target_dotted: "lib",
            old: "Beta",
            new: "Pair",
            rewritten: &p_rew,
            edits: &p_edits,
            runs: &p_runs,
        },
        &p_ov,
    );
    assert!(p_res.unwrap_err().to_string().contains("pattern"));
}

#[test]
fn oracle_opt_audit_outcomes_and_remarks_edge_paths() {
    use zed_codegen::{InspectConfig, OptLevel};
    use zed_kernel::Value;
    use zed_num::Int;
    use zed_opt::{PipelineOptConfig, optimize_module};
    use zed_verify::Grade;
    use zed_zir::plan_module_rc;

    use crate::oracle::OracleConfig;
    use crate::oracle_opt::{
        check_r3_opt_audit, ensure_proved_grade, exec_opt_jit, verify_r3_opt_outcomes,
    };
    use crate::pipeline::{CompileConfig, compile_source};
    use crate::remarks::{
        RemarkFilter, inspect_compiled_source, render_unit_opt_remarks,
        render_workspace_diagnostics_with_remarks,
    };
    use crate::unit_link::CompiledWorkspace;
    use crate::{DiagFormat, DriverError};

    // 1. `oracle_opt`: verify_r3_opt_outcomes error and success paths.
    let v1 = Value::Int(Int::from(1));
    let v2 = Value::Int(Int::from(2));
    assert!(verify_r3_opt_outcomes(1, &v1, &v1, "int:1", "int:1", "int:1", "int:1", true).is_ok());
    assert!(verify_r3_opt_outcomes(1, &v1, &v1, "int:1", "int:1", "int:1", "other", false).is_ok());
    assert!(matches!(
        verify_r3_opt_outcomes(2, &v1, &v1, "int:1", "int:1", "int:1", "int:1", true),
        Err(DriverError::OracleMismatch { .. })
    ));
    assert!(matches!(
        verify_r3_opt_outcomes(1, &v1, &v1, "int:1", "int:2", "int:2", "int:1", true),
        Err(DriverError::OracleMismatch { .. })
    ));
    assert!(matches!(
        verify_r3_opt_outcomes(1, &v1, &v1, "int:1", "int:1", "int:2", "int:1", true),
        Err(DriverError::OracleMismatch { .. })
    ));
    assert!(matches!(
        verify_r3_opt_outcomes(1, &v1, &v2, "int:1", "int:1", "int:1", "int:1", true),
        Err(DriverError::OracleMismatch { .. })
    ));
    assert!(matches!(
        verify_r3_opt_outcomes(1, &v1, &v1, "int:1", "int:1", "int:1", "int:2", true),
        Err(DriverError::OracleMismatch { .. })
    ));
    assert!(ensure_proved_grade(Grade::Proved).is_ok());
    assert!(matches!(
        ensure_proved_grade(Grade::Assumed),
        Err(DriverError::OracleMismatch { .. })
    ));

    // 2. `oracle_opt`: tampered combined cert replay fails cleanly + MissingEntry in `exec_opt_jit`.
    let unit = compile_source(
        "opt_unit.zed",
        "main() -> int = 1;\n",
        CompileConfig::default(),
    )
    .expect("compile ok");
    let zir = unit.residual().expect("residual").residual_module.clone();
    let mut opt =
        optimize_module(&zir, &unit.interner, &PipelineOptConfig::default()).expect("opt ok");
    assert!(check_r3_opt_audit(&zir, &opt.module, &opt.cert, &unit.interner, true).is_ok());
    assert!(check_r3_opt_audit(&zir, &opt.module, &opt.cert, &unit.interner, false).is_ok());
    opt.cert.final_addr = zed_hash::Digest::ZERO;
    assert!(matches!(
        check_r3_opt_audit(&zir, &opt.module, &opt.cert, &unit.interner, true),
        Err(DriverError::Runtime(_))
    ));
    let mut no_entry = opt.module.clone();
    no_entry.entry = None;
    let rc = plan_module_rc(&no_entry).expect("rc plan");
    assert!(matches!(
        exec_opt_jit(&unit, &no_entry, &rc, &OracleConfig::default()),
        Err(DriverError::MissingEntry)
    ));

    // 3. `remarks`: empty remarks rendering, compiled=None workspace rendering, and syntax error in inspect.
    let rendered = render_unit_opt_remarks(
        &unit,
        DiagFormat::Plain,
        OptLevel::Speed,
        true,
        RemarkFilter::TailCall,
    )
    .expect("empty remarks ok");
    assert!(rendered.is_empty());

    let empty_ws = CompiledWorkspace {
        workspace: None,
        linked_source: None,
        compiled: None,
        diagnostics: zed_diag::DiagBag::new(),
    };
    let ws_out = render_workspace_diagnostics_with_remarks(
        &empty_ws,
        DiagFormat::Plain,
        OptLevel::Speed,
        true,
        RemarkFilter::All,
    )
    .expect("empty ws remarks ok");
    assert!(ws_out.is_empty());

    let bad_inspect = inspect_compiled_source(
        "bad_inspect.zed",
        "main( = ",
        None,
        &InspectConfig::default(),
    );
    assert!(matches!(
        bad_inspect,
        Err(DriverError::CompileFailed { .. })
    ));

    // Non-empty remarks rendering + missing fn + missing file + VCode=None report rendering.
    let tail_src = "sum_tail(n: int, acc: int) -> int = if n <= 0 { acc } else { sum_tail(n - 1, acc + n) };\nmain() -> int = sum_tail(5, 0);\n";
    let tail_unit = compile_source("tail_rem.zed", tail_src, CompileConfig::default())
        .expect("tail compile ok");
    let non_empty_rem = render_unit_opt_remarks(
        &tail_unit,
        DiagFormat::Plain,
        OptLevel::Speed,
        true,
        RemarkFilter::All,
    )
    .expect("tail remarks ok");
    assert!(!non_empty_rem.is_empty());
    assert!(
        inspect_compiled_source(
            "ok_fn.zed",
            "main() -> int = 1;\n",
            Some("missing_fn"),
            &InspectConfig::default(),
        )
        .is_err()
    );
    assert!(
        crate::remarks::inspect_compiled_file(
            std::path::Path::new("/nonexistent/zed_missing_inspect_file.zed"),
            None,
            &InspectConfig::default(),
        )
        .is_err()
    );
    let clif_infos = inspect_compiled_source(
        "vcode_none.zed",
        "main() -> int = 1;\n",
        Some("main"),
        &InspectConfig::default(),
    )
    .expect("inspect ok");
    let vcode_none_txt =
        crate::remarks::render_inspect_report(&clif_infos, zed_codegen::EmitKind::VCode, false);
    assert!(vcode_none_txt.contains("main"));

    // 4. `oracle_opt`: error propagation paths across kernel/JIT/opt/RC/AOT/leak checks.
    use crate::oracle_opt::{
        R3OptOracleConfig, decode_opt_jit_word, exec_opt_aot, plan_and_verify_opt_rc,
        run_r3_opt_on_zir,
    };

    // Arity mismatch in `exec_opt_jit` (`call_func_owned` err) + missing entry inside `run_r3_opt_on_zir`.
    let unary_unit = compile_source(
        "unary_opt.zed",
        "main(x: int) -> int = x + 1;\n",
        CompileConfig::default(),
    )
    .expect("unary compile");
    let unary_zir = unary_unit
        .residual()
        .expect("unary residual")
        .residual_module
        .clone();
    let unary_rc = plan_module_rc(&unary_zir).expect("unary rc");
    assert!(exec_opt_jit(&unary_unit, &unary_zir, &unary_rc, &OracleConfig::default()).is_err());
    assert!(matches!(
        run_r3_opt_on_zir(
            "r3_no_entry_zir",
            &unit,
            &no_entry,
            &v1,
            "int:1".to_owned(),
            true,
            "int:1".to_owned(),
            1,
            &R3OptOracleConfig::default(),
        ),
        Err(DriverError::MissingEntry)
    ));

    assert!(matches!(
        run_r3_opt_on_zir(
            "r3_parity_err",
            &unit,
            &zir,
            &v1,
            "int:1".to_owned(),
            true,
            "int:999".to_owned(),
            1,
            &R3OptOracleConfig::default(),
        ),
        Err(DriverError::OracleMismatch { .. })
    ));
    let mut bad_zir = zir.clone();
    bad_zir.entry = Some(zed_zir::FuncId(999));
    assert!(
        run_r3_opt_on_zir(
            "r3_bad_zir",
            &unit,
            &bad_zir,
            &v1,
            "int:1".to_owned(),
            true,
            "int:1".to_owned(),
            1,
            &R3OptOracleConfig::default(),
        )
        .is_err()
    );
    assert!(
        exec_opt_aot(
            "r3_no_entry_aot",
            &unit,
            &no_entry,
            &rc,
            &OracleConfig::default(),
        )
        .is_err()
    );
    let mut broken_rc_zir = opt.module.clone();
    if let Some(reg) = broken_rc_zir.regions.get_mut(zed_zir::RegionId(0)) {
        reg.results.push(zed_zir::ValueId(999_999));
    }
    assert!(plan_and_verify_opt_rc(&mut broken_rc_zir).is_err());
    assert!(exec_opt_jit(&unit, &broken_rc_zir, &rc, &OracleConfig::default()).is_err());

    let mut rt_a = zed_rt::RtContext::new(64);
    let mut rt_b = zed_rt::RtContext::new(64);
    let arr_b = rt_b.heap.alloc_array_owned(&[]).expect("alloc b");
    assert!(decode_opt_jit_word(&mut rt_a, arr_b).is_err());
    let arr_a = rt_a.heap.alloc_array_owned(&[]).expect("alloc a");
    let leak_a = rt_a.heap.alloc_array_owned(&[]).expect("alloc leak");
    assert!(decode_opt_jit_word(&mut rt_a, arr_a).is_err());
    let _ = rt_a.heap.release(leak_a);

    // 5. `remarks`: missing residual and invalid-ZIR error propagation in unit/workspace remarks & inspect.
    let mut no_res_unit = compile_source(
        "no_res.zed",
        "main() -> int = 1;\n",
        CompileConfig::default(),
    )
    .expect("compile ok");
    no_res_unit.staged.residual = None;
    assert!(matches!(
        crate::remarks::inspect_compiled_unit(&mut no_res_unit, None, &InspectConfig::default()),
        Err(DriverError::MissingEntry)
    ));
    no_res_unit.staged.elaborated = None;
    assert!(matches!(
        crate::run_jit(
            &no_res_unit,
            &RunConfig {
                use_residual: false,
                ..RunConfig::default()
            },
            None,
        ),
        Err(DriverError::MissingEntry)
    ));
    let fn_unit = compile_source(
        "fn_ret.zed",
        "id(x: int) -> int = x;\nmain() -> (int -> int) = id;\n",
        CompileConfig::default(),
    )
    .expect("compile fn_ret");
    assert!(
        crate::pipeline::run_jit_opt_kernel(&fn_unit, &RunConfig::default(), None, true).is_err()
    );
    let mut broken_res_unit = compile_source(
        "broken_res.zed",
        "main() -> int = 1;\n",
        CompileConfig::default(),
    )
    .expect("compile ok");
    if let Some(res) = broken_res_unit.staged.residual.as_mut() {
        res.residual_module = broken_rc_zir;
    }
    assert!(
        render_unit_opt_remarks(
            &broken_res_unit,
            DiagFormat::Plain,
            OptLevel::Speed,
            true,
            RemarkFilter::All,
        )
        .is_err()
    );
    assert!(
        crate::remarks::inspect_compiled_unit(
            &mut broken_res_unit,
            None,
            &InspectConfig::default(),
        )
        .is_err()
    );
    let broken_ws = CompiledWorkspace {
        workspace: None,
        linked_source: None,
        compiled: Some(broken_res_unit),
        diagnostics: zed_diag::DiagBag::new(),
    };
    assert!(
        render_workspace_diagnostics_with_remarks(
            &broken_ws,
            DiagFormat::Plain,
            OptLevel::Speed,
            true,
            RemarkFilter::All,
        )
        .is_err()
    );
}
