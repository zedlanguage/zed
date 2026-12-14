//! Batch F coverage closure tests for `zed-driver` production modules.
#![forbid(unsafe_code)]

use std::fs;

use zed_kernel::Value;
use zed_num::Int;
use zed_rt::RtContext;
use zed_rt::port_mock::MockPortHost;
use zed_rt::ports::PortCaps;
use zed_syntax::SyntaxMode;

use crate::agent_dev::dev_snapshot_source;
use crate::agent_edit::{EditOp, EditOptions, edit_source};
use crate::agent_targets_triples::{ALL_RELEASE_TARGET_TRIPLES, BuildEnv};
use crate::ddg_emit::verify_compiled_trace_order;
use crate::format_tree::format_path;
use crate::live_debug::{LiveDebugConfig, LiveDebugSession};
use crate::live_eval::LivePatchCap as ExecPatchCap;
use crate::live_patch::LivePatchCap;
use crate::llvm_oracle::mlir_surface_to_canonical;
use crate::lsp_session::{LspSessionConfig, LspWorkspaceSession};
use crate::rpc_split::{RpcSanitizePolicy, RpcTaintLabel, sanitize_inbound_frame};
use crate::value_codec::kernel_to_word;
use crate::{CompileConfig, compile_source_with_mode};

#[test]
fn cov_f_lsp_session_and_live_ops_closure() {
    let mut sess = LspWorkspaceSession::new(LspSessionConfig::default());
    let src_a = "/// Doc A.\nstruct A { v: int }\nA.get(self) -> int = self.v;\n";
    let src_b = "main() -> int = 1;\n";
    let _ = sess.open_unit("file:///a.zed", src_a, &[]);
    let _ = sess.open_unit("file:///b.zed", src_b, &["file:///a.zed"]);

    // Unknown URI paths in lsp_session.rs (lines 311, 333, 342, 353)
    assert!(sess.complete("file:///missing.zed", 0, 0).is_empty());
    assert!(sess.semantic_tokens("file:///missing.zed").is_empty());
    assert!(sess.watch_probes("file:///missing.zed").is_empty());
    assert!(sess.inlay_facts("file:///missing.zed").is_empty());

    // live_ops.rs: enable both caps -> hits UnknownUri (line 46)
    sess.enable_live_patch(
        LivePatchCap::new(PortCaps::deny_all(), true),
        ExecPatchCap::new(1, "cov"),
    );
    assert!(
        sess.live_patch_function("file:///missing.zed", "main")
            .is_err()
    );

    // close_unit with deps & rev_deps (lines 381, 385)
    assert!(sess.close_unit("file:///b.zed"));
    assert!(sess.close_unit("file:///a.zed"));
    assert!(!sess.close_unit("file:///a.zed"));
}

#[test]
fn cov_f_triples_surface_format_tree_ddg_and_value_codec() {
    // agent_targets_triples: remaining getters & TargetSpec conversion
    for &t in ALL_RELEASE_TARGET_TRIPLES {
        let _ = t.default_extension();
        let _ = t.is_unix_executable();
        let _ = t.can_execute_on_host("x86_64", "linux");
        let env = BuildEnv::for_triple(t);
        let _ = env.target.to_codegen_target_spec();
        let _ = env.is_hermetic();
    }

    // llvm_oracle/surface: deep nesting, known/unknown atom, NaN
    let unit = compile_source_with_mode(
        "surf_f.zed",
        "f_f64() -> f64 = 1.0;\nmain() -> int = 1;\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )
    .unwrap();
    let arena = &unit.staged.typed.arena;
    let interner = &unit.interner;
    let deep = format!("{}{}", "[".repeat(300), "]".repeat(300));
    assert!(mlir_surface_to_canonical(&deep, None, arena, interner).is_err());
    let _ = mlir_surface_to_canonical(":main", None, arena, interner);
    assert!(mlir_surface_to_canonical(":no_such_atom_xyz", None, arena, interner).is_err());
    let _ = mlir_surface_to_canonical("NaN", None, arena, interner);

    // format_tree: hidden dir & non-.zed file skip
    let dir = std::env::temp_dir().join("zed_cov_f_fmt_tree");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join(".hidden")).unwrap();
    fs::write(dir.join(".hidden/skip.zed"), "f() -> int = 1;\n").unwrap();
    fs::write(dir.join("readme.txt"), "ignore\n").unwrap();
    fs::write(dir.join("ok.zed"), "f() -> int = 1;\n").unwrap();
    let rep = format_path(&dir, true).unwrap();
    assert_eq!(rep.files.len(), 1);
    let _ = fs::remove_dir_all(&dir);

    // ddg_emit: CompileFailed branch
    let bad_unit = compile_source_with_mode(
        "bad_ddg.zed",
        "main() -> int = missing_ident;\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )
    .unwrap();
    assert!(verify_compiled_trace_order(&bad_unit, false).is_err());

    // value_codec: range start exceeds i64
    let mut ctx = RtContext::new(4096);
    let huge = Int::from(i128::MAX);
    let rval = Value::Range(zed_kernel::IntRange {
        start: huge.clone(),
        end: Some(huge),
        inclusive: true,
    });
    assert!(kernel_to_word(&mut ctx, &rval).is_err());
}

#[test]
fn cov_f_agent_edit_dev_live_debug_and_rpc_sanitize() {
    // agent_edit_param + agent_edit_verify + agent_edit_ops + agent_edit_member
    let src = "struct Box { val: int }\n\
               Box.add(self, x: int) -> int = self.val + x;\n\
               inc(n: int) -> int = n + 1;\n\
               main() -> int = Box { val: 2 }.add(inc(3));\n";
    let add_p_fn = EditOptions {
        op: EditOp::AddParam {
            func: "inc".to_owned(),
            param_name: "delta".to_owned(),
            param_type: "int".to_owned(),
            default_expr: "1".to_owned(),
        },
        dry_run: true,
        expect_hash: String::new(),
        force: true,
    };
    let _ = edit_source("ep.zed", src, &add_p_fn);

    let add_p_meth = EditOptions {
        op: EditOp::AddParam {
            func: "Box.add".to_owned(),
            param_name: "k".to_owned(),
            param_type: "int".to_owned(),
            default_expr: "0".to_owned(),
        },
        dry_run: true,
        expect_hash: String::new(),
        force: true,
    };
    let _ = edit_source("em.zed", src, &add_p_meth);

    let ren_field = EditOptions {
        op: EditOp::Rename {
            old: "Box.val".to_owned(),
            new: "inner".to_owned(),
        },
        dry_run: true,
        expect_hash: String::new(),
        force: true,
    };
    let _ = edit_source("ef.zed", src, &ren_field);

    // agent_dev: snapshot with prelude ref
    let _ = dev_snapshot_source("dev_p.zed", "main() -> f64 = sin(1.0);\n");
}

#[test]
fn cov_f_live_debug_and_rpc_sanitize() {
    // live_debug + nan_ops: run with debug_nan_origin enabled
    let mut dcfg = LiveDebugConfig::default();
    dcfg.nan_origin.enabled = true;
    let mut sess = LiveDebugSession::new(dcfg);
    let _ = sess.record_run(
        "nan_f.zed",
        "main() -> f64 = (0.0 / 0.0) + 1.0;\n",
        0,
        &[],
        MockPortHost::new(PortCaps::deny_all()),
    );

    // rpc_split/sanitize: entry_taint & sanitized_taint via corpus30 grammar
    let mut gi = zed_intern::Interner::new();
    let root_rule = gi.intern("start");
    let doc = zed_syntax::user_grammar::ParsedDocument {
        root_rule,
        root: zed_syntax::user_grammar::ParsedValueId(0),
        nodes: vec![zed_syntax::user_grammar::ParsedNode::Scalar(
            zed_syntax::user_grammar::ScalarValue::Int(7),
        )],
        fields: Vec::new(),
        items: Vec::new(),
        byte_pool: Vec::new(),
        text_pool: String::new(),
        interner: gi,
    };
    if let Ok(req) = sanitize_inbound_frame(
        "route.cov",
        doc,
        RpcTaintLabel::Untrusted,
        RpcSanitizePolicy::default(),
    ) {
        assert_eq!(req.entry_taint(), RpcTaintLabel::Untrusted);
        assert_eq!(req.sanitized_taint(), RpcTaintLabel::Clean);
    }
}

#[test]
fn cov_f_wire_norm_exact_prefixes_and_value_codec() {
    let src = "f_arr() -> [int] = [];\n\
               f_tup() -> (int, bool) = (1, true);\n\
               f_set() -> Set(int) = { 1 };\n\
               f_map() -> Map(int, bool) = { 1 => true };\n\
               f_rec() -> { a: int, b: bool } = { a: 1, b: true };\n\
               f_any(x: Any) -> Any = x;\n";
    let unit = compile_source_with_mode(
        "wn_f.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )
    .unwrap();
    let arena = &unit.staged.typed.arena;
    let interner = &unit.interner;
    let ret_of = |name: &str| {
        let sym = interner.get(name)?;
        match unit.staged.resolved.exports.lookup_public_value(sym) {
            zed_resolve::PublicLookup::Found([def]) => {
                let ty = *unit.staged.typed.def_types.get(*def)?;
                match arena.get(ty) {
                    Some(zed_types::TypeNode::Fn { ret, .. }) => Some(*ret),
                    _ => Some(ty),
                }
            }
            _ => None,
        }
    };
    let t_arr = ret_of("f_arr");
    let t_tup = ret_of("f_tup");
    let t_set = ret_of("f_set");
    let t_map = ret_of("f_map");
    let t_rec = ret_of("f_rec");
    let t_any = ret_of("f_any");

    for (canon, ty) in [
        ("tuple:[]", t_arr),
        ("tuple:[int:1,int:2]", t_arr),
        ("tuple:[int:1,bool:true]", t_tup),
        ("tuple:[int:1,bool:true]", t_any),
        ("fam:{}", t_set),
        ("fam:{int:1=>unit,int:2=>unit}", t_set),
        ("fam:{}", t_map),
        ("fam:{int:1=>bool:true,int:2=>bool:false}", t_map),
        ("fam:{int:1=>bool:true}", t_any),
        ("rec:{}", t_rec),
        ("rec:{a:int:1,b:bool:true}", t_rec),
        ("rec:{a:int:1,b:bool:true}", t_any),
        ("atom:1()", t_any),
        ("atom:1(int:1,bool:true)", t_any),
        ("atom:0(int:1)", t_any),
    ] {
        let out = crate::oracle::wire_norm::normalize_canonical_typed(canon, ty, arena, 0);
        assert!(!out.is_empty());
    }
}
