//! Batch D coverage closure tests for `zed-driver` production modules.
#![forbid(unsafe_code)]

use std::fs;
use std::path::Path;

use zed_codegen::strategy::{HostEnv, TargetSpec as CodegenTargetSpec};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_resolve::PackageManifest;
use zed_rt::port_mock::MockPortHost;
use zed_rt::ports::PortCaps;
use zed_rt::{RtContext, RtHeap};
use zed_stage::fact_wave::FactWaveCache;
use zed_syntax::SyntaxMode;

use crate::agent_dev::{dev_snapshot_file, dev_snapshot_source};
use crate::agent_edit::{EditOp, EditOptions, edit_source};
use crate::agent_query::{QueryMode, query_file, query_source};
use crate::agent_targets_triples::{ALL_RELEASE_TARGET_TRIPLES, BuildEnv, ReleaseTargetTriple};
use crate::dirty_cone::{DirtyConeEngine, DirtyConeGraph};
use crate::doc_site::{
    DocSiteConfig, DocWorkspace, extract_doc_module_source, verify_doc_workspace,
};
use crate::format_tree::format_path;
use crate::incremental_session::{
    IncrementalSessionConfig, IncrementalUnitInput, IncrementalWorkspaceSession,
};
use crate::interleave_rt::InterleavedDirtyBridge;
use crate::live_debug::{LiveDebugConfig, LiveDebugSession};
use crate::live_eval::{EvalCap, LivePatchCap, LiveTableConfig, ReactivityProfile};
use crate::live_patch::compute_word_digest;
use crate::llvm_oracle::mlir_surface_to_canonical;
use crate::manifest_caps::{audit_foreign_native_bytes, derive_manifest_runtime_policy};
use crate::oracle::wire_norm::normalize_canonical_typed;
use crate::port_replay::record_and_replay_cli;
use crate::prelude::{prepare_source_with_interface, prepare_source_with_prelude};
use crate::prelude_scan::might_reference_prelude_interface;
use crate::rpc_split::{RpcSanitizePolicy, RpcTaintLabel};
use crate::value_codec::{format_word_surface, kernel_to_word, word_to_kernel};
use crate::{CompileConfig, RunConfig, compile_source_with_mode};

#[test]
fn cov_d_small_getters_triples_caps_and_doc_site() {
    for (idx, &t) in ALL_RELEASE_TARGET_TRIPLES.iter().enumerate() {
        assert_eq!(ReleaseTargetTriple::from_index(idx as u8), Some(t));
        assert!(!t.bin_format().is_empty());
        assert!(!t.abi_profile().is_empty());
        assert!(t.ptr_bits() == 32 || t.ptr_bits() == 64);
    }
    assert!(ReleaseTargetTriple::from_index(255).is_none());
    let mut cg = CodegenTargetSpec::default().single_core();
    cg.env = HostEnv::Freestanding;
    let env = BuildEnv::for_triple(ReleaseTargetTriple::X86_64Linux).with_codegen_spec(cg);
    let _ = env.inject_s0_constants("main() -> int = 1;\n");

    for p in [
        ReactivityProfile::Tiny,
        ReactivityProfile::Balanced,
        ReactivityProfile::Throughput,
        ReactivityProfile::Playground,
    ] {
        assert!(p.break_even_threshold(100, 50, 10) >= 1);
        assert_eq!(p.break_even_threshold(100, 10, 50), u64::MAX);
        assert_eq!(p.break_even_threshold(0, 50, 10), 1);
        let cfg = LiveTableConfig::for_profile(p);
        assert!(cfg.effective_jit_threshold() > 0);
    }
    let cap = EvalCap::pure(1, "issuer");
    let lcap = LivePatchCap::new(2, "issuer").with_eval_cap(cap);
    assert_eq!(lcap.grant_id(), 2);

    let m = PackageManifest {
        options: vec!["allow_ffi_ctor=libx".to_owned()],
        ..PackageManifest::default()
    };
    let _ = derive_manifest_runtime_policy(&m, &[vec!["a".to_owned()]], Path::new("."));
    let _ = audit_foreign_native_bytes("libx", &[], true, Some(&m));

    let dcfg = DocSiteConfig::default();
    let m1 = extract_doc_module_source(
        "a",
        "a.m1",
        "m1.zed",
        "/// See {@link missing_sym} and {@eval 1 + 2} and {@eval 1 + } and {@link\n\
         f() -> int = 1;\n",
        dcfg.clone(),
    )
    .unwrap();
    let m2 = extract_doc_module_source(
        "a",
        "a.m0",
        "m0.zed",
        "/// Clean doc.\ng() -> int = 2;\n",
        dcfg,
    )
    .unwrap();
    let ws = DocWorkspace::from_modules(vec![m1, m2]);
    assert_eq!(ws.modules[0].mod_path, "a.m0");
    let rep = verify_doc_workspace(&ws, SyntaxMode::DotAssign).unwrap();
    assert!(!rep.errors.is_empty());
}

#[test]
fn cov_d_value_codec_digest_format_tree_and_rpc_sanitize() {
    let mut ctx = RtContext::new(4096);
    let interner = Interner::new();
    let iv_val = Value::IntervalSet(vec![(1, 5), (10, 20)]);
    let iv_word = kernel_to_word(&mut ctx, &iv_val).unwrap();
    let rt_back = word_to_kernel(&ctx, iv_word.as_ref(&ctx.heap).unwrap()).unwrap();
    assert_eq!(rt_back, iv_val);
    let surf = format_word_surface(&ctx, iv_word.as_ref(&ctx.heap).unwrap(), &interner);
    assert!(!surf.is_empty());
    let _ = compute_word_digest(&ctx.heap, &iv_word);
    ctx.heap.release(iv_word).unwrap();

    let b_word = ctx
        .heap
        .alloc_bytes_owned(b"hello world 1234567890")
        .unwrap();
    let _ = word_to_kernel(&ctx, b_word.as_ref(&ctx.heap).unwrap()).unwrap();
    let _ = compute_word_digest(&ctx.heap, &b_word);
    ctx.heap.release(b_word).unwrap();

    let flat_i_val = Value::Tuple(vec![Value::Int(1.into()), Value::Int(2.into())]);
    let fi_o = kernel_to_word(&mut ctx, &flat_i_val).unwrap();
    let _ = compute_word_digest(&ctx.heap, &fi_o);
    ctx.heap.release(fi_o).unwrap();

    let flat_f_val = Value::Tuple(vec![
        Value::F64(zed_num::CanonF64::new(1.5)),
        Value::F64(zed_num::CanonF64::new(2.5)),
    ]);
    let ff_o = kernel_to_word(&mut ctx, &flat_f_val).unwrap();
    let _ = compute_word_digest(&ctx.heap, &ff_o);
    ctx.heap.release(ff_o).unwrap();

    let _ = (RpcTaintLabel::Untrusted, RpcSanitizePolicy::default());

    let dir = std::env::temp_dir().join("zed_cov_d_fmt_tree");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("dirty.zed"), "f(x:int)->int=x+1;\n").unwrap();
    let rep_chk = format_path(&dir, true).unwrap();
    assert!(!rep_chk.render_summary(true).is_empty());
    let rep_wr = format_path(&dir, false).unwrap();
    assert!(!rep_wr.render_summary(false).is_empty());
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cov_d_agent_edit_dev_query_and_prelude() {
    let src = "struct S { a: int }\nf(x: int) -> int = x + 1;\nmain() -> int = f(2);\n";
    let bad_param_cases = [
        ("f", "123bad", "int", "0"),
        ("f", "y", "int", "   "),
        ("S", "y", "int", "0"),
        ("f", "x", "int", "0"),
        ("missing_fn", "y", "int", "0"),
    ];
    for (func, pname, pty, def) in bad_param_cases {
        let opts = EditOptions {
            op: EditOp::AddParam {
                func: func.to_owned(),
                param_name: pname.to_owned(),
                param_type: pty.to_owned(),
                default_expr: def.to_owned(),
            },
            dry_run: true,
            expect_hash: String::new(),
            force: true,
        };
        assert!(edit_source("e.zed", src, &opts).is_err());
    }
    for (old, new) in [("123bad", "ok"), ("f", "123bad"), ("no_such_sym", "ok")] {
        let opts = EditOptions {
            op: EditOp::Rename {
                old: old.to_owned(),
                new: new.to_owned(),
            },
            dry_run: true,
            expect_hash: String::new(),
            force: true,
        };
        assert!(edit_source("e.zed", src, &opts).is_err());
    }

    let dir = std::env::temp_dir().join("zed_cov_d_agent");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let fpath = dir.join("m.zed");
    fs::write(&fpath, src).unwrap();
    let snap = dev_snapshot_file(&fpath).unwrap();
    assert!(!snap.symbols.is_empty());
    let _ = dev_snapshot_source("bad.zed", "broken syntax {{{");
    let _ = query_file(&fpath, &QueryMode::Refs("f".to_owned()));
    let _ = query_source("m.zed", src, &QueryMode::Duplicates);
    let _ = fs::remove_dir_all(&dir);

    let emb_iface = zed_resolve::build_embedded_prelude_interface();
    let p_src = "main() -> f64 = sin(1.0);\n";
    let _ = might_reference_prelude_interface(p_src, &emb_iface);
    let _ = might_reference_prelude_interface("main() -> int = 1;\n", &emb_iface);
    let _ = prepare_source_with_prelude(p_src, true);
    let _ = prepare_source_with_interface(p_src, true, SyntaxMode::Legacy, &emb_iface);
    let _ =
        prepare_source_with_interface("main() -> int = 1;\n", true, SyntaxMode::Legacy, &emb_iface);
}

#[test]
fn cov_d_dirty_cone_interleave_live_debug_and_incremental() {
    let g = DirtyConeGraph::new(Vec::new(), Vec::new()).unwrap();
    let eng = DirtyConeEngine::new(g);
    let _ = eng.arena();
    let mut heap = RtHeap::new();

    let fwc = FactWaveCache::default();
    if let Ok(mut bridge) = InterleavedDirtyBridge::from_fact_cache(&fwc) {
        let _ = bridge.stats();
        let _ = bridge.release_all(&mut heap);
    }

    let mut sess = LiveDebugSession::new(LiveDebugConfig::default());
    assert!(sess.timeline().is_none());
    let _ = sess.record_run(
        "dbg.zed",
        "main() -> f64 = 1.0 + 2.0;\n",
        0,
        &[],
        MockPortHost::new(PortCaps::deny_all()),
    );
    if let Some(tl) = sess.timeline() {
        let _ = tl.seek_checkpoint_o1(0);
    }

    let units = vec![IncrementalUnitInput {
        name: "a.zed".to_owned(),
        source: "f(x: int) -> int = x + 1;\n".to_owned(),
        deps: Vec::new(),
    }];
    if let Ok((inc, _)) =
        IncrementalWorkspaceSession::from_units(units, IncrementalSessionConfig::default())
    {
        let _ = inc.unit_symbol_queries("a.zed");
        let _ = inc.unit_export_fingerprints("a.zed");
        let _ = inc.unit_symbol_queries("missing.zed");
        let _ = inc.unit_export_fingerprints("missing.zed");
        let _ = inc.close();
    }
}

#[test]
fn cov_d_wire_norm_surface_and_port_replay() {
    let src = "f_unit() -> () = ();\n\
               f_bool() -> bool = false;\n\
               f_f64() -> f64 = 1.5;\n\
               f_arr() -> [int] = [];\n\
               f_set() -> Set(int) = { 1 };\n\
               f_map() -> Map(int, bool) = { 1 => true };\n\
               f_rec() -> { a: int, b: bool } = { a: 1, b: true };\n";
    let unit =
        compile_source_with_mode("wn.zed", src, CompileConfig::default(), SyntaxMode::Legacy)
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
    let t_unit = ret_of("f_unit");
    let t_bool = ret_of("f_bool");
    let t_f64 = ret_of("f_f64");
    let t_arr = ret_of("f_arr");
    let t_set = ret_of("f_set");
    let t_map = ret_of("f_map");
    let t_rec = ret_of("f_rec");

    assert_eq!(
        mlir_surface_to_canonical("()", t_unit, arena, interner).unwrap(),
        "unit"
    );
    assert_eq!(
        mlir_surface_to_canonical("false", t_bool, arena, interner).unwrap(),
        "bool:false"
    );
    assert!(mlir_surface_to_canonical("nan", t_f64, arena, interner).is_ok());
    assert!(mlir_surface_to_canonical("not_a_float", t_f64, arena, interner).is_err());
    assert!(mlir_surface_to_canonical("[]", t_arr, arena, interner).is_ok());

    for (canon, ty) in [
        ("arr:[]", t_arr),
        ("set:{}", t_set),
        ("set:{int:1,int:2}", t_set),
        ("map:{}", t_map),
        ("map:{int:1=>bool:true}", t_map),
        ("rec:{a:int:1,b:bool:true}", t_rec),
        ("rec:{}", t_rec),
    ] {
        let _ = normalize_canonical_typed(canon, ty, arena, 0);
    }

    let cli_unit = compile_source_with_mode(
        "cli_rep.zed",
        "main() -> int = 42;\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )
    .unwrap();
    let _ = record_and_replay_cli(
        &cli_unit,
        &["prog", "arg1"],
        &RunConfig::default(),
        MockPortHost::new(PortCaps::deny_all()),
    );
}
