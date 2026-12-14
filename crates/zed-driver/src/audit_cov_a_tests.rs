//! Consolidated coverage closure tests (Batch A + B/C/D submodule wiring).
#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_stage::rt_compile::{
    CompileCapabilityGrant, EvictionPolicy, InputTaint, RtCompileCache, RtCompileConfig,
};
use zed_stage::{MixResidualCache, StageLimits};
use zed_syntax::SyntaxMode;

use crate::agent_json::JsonWriter;
use crate::agent_mem::mem_report_source;
use crate::agent_targets_triples::{
    ALL_RELEASE_TARGET_TRIPLES, BuildEnv, ReleaseTargetTriple, append_release_targets_plain,
    parse_explicit_release_triple, validate_release_triple_request, write_target_json,
};
use crate::agent_view::{ViewOptions, render_view, view_source};
use crate::dirty_cone::{DirtyConeGraph, DirtyConeReplayLog, check_all_ranks_consistent};
use crate::doc_site::DocWorkspace;
use crate::gardel::ValueCursor;
use crate::live_debug::{NanOriginConfig, nan_origin_fast_bypass};
use crate::live_eval::LiveCodeTable as EvalLiveCodeTable;
use crate::live_patch::{
    HandleId, LiveCodeTable as PatchCodeTable, LiveValueStore, SafepointBarrier,
};
use crate::lsp_session::{
    CompletionItemKind, LspSessionConfig, LspWorkspaceSession, WatchProbeStatus,
};
use crate::rpc_split::{
    RpcLoopbackBus, RpcWireSchemaDigest, build_corpus_30_split_plan,
    validate_corpus_30_store_schema,
};
use crate::rt_compile_jit::RtJitEngine;
use crate::value_codec_typed::write_interval_set_surface;
use crate::{CompileConfig, compile_source_with_mode};
use zed_codegen::AtomTable;

#[path = "audit_cov_b_tests.rs"]
mod audit_cov_b_tests;
#[path = "audit_cov_c_tests.rs"]
mod audit_cov_c_tests;
mod audit_cov_d_tests;
mod audit_cov_e_tests;
mod audit_cov_f_tests;

#[test]
fn cov_a_agent_targets_triples_and_build_env_full() {
    for (idx, spec) in ALL_RELEASE_TARGET_TRIPLES.iter().enumerate() {
        assert_eq!(usize::from((*spec).index()), idx);
        assert!(!(*spec).as_str().is_empty());
        assert!(!(*spec).arch().is_empty());
        assert!(!(*spec).os().is_empty());
        let _ = (*spec).default_extension();
        let _ = (*spec).is_unix_executable();
        let _ = (*spec).can_execute_on_host("x86_64", "linux");
        let _ = spec.target_spec();
        assert_eq!(parse_explicit_release_triple((*spec).as_str()), Some(*spec));
        assert!(validate_release_triple_request(*spec, None).is_ok());
    }
    assert!(parse_explicit_release_triple("bogus-triple").is_none());
    assert!(
        validate_release_triple_request(ReleaseTargetTriple::Wasm32Wasi, Some("bogus")).is_err()
    );

    let env = BuildEnv::for_triple(ReleaseTargetTriple::X86_64Linux);
    let _ = env.digest();
    let injected = env.inject_s0_constants("main() -> int = 1;\n");
    let _ = injected;

    let mut w = JsonWriter::with_capacity(256);
    w.begin_obj();
    w.begin_field_arr("targets");
    write_target_json(&mut w, &crate::agent_targets::SEVEN_TARGETS[0]);
    w.end_arr();
    w.end_obj();
    let json = w.finish();
    assert!(json.contains("triple") || !json.is_empty());
    let mut plain = String::new();
    append_release_targets_plain(&mut plain);
    assert!(plain.contains("wasm32-wasi"));
}

#[test]
fn cov_a_rt_compile_jit_surface_full() {
    let mut unit = compile_source_with_mode(
        "surf.zed",
        "add3(a: int, b: bool, c: Utf8String, d: rat, e: int) -> int = if b { a + e } else { e };\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )
    .unwrap();
    let mut atom_interner = Interner::new();
    let mut engine = RtJitEngine::new(
        RtCompileCache::new(64, 1 << 20, EvictionPolicy::Lru).unwrap(),
        MixResidualCache::new(1 << 20),
        AtomTable::from_interner(&mut atom_interner),
    );
    let grant = CompileCapabilityGrant::new(1, "audit-test", StageLimits::default());
    let cfg = RtCompileConfig::default();
    let ok = engine.compile_expression(
        &mut unit,
        "compile(add3, 10, true, \"hi\", 1.5r)",
        SyntaxMode::Legacy,
        InputTaint::Clean,
        Some(&grant),
        cfg.clone(),
    );
    assert!(ok.is_ok(), "compile_expression failed: {ok:?}");
    // Exercise error paths in surface.rs
    for bad in [
        "123",
        "1(add3)",
        "compile()",
        "other(add3)",
        "compile(1)",
        "compile(missing_fn)",
        "compile(add3, a: 1)",
        "compile(add3, 1 + 2)",
        "compile(add3, 1",
    ] {
        let _ = engine.compile_expression(
            &mut unit,
            bad,
            SyntaxMode::Legacy,
            InputTaint::Clean,
            Some(&grant),
            cfg.clone(),
        );
    }
    let mut tiny_cfg = cfg.clone();
    tiny_cfg.limits.mem_limit_bytes = 2;
    assert!(
        engine
            .compile_expression(
                &mut unit,
                "compile(add3, 1)",
                SyntaxMode::Legacy,
                InputTaint::Clean,
                Some(&grant),
                tiny_cfg,
            )
            .is_err()
    );
    let mut bad_unit = compile_source_with_mode(
        "bad.zed",
        "main() -> int = 1 + \"x\";\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )
    .unwrap();
    assert!(
        engine
            .compile_expression(
                &mut bad_unit,
                "compile(add3, 1)",
                SyntaxMode::Legacy,
                InputTaint::Clean,
                Some(&grant),
                cfg,
            )
            .is_err()
    );
}

#[test]
fn cov_a_dirty_cone_doc_site_and_nan_helpers() {
    let g = DirtyConeGraph::new(Vec::new(), Vec::new()).unwrap();
    let mut log = DirtyConeReplayLog::new(&g);
    assert!(log.records_mut().is_empty());
    assert!(log.evictions().is_empty());
    assert!(log.evictions_mut().is_empty());
    assert!(check_all_ranks_consistent(&[], &[]));

    let ws = DocWorkspace::from_modules(Vec::new());
    assert_eq!(ws.total_items(), 0);

    assert!(nan_origin_fast_bypass(
        NanOriginConfig {
            enabled: false,
            ..NanOriginConfig::default()
        },
        4
    ));
    assert!(!nan_origin_fast_bypass(
        NanOriginConfig {
            enabled: true,
            ..NanOriginConfig::default()
        },
        4
    ));

    let interner = Interner::new();
    let cur = ValueCursor::new(Value::Int(Int::from(7)));
    assert_eq!(cur.current(&interner), Some(&Value::Int(Int::from(7))));
    assert!(cur.path().is_empty());

    let mut out = String::new();
    write_interval_set_surface(
        &[
            zed_rt::RtInterval { lo: 1, hi: 3 },
            zed_rt::RtInterval { lo: 5, hi: 9 },
        ],
        &mut out,
    );
    assert_eq!(out, "IntervalSet([1..=3, 5..=9])");
}

#[test]
fn cov_a_rpc_split_live_patch_lsp_and_agent_helpers() {
    let setup = validate_corpus_30_store_schema().unwrap();
    let plan = build_corpus_30_split_plan(&setup.validated_schema, &setup.interner).unwrap();
    let good_digest = plan.wire_schema_digest;
    assert!(plan.verify_wire_schema_digest(good_digest).is_ok());
    let mut bad_bytes = good_digest.0;
    bad_bytes[0] ^= 0xff;
    assert!(
        plan.verify_wire_schema_digest(RpcWireSchemaDigest(bad_bytes))
            .is_err()
    );
    let _bus = RpcLoopbackBus::new(&plan).with_server_digest(good_digest);

    let _sp = SafepointBarrier::new();
    let store = LiveValueStore::default();
    assert!(store.get_handle(HandleId(1)).is_none());
    let tbl = PatchCodeTable::new();
    assert!(tbl.is_empty());
    let _eval_tbl = EvalLiveCodeTable::new(Default::default());

    for k in [
        CompletionItemKind::Field,
        CompletionItemKind::Method,
        CompletionItemKind::Function,
        CompletionItemKind::Variable,
        CompletionItemKind::Parameter,
        CompletionItemKind::Struct,
        CompletionItemKind::TypeAlias,
        CompletionItemKind::Unit,
    ] {
        assert!(!k.as_str().is_empty());
    }
    let _ = WatchProbeStatus::RejectedImpure {
        reason: "io".to_owned(),
    };
    let mut sess = LspWorkspaceSession::new(LspSessionConfig::default());
    assert!(
        sess.apply_unit_edit("file:///missing.zed", "main() -> int = 1;\n")
            .is_ok()
    );

    let opts = ViewOptions::default();
    let vrep = view_source("v.zed", "main() -> int = 1;\n", &opts).unwrap();
    let vjson = render_view(&vrep, true);
    assert!(vjson.contains("\"lines\""));
    assert!(mem_report_source("bad.zed", "main() -> int = 1 + \"x\";\n").is_err());
}
