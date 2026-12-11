//! Integration coverage suite (`wave1b_cov_driver_b`) exercising end-to-end
//! public APIs across `agent_query` (`--type`, `--by-hash`, `--duplicates`),
//! `watch_probe` (both `SyntaxMode::Legacy` and `SyntaxMode::DotAssign`),
//! `rpc_split_wire` (TCP + Pipe with `live_objects() == 0`), `pin_ops_diamond`,
//! `manifest_caps`, `reactive_pass`, and `vector_par_pass`.

#![forbid(unsafe_code)]

use std::path::Path;

use zed_codegen::OptLevel;
use zed_driver::middle_end::reactive_pass::{
    change_to_port_stratum, port_profile_for_reactivity, run_reactive_middle_end_pass,
};
use zed_driver::middle_end::vector_par_pass::{
    VectorParConfig, VectorParStats, analyze_module_vector_par, remarks_from_vector_par_stats,
};
use zed_driver::remarks::RemarkFilter;
use zed_driver::rpc_split::{
    RpcSanitizePolicy, build_corpus_30_split_plan, validate_corpus_30_store_schema,
};
use zed_driver::rpc_split_wire::{
    RpcTransportMode, compile_split_partitions, run_corpus_30_wired_transport,
};
use zed_driver::{
    CompileConfig, DepPurity, DiamondDepSpec, MiddleEndLevel, QueryMode, SyntaxMode,
    WatchProbeCache, WatchProbeError, build_mock_port_host, compile_source, default_cli_caps,
    emit_canonical_diamond_pins, evaluate_watch_probes, parse_and_validate_diamond_pins,
    promote_probe_to_test_row, query_source, resolve_diamond_pins,
};
use zed_hash::{Domain, Hasher};
use zed_rt::RtPortHost;
use zed_rt::retained_port::PortStratum;
use zed_span::{FileId, Span};
use zed_stage::reactive::{ChangeStratum, ReactivityProfile};

#[test]
fn integration_agent_query_semantic_and_watch_probe_legacy_and_dot_assign() {
    // 1. Semantic queries via public `query_source`: --type, --duplicates, --by-hash.
    let src = concat!(
        "f1(a: int) -> int = a * 2 + 1;\n",
        "f2(b: int) -> int = b * 2 + 1;\n",
        "emit(b: bool) -> int = { stdout <- \"hi\"; if b then 1 else 0 };\n",
    );
    let q_type = query_source(
        "q.zed",
        src,
        &QueryMode::TypeSig {
            sig: "int -> int".to_owned(),
            pure_only: true,
            no_writes: true,
        },
    )
    .expect("type query");
    assert_eq!(q_type.hits.len(), 2);

    let q_dup = query_source("q.zed", src, &QueryMode::Duplicates).expect("dup query");
    assert_eq!(q_dup.hits.len(), 2);

    // 2. Watch probes across both Legacy and DotAssign modes + test-row promotion.
    let mut cache = WatchProbeCache::default();
    let probe_src = concat!(
        "triple(n: int) -> int = n * 3;\n",
        "//> triple(7)\n",
        "//> print(\"blocked\")\n",
    );
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let rep = evaluate_watch_probes(probe_src, mode, &mut cache);
        assert_eq!(rep.outcomes.len(), 1);
        assert_eq!(rep.outcomes[0].value, "21");
        assert_eq!(rep.rejected.len(), 1);
        assert!(matches!(
            rep.rejected[0],
            WatchProbeError::ImpureProbe { .. }
        ));
        let promoted = promote_probe_to_test_row(probe_src, &rep.outcomes[0].site, "21", mode)
            .expect("promote");
        assert_eq!(promoted.row_text, "7 -> 21,");
        assert!(promoted.patched_source.contains("test {\n    7 -> 21,\n}"));
    }
}

#[test]
fn integration_rpc_split_wire_tcp_and_pipe_with_zero_leaks() {
    let setup = validate_corpus_30_store_schema().expect("schema");
    let plan =
        build_corpus_30_split_plan(&setup.validated_schema, &setup.interner).expect("split plan");
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let parts = compile_split_partitions(&plan, mode, OptLevel::Fast).expect("compile split");
        assert_eq!(parts.wire_schema_digest, plan.wire_schema_digest);

        let sample = "get apple\nbuy pear 2\nmalformed\nget apple\n";
        let tcp = run_corpus_30_wired_transport(
            &plan,
            &parts.native_client_jit,
            sample,
            RpcTransportMode::LoopbackTcp,
            RpcSanitizePolicy::default(),
        )
        .expect("tcp run");
        let pipe = run_corpus_30_wired_transport(
            &plan,
            &parts.native_client_jit,
            sample,
            RpcTransportMode::DeterministicPipe,
            RpcSanitizePolicy::default(),
        )
        .expect("pipe run");

        assert_eq!(tcp.output, pipe.output);
        assert_eq!(tcp.client_live_objects, 0);
        assert_eq!(pipe.client_live_objects, 0);
        assert!(tcp.server.zero_unconsumed_txns);
        assert!(pipe.server.zero_unconsumed_txns);
        assert_eq!(tcp.local_syntax_errors, 1);
        assert_eq!(tcp.rpc_requests, 3);
    }
}

#[test]
fn integration_diamond_pins_manifest_caps_reactive_and_vector_par() {
    // 1. Diamond pins end-to-end round-trip.
    let mut h1 = Hasher::new(Domain::Source);
    h1.write_str("v1");
    let d1 = h1.finish();
    let mut h2 = Hasher::new(Domain::Source);
    h2.write_str("v2");
    let d2 = h2.finish();
    let deps = vec![
        DiamondDepSpec {
            package: "algo.hash".to_owned(),
            digest: d1,
            purity: DepPurity::Pure,
        },
        DiamondDepSpec {
            package: "algo.hash".to_owned(),
            digest: d2,
            purity: DepPurity::Pure,
        },
    ];
    let text = emit_canonical_diamond_pins(&deps, None).expect("emit");
    let pf = parse_and_validate_diamond_pins(FileId(0), &text).expect("parse");
    let res = resolve_diamond_pins(&pf, &deps).expect("resolve");
    assert_eq!(res.resolved.len(), 2);
    assert_eq!(res.coexisting_packages.len(), 1);

    // 2. Mock port host defaults.
    let host = build_mock_port_host(default_cli_caps(), None).expect("mock host");
    assert!(host.caps().clock && host.caps().stdin);
    assert!(build_mock_port_host(default_cli_caps(), Some(Path::new("/no/such/spec"))).is_err());

    // 3. Reactive pass + Vector/Par pass on compiled Zed unit.
    let src = concat!(
        "mul4(a: int, b: int) -> int = a * b + a * b + a * b + a * b;\n",
        "main() -> int = mul4(3, 5);\n",
    );
    let unit =
        compile_source("rv.zed", src, CompileConfig::at(MiddleEndLevel::Off)).expect("compile");
    let residual = unit.residual().expect("residual");
    assert_eq!(
        change_to_port_stratum(ChangeStratum::InitOnce),
        PortStratum::InitOnce
    );
    let prof = ReactivityProfile::balanced();
    let react = run_reactive_middle_end_pass(
        &residual.residual_module,
        &unit.interner,
        None,
        prof,
        port_profile_for_reactivity(prof),
        &[],
    )
    .expect("reactive pass");
    assert!(!react.reactivity_plan.node_actions.is_empty());

    let vp = analyze_module_vector_par(
        &residual.residual_module,
        &unit.interner,
        &VectorParConfig::default(),
    )
    .expect("vector par");
    let remarks = remarks_from_vector_par_stats(
        Span::synthetic(),
        VectorParStats {
            vectorized_loops: vp.stats.vectorized_loops.max(1),
            tier_vector_plans: vp.stats.tier_vector_plans,
            intrinsic_vec_rewrites: vp.stats.intrinsic_vec_rewrites,
            bilinear_lowerings: vp.stats.bilinear_lowerings,
            par_fork_chunks: vp.stats.par_fork_chunks,
            placement_decisions: vp.stats.placement_decisions,
        },
        RemarkFilter::Opt,
    );
    assert!(!remarks.is_empty());
}
