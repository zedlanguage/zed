//! Unit tests for `rpc_split_wire` covering partition boundary checks,
//! compile error paths, cut boundary audit, `dispatch_owned_server_frame`
//! replay/decode/error handling, TCP & Pipe wired transports, and
//! `map_split_err_to_rt` exhaustiveness.

#![forbid(unsafe_code)]

use std::sync::mpsc;

use zed_codegen::OptLevel;
use zed_codegen::ssa_rpc_split::RpcNativeClientJit;
use zed_opt::rpc_cut::{AuthorityPin, RpcEdge, RpcGraph};
use zed_rt::{
    DEFAULT_STACK_LIMIT, RT_RPC_KIND_REQUEST, RT_RPC_KIND_RESPONSE, RtContext, RtRpcError,
    RtRpcPipeClient, RtRpcTcpClient, rt_encode_rpc_frame,
};
use zed_stage::StageLimits;
use zed_syntax::SyntaxMode;
use zed_syntax::user_grammar::{CompiledUserGrammar, parse_user_grammar_spec};

use super::{
    PipeServerGuard, RpcTransportMode, call_single_wired_rpc, check_rpc_cut_boundary,
    compile_split_partitions, compile_split_partitions_with_config, decode_rpc_response_word,
    dispatch_owned_server_frame, finish_wired_corpus_30, map_split_err_to_rt, release_rpc_word,
    run_corpus_30_wired_transport, snapshot_corpus_30_store, spawn_corpus_30_tcp_server,
};
use crate::CompileConfig;
use crate::rpc_split::{
    CORPUS_30_ROUTE_ID, RpcBusStats, RpcSanitizePolicy, RpcSplitError, RpcSplitPlan,
    RpcWireSchemaDigest, build_corpus_30_split_plan, open_corpus_30_price_store,
    validate_corpus_30_store_schema,
};

fn make_plan() -> RpcSplitPlan {
    let setup = validate_corpus_30_store_schema().expect("schema");
    build_corpus_30_split_plan(&setup.validated_schema, &setup.interner).expect("plan")
}

#[test]
fn compile_split_partitions_and_cut_boundary_cover_all_ok_and_fail_closed_paths() {
    let plan = make_plan();

    // Valid compilation succeeds.
    let parts =
        compile_split_partitions(&plan, SyntaxMode::Legacy, OptLevel::Fast).expect("compile split");
    assert_eq!(parts.wire_schema_digest, plan.wire_schema_digest);

    // Client partition leaking `store:` or `#secret` rejected fail-closed.
    let mut bad_store = plan.clone();
    bad_store
        .client_stub
        .zed_source
        .push_str("\n// store: prices\n");
    assert!(compile_split_partitions(&bad_store, SyntaxMode::Legacy, OptLevel::Fast).is_err());

    let mut bad_secret = plan.clone();
    bad_secret.client_stub.zed_source.push_str("\n// #secret\n");
    assert!(compile_split_partitions(&bad_secret, SyntaxMode::Legacy, OptLevel::Fast).is_err());

    // Missing taint boundary enforcement rejected fail-closed.
    let mut bad_taint = plan.clone();
    bad_taint.server_dispatch.taint_boundary_enforced = false;
    assert!(compile_split_partitions(&bad_taint, SyntaxMode::Legacy, OptLevel::Fast).is_err());

    // Client lexical error (`compile_source_with_mode` Err) and type error (`check_compiled_unit` Err).
    let mut bad_cli_lex = plan.clone();
    bad_cli_lex.client_stub.zed_source = "f() = \"unterminated".to_owned();
    assert!(compile_split_partitions(&bad_cli_lex, SyntaxMode::Legacy, OptLevel::Fast).is_err());

    let mut bad_cli_ty = plan.clone();
    bad_cli_ty.client_stub.zed_source = "f(x: int) -> str = x;\n".to_owned();
    assert!(compile_split_partitions(&bad_cli_ty, SyntaxMode::Legacy, OptLevel::Fast).is_err());

    // Server lexical error and type error.
    let mut bad_srv_lex = plan.clone();
    bad_srv_lex.server_dispatch.zed_source = "g() = \"unterminated".to_owned();
    assert!(compile_split_partitions(&bad_srv_lex, SyntaxMode::Legacy, OptLevel::Fast).is_err());

    let mut bad_srv_ty = plan.clone();
    bad_srv_ty.server_dispatch.zed_source = "g(x: int) -> str = x;\n".to_owned();
    assert!(compile_split_partitions(&bad_srv_ty, SyntaxMode::Legacy, OptLevel::Fast).is_err());

    // Staging budget errors propagate through both client and server compile_source_with_mode `?`.
    let stage_src = "make_five() -> int = 2 + 3;\nk = make_five();\nexact: int[5..=5] = k;\n";
    let tight_cfg = CompileConfig {
        stage_limits: StageLimits {
            work_limit: 2,
            ..StageLimits::default()
        },
        ..CompileConfig::default()
    };
    let mut bad_cli_stage = plan.clone();
    bad_cli_stage.client_stub.zed_source = stage_src.to_owned();
    assert!(
        compile_split_partitions_with_config(
            &bad_cli_stage,
            SyntaxMode::Legacy,
            OptLevel::Fast,
            tight_cfg,
        )
        .is_err()
    );
    let mut bad_srv_stage = plan.clone();
    bad_srv_stage.client_stub.zed_source = "ok() -> int = 1;\n".to_owned();
    bad_srv_stage.server_dispatch.zed_source = stage_src.to_owned();
    assert!(
        compile_split_partitions_with_config(
            &bad_srv_stage,
            SyntaxMode::Legacy,
            OptLevel::Fast,
            tight_cfg,
        )
        .is_err()
    );

    // check_rpc_cut_boundary: valid cut Ok(()) and secret-crossing cut Err(..).
    let mut ok_g = RpcGraph::new();
    let c = ok_g.add_node("cli", AuthorityPin::ClientOnly, false, false);
    let s = ok_g.add_node("srv", AuthorityPin::ServerOnly, false, false);
    ok_g.add_edge(RpcEdge {
        src: c,
        dst: s,
        keypath: "api.req".to_owned(),
        schema_tag: "Req".to_owned(),
        wire_cost: 10,
        grammar_serializable: true,
        secret_payload: false,
    });
    assert!(check_rpc_cut_boundary(&ok_g).is_ok());

    let mut bad_g = RpcGraph::new();
    let c2 = bad_g.add_node("cli", AuthorityPin::ClientOnly, false, false);
    let s2 = bad_g.add_node("srv", AuthorityPin::ServerOnly, true, false);
    bad_g.add_edge(RpcEdge {
        src: c2,
        dst: s2,
        keypath: "api.secret".to_owned(),
        schema_tag: "Sec".to_owned(),
        wire_cost: 10,
        grammar_serializable: true,
        secret_payload: true,
    });
    assert!(check_rpc_cut_boundary(&bad_g).is_err());
}

#[test]
fn dispatch_owned_server_frame_and_error_mapper_cover_all_branches() {
    let plan = make_plan();
    let (mut store, mut reg) = open_corpus_30_price_store(&[]).expect("store");
    let mut slot = None;

    // Malformed frame triggers rt_decode_rpc_frame Err.
    assert!(
        dispatch_owned_server_frame(
            &plan,
            &mut store,
            &mut reg,
            RpcSanitizePolicy::default(),
            None,
            &mut slot,
            b"garbage",
        )
        .is_err()
    );

    // Nonce == 0 triggers ReplayDetected.
    let f0 = rt_encode_rpc_frame(
        RT_RPC_KIND_REQUEST,
        0,
        plan.wire_schema_digest.as_bytes(),
        CORPUS_30_ROUTE_ID,
        b"get apple",
    )
    .expect("f0");
    assert!(matches!(
        dispatch_owned_server_frame(
            &plan,
            &mut store,
            &mut reg,
            RpcSanitizePolicy::default(),
            None,
            &mut slot,
            &f0,
        ),
        Err(RtRpcError::ReplayDetected { last: 0, actual: 0 })
    ));

    // Valid frame with nonce=1 succeeds; replaying nonce=1 triggers ReplayDetected.
    let f1 = rt_encode_rpc_frame(
        RT_RPC_KIND_REQUEST,
        1,
        plan.wire_schema_digest.as_bytes(),
        CORPUS_30_ROUTE_ID,
        b"get apple",
    )
    .expect("f1");
    assert!(
        dispatch_owned_server_frame(
            &plan,
            &mut store,
            &mut reg,
            RpcSanitizePolicy::default(),
            None,
            &mut slot,
            &f1,
        )
        .is_ok()
    );
    assert!(matches!(
        dispatch_owned_server_frame(
            &plan,
            &mut store,
            &mut reg,
            RpcSanitizePolicy::default(),
            None,
            &mut slot,
            &f1,
        ),
        Err(RtRpcError::ReplayDetected { last: 1, actual: 1 })
    ));

    // Denied server capabilities with nonce=2 triggers CapabilityDenied -> map_split_err_to_rt.
    let f2 = rt_encode_rpc_frame(
        RT_RPC_KIND_REQUEST,
        2,
        plan.wire_schema_digest.as_bytes(),
        CORPUS_30_ROUTE_ID,
        b"get apple",
    )
    .expect("f2");
    let empty_caps: Vec<String> = Vec::new();
    assert!(matches!(
        dispatch_owned_server_frame(
            &plan,
            &mut store,
            &mut reg,
            RpcSanitizePolicy::default(),
            Some(&empty_caps),
            &mut slot,
            &f2,
        ),
        Err(RtRpcError::CapabilityDenied { .. })
    ));
    let _ = store.close();

    // Exhaustively test all 6 arms of map_split_err_to_rt plus rt_driver_err.
    let d = RpcWireSchemaDigest([7u8; 32]);
    assert!(matches!(
        map_split_err_to_rt(RpcSplitError::SchemaMismatch {
            expected: d,
            actual: d
        }),
        RtRpcError::SchemaMismatch
    ));
    assert!(matches!(
        map_split_err_to_rt(RpcSplitError::CapabilityDenied {
            boundary: "b".to_owned(),
            detail: "d".to_owned(),
        }),
        RtRpcError::CapabilityDenied { .. }
    ));
    assert!(matches!(
        map_split_err_to_rt(RpcSplitError::ReplayDetected {
            expected_gt: 5,
            actual: 5,
        }),
        RtRpcError::ReplayDetected { last: 5, actual: 5 }
    ));
    assert!(matches!(
        map_split_err_to_rt(RpcSplitError::UntrustedPayloadRejected {
            route: "r".to_owned(),
            field: "f".to_owned(),
            detail: "d".to_owned(),
        }),
        RtRpcError::UntrustedPayload { .. }
    ));
    assert!(matches!(
        map_split_err_to_rt(RpcSplitError::UnknownRoute {
            route: "x".to_owned()
        }),
        RtRpcError::RouteMismatch { .. }
    ));
    assert!(matches!(
        map_split_err_to_rt(RpcSplitError::FrameMalformed {
            detail: "bad".to_owned()
        }),
        RtRpcError::MalformedFrame { .. }
    ));
}

#[test]
fn wired_tcp_pipe_empty_and_atom_failure_paths() {
    let plan = make_plan();
    let jit = RpcNativeClientJit::compile(OptLevel::Fast).expect("jit");

    // 1. Empty input over both TCP and Pipe exercises default bus_stats snapshot when 0 frames sent.
    let rep_tcp = run_corpus_30_wired_transport(
        &plan,
        &jit,
        "",
        RpcTransportMode::LoopbackTcp,
        RpcSanitizePolicy::default(),
    )
    .expect("tcp empty");
    assert_eq!(rep_tcp.rpc_requests, 0);
    assert_eq!(rep_tcp.client_live_objects, 0);

    let rep_pipe = run_corpus_30_wired_transport(
        &plan,
        &jit,
        "bad line\nget apple\n",
        RpcTransportMode::DeterministicPipe,
        RpcSanitizePolicy::default(),
    )
    .expect("pipe mixed");
    assert_eq!(rep_pipe.local_syntax_errors, 1);
    assert_eq!(rep_pipe.rpc_requests, 1);
    assert_eq!(rep_pipe.client_live_objects, 0);
    assert!(rep_pipe.output.contains("bad request at "));

    // 2. Tampered digest causes client to receive failure atom on TCP (empty caps -> PERMISSION_DENIED;
    //    default caps + wrong digest -> CONTRACT_MISMATCH).
    let (server, snap_rx) =
        spawn_corpus_30_tcp_server(plan.clone(), RpcSanitizePolicy::default(), Some(Vec::new()))
            .expect("tcp server");
    let cli = RtRpcTcpClient::connect(server.addr()).expect("connect");
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.set_rpc_client(Box::new(cli));
    let wrong_digest = RpcWireSchemaDigest([0xAA; 32]);
    let atom_res =
        call_single_wired_rpc(&jit, &mut rt, CORPUS_30_ROUTE_ID, wrong_digest, "get apple")
            .expect("rpc call returns atom");
    assert!(atom_res.is_err());
    assert_eq!(rt.heap.live_objects(), 0);
    drop(rt.take_rpc_client());
    server.shutdown();
    let snap = snap_rx.recv().expect("snap");
    assert!(snap.zero_unconsumed_txns);

    // 3. drive_corpus_30_client error branch when client has no RPC transport attached -> returns failure atom.
    let mut rt_no_client = RtContext::new(DEFAULT_STACK_LIMIT);
    let no_cli_res = super::drive_corpus_30_client(&plan, &jit, &mut rt_no_client, "get apple\n");
    assert!(no_cli_res.is_err());

    // 4. Tight heap limits trigger OOM on route_w, digest_w, payload_w, and inside drive_corpus_30_client.
    for cap in [1u64, 48, 128, 256, 384] {
        let mut rt_tiny = RtContext::with_limits(DEFAULT_STACK_LIMIT, cap);
        let big_payload = "x".repeat(512);
        let _ = call_single_wired_rpc(
            &jit,
            &mut rt_tiny,
            CORPUS_30_ROUTE_ID,
            plan.wire_schema_digest,
            &big_payload,
        );
    }
    let mut rt_oom_drive = RtContext::with_limits(DEFAULT_STACK_LIMIT, 1);
    assert!(super::drive_corpus_30_client(&plan, &jit, &mut rt_oom_drive, "get apple\n").is_err());

    // Disconnected snapshot channel exercises `snap_rx.recv().map_err(rt_err)?` in finish_wired_corpus_30.
    let (disc_tx, disc_rx) = mpsc::channel();
    drop(disc_tx);
    let mut noop_pipe = RtRpcPipeClient::new(|_| Err(RtRpcError::SchemaMismatch));
    assert!(zed_rt::RtRpcClient::exchange_frame(&mut noop_pipe, b"").is_err());
    assert!(
        finish_wired_corpus_30(
            RpcTransportMode::DeterministicPipe,
            &plan,
            &jit,
            Box::new(noop_pipe),
            "",
            None,
            disc_rx,
        )
        .is_err()
    );

    // 4b. decode_rpc_response_word and release_rpc_words error paths (cross-heap & non-rope).
    let mut rt_a = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut rt_b = RtContext::new(DEFAULT_STACK_LIMIT);
    let foreign_w = rt_b
        .heap
        .alloc_rope_str_owned("foreign-heap-rope-payload")
        .expect("foreign");
    assert!(decode_rpc_response_word(&rt_a, &foreign_w).is_err());
    let bytes_w = rt_a.heap.alloc_bytes_owned(b"raw").expect("bytes");
    assert!(decode_rpc_response_word(&rt_a, &bytes_w).is_err());
    assert!(release_rpc_word(&mut rt_a, bytes_w).is_ok());
    assert!(release_rpc_word(&mut rt_a, foreign_w).is_err());

    // 4c. PipeServerGuard closed-store dispatch error + Drop with store == None.
    let (tx_closed, _rx_closed) = mpsc::channel();
    let mut closed_guard = PipeServerGuard {
        plan: plan.clone(),
        store: None,
        reg: zed_rt::ResourceFinalizerRegistry::new(),
        policy: RpcSanitizePolicy::default(),
        bus_state: None,
        snap_tx: tx_closed,
    };
    assert!(matches!(
        closed_guard.dispatch(b""),
        Err(RtRpcError::Transport { .. })
    ));
    drop(closed_guard);

    // 4d. drive_corpus_30_client non-syntax grammar error (missing "Request" rule) and bad Response frame.
    let mut bad_gram_plan = plan.clone();
    let mini_spec = parse_user_grammar_spec("struct Dummy grammar { \"ok\" }").expect("parse g");
    bad_gram_plan.staged_grammar.compiled =
        CompiledUserGrammar::compile(&mini_spec).expect("compile g");
    let mut rt_g = RtContext::new(DEFAULT_STACK_LIMIT);
    assert!(super::drive_corpus_30_client(&bad_gram_plan, &jit, &mut rt_g, "get apple\n").is_err());

    let bad_resp_digest = *plan.wire_schema_digest.as_bytes();
    let mut rt_bad_resp = RtContext::new(DEFAULT_STACK_LIMIT);
    rt_bad_resp.set_rpc_client(Box::new(RtRpcPipeClient::new(move |_| {
        rt_encode_rpc_frame(
            RT_RPC_KIND_RESPONSE,
            1,
            &bad_resp_digest,
            CORPUS_30_ROUTE_ID,
            b"NOT_A_VALID_RESPONSE",
        )
    })));
    assert!(super::drive_corpus_30_client(&plan, &jit, &mut rt_bad_resp, "get apple\n").is_err());
    drop(rt_bad_resp.take_rpc_client());

    // 5. Strict sanitization rejection propagates errors through both TCP and Pipe drivers.
    let tight_pol = RpcSanitizePolicy {
        max_leaf_bytes: 3,
        ..RpcSanitizePolicy::default()
    };
    assert!(
        run_corpus_30_wired_transport(
            &plan,
            &jit,
            "get apple\n",
            RpcTransportMode::LoopbackTcp,
            tight_pol,
        )
        .is_err()
    );
    assert!(
        run_corpus_30_wired_transport(
            &plan,
            &jit,
            "get apple\n",
            RpcTransportMode::DeterministicPipe,
            tight_pol,
        )
        .is_err()
    );

    // 6. snapshot_corpus_30_store when a key is deleted exercises the missing-key false branch.
    let (mut store, mut reg) = open_corpus_30_price_store(&[]).expect("store");
    let mut tx = zed_rt::persist_store::PersistTxn::begin(&mut store, &mut reg).expect("begin");
    tx.delete("plum");
    let _ = tx.commit(&mut store, &mut reg).expect("commit");
    let snap2 = snapshot_corpus_30_store(store, RpcBusStats::default());
    assert!(!snap2.item_stocks.contains_key("plum"));
}
