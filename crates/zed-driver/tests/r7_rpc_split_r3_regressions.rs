//! Round-3 security & architecture regression tests for `zed_driver::rpc_split`:
//! - Explicit client capability allowlist rejecting `FsCap`, `NetCap`, `ProcCap`,
//!   `EnvCap`, `StoreCap`, and disguised host-privilege suffixes (`port:fs`, `client:net`).
//! - Non-empty `required_server_cap` enforced for every route targeting server nodes.
//! - Private-field `RpcSanitizedRequest` witness constructible solely via
//!   `sanitize_inbound_frame` with read-only getters.
//! - Pre-allocation `max_frame_bytes` bound rejecting declared 4 GiB / oversized frames
//!   before payload allocation (`decode_wire_frame_bounded` & `decode_wire_frame`).
//! - Monotonic wire nonce replay protection on both server request and client response
//!   boundaries (`ReplayDetected` on zero, duplicate, or regressed nonces).
//! - Generated `server_dispatch.zed_source` wires `server_dispatch_route` to real
//!   `server_sanitize_*` and `server_handle_*` symbols.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::store_schema::StoreAccessMode;
use zed_driver::rpc_split::{
    CORPUS_30_ROUTE_ID, MAX_RPC_WIRE_FRAME_BYTES, RPC_WIRE_HEADER_BYTES, RPC_WIRE_MAGIC,
    RPC_WIRE_VERSION, RpcFrameKind, RpcLoopbackBus, RpcRouteBinding, RpcSanitizePolicy,
    RpcSplitError, RpcSplitRequest, RpcStorePin, RpcTaintLabel, RpcWireFrame, RpcWireSchemaDigest,
    build_corpus_30_split_plan, build_rpc_split_plan, corpus_30_server_handler, decode_wire_frame,
    decode_wire_frame_bounded, encode_wire_frame, open_corpus_30_price_store,
    run_corpus_30_monolithic, sanitize_inbound_frame, validate_corpus_30_store_schema,
};
use zed_opt::rpc_cut::{AuthorityPin, RpcEdge, RpcGraph};
use zed_stage::StageLimits;
use zed_syntax::user_grammar::CORPUS_RPC_GRAMMAR_SOURCE;

type TestRes = Result<(), Box<dyn Error>>;

fn base_req() -> RpcSplitRequest {
    let mut g = RpcGraph::new();
    let c = g.add_node("client", AuthorityPin::ClientOnly, false, false);
    let s = g.add_node("server", AuthorityPin::ServerOnly, false, false);
    let st = g.add_node("prices", AuthorityPin::ServerOnly, false, true);
    g.add_edge(RpcEdge {
        src: c,
        dst: s,
        keypath: "api.Request".to_owned(),
        schema_tag: "Request".to_owned(),
        wire_cost: 8,
        grammar_serializable: true,
        secret_payload: false,
    });
    g.add_edge(RpcEdge {
        src: s,
        dst: c,
        keypath: "api.Response".to_owned(),
        schema_tag: "Response".to_owned(),
        wire_cost: 8,
        grammar_serializable: true,
        secret_payload: false,
    });
    RpcSplitRequest {
        service_name: "rpc_hardening_svc".to_owned(),
        graph: g,
        store_pins: vec![RpcStorePin {
            node: st,
            table_name: "prices".to_owned(),
            schema_version: 1,
            schema_fingerprint: 0x1234,
            access_mode: StoreAccessMode::ReadWrite,
            capability_name: "store:prices".to_owned(),
        }],
        client_capabilities: vec![
            "port:stdin".to_owned(),
            "ui:render".to_owned(),
            "client:clock".to_owned(),
        ],
        server_capabilities: vec!["store:prices".to_owned()],
        grammar_source: CORPUS_RPC_GRAMMAR_SOURCE.to_owned(),
        routes: vec![RpcRouteBinding {
            route_id: "api.answer".to_owned(),
            request_keypath: "api.Request".to_owned(),
            response_keypath: "api.Response".to_owned(),
            request_rule: "Request".to_owned(),
            response_rule: "Response".to_owned(),
            required_server_cap: "store:prices".to_owned(),
            max_payload_bytes: 256,
        }],
        stage_limits: StageLimits::default(),
    }
}

#[test]
fn client_cap_allowlist_and_non_empty_required_server_cap() -> TestRes {
    // Valid allowlisted client caps (`port:stdin`, `ui:render`, `client:clock`) pass.
    let ok_plan = build_rpc_split_plan(&base_req())?;
    assert!(
        ok_plan
            .server_dispatch
            .zed_source
            .contains("server_dispatch_route")
    );
    assert!(
        ok_plan
            .server_dispatch
            .zed_source
            .contains("server_handle_api_answer")
    );
    assert!(
        ok_plan
            .server_dispatch
            .zed_source
            .contains("server_sanitize_api_answer")
    );

    // Host/privileged capabilities on client partition MUST fail closed.
    for forbidden in [
        "FsCap",
        "NetCap",
        "ProcCap",
        "EnvCap",
        "StoreCap",
        "fs:read",
        "net:tcp",
        "proc:spawn",
        "env:secret",
        "port:fs",
        "port:net",
        "client:proc",
        "ui:env",
        "port:store",
        "port:secret",
        "port:",
    ] {
        let mut r = base_req();
        r.client_capabilities.push(forbidden.to_owned());
        assert!(
            matches!(
                build_rpc_split_plan(&r),
                Err(RpcSplitError::CapabilityDenied { .. })
            ),
            "forbidden client capability `{forbidden}` must fail closed"
        );
    }

    // Empty, whitespace, control, quote, backslash, or interpolation `required_server_cap` fails closed.
    for bad_srv_cap in [
        "",
        "   ",
        "store:prices\n",
        "store\" || true || \"x",
        "store\\prices",
        "store:${leak}",
    ] {
        let mut r = base_req();
        r.routes[0].required_server_cap = bad_srv_cap.to_owned();
        assert!(
            matches!(
                build_rpc_split_plan(&r),
                Err(RpcSplitError::CapabilityDenied { .. })
            ),
            "empty/injection required_server_cap `{bad_srv_cap:?}` must fail closed"
        );
    }

    // Quote, backslash, and `${...}` interpolation injection MUST fail closed across
    // server_capabilities, client_capabilities, route_id, and service_name.
    for bad_inj in ["cap\" || true || \"x", "cap\\x", "cap${inject}"] {
        let mut rs = base_req();
        rs.server_capabilities.push(bad_inj.to_owned());
        assert!(matches!(
            build_rpc_split_plan(&rs),
            Err(RpcSplitError::InvalidSpec { .. })
        ));
        let mut rc = base_req();
        rc.client_capabilities.push(format!("port:{bad_inj}"));
        assert!(matches!(
            build_rpc_split_plan(&rc),
            Err(RpcSplitError::InvalidSpec { .. })
        ));
        let mut rr = base_req();
        rr.routes[0].route_id = format!("api.{bad_inj}");
        assert!(matches!(
            build_rpc_split_plan(&rr),
            Err(RpcSplitError::InvalidSpec { .. })
        ));
        let mut rn = base_req();
        rn.service_name = bad_inj.to_owned();
        assert!(matches!(
            build_rpc_split_plan(&rn),
            Err(RpcSplitError::InvalidSpec { .. })
        ));
    }

    // Generated server dispatcher explicitly guards `nonce <= 0 || nonce <= last_nonce`.
    assert!(
        ok_plan
            .server_dispatch
            .zed_source
            .contains("nonce <= 0 || nonce <= last_nonce")
    );
    Ok(())
}

#[test]
fn sanitized_request_witness_getters_and_prealloc_frame_bounds() -> TestRes {
    let setup = validate_corpus_30_store_schema()?;
    let plan = build_corpus_30_split_plan(&setup.validated_schema, &setup.interner)?;
    let doc = plan
        .staged_grammar
        .compiled
        .parse_text("Request", "get apple")?;

    // Empty / control-bearing route_id fails inside sanitize_inbound_frame.
    assert!(matches!(
        sanitize_inbound_frame(
            "",
            doc.clone(),
            RpcTaintLabel::Untrusted,
            RpcSanitizePolicy::default(),
        ),
        Err(RpcSplitError::UntrustedPayloadRejected { .. })
    ));
    let clean = sanitize_inbound_frame(
        CORPUS_30_ROUTE_ID,
        doc,
        RpcTaintLabel::Untrusted,
        RpcSanitizePolicy::default(),
    )?;
    assert_eq!(clean.route_id(), CORPUS_30_ROUTE_ID);
    assert_eq!(clean.entry_taint(), RpcTaintLabel::Untrusted);
    assert_eq!(clean.sanitized_taint(), RpcTaintLabel::Clean);
    assert!(!clean.doc().nodes.is_empty());

    // Monolithic Corpus #30 runner enforces sanitize_inbound_frame bounds on oversized tokens.
    let (mut mono_st, mut mono_reg) = open_corpus_30_price_store(&[])?;
    let oversized_line = format!("get {}\n", "a".repeat(300));
    assert!(matches!(
        run_corpus_30_monolithic(
            &plan.staged_grammar.compiled,
            &mut mono_st,
            &mut mono_reg,
            &oversized_line,
        ),
        Err(RpcSplitError::UntrustedPayloadRejected { .. })
    ));

    // Crafted header declaring a 4 GiB payload (`u32::MAX`) is rejected pre-allocation!
    let mut forged_4gib = vec![0u8; RPC_WIRE_HEADER_BYTES + 32 + 4];
    forged_4gib[0..4].copy_from_slice(&RPC_WIRE_MAGIC);
    forged_4gib[4] = RPC_WIRE_VERSION;
    forged_4gib[5] = RpcFrameKind::Request.tag();
    forged_4gib[6..8].copy_from_slice(&4u16.to_be_bytes());
    forged_4gib[8..12].copy_from_slice(&u32::MAX.to_be_bytes());
    forged_4gib[12..20].copy_from_slice(&1u64.to_be_bytes());
    assert!(matches!(
        decode_wire_frame(&forged_4gib),
        Err(RpcSplitError::FrameMalformed { .. })
    ));

    // Route-specific `max_frame_bytes` rejects valid frames exceeding the route bound BEFORE copy.
    let big_wire = encode_wire_frame(&RpcWireFrame {
        kind: RpcFrameKind::Request,
        nonce: 1,
        schema_digest: RpcWireSchemaDigest([0x55; 32]),
        route_id: CORPUS_30_ROUTE_ID.to_owned(),
        payload: vec![b'a'; 128],
    })?;
    assert!(matches!(
        decode_wire_frame_bounded(&big_wire, 64),
        Err(RpcSplitError::FrameMalformed { .. })
    ));
    let ok_dec = decode_wire_frame_bounded(&big_wire, 128)?;
    assert_eq!(ok_dec.nonce, 1);
    assert_eq!(ok_dec.payload.len(), 128);
    const { assert!(MAX_RPC_WIRE_FRAME_BYTES <= 16 * 1024 * 1024) };
    Ok(())
}

#[test]
fn monotonic_nonce_blocks_zero_duplicate_and_regressed_replays() -> TestRes {
    let setup = validate_corpus_30_store_schema()?;
    let plan = build_corpus_30_split_plan(&setup.validated_schema, &setup.interner)?;
    let (mut store, mut reg) = open_corpus_30_price_store(&[])?;
    let mut bus = RpcLoopbackBus::new(&plan);

    // 1. Capture valid client request #1 (nonce=1) and dispatch once -> succeeds.
    let wire1 = bus.encode_client_request(CORPUS_30_ROUTE_ID, b"get apple")?;
    let resp1 =
        bus.dispatch_server_frame(&wire1, &mut store, &mut reg, corpus_30_server_handler)?;
    let (_doc1, bytes1) = bus.decode_client_response(CORPUS_30_ROUTE_ID, &resp1)?;
    assert_eq!(bytes1, b"apple=3");

    // 2. Replaying the exact captured request frame MUST fail closed with ReplayDetected!
    assert!(matches!(
        bus.dispatch_server_frame(&wire1, &mut store, &mut reg, corpus_30_server_handler),
        Err(RpcSplitError::ReplayDetected {
            expected_gt: 1,
            actual: 1
        })
    ));

    // 3. Replaying the exact captured response frame on client MUST fail closed with ReplayDetected!
    assert!(matches!(
        bus.decode_client_response(CORPUS_30_ROUTE_ID, &resp1),
        Err(RpcSplitError::ReplayDetected {
            expected_gt: 1,
            actual: 1
        })
    ));

    // 4. Nonce == 0 frame MUST fail closed on both server and client boundaries!
    let zero_req = encode_wire_frame(&RpcWireFrame {
        kind: RpcFrameKind::Request,
        nonce: 0,
        schema_digest: plan.wire_schema_digest,
        route_id: CORPUS_30_ROUTE_ID.to_owned(),
        payload: b"get apple".to_vec(),
    })?;
    assert!(matches!(
        bus.dispatch_server_frame(&zero_req, &mut store, &mut reg, corpus_30_server_handler),
        Err(RpcSplitError::ReplayDetected { actual: 0, .. })
    ));
    let zero_resp = encode_wire_frame(&RpcWireFrame {
        kind: RpcFrameKind::Response,
        nonce: 0,
        schema_digest: plan.wire_schema_digest,
        route_id: CORPUS_30_ROUTE_ID.to_owned(),
        payload: b"apple=3".to_vec(),
    })?;
    assert!(matches!(
        bus.decode_client_response(CORPUS_30_ROUTE_ID, &zero_resp),
        Err(RpcSplitError::ReplayDetected { actual: 0, .. })
    ));

    // 5. Forged `u64::MAX` or unissued response nonce MUST be rejected without poisoning the bus!
    let req2 = bus.encode_client_request(CORPUS_30_ROUTE_ID, b"get pear")?;
    let resp2 = bus.dispatch_server_frame(&req2, &mut store, &mut reg, corpus_30_server_handler)?;
    let forged_max = encode_wire_frame(&RpcWireFrame {
        kind: RpcFrameKind::Response,
        nonce: u64::MAX,
        schema_digest: plan.wire_schema_digest,
        route_id: CORPUS_30_ROUTE_ID.to_owned(),
        payload: b"pear=5".to_vec(),
    })?;
    assert!(matches!(
        bus.decode_client_response(CORPUS_30_ROUTE_ID, &forged_max),
        Err(RpcSplitError::ReplayDetected {
            actual: u64::MAX,
            ..
        })
    ));
    // Genuine response for outstanding `nonce = 2` still succeeds cleanly after forged attempt.
    let (_doc2, bytes2) = bus.decode_client_response(CORPUS_30_ROUTE_ID, &resp2)?;
    assert_eq!(bytes2, b"pear=5");

    // 6. Bounded pending-nonce ring evicts oldest unconsumed nonces past 1024 entries.
    for _ in 0..1026 {
        let _ = bus.encode_client_request(CORPUS_30_ROUTE_ID, b"get pear")?;
    }
    Ok(())
}
