//! Exhaustive fail-closed edge, security, capability, framing, tamper, `#untrusted`
//! sanitizer, and `PersistStore` rollback tests for `zed_driver::rpc_split`
//! (`R7-03b/rpc-split`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::store_schema::StoreAccessMode;
use zed_driver::rpc_split::{
    CORPUS_30_ROUTE_ID, RPC_WIRE_HEADER_BYTES, RpcFrameKind, RpcLoopbackBus, RpcRouteBinding,
    RpcSanitizePolicy, RpcSplitError, RpcSplitRequest, RpcStorePin, RpcWireFrame,
    RpcWireSchemaDigest, build_corpus_30_split_plan, build_rpc_split_plan,
    corpus_30_server_handler, decode_wire_frame, encode_wire_frame, open_corpus_30_price_store,
    run_corpus_30_monolithic, run_corpus_30_split, validate_corpus_30_store_schema,
};
use zed_opt::rpc_cut::{AuthorityPin, RpcCutError, RpcEdge, RpcGraph, RpcNodeId};
use zed_rt::persist_store::PersistTxn;
use zed_rt::{StoreRow, StoreValue};
use zed_stage::StageLimits;
use zed_syntax::user_grammar::{CORPUS_RPC_GRAMMAR_SOURCE, ParsedDocument};

type TestRes = Result<(), Box<dyn Error>>;

fn minimal_valid_request() -> RpcSplitRequest {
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
        service_name: "edge_svc".to_owned(),
        graph: g,
        store_pins: vec![RpcStorePin {
            node: st,
            table_name: "prices".to_owned(),
            schema_version: 1,
            schema_fingerprint: 0x1234,
            access_mode: StoreAccessMode::ReadWrite,
            capability_name: "store:prices".to_owned(),
        }],
        client_capabilities: vec!["port:stdin".to_owned()],
        server_capabilities: vec!["store:prices".to_owned()],
        grammar_source: CORPUS_RPC_GRAMMAR_SOURCE.to_owned(),
        routes: vec![RpcRouteBinding {
            route_id: "0route".to_owned(),
            request_keypath: "api.Request".to_owned(),
            response_keypath: "api.Response".to_owned(),
            request_rule: "Request".to_owned(),
            response_rule: "Response".to_owned(),
            required_server_cap: "store:prices".to_owned(),
            max_payload_bytes: 64,
        }],
        stage_limits: StageLimits::default(),
    }
}

#[test]
fn rejects_authority_secret_capability_store_pin_and_route_spec_violations() -> TestRes {
    // 1. Empty service_name & empty routes.
    let mut r = minimal_valid_request();
    r.service_name = "   ".to_owned();
    assert!(matches!(
        build_rpc_split_plan(&r),
        Err(RpcSplitError::InvalidSpec { .. })
    ));
    let mut r = minimal_valid_request();
    r.routes.clear();
    assert!(matches!(
        build_rpc_split_plan(&r),
        Err(RpcSplitError::InvalidSpec { .. })
    ));

    // 2. Store pin errors: version 0, empty name, duplicate table, OOB node, non-ServerOnly node.
    let mut r = minimal_valid_request();
    r.store_pins[0].schema_version = 0;
    assert!(matches!(
        build_rpc_split_plan(&r),
        Err(RpcSplitError::StoreSchema { .. })
    ));
    let mut r = minimal_valid_request();
    let dup = r.store_pins[0].clone();
    r.store_pins.push(dup);
    assert!(matches!(
        build_rpc_split_plan(&r),
        Err(RpcSplitError::StoreSchema { .. })
    ));
    let mut r = minimal_valid_request();
    r.store_pins[0].node = RpcNodeId(99);
    assert!(matches!(
        build_rpc_split_plan(&r),
        Err(RpcSplitError::StoreSchema { .. })
    ));
    let mut r = minimal_valid_request();
    r.store_pins[0].node = RpcNodeId(0); // ClientOnly node
    assert!(matches!(
        build_rpc_split_plan(&r),
        Err(RpcSplitError::CapabilityDenied { .. })
    ));

    // 3. Client cannot claim server store or secret capabilities.
    for forbidden_cap in ["store:prices", "secret:hmac_key"] {
        let mut r = minimal_valid_request();
        r.client_capabilities.push(forbidden_cap.to_owned());
        assert!(matches!(
            build_rpc_split_plan(&r),
            Err(RpcSplitError::CapabilityDenied { .. })
        ));
    }

    // 4. Dinic cut refusals: secret crossing, capability crossing, non-serializable crossing.
    let mut r = minimal_valid_request();
    r.graph.edges[0].secret_payload = true;
    assert!(matches!(
        build_rpc_split_plan(&r),
        Err(RpcSplitError::Cut(
            RpcCutError::SecretLeakAcrossBoundary { .. }
        ))
    ));
    let mut r = minimal_valid_request();
    r.graph.nodes[0].capability_bearing = true;
    assert!(matches!(
        build_rpc_split_plan(&r),
        Err(RpcSplitError::Cut(
            RpcCutError::CapabilityLeakAcrossBoundary { .. }
        ))
    ));
    let mut r = minimal_valid_request();
    r.graph.edges[0].grammar_serializable = false;
    assert!(matches!(
        build_rpc_split_plan(&r),
        Err(RpcSplitError::Cut(
            RpcCutError::UncuttableGrammarBoundary { .. }
        ))
    ));

    // 5. Route validation errors: empty route_id / zero cap, duplicate route, missing keypath,
    //    wrong direction, undefined grammar rule, ungranted server capability, bad grammar/limits.
    let mut r = minimal_valid_request();
    r.routes[0].max_payload_bytes = 0;
    assert!(matches!(
        build_rpc_split_plan(&r),
        Err(RpcSplitError::InvalidSpec { .. })
    ));
    let mut r = minimal_valid_request();
    let dup_route = r.routes[0].clone();
    r.routes.push(dup_route);
    assert!(matches!(
        build_rpc_split_plan(&r),
        Err(RpcSplitError::InvalidSpec { .. })
    ));
    let mut r = minimal_valid_request();
    r.routes[0].request_keypath = "no.such.kp".to_owned();
    assert!(matches!(
        build_rpc_split_plan(&r),
        Err(RpcSplitError::InvalidSpec { .. })
    ));
    let mut r = minimal_valid_request();
    r.routes[0].request_keypath = "api.Response".to_owned(); // wrong direction
    assert!(matches!(
        build_rpc_split_plan(&r),
        Err(RpcSplitError::InvalidSpec { .. })
    ));
    let mut r = minimal_valid_request();
    r.routes[0].response_keypath = "no.such.resp".to_owned();
    assert!(matches!(
        build_rpc_split_plan(&r),
        Err(RpcSplitError::InvalidSpec { .. })
    ));
    let mut r = minimal_valid_request();
    r.routes[0].response_keypath = "api.Request".to_owned(); // wrong direction
    assert!(matches!(
        build_rpc_split_plan(&r),
        Err(RpcSplitError::InvalidSpec { .. })
    ));
    let mut r = minimal_valid_request();
    r.routes[0].request_rule = "NoSuchRule".to_owned();
    assert!(matches!(
        build_rpc_split_plan(&r),
        Err(RpcSplitError::InvalidSpec { .. })
    ));
    let mut r = minimal_valid_request();
    r.routes[0].required_server_cap = "store:admin".to_owned();
    assert!(matches!(
        build_rpc_split_plan(&r),
        Err(RpcSplitError::CapabilityDenied { .. })
    ));
    let mut r = minimal_valid_request();
    r.stage_limits.work_limit = 1;
    assert!(matches!(
        build_rpc_split_plan(&r),
        Err(RpcSplitError::GrammarMix(_))
    ));
    let mut r = minimal_valid_request();
    r.grammar_source = "".to_owned();
    assert!(matches!(
        build_rpc_split_plan(&r),
        Err(RpcSplitError::GrammarParse(_))
    ));

    // Digit-leading route_id (`0route`) produces valid sanitized Zed identifier (`r0route`).
    let plan = build_rpc_split_plan(&minimal_valid_request())?;
    assert!(plan.client_stub.zed_source.contains("client_call_r0route"));
    assert_eq!(plan.wire_schema_digest.to_string().len(), 64);
    Ok(())
}

#[test]
fn rejects_every_malformed_truncated_trailing_and_tampered_wire_frame() -> TestRes {
    let digest = RpcWireSchemaDigest([0xAB; 32]);
    // 1. Empty route_id and oversized route_id (> u16::MAX) rejected on encode.
    assert!(matches!(
        encode_wire_frame(&RpcWireFrame {
            kind: RpcFrameKind::Request,
            schema_digest: digest,
            route_id: String::new(),
            payload: vec![1, 2],
        }),
        Err(RpcSplitError::FrameMalformed { .. })
    ));
    assert!(matches!(
        encode_wire_frame(&RpcWireFrame {
            kind: RpcFrameKind::Request,
            schema_digest: digest,
            route_id: "r".repeat(70_000),
            payload: vec![1],
        }),
        Err(RpcSplitError::FrameMalformed { .. })
    ));

    // 2. Round-trip Error frame kind too.
    let err_frame = RpcWireFrame {
        kind: RpcFrameKind::Error,
        schema_digest: digest,
        route_id: "api.err".to_owned(),
        payload: b"boom".to_vec(),
    };
    let encoded_err = encode_wire_frame(&err_frame)?;
    assert_eq!(decode_wire_frame(&encoded_err)?, err_frame);

    let valid = encode_wire_frame(&RpcWireFrame {
        kind: RpcFrameKind::Request,
        schema_digest: digest,
        route_id: "api.answer".to_owned(),
        payload: b"get apple".to_vec(),
    })?;

    // 3. Too short (< min header + checksum).
    assert!(matches!(
        decode_wire_frame(&valid[..10]),
        Err(RpcSplitError::FrameMalformed { .. })
    ));
    // 4. Bad magic, bad version, bad kind tag, zero route_len.
    let mut bad_magic = valid.clone();
    bad_magic[0] = b'X';
    assert!(matches!(
        decode_wire_frame(&bad_magic),
        Err(RpcSplitError::FrameMalformed { .. })
    ));
    let mut bad_ver = valid.clone();
    bad_ver[4] = 99;
    assert!(matches!(
        decode_wire_frame(&bad_ver),
        Err(RpcSplitError::FrameMalformed { .. })
    ));
    let mut bad_kind = valid.clone();
    bad_kind[5] = 77;
    assert!(matches!(
        decode_wire_frame(&bad_kind),
        Err(RpcSplitError::FrameMalformed { .. })
    ));
    let mut zero_route = valid.clone();
    zero_route[6] = 0;
    zero_route[7] = 0;
    assert!(matches!(
        decode_wire_frame(&zero_route),
        Err(RpcSplitError::FrameMalformed { .. })
    ));

    // 5. Truncated payload & trailing garbage bytes.
    assert!(matches!(
        decode_wire_frame(&valid[..valid.len() - 1]),
        Err(RpcSplitError::FrameMalformed { .. })
    ));
    let mut trailing = valid.clone();
    trailing.push(0x00);
    assert!(matches!(
        decode_wire_frame(&trailing),
        Err(RpcSplitError::FrameMalformed { .. })
    ));

    // 6. 1-bit flip in schema digest, route, payload, or checksum rejected by BLAKE3 check.
    for flip_idx in [
        15usize,
        RPC_WIRE_HEADER_BYTES + 1,
        valid.len() - 35,
        valid.len() - 1,
    ] {
        let mut flipped = valid.clone();
        flipped[flip_idx] ^= 0x01;
        assert!(matches!(
            decode_wire_frame(&flipped),
            Err(RpcSplitError::FrameMalformed { .. })
        ));
    }

    // 7. Re-signed frame with non-UTF8 route_id rejected after checksum check.
    let mut bad_utf8_body = valid[..valid.len() - 32].to_vec();
    bad_utf8_body[RPC_WIRE_HEADER_BYTES] = 0xFF;
    let mut h = zed_hash::Hasher::with_domain(zed_driver::rpc_split::DOM_RPC_FRAME_WIRE);
    h.write_bytes(&bad_utf8_body);
    bad_utf8_body.extend_from_slice(h.finish().as_bytes());
    assert!(matches!(
        decode_wire_frame(&bad_utf8_body),
        Err(RpcSplitError::FrameMalformed { .. })
    ));
    Ok(())
}

#[test]
fn bus_enforces_schema_mismatch_capability_denied_wire_decode_and_untrusted_sanitizer() -> TestRes {
    let setup = validate_corpus_30_store_schema()?;
    let plan = build_corpus_30_split_plan(&setup.validated_schema, &setup.interner)?;
    let (mut store, mut reg) = open_corpus_30_price_store(&[])?;

    // 1. O(1) lookup & digest verification errors on RpcSplitPlan.
    assert!(plan.lookup_route("no.route").is_none());
    let bad_digest = RpcWireSchemaDigest([0xEE; 32]);
    assert!(matches!(
        plan.verify_wire_schema_digest(bad_digest),
        Err(RpcSplitError::SchemaMismatch { .. })
    ));
    assert!(matches!(
        plan.verify_route_digest("no.route", bad_digest),
        Err(RpcSplitError::UnknownRoute { .. })
    ));
    assert!(matches!(
        plan.verify_route_digest(CORPUS_30_ROUTE_ID, bad_digest),
        Err(RpcSplitError::SchemaMismatch { .. })
    ));

    // 2. Client/server `#rpcSchemaMismatch` in both directions.
    let mut bad_client_bus = RpcLoopbackBus::new(&plan).with_client_digest(bad_digest);
    assert!(matches!(
        bad_client_bus.call_roundtrip(
            CORPUS_30_ROUTE_ID,
            b"get apple",
            &mut store,
            &mut reg,
            corpus_30_server_handler,
        ),
        Err(RpcSplitError::SchemaMismatch { .. })
    ));
    assert_eq!(bad_client_bus.stats().rejected_frames, 1);

    let mut bad_server_bus = RpcLoopbackBus::new(&plan).with_server_digest(bad_digest);
    let fake_resp = encode_wire_frame(&RpcWireFrame {
        kind: RpcFrameKind::Response,
        schema_digest: bad_digest,
        route_id: CORPUS_30_ROUTE_ID.to_owned(),
        payload: b"apple=3".to_vec(),
    })?;
    assert!(matches!(
        bad_server_bus.decode_client_response(CORPUS_30_ROUTE_ID, &fake_resp),
        Err(RpcSplitError::SchemaMismatch { .. })
    ));

    // 3. Server `#rpcCapabilityDenied` when server lacks `store:prices`.
    let mut no_cap_bus = RpcLoopbackBus::new(&plan).with_granted_server_caps(Vec::new());
    assert!(matches!(
        no_cap_bus.call_roundtrip(
            CORPUS_30_ROUTE_ID,
            b"get apple",
            &mut store,
            &mut reg,
            corpus_30_server_handler,
        ),
        Err(RpcSplitError::CapabilityDenied { .. })
    ));

    // 4. Unknown route, wrong frame kind, non-UTF8, bad syntax, oversized payload.
    let mut bus = RpcLoopbackBus::new(&plan);
    assert!(matches!(
        bus.encode_client_request("no.route", b"get apple"),
        Err(RpcSplitError::UnknownRoute { .. })
    ));
    assert!(matches!(
        bus.encode_client_request(CORPUS_30_ROUTE_ID, &[0xFF, 0xFE]),
        Err(RpcSplitError::WireDecode { .. })
    ));
    assert!(matches!(
        bus.encode_client_request(CORPUS_30_ROUTE_ID, b"sell apple 1"),
        Err(RpcSplitError::WireDecode { .. })
    ));
    let huge = format!("get {}", "a".repeat(5000));
    assert!(matches!(
        bus.encode_client_request(CORPUS_30_ROUTE_ID, huge.as_bytes()),
        Err(RpcSplitError::WireDecode { .. })
    ));

    // Send Response frame into server dispatcher, and Request frame into client decoder.
    let resp_as_req = encode_wire_frame(&RpcWireFrame {
        kind: RpcFrameKind::Response,
        schema_digest: plan.wire_schema_digest,
        route_id: CORPUS_30_ROUTE_ID.to_owned(),
        payload: b"get apple".to_vec(),
    })?;
    assert!(matches!(
        bus.dispatch_server_frame(&resp_as_req, &mut store, &mut reg, corpus_30_server_handler),
        Err(RpcSplitError::FrameMalformed { .. })
    ));
    let req_as_resp = encode_wire_frame(&RpcWireFrame {
        kind: RpcFrameKind::Request,
        schema_digest: plan.wire_schema_digest,
        route_id: CORPUS_30_ROUTE_ID.to_owned(),
        payload: b"apple=3".to_vec(),
    })?;
    assert!(matches!(
        bus.decode_client_response(CORPUS_30_ROUTE_ID, &req_as_resp),
        Err(RpcSplitError::FrameMalformed { .. })
    ));
    assert!(matches!(
        bus.decode_client_response(CORPUS_30_ROUTE_ID, b"short"),
        Err(RpcSplitError::FrameMalformed { .. })
    ));
    assert!(matches!(
        bus.dispatch_server_frame(b"short", &mut store, &mut reg, corpus_30_server_handler),
        Err(RpcSplitError::FrameMalformed { .. })
    ));

    // Server-side oversized payload, unknown route, & bad grammar syntax.
    let oversized_frame = encode_wire_frame(&RpcWireFrame {
        kind: RpcFrameKind::Request,
        schema_digest: plan.wire_schema_digest,
        route_id: CORPUS_30_ROUTE_ID.to_owned(),
        payload: huge.as_bytes().to_vec(),
    })?;
    assert!(matches!(
        bus.dispatch_server_frame(
            &oversized_frame,
            &mut store,
            &mut reg,
            corpus_30_server_handler
        ),
        Err(RpcSplitError::WireDecode { .. })
    ));
    let oversized_resp = encode_wire_frame(&RpcWireFrame {
        kind: RpcFrameKind::Response,
        schema_digest: plan.wire_schema_digest,
        route_id: CORPUS_30_ROUTE_ID.to_owned(),
        payload: vec![b'x'; 5000],
    })?;
    assert!(matches!(
        bus.decode_client_response(CORPUS_30_ROUTE_ID, &oversized_resp),
        Err(RpcSplitError::WireDecode { .. })
    ));
    let unknown_route_frame = encode_wire_frame(&RpcWireFrame {
        kind: RpcFrameKind::Request,
        schema_digest: plan.wire_schema_digest,
        route_id: "ghost.route".to_owned(),
        payload: b"get apple".to_vec(),
    })?;
    assert!(matches!(
        bus.dispatch_server_frame(
            &unknown_route_frame,
            &mut store,
            &mut reg,
            corpus_30_server_handler
        ),
        Err(RpcSplitError::UnknownRoute { .. })
    ));
    let bad_syntax_frame = encode_wire_frame(&RpcWireFrame {
        kind: RpcFrameKind::Request,
        schema_digest: plan.wire_schema_digest,
        route_id: CORPUS_30_ROUTE_ID.to_owned(),
        payload: b"sell apple 1".to_vec(),
    })?;
    assert!(matches!(
        bus.dispatch_server_frame(
            &bad_syntax_frame,
            &mut store,
            &mut reg,
            corpus_30_server_handler
        ),
        Err(RpcSplitError::WireDecode { .. })
    ));

    // 5. `#untrusted` sanitizer rejects over-long text token.
    let mut tight_bus = RpcLoopbackBus::new(&plan).with_sanitize_policy(RpcSanitizePolicy {
        max_leaf_bytes: 3,
        forbid_negative_ints: true,
        forbid_control_chars: true,
    });
    assert!(matches!(
        tight_bus.call_roundtrip(
            CORPUS_30_ROUTE_ID,
            b"get apple",
            &mut store,
            &mut reg,
            corpus_30_server_handler,
        ),
        Err(RpcSplitError::UntrustedPayloadRejected { .. })
    ));

    // 6. Handler error and commit failure both roll back PersistTxn cleanly with 0 unconsumed txns!
    let mut err_bus = RpcLoopbackBus::new(&plan);
    let err_res = err_bus.call_roundtrip(
        CORPUS_30_ROUTE_ID,
        b"get apple",
        &mut store,
        &mut reg,
        |_req, _g, _txn, _st| {
            Err(RpcSplitError::InvalidSpec {
                detail: "simulated handler error".to_owned(),
            })
        },
    );
    assert!(matches!(err_res, Err(RpcSplitError::InvalidSpec { .. })));
    assert_eq!(err_bus.stats().txns_rolled_back, 1);

    // Stage an invalid row (wrong column type) and request commit -> PersistStore rejects & rolls back!
    let commit_fail = err_bus.call_roundtrip(
        CORPUS_30_ROUTE_ID,
        b"get apple",
        &mut store,
        &mut reg,
        |_req, g, txn, _st| {
            txn.put(
                "bad",
                StoreRow::new()
                    .with_col("item", StoreValue::Utf8("bad".to_owned()))
                    .with_col("price", StoreValue::Utf8("not_int".to_owned())),
            );
            Ok((g.parse_text("Response", "missing:bad")?, true))
        },
    );
    assert!(matches!(commit_fail, Err(RpcSplitError::Persist(_))));
    assert!(store.audit_unconsumed_txns().is_ok());
    Ok(())
}

#[test]
fn sanitizer_blocks_control_chars_negative_ints_and_oversized_binary_bytes() -> TestRes {
    let mut req = minimal_valid_request();
    req.grammar_source = r#"
        type RawTok = Utf8String matching grammar { any+ };
        struct CtrlReq grammar { "c:" s: RawTok }
        struct CtrlResp grammar { "ok:" s: RawTok }
    "#
    .to_owned();
    req.routes[0].request_rule = "CtrlReq".to_owned();
    req.routes[0].response_rule = "CtrlResp".to_owned();
    let text_plan = build_rpc_split_plan(&req)?;
    let (mut store, mut reg) = open_corpus_30_price_store(&[])?;

    let mut bus = RpcLoopbackBus::new(&text_plan);
    assert!(matches!(
        bus.call_roundtrip(
            "0route",
            b"c:\x07bell",
            &mut store,
            &mut reg,
            |_r, g, _t, _s| Ok((g.parse_text("CtrlResp", "ok:x")?, false))
        ),
        Err(RpcSplitError::UntrustedPayloadRejected { .. })
    ));

    // Binary grammar testing negative `i16` and oversized `terminated(0)` bytes leaf.
    let mut bin_req = minimal_valid_request();
    bin_req.grammar_source = r#"
        struct BinNegReq grammar {
            v: i16 with endian(#big)
            blob: u8* with terminated(0)
        }
        struct BinNegResp grammar { ok: u8 }
    "#
    .to_owned();
    bin_req.routes[0].request_rule = "BinNegReq".to_owned();
    bin_req.routes[0].response_rule = "BinNegResp".to_owned();
    bin_req.routes[0].max_payload_bytes = 64;
    let bin_plan = build_rpc_split_plan(&bin_req)?;

    let mut bin_bus = RpcLoopbackBus::new(&bin_plan).with_sanitize_policy(RpcSanitizePolicy {
        max_leaf_bytes: 4,
        forbid_negative_ints: true,
        forbid_control_chars: true,
    });
    // Invalid binary wire (missing 0 terminator) -> WireDecode.
    assert!(matches!(
        bin_bus.encode_client_request("0route", &[0x00, 0x01, b'a']),
        Err(RpcSplitError::WireDecode { .. })
    ));
    // Negative i16 (-5 = 0xFFFB) rejected when forbid_negative_ints == true.
    assert!(matches!(
        bin_bus.call_roundtrip(
            "0route",
            &[0xFF, 0xFB, b'o', b'k', 0x00],
            &mut store,
            &mut reg,
            |_r, g, _t, _s| Ok((g.parse_bytes("BinNegResp", &[1])?, false))
        ),
        Err(RpcSplitError::UntrustedPayloadRejected { .. })
    ));
    // Oversized Bytes leaf (5 > max_leaf_bytes 4) rejected.
    assert!(matches!(
        bin_bus.call_roundtrip(
            "0route",
            &[0x00, 0x01, b'a', b'b', b'c', b'd', b'e', 0x00],
            &mut store,
            &mut reg,
            |_r, g, _t, _s| Ok((g.parse_bytes("BinNegResp", &[1])?, false))
        ),
        Err(RpcSplitError::UntrustedPayloadRejected { .. })
    ));
    // With forbid_negative_ints == false, negative i16 succeeds.
    let mut allow_neg = RpcLoopbackBus::new(&bin_plan).with_sanitize_policy(RpcSanitizePolicy {
        max_leaf_bytes: 16,
        forbid_negative_ints: false,
        forbid_control_chars: false,
    });
    let (_doc, resp_bytes) = allow_neg.call_roundtrip(
        "0route",
        &[0xFF, 0xFB, b'o', b'k', 0x00],
        &mut store,
        &mut reg,
        |_r, g, _t, _s| Ok((g.parse_bytes("BinNegResp", &[1])?, false)),
    )?;
    assert_eq!(resp_bytes, vec![1]);

    // Exercise Corpus #30 overflow & extra_items seeding + monolithic/split error handling.
    let setup = validate_corpus_30_store_schema()?;
    let c30_plan = build_corpus_30_split_plan(&setup.validated_schema, &setup.interner)?;
    let (mut st_extra, mut reg_extra) = open_corpus_30_price_store(&[("gold", i64::MAX, 10)])?;
    let mut c30_bus = RpcLoopbackBus::new(&c30_plan);
    assert!(matches!(
        c30_bus.call_roundtrip(
            CORPUS_30_ROUTE_ID,
            b"buy gold 2",
            &mut st_extra,
            &mut reg_extra,
            corpus_30_server_handler,
        ),
        Err(RpcSplitError::WireDecode { .. })
    ));
    // Overflowing count string (> i64::MAX) rejected cleanly.
    assert!(matches!(
        c30_bus.call_roundtrip(
            CORPUS_30_ROUTE_ID,
            b"buy gold 99999999999999999999999999",
            &mut st_extra,
            &mut reg_extra,
            corpus_30_server_handler,
        ),
        Err(RpcSplitError::WireDecode { .. })
    ));
    // Verify monolithic and split handle syntax errors identically even on single bad line.
    let m_bad = run_corpus_30_monolithic(
        &c30_plan.staged_grammar.compiled,
        &mut st_extra,
        &mut reg_extra,
        "badline\n",
    )?;
    let s_bad = run_corpus_30_split(&c30_plan, &mut st_extra, &mut reg_extra, "badline\n")?;
    assert_eq!(m_bad, s_bad.output);
    assert_eq!(s_bad.local_syntax_errors, 1);

    // Non-struct, missing `item`, missing `qty`, corrupt price column, omitted stock, and
    // unknown-rule `GrammarExec` error propagation in Corpus #30 runners.
    let bad_doc: ParsedDocument = c30_plan.staged_grammar.compiled.parse_text("Word", "abc")?;
    let mut txn = PersistTxn::begin(&mut st_extra, &mut reg_extra)?;
    let bad_req = zed_driver::rpc_split::RpcSanitizedRequest {
        route_id: CORPUS_30_ROUTE_ID.to_owned(),
        doc: bad_doc,
        entry_taint: zed_driver::rpc_split::RpcTaintLabel::Untrusted,
        sanitized_taint: zed_driver::rpc_split::RpcTaintLabel::Clean,
    };
    assert!(matches!(
        corpus_30_server_handler(
            &bad_req,
            &c30_plan.staged_grammar.compiled,
            &mut txn,
            &st_extra
        ),
        Err(RpcSplitError::WireDecode { .. })
    ));

    let fake_g = zed_syntax::user_grammar::CompiledUserGrammar::compile(
        &zed_syntax::user_grammar::parse_user_grammar_spec(
            "type W = Utf8String matching grammar { alpha+ };\n\
             struct NoItem grammar { other: W }\n\
             struct NoQty grammar { item: W }",
        )?,
    )?;
    for (rule, text) in [("NoItem", "abc"), ("NoQty", "apple")] {
        let fdoc = fake_g.parse_text(rule, text)?;
        let freq = zed_driver::rpc_split::RpcSanitizedRequest {
            route_id: CORPUS_30_ROUTE_ID.to_owned(),
            doc: fdoc,
            entry_taint: zed_driver::rpc_split::RpcTaintLabel::Untrusted,
            sanitized_taint: zed_driver::rpc_split::RpcTaintLabel::Clean,
        };
        assert!(matches!(
            corpus_30_server_handler(
                &freq,
                &c30_plan.staged_grammar.compiled,
                &mut txn,
                &st_extra
            ),
            Err(RpcSplitError::WireDecode { .. })
        ));
    }

    // Buy when `stock` column is absent (default -> 0 < qty -> read-only rollback, returns Price).
    let mut st_nostock_txn = txn;
    st_nostock_txn.put(
        "nostock",
        StoreRow::new()
            .with_col("item", StoreValue::Utf8("nostock".to_owned()))
            .with_col("price", StoreValue::Int(4)),
    );
    st_nostock_txn.commit(&mut st_extra, &mut reg_extra)?;
    let (_ns_doc, ns_wire) = c30_bus.call_roundtrip(
        CORPUS_30_ROUTE_ID,
        b"buy nostock 2",
        &mut st_extra,
        &mut reg_extra,
        corpus_30_server_handler,
    )?;
    assert_eq!(ns_wire, b"nostock=8");

    // Corrupt non-integer `price` column in a custom PersistStore triggers `StoreSchema`.
    let bad_rt_schema = zed_rt::StoreSchema::new(
        "prices_bad",
        zed_rt::StoreKind::Kv,
        zed_rt::CommitStrength::Transactional,
        vec![
            zed_rt::StoreColumn::new(
                "item",
                zed_rt::StoreColType::Utf8String { max_len: Some(64) },
            )
            .primary_key(),
            zed_rt::StoreColumn::new(
                "price",
                zed_rt::StoreColType::Utf8String { max_len: Some(16) },
            ),
        ],
    )?;
    let bad_ver = zed_rt::persist_store::VersionedSchema::new(1, bad_rt_schema, Vec::new())?;
    let mut bad_st = zed_rt::persist_store::PersistStore::open_memory(
        bad_ver,
        zed_rt::persist_store::PersistConfig::default(),
    )?;
    let mut bad_reg = zed_rt::ResourceFinalizerRegistry::new();
    let mut btxn = PersistTxn::begin(&mut bad_st, &mut bad_reg)?;
    btxn.put(
        "apple",
        StoreRow::new()
            .with_col("item", StoreValue::Utf8("apple".to_owned()))
            .with_col("price", StoreValue::Utf8("three".to_owned())),
    );
    btxn.commit(&mut bad_st, &mut bad_reg)?;
    assert!(matches!(
        c30_bus.call_roundtrip(
            CORPUS_30_ROUTE_ID,
            b"get apple",
            &mut bad_st,
            &mut bad_reg,
            corpus_30_server_handler,
        ),
        Err(RpcSplitError::StoreSchema { .. })
    ));

    // Non-Syntax GrammarExecError & handler overflow propagation in monolithic & split Corpus #30 runners.
    assert!(matches!(
        run_corpus_30_monolithic(&fake_g, &mut st_extra, &mut reg_extra, "abc\n"),
        Err(RpcSplitError::GrammarExec(_))
    ));
    assert!(matches!(
        run_corpus_30_monolithic(
            &c30_plan.staged_grammar.compiled,
            &mut st_extra,
            &mut reg_extra,
            "buy gold 2\n",
        ),
        Err(RpcSplitError::WireDecode { .. })
    ));
    assert!(matches!(
        run_corpus_30_split(&text_plan, &mut st_extra, &mut reg_extra, "c:abc\n"),
        Err(RpcSplitError::GrammarExec(_))
    ));
    assert!(matches!(
        run_corpus_30_split(&c30_plan, &mut st_extra, &mut reg_extra, "buy gold 2\n"),
        Err(RpcSplitError::WireDecode { .. })
    ));

    // Grammar lacking `Response` rule hits error propagation on both hit and missing branches.
    let mut txn_miss_g = PersistTxn::begin(&mut st_extra, &mut reg_extra)?;
    for raw_line in ["get kiwi", "get apple"] {
        let doc = c30_plan
            .staged_grammar
            .compiled
            .parse_text("Request", raw_line)?;
        let req = zed_driver::rpc_split::RpcSanitizedRequest {
            route_id: CORPUS_30_ROUTE_ID.to_owned(),
            doc,
            entry_taint: zed_driver::rpc_split::RpcTaintLabel::Untrusted,
            sanitized_taint: zed_driver::rpc_split::RpcTaintLabel::Clean,
        };
        assert!(matches!(
            corpus_30_server_handler(&req, &fake_g, &mut txn_miss_g, &st_extra),
            Err(RpcSplitError::GrammarExec(_))
        ));
    }
    txn_miss_g.rollback(&mut st_extra, &mut reg_extra)?;
    assert!(st_extra.audit_unconsumed_txns().is_ok());
    assert!(bad_st.audit_unconsumed_txns().is_ok());
    Ok(())
}

#[test]
fn round2_enforces_atomic_response_rollback_hardened_caps_bidirectional_cuts_and_ident_hygiene()
-> TestRes {
    // P0-1: Wrong response root rule & oversized response payload MUST roll back PersistTxn
    //       BEFORE commit, leaving PersistStore untouched with zero unconsumed transactions!
    let mut tight_req = minimal_valid_request();
    tight_req.routes[0].max_payload_bytes = 12;
    let tight_plan = build_rpc_split_plan(&tight_req)?;
    let (mut store, mut reg) = open_corpus_30_price_store(&[])?;
    let mut bus = RpcLoopbackBus::new(&tight_plan);
    let gen_before = store.generation();

    // Wrong response root rule (`Request` returned instead of `Response`) while staging a write.
    let bad_rule = bus.call_roundtrip(
        "0route",
        b"get apple",
        &mut store,
        &mut reg,
        |_req, g, txn, _st| {
            txn.put(
                "apple",
                StoreRow::new()
                    .with_col("item", StoreValue::Utf8("apple".to_owned()))
                    .with_col("price", StoreValue::Int(999))
                    .with_col("stock", StoreValue::Int(0)),
            );
            Ok((g.parse_text("Request", "get apple")?, true))
        },
    );
    assert!(matches!(bad_rule, Err(RpcSplitError::WireDecode { .. })));
    assert_eq!(store.generation(), gen_before);
    assert_eq!(store.get("apple")?.get("price"), Some(&StoreValue::Int(3)));
    assert_eq!(bus.stats().txns_committed, 0);
    assert_eq!(bus.stats().txns_rolled_back, 1);
    assert_eq!(bus.stats().rejected_frames, 1);

    // Oversized server response (`> max_payload_bytes = 12`) while staging a write.
    let bad_size = bus.call_roundtrip(
        "0route",
        b"get apple",
        &mut store,
        &mut reg,
        |_req, g, txn, _st| {
            txn.put(
                "apple",
                StoreRow::new()
                    .with_col("item", StoreValue::Utf8("apple".to_owned()))
                    .with_col("price", StoreValue::Int(888))
                    .with_col("stock", StoreValue::Int(0)),
            );
            Ok((g.parse_text("Response", "missing:verylongitemname")?, true))
        },
    );
    assert!(matches!(bad_size, Err(RpcSplitError::WireDecode { .. })));
    assert_eq!(store.generation(), gen_before);
    assert_eq!(store.get("apple")?.get("price"), Some(&StoreValue::Int(3)));
    assert_eq!(bus.stats().txns_rolled_back, 2);
    assert_eq!(bus.stats().rejected_frames, 2);
    assert!(store.audit_unconsumed_txns().is_ok());

    // Client response decode failure increments `rejected_frames`.
    let bad_resp_syntax = encode_wire_frame(&RpcWireFrame {
        kind: RpcFrameKind::Response,
        schema_digest: tight_plan.wire_schema_digest,
        route_id: "0route".to_owned(),
        payload: b"not_a_resp".to_vec(),
    })?;
    assert!(matches!(
        bus.decode_client_response("0route", &bad_resp_syntax),
        Err(RpcSplitError::WireDecode { .. })
    ));
    assert_eq!(bus.stats().rejected_frames, 3);

    // P0-2: Case/whitespace/shared server cap isolation + store pin `capability_bearing` / empty cap.
    for bad_client_cap in [
        "STORE:prices",
        " store:prices",
        "SECRET:hmac",
        "#secret_tok",
        "db:admin",
        " DB:ADMIN ",
    ] {
        let mut r = minimal_valid_request();
        r.server_capabilities.push("db:admin".to_owned());
        r.client_capabilities.push(bad_client_cap.to_owned());
        assert!(matches!(
            build_rpc_split_plan(&r),
            Err(RpcSplitError::CapabilityDenied { .. })
        ));
    }
    let mut r_empty_cap = minimal_valid_request();
    r_empty_cap.client_capabilities.push("   ".to_owned());
    assert!(matches!(
        build_rpc_split_plan(&r_empty_cap),
        Err(RpcSplitError::InvalidSpec { .. })
    ));
    let mut r_srv_ctrl = minimal_valid_request();
    r_srv_ctrl.server_capabilities.push("cap\nbar".to_owned());
    assert!(matches!(
        build_rpc_split_plan(&r_srv_ctrl),
        Err(RpcSplitError::InvalidSpec { .. })
    ));
    let mut r_pin_empty = minimal_valid_request();
    r_pin_empty.store_pins[0].capability_name = "  ".to_owned();
    assert!(matches!(
        build_rpc_split_plan(&r_pin_empty),
        Err(RpcSplitError::StoreSchema { .. })
    ));
    let mut r_pin_nocap = minimal_valid_request();
    r_pin_nocap.graph.nodes[2].capability_bearing = false;
    assert!(matches!(
        build_rpc_split_plan(&r_pin_nocap),
        Err(RpcSplitError::CapabilityDenied { .. })
    ));

    // P0-3: Bidirectional shared-keypath cut edges succeed; unbound cut edges are rejected!
    let mut bi = minimal_valid_request();
    bi.graph.edges[0].keypath = "api.msg".to_owned();
    bi.graph.edges[1].keypath = "api.msg".to_owned();
    bi.routes[0].request_keypath = "api.msg".to_owned();
    bi.routes[0].response_keypath = "api.msg".to_owned();
    let bi_plan = build_rpc_split_plan(&bi)?;
    assert_eq!(bi_plan.cut_plan.cut_edges.len(), 2);

    let mut unbound = minimal_valid_request();
    unbound.graph.add_edge(RpcEdge {
        src: RpcNodeId(0),
        dst: RpcNodeId(1),
        keypath: "api.rogue".to_owned(),
        schema_tag: "Rogue".to_owned(),
        wire_cost: 4,
        grammar_serializable: true,
        secret_payload: false,
    });
    assert!(matches!(
        build_rpc_split_plan(&unbound),
        Err(RpcSplitError::InvalidSpec { .. })
    ));

    // P0-4: Sanitized route_id collision (`api.get` vs `api_get`), newline injection, and `> u16::MAX`.
    let mut col = minimal_valid_request();
    col.routes[0].route_id = "api.get".to_owned();
    let mut r2 = col.routes[0].clone();
    r2.route_id = "api_get".to_owned();
    col.routes.push(r2);
    assert!(matches!(
        build_rpc_split_plan(&col),
        Err(RpcSplitError::InvalidSpec { .. })
    ));
    let mut nl_svc = minimal_valid_request();
    nl_svc.service_name = "svc\nbackdoor() -> int = 1;".to_owned();
    assert!(matches!(
        build_rpc_split_plan(&nl_svc),
        Err(RpcSplitError::InvalidSpec { .. })
    ));
    let mut long_route = minimal_valid_request();
    long_route.routes[0].route_id = "r".repeat(70_000);
    assert!(matches!(
        build_rpc_split_plan(&long_route),
        Err(RpcSplitError::InvalidSpec { .. })
    ));
    Ok(())
}
