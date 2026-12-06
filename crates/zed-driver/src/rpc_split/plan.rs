//! Auto-split RPC planner composing `zed_opt::rpc_cut` Dinic min-cut,
//! `zed_check::store_schema` server-pinned tables, `zed_stage::grammar_mix`
//! bijective wire grammar staging, and deterministic BLAKE3 digest pinning.

#![forbid(unsafe_code)]

use zed_check::store_schema::{StoreAccessMode, ValidatedStoreSchema};
use zed_hash::{FastHashMap, FastHashSet, Hasher};
use zed_intern::Interner;
use zed_opt::rpc_cut::{
    AuthorityPin, RpcCutPlan, RpcEdge, RpcGraph, build_rpc_graph_from_zir, solve_rpc_cut,
    verify_rpc_cut,
};
use zed_stage::StageLimits;
use zed_stage::grammar_mix::{StagedGrammarPlan, stage_user_grammar};
use zed_syntax::user_grammar::{CORPUS_RPC_GRAMMAR_SOURCE, parse_user_grammar_spec};
use zed_zir::{ValueId, ZirModule};

use super::codegen::emit_split_artifacts;
use super::corpus30::CORPUS_30_ROUTE_ID;
use super::types::{
    CompiledRouteCodec, DOM_RPC_SPLIT_PLAN, DOM_RPC_WIRE_SCHEMA, RpcRouteBinding, RpcSplitError,
    RpcSplitPlan, RpcSplitRequest, RpcStorePin, RpcTaintLabel, RpcWireCodecMode,
    RpcWireSchemaDigest,
};
use super::validate::{
    index_cut_edges, validate_capabilities_and_stores, validate_request_basics,
    validate_single_route, verify_all_cut_edges_bound, verify_store_pins_on_server,
};

/// Executes end-to-end auto-split client/server RPC planning:
/// 1. Validates service metadata, capability boundary isolation, and `store(...)` pins.
/// 2. Solves & independently certifies the Dinic min-cut via `zed_opt::rpc_cut`.
/// 3. Verifies every pinned persistent store landed strictly on `RpcSide::Server`.
/// 4. Stages the bijective wire grammar via `zed_stage::grammar_mix` under `StageLimits(W, M)`.
/// 5. Verifies every cut edge is bound by a route with unique sanitized identifiers,
///    pins BLAKE3 wire-schema digests, and emits client/server artifacts.
pub fn build_rpc_split_plan(req: &RpcSplitRequest) -> Result<RpcSplitPlan, RpcSplitError> {
    validate_request_basics(req)?;
    let boundary = validate_capabilities_and_stores(req)?;

    let cut_plan = solve_rpc_cut(&req.graph)?;
    verify_rpc_cut(&req.graph, &cut_plan)?;
    verify_store_pins_on_server(&boundary.store_pins, &cut_plan)?;

    let spec = parse_user_grammar_spec(&req.grammar_source)?;
    let staged_grammar = stage_user_grammar(&spec, req.stage_limits)?;
    let routes = compile_route_codecs(req, &cut_plan, &staged_grammar, &boundary.server_caps)?;

    let wire_schema_digest =
        compute_global_wire_digest(&cut_plan, &staged_grammar, &routes, &boundary.store_pins);
    let (client_stub, server_dispatch) = emit_split_artifacts(
        &req.service_name,
        &routes,
        wire_schema_digest,
        cut_plan.handshake_digest,
        &boundary.client_caps,
        &boundary.server_caps,
        &boundary.store_pins,
    );

    let mut route_index = FastHashMap::default();
    route_index.reserve(routes.len());
    for (idx, route) in routes.iter().enumerate() {
        route_index.insert(route.route_id.clone(), idx);
    }

    let split_digest = compute_split_digest(
        &req.service_name,
        &cut_plan,
        wire_schema_digest,
        client_stub.artifact_digest,
        server_dispatch.artifact_digest,
    );

    Ok(RpcSplitPlan {
        service_name: req.service_name.clone(),
        cut_plan,
        staged_grammar,
        wire_schema_digest,
        routes,
        route_index,
        client_stub,
        server_dispatch,
        split_digest,
    })
}

/// Builds an [`RpcGraph`] directly from a [`ZirModule`] via `zed_opt::rpc_cut::build_rpc_graph_from_zir`
/// and runs [`build_rpc_split_plan`] over the resulting ZIR dependency graph.
#[expect(
    clippy::too_many_arguments,
    reason = "ZIR split entry bridges ZirModule authority pins, secrets, store pins, capabilities, grammar, and routes"
)]
pub fn build_zir_rpc_split_plan(
    service_name: impl Into<String>,
    module: &ZirModule,
    interner: &Interner,
    client_pins: &FastHashSet<ValueId>,
    server_pins: &FastHashSet<ValueId>,
    secret_values: &FastHashSet<ValueId>,
    store_pins: Vec<RpcStorePin>,
    client_capabilities: Vec<String>,
    server_capabilities: Vec<String>,
    grammar_source: impl Into<String>,
    routes: Vec<RpcRouteBinding>,
    stage_limits: StageLimits,
) -> Result<RpcSplitPlan, RpcSplitError> {
    let graph =
        build_rpc_graph_from_zir(module, interner, client_pins, server_pins, secret_values)?;
    let req = RpcSplitRequest {
        service_name: service_name.into(),
        graph,
        store_pins,
        client_capabilities,
        server_capabilities,
        grammar_source: grammar_source.into(),
        routes,
        stage_limits,
    };
    build_rpc_split_plan(&req)
}

/// Builds the canonical Corpus `#30` (`zed/corpus/30-client-server`) auto-split
/// client/server RPC plan pinning `prices` to `RpcSide::Server` and `main.stdin`/`main.stdout`
/// to `RpcSide::Client` over `CORPUS_RPC_GRAMMAR_SOURCE`.
pub fn build_corpus_30_split_plan(
    prices_schema: &ValidatedStoreSchema,
    interner: &Interner,
) -> Result<RpcSplitPlan, RpcSplitError> {
    let mut graph = RpcGraph::new();
    let client_in = graph.add_node("main.stdin", AuthorityPin::ClientOnly, false, false);
    let client_parse = graph.add_node("main.parseText", AuthorityPin::Flexible, false, false);
    let server_answer = graph.add_node("server.answer", AuthorityPin::Flexible, false, false);
    let server_store = graph.add_node("server.prices_store", AuthorityPin::ServerOnly, false, true);
    let client_out = graph.add_node("main.stdout", AuthorityPin::ClientOnly, false, false);

    graph.add_edge(RpcEdge {
        src: client_in,
        dst: client_parse,
        keypath: "client.raw_line".to_owned(),
        schema_tag: "Utf8String".to_owned(),
        wire_cost: 64,
        grammar_serializable: true,
        secret_payload: false,
    });
    graph.add_edge(RpcEdge {
        src: client_parse,
        dst: server_answer,
        keypath: "api.Request".to_owned(),
        schema_tag: "Request".to_owned(),
        wire_cost: 8,
        grammar_serializable: true,
        secret_payload: false,
    });
    graph.add_edge(RpcEdge {
        src: server_answer,
        dst: server_store,
        keypath: "server.prices_lookup".to_owned(),
        schema_tag: "StoreHandle".to_owned(),
        wire_cost: 4,
        grammar_serializable: false,
        secret_payload: false,
    });
    graph.add_edge(RpcEdge {
        src: server_answer,
        dst: client_out,
        keypath: "api.Response".to_owned(),
        schema_tag: "Response".to_owned(),
        wire_cost: 8,
        grammar_serializable: true,
        secret_payload: false,
    });

    let pin = RpcStorePin::from_validated(
        server_store,
        prices_schema,
        interner,
        StoreAccessMode::ReadWrite,
    );
    let req = RpcSplitRequest {
        service_name: "corpus_30_client_server".to_owned(),
        graph,
        store_pins: vec![pin.clone()],
        client_capabilities: vec!["port:stdin".to_owned(), "port:stdout".to_owned()],
        server_capabilities: vec![pin.capability_name.clone()],
        grammar_source: CORPUS_RPC_GRAMMAR_SOURCE.to_owned(),
        routes: vec![RpcRouteBinding {
            route_id: CORPUS_30_ROUTE_ID.to_owned(),
            request_keypath: "api.Request".to_owned(),
            response_keypath: "api.Response".to_owned(),
            request_rule: "Request".to_owned(),
            response_rule: "Response".to_owned(),
            required_server_cap: pin.capability_name,
            max_payload_bytes: 4096,
        }],
        stage_limits: StageLimits::default(),
    };
    build_rpc_split_plan(&req)
}

fn compile_route_codecs(
    req: &RpcSplitRequest,
    cut_plan: &RpcCutPlan,
    staged: &StagedGrammarPlan,
    server_caps: &[String],
) -> Result<Vec<CompiledRouteCodec>, RpcSplitError> {
    let cut_by_dir_kp = index_cut_edges(cut_plan);
    let server_cap_set: FastHashSet<&str> = server_caps.iter().map(String::as_str).collect();
    let wire_mode = RpcWireCodecMode::from_grammar_mode(staged.mode);

    let mut sorted_bindings = req.routes.clone();
    sorted_bindings.sort_by(|a, b| a.route_id.cmp(&b.route_id));

    let mut seen_routes: FastHashSet<&str> = FastHashSet::default();
    seen_routes.reserve(sorted_bindings.len());
    let mut seen_idents: FastHashSet<String> = FastHashSet::default();
    seen_idents.reserve(sorted_bindings.len());
    let mut bound_cut_keys = FastHashSet::default();
    bound_cut_keys.reserve(cut_plan.cut_edges.len());
    let mut codecs = Vec::with_capacity(sorted_bindings.len());

    for r in &sorted_bindings {
        validate_single_route(
            r,
            &mut seen_routes,
            &mut seen_idents,
            &cut_by_dir_kp,
            &mut bound_cut_keys,
            staged,
            &server_cap_set,
        )?;
        let route_digest = compute_route_wire_digest(cut_plan, staged, r, wire_mode);
        codecs.push(CompiledRouteCodec {
            route_id: r.route_id.clone(),
            request_keypath: r.request_keypath.clone(),
            response_keypath: r.response_keypath.clone(),
            request_rule: r.request_rule.clone(),
            response_rule: r.response_rule.clone(),
            wire_mode,
            wire_schema_digest: route_digest,
            required_server_cap: r.required_server_cap.clone(),
            max_payload_bytes: r.max_payload_bytes,
            taint_on_server_entry: RpcTaintLabel::Untrusted,
        });
    }
    verify_all_cut_edges_bound(cut_plan, &bound_cut_keys)?;
    Ok(codecs)
}

fn compute_route_wire_digest(
    cut_plan: &RpcCutPlan,
    staged: &StagedGrammarPlan,
    route: &RpcRouteBinding,
    wire_mode: RpcWireCodecMode,
) -> RpcWireSchemaDigest {
    let mut h = Hasher::with_domain(DOM_RPC_WIRE_SCHEMA);
    h.write_tag(1);
    h.write_bytes(&cut_plan.handshake_digest);
    h.write_bytes(staged.summary.combined_digest.as_bytes());
    h.write_tag(wire_mode.tag());
    h.write_str(&route.route_id);
    h.write_str(&route.request_keypath);
    h.write_str(&route.response_keypath);
    h.write_str(&route.request_rule);
    h.write_str(&route.response_rule);
    h.write_str(&route.required_server_cap);
    h.write_u64(route.max_payload_bytes as u64);
    RpcWireSchemaDigest(*h.finish().as_bytes())
}

fn compute_global_wire_digest(
    cut_plan: &RpcCutPlan,
    staged: &StagedGrammarPlan,
    routes: &[CompiledRouteCodec],
    store_pins: &[RpcStorePin],
) -> RpcWireSchemaDigest {
    let mut h = Hasher::with_domain(DOM_RPC_WIRE_SCHEMA);
    h.write_tag(2);
    h.write_bytes(&cut_plan.handshake_digest);
    h.write_bytes(staged.summary.combined_digest.as_bytes());
    h.write_u64(routes.len() as u64);
    for r in routes {
        h.write_str(&r.route_id);
        h.write_bytes(r.wire_schema_digest.as_bytes());
    }
    h.write_u64(store_pins.len() as u64);
    for pin in store_pins {
        h.write_str(&pin.table_name);
        h.write_u64(pin.schema_version);
        h.write_u64(pin.schema_fingerprint);
    }
    RpcWireSchemaDigest(*h.finish().as_bytes())
}

fn compute_split_digest(
    service_name: &str,
    cut_plan: &RpcCutPlan,
    wire_schema_digest: RpcWireSchemaDigest,
    client_artifact_digest: [u8; 32],
    server_artifact_digest: [u8; 32],
) -> [u8; 32] {
    let mut h = Hasher::with_domain(DOM_RPC_SPLIT_PLAN);
    h.write_str(service_name);
    h.write_bytes(&cut_plan.plan_digest);
    h.write_bytes(wire_schema_digest.as_bytes());
    h.write_bytes(&client_artifact_digest);
    h.write_bytes(&server_artifact_digest);
    *h.finish().as_bytes()
}
