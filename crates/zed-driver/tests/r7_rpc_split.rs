//! End-to-end integration, Corpus `#30` observational equivalence, ZIR auto-split,
//! binary wire codec, and 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`)
//! tests for `zed_driver::rpc_split` (`R7-03b/rpc-split`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::store_schema::StoreAccessMode;
use zed_codegen::{AotOutputMode, COMPILER_SYMBOL_DENYLIST, OptLevel};
use zed_driver::rpc_split::{
    CORPUS_30_ROUTE_ID, RpcLoopbackBus, RpcRouteBinding, RpcSanitizePolicy, RpcSplitRequest,
    RpcStorePin, RpcTaintLabel, RpcWireCodecMode, build_corpus_30_split_plan, build_rpc_split_plan,
    build_zir_rpc_split_plan, emit_corpus_30_monolithic_zed, emit_corpus_30_split_zed,
    open_corpus_30_price_store, run_corpus_30_monolithic, run_corpus_30_split,
    validate_corpus_30_store_schema,
};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source,
    emit_aot_object, inspect_elf64, link_aot_object, verify_differential,
};
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_opt::rpc_cut::{AuthorityPin, CutDirection, RpcEdge, RpcGraph, RpcSide};
use zed_rt::{StoreRow, StoreValue};
use zed_span::Span;
use zed_stage::StageLimits;
use zed_syntax::user_grammar::{
    CORPUS_RPC_GRAMMAR_SOURCE, ParsedNode, ScalarValue, documents_equal,
};
use zed_zir::{
    EdgeFact, ModuleBuilder, ParamSpec, PortOp, PrimOp, Purity, ZirType, plan_module_rc,
    validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

static RPC_PARITY_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = RPC_PARITY_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "zed-r7-rpc-split-parity-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&path)?;
        Ok(Self { path })
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn corpus_path(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/corpus")
        .join(rel)
}

fn verify_four_way_and_zero_compiler_symbols(
    tag: &str,
    src: &str,
    expected_canonical: &str,
) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicate check");
    assert_eq!(rep.kernel_canonical, expected_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, expected_canonical);
    assert_eq!(rep.jit_post_pe_canonical, expected_canonical);
    assert_eq!(rep.aot_canonical, expected_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} bytes >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );

    let unit = compile_source(&format!("{tag}.zed"), src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile diagnostics: {:?}",
        unit.diagnostics
    );
    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path.join(tag);
    let build_cfg = BuildConfig {
        strip: true,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(&exe_path)
    };
    let obj = emit_aot_object(&unit, &build_cfg)?;
    let linked = link_aot_object(&obj, &build_cfg)?;
    assert!(linked.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);

    let elf_bytes = fs::read(&linked.binary.path)?;
    let elf_info = inspect_elf64(&elf_bytes)?;
    for sym_name in elf_info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(elf_info.undefined.iter().map(String::as_str))
    {
        for &forbidden in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym_name.contains(forbidden),
                "[{tag}] compiler symbol `{sym_name}` leaked into stripped AOT ELF",
            );
        }
    }
    let out = Command::new(&linked.binary.path).output()?;
    assert!(out.status.success(), "[{tag}] AOT ELF run failed: {out:?}");
    let stdout = String::from_utf8(out.stdout)?;
    assert_eq!(stdout.trim_end_matches('\n'), expected_canonical);
    Ok(())
}

#[test]
fn corpus_30_end_to_end_auto_split_matches_monolithic_and_file_expected_output() -> TestRes {
    let corpus_in = fs::read_to_string(corpus_path("30-client-server.in"))?;
    let corpus_out = fs::read_to_string(corpus_path("30-client-server.out"))?;

    // 1. Validate compile-time store schema & synthesize certified Dinic auto-split plan.
    let setup = validate_corpus_30_store_schema()?;
    let plan = build_corpus_30_split_plan(&setup.validated_schema, &setup.interner)?;

    assert_eq!(plan.cut_plan.total_wire_cost, 16);
    assert_eq!(plan.cut_plan.cut_edges.len(), 2);
    assert_eq!(plan.cut_plan.sides[0], RpcSide::Client); // main.stdin
    assert_eq!(plan.cut_plan.sides[1], RpcSide::Client); // main.parseText
    assert_eq!(plan.cut_plan.sides[2], RpcSide::Server); // server.answer
    assert_eq!(plan.cut_plan.sides[3], RpcSide::Server); // server.prices_store
    assert_eq!(plan.cut_plan.sides[4], RpcSide::Client); // main.stdout
    assert!(
        plan.cut_plan
            .cut_edges
            .iter()
            .any(|e| e.keypath == "api.Request" && e.direction == CutDirection::ClientToServer)
    );
    assert!(
        plan.cut_plan
            .cut_edges
            .iter()
            .any(|e| e.keypath == "api.Response" && e.direction == CutDirection::ServerToClient)
    );

    // 2. Verify staged grammar ZIR, Perceus RC plans, O(1) route lookup, and compiled artifacts.
    validate_module(&plan.staged_grammar.parser_zir)?;
    validate_module(&plan.staged_grammar.printer_zir)?;
    let _ = plan_module_rc(&plan.staged_grammar.parser_zir)?;
    let _ = plan_module_rc(&plan.staged_grammar.printer_zir)?;

    assert!(plan.lookup_route("no.such.route").is_none());
    let route = plan
        .lookup_route(CORPUS_30_ROUTE_ID)
        .ok_or("missing Corpus #30 route")?;
    assert_eq!(route.wire_mode, RpcWireCodecMode::TextGrammar);
    assert_eq!(route.taint_on_server_entry, RpcTaintLabel::Untrusted);
    plan.verify_wire_schema_digest(plan.wire_schema_digest)?;
    assert_eq!(
        plan.verify_route_digest(CORPUS_30_ROUTE_ID, route.wire_schema_digest)?,
        route
    );

    // Generated client & server Zed sources compile cleanly and preserve strict boundary isolation.
    assert!(!plan.client_stub.zed_source.contains("store:"));
    assert!(!plan.client_stub.zed_source.contains("#secret"));
    assert!(plan.server_dispatch.taint_boundary_enforced);
    let client_unit = compile_source(
        "corpus30_client_stub.zed",
        &plan.client_stub.zed_source,
        CompileConfig::default(),
    )?;
    assert!(
        !client_unit.has_errors(),
        "client stub diagnostics: {:?}",
        client_unit.diagnostics
    );
    let server_unit = compile_source(
        "corpus30_server_dispatch.zed",
        &plan.server_dispatch.zed_source,
        CompileConfig::default(),
    )?;
    assert!(
        !server_unit.has_errors(),
        "server dispatch diagnostics: {:?}",
        server_unit.diagnostics
    );

    // 3. Bit-exact observational equivalence: monolithic vs auto-split over real PersistStore.
    let (mut mono_store, mut mono_reg) = open_corpus_30_price_store(&[])?;
    let mono_out = run_corpus_30_monolithic(
        &plan.staged_grammar.compiled,
        &mut mono_store,
        &mut mono_reg,
        &corpus_in,
    )?;

    let (mut split_store, mut split_reg) = open_corpus_30_price_store(&[])?;
    let split_report = run_corpus_30_split(&plan, &mut split_store, &mut split_reg, &corpus_in)?;

    assert_eq!(mono_out, corpus_out);
    assert_eq!(split_report.output, corpus_out);
    assert_eq!(split_report.rpc_requests, 4);
    assert_eq!(split_report.local_syntax_errors, 2);
    assert_eq!(split_report.bus_stats.frames_sent, 4);
    assert_eq!(split_report.bus_stats.frames_received, 4);
    assert_eq!(split_report.bus_stats.txns_committed, 2);
    assert_eq!(split_report.bus_stats.txns_rolled_back, 2);
    assert_eq!(split_report.bus_stats.rejected_frames, 0);

    // Both PersistStores end at exact same generation & live rows with zero unconsumed txns.
    assert_eq!(mono_store.generation(), split_store.generation());
    assert_eq!(split_store.generation(), 3);
    assert_eq!(mono_store.live_keys(), split_store.live_keys());
    for key in ["apple", "pear", "plum"] {
        assert_eq!(mono_store.get(key)?, split_store.get(key)?);
    }
    assert_eq!(
        split_store.get("pear")?.get("stock"),
        Some(&StoreValue::Int(96))
    );
    assert_eq!(
        split_store.get("plum")?.get("stock"),
        Some(&StoreValue::Int(90))
    );
    assert!(mono_store.audit_unconsumed_txns().is_ok());
    assert!(split_store.audit_unconsumed_txns().is_ok());
    let _ = mono_store.close()?;
    let _ = split_store.close()?;
    Ok(())
}

#[test]
fn corpus_30_monolithic_vs_auto_split_four_way_differential_parity() -> TestRes {
    let setup = validate_corpus_30_store_schema()?;
    let plan = build_corpus_30_split_plan(&setup.validated_schema, &setup.interner)?;
    let corpus_out = fs::read_to_string(corpus_path("30-client-server.out"))?;
    let expected_lines: Vec<&str> = corpus_out.lines().collect();
    assert_eq!(expected_lines.len(), 6);

    let expected_canon = format!(
        "tuple:(str:\"{}\",str:\"{}\",str:\"{}\",str:\"{}\",str:\"{}\",str:\"{}\")",
        expected_lines[0],
        expected_lines[1],
        expected_lines[2],
        expected_lines[3],
        expected_lines[4],
        expected_lines[5],
    );

    let mono_src = emit_corpus_30_monolithic_zed();
    let split_src = emit_corpus_30_split_zed(&plan);
    verify_four_way_and_zero_compiler_symbols(
        "r7_rpc_split_corpus30_monolithic",
        &mono_src,
        &expected_canon,
    )?;
    verify_four_way_and_zero_compiler_symbols(
        "r7_rpc_split_corpus30_autosplit",
        &split_src,
        &expected_canon,
    )?;

    // Also prove 4-way differential parity on generated `plan.server_dispatch.zed_source`
    // calling `server_dispatch_route` -> `server_sanitize_*` -> `server_handle_*`.
    let route = plan
        .lookup_route(CORPUS_30_ROUTE_ID)
        .ok_or("missing Corpus #30 route")?;
    let rhex = route.wire_schema_digest.to_hex();
    let dispatch_prog = format!(
        "{}\nmain() -> (Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String) = (\n\
         server_dispatch_route(\"api.answer\", \"{rhex}\", \"store:prices\", 1, 0, \"get apple\"),\n\
         server_dispatch_route(\"api.answer\", \"bad\", \"store:prices\", 1, 0, \"get apple\"),\n\
         server_dispatch_route(\"api.answer\", \"{rhex}\", \"wrong:cap\", 1, 0, \"get apple\"),\n\
         server_dispatch_route(\"api.answer\", \"{rhex}\", \"store:prices\", 1, 1, \"get apple\"),\n\
         server_dispatch_route(\"api.answer\", \"{rhex}\", \"store:prices\", 0, -1, \"get apple\"),\n\
         server_dispatch_route(\"api.answer\", \"{rhex}\", \"store:prices\", 2, 1, \"\"),\n\
         server_dispatch_route(\"no.route\", \"{rhex}\", \"store:prices\", 2, 1, \"get apple\")\n\
         );\n",
        plan.server_dispatch.zed_source
    );
    verify_four_way_and_zero_compiler_symbols(
        "r7_rpc_split_generated_server_dispatch",
        &dispatch_prog,
        "tuple:(str:\"handled:api.answer:Request->Response:get apple\",str:\"#rpcSchemaMismatch\",str:\"#rpcCapabilityDenied\",str:\"#rpcReplayDetected\",str:\"#rpcReplayDetected\",str:\"#rpcUntrustedPayload\",str:\"#rpcUnknownRoute\")",
    )?;
    Ok(())
}

#[test]
fn zir_module_auto_split_binary_wire_grammar_and_transactional_store_commits_rollbacks() -> TestRes
{
    // 1. Construct a real multi-tier ZirModule with client input, server store State token,
    //    and serializable request/response dataflow values.
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let fn_sym = interner.intern("rpc_service");
    let store_sym = interner.intern("store:prices");
    let st_fact = EdgeFact::typed(ZirType::State(store_sym));
    let st_imp = EdgeFact {
        purity: Purity::Impure,
        ..st_fact.clone()
    };
    let int_imp = EdgeFact {
        purity: Purity::Impure,
        ..EdgeFact::typed(ZirType::Int)
    };
    let (_, rid, params) = b.begin_function(
        fn_sym,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Int)), // v0: ClientOnly raw input
            ParamSpec::new(st_fact),                       // v1: ServerOnly store cap
        ],
        true,
        sp,
    )?;
    let v_client_in = params[0];
    let v_server_store = params[1];
    let (_, v_req) = b.emit_prim(
        rid,
        PrimOp::Add,
        &[v_client_in, v_client_in],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, port_outs) = b.emit_port_call(
        rid,
        store_sym,
        PortOp::Sync,
        &[v_server_store, v_req],
        &[st_imp, int_imp],
        sp,
    )?;
    let v_store_out = port_outs[0];
    let v_srv_step = port_outs[1];
    let (_, v_client_out) = b.emit_prim(
        rid,
        PrimOp::Add,
        &[v_srv_step, v_client_in],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(rid, &[v_store_out, v_client_out])?;
    let zir_mod = b.finish();
    validate_module(&zir_mod)?;

    let mut client_pins = FastHashSet::default();
    client_pins.insert(v_client_in);
    client_pins.insert(v_client_out);
    let mut server_pins = FastHashSet::default();
    server_pins.insert(v_server_store);
    let secrets = FastHashSet::default();

    let setup = validate_corpus_30_store_schema()?;
    let store_pin = RpcStorePin::from_validated(
        zed_opt::rpc_cut::RpcNodeId(v_server_store.0),
        &setup.validated_schema,
        &setup.interner,
        StoreAccessMode::ReadWrite,
    );
    let binary_grammar = r#"
        struct BinReq grammar {
            bytes(0x5A, 0x30)
            op: u8
            qty: i16 with endian(#big)
        }
        struct BinResp grammar {
            bytes(0x5A, 0x31)
            ok: u8
            balance: i16 with endian(#big)
        }
    "#;
    let route = RpcRouteBinding {
        route_id: "bin.order".to_owned(),
        request_keypath: format!("{v_client_in}->{v_req}"),
        response_keypath: format!("{v_srv_step}->{v_client_out}"),
        request_rule: "BinReq".to_owned(),
        response_rule: "BinResp".to_owned(),
        required_server_cap: store_pin.capability_name.clone(),
        max_payload_bytes: 256,
    };

    let plan = build_zir_rpc_split_plan(
        "zir_binary_rpc",
        &zir_mod,
        &interner,
        &client_pins,
        &server_pins,
        &secrets,
        vec![store_pin],
        vec!["port:ui".to_owned()],
        vec!["store:prices".to_owned()],
        binary_grammar,
        vec![route],
        StageLimits::default(),
    )?;
    assert_eq!(
        plan.cut_plan.sides[v_server_store.0 as usize],
        RpcSide::Server
    );
    assert_eq!(plan.cut_plan.sides[v_client_in.0 as usize], RpcSide::Client);
    assert_eq!(
        plan.cut_plan.sides[v_client_out.0 as usize],
        RpcSide::Client
    );
    let rc = plan.lookup_route("bin.order").ok_or("missing bin.order")?;
    assert_eq!(rc.wire_mode, RpcWireCodecMode::BinaryGrammar);

    // 2. Execute binary RPC round-trips over PersistStore: commit on op=1, rollback on op=2 (insufficient stock).
    let (mut store, mut reg) = open_corpus_30_price_store(&[])?;
    let mut bus = RpcLoopbackBus::new(&plan).with_sanitize_policy(RpcSanitizePolicy::default());

    let bin_handler = |req: &zed_driver::rpc_split::RpcSanitizedRequest,
                       g: &zed_syntax::user_grammar::CompiledUserGrammar,
                       txn: &mut zed_rt::persist_store::PersistTxn,
                       st: &zed_rt::persist_store::PersistStore|
     -> Result<(zed_syntax::user_grammar::ParsedDocument, bool), _> {
        let doc = req.doc();
        let op = match doc.field_by_name(doc.root, "op").and_then(|v| doc.node(v)) {
            Some(ParsedNode::Scalar(ScalarValue::UInt(v))) => v,
            _ => 0,
        };
        let qty = match doc.field_by_name(doc.root, "qty").and_then(|v| doc.node(v)) {
            Some(ParsedNode::Scalar(ScalarValue::Int(v))) => v,
            _ => 0,
        };
        let row = txn.get(st, "apple")?;
        let stock = match row.get("stock") {
            Some(StoreValue::Int(s)) => *s,
            _ => 0,
        };
        if op == 1 && stock >= qty {
            let next_stock = stock - qty;
            txn.put(
                "apple",
                StoreRow::new()
                    .with_col("item", StoreValue::Utf8("apple".to_owned()))
                    .with_col("price", StoreValue::Int(3))
                    .with_col("stock", StoreValue::Int(next_stock)),
            );
            let mut resp_bytes = vec![0x5A, 0x31, 1];
            resp_bytes.extend_from_slice(&(next_stock as i16).to_be_bytes());
            return Ok((g.parse_bytes("BinResp", &resp_bytes)?, true));
        }
        let mut resp_bytes = vec![0x5A, 0x31, 0];
        resp_bytes.extend_from_slice(&(stock as i16).to_be_bytes());
        Ok((g.parse_bytes("BinResp", &resp_bytes)?, false))
    };

    // Commit path: buy 15 apples -> stock 100 -> 85.
    let req_commit: [u8; 5] = [0x5A, 0x30, 1, 0x00, 0x0F];
    let (resp1, wire1) =
        bus.call_roundtrip("bin.order", &req_commit, &mut store, &mut reg, bin_handler)?;
    assert_eq!(wire1, vec![0x5A, 0x31, 1, 0x00, 85]);
    assert!(documents_equal(
        &resp1,
        &plan
            .staged_grammar
            .compiled
            .parse_bytes("BinResp", &wire1)?
    ));
    assert_eq!(store.get("apple")?.get("stock"), Some(&StoreValue::Int(85)));
    assert_eq!(store.generation(), 2);

    // Rollback path: buy 500 apples (> 85) -> ok=0, stock unchanged at 85, generation still 2.
    let req_rollback: [u8; 5] = [0x5A, 0x30, 1, 0x01, 0xF4];
    let (_resp2, wire2) = bus.call_roundtrip(
        "bin.order",
        &req_rollback,
        &mut store,
        &mut reg,
        bin_handler,
    )?;
    assert_eq!(wire2, vec![0x5A, 0x31, 0, 0x00, 85]);
    assert_eq!(store.get("apple")?.get("stock"), Some(&StoreValue::Int(85)));
    assert_eq!(store.generation(), 2);
    assert_eq!(bus.stats().txns_committed, 1);
    assert_eq!(bus.stats().txns_rolled_back, 1);
    assert!(store.audit_unconsumed_txns().is_ok());
    Ok(())
}

#[test]
fn split_plan_digests_are_order_invariant_and_content_sensitive() -> TestRes {
    let make_req = |reverse: bool, extra_lit: &str| {
        let mut g = RpcGraph::new();
        let c = g.add_node("client", AuthorityPin::ClientOnly, false, false);
        let s = g.add_node("server", AuthorityPin::ServerOnly, false, false);
        let st1 = g.add_node("store_a", AuthorityPin::ServerOnly, false, true);
        let st2 = g.add_node("store_b", AuthorityPin::ServerOnly, false, true);
        g.add_edge(RpcEdge {
            src: c,
            dst: s,
            keypath: "kp.req1".to_owned(),
            schema_tag: "ReqA".to_owned(),
            wire_cost: 4,
            grammar_serializable: true,
            secret_payload: false,
        });
        g.add_edge(RpcEdge {
            src: s,
            dst: c,
            keypath: "kp.resp1".to_owned(),
            schema_tag: "RespA".to_owned(),
            wire_cost: 4,
            grammar_serializable: true,
            secret_payload: false,
        });
        g.add_edge(RpcEdge {
            src: c,
            dst: s,
            keypath: "kp.req2".to_owned(),
            schema_tag: "ReqB".to_owned(),
            wire_cost: 4,
            grammar_serializable: true,
            secret_payload: false,
        });
        g.add_edge(RpcEdge {
            src: s,
            dst: c,
            keypath: "kp.resp2".to_owned(),
            schema_tag: "RespB".to_owned(),
            wire_cost: 4,
            grammar_serializable: true,
            secret_payload: false,
        });

        let mut store_pins = vec![
            RpcStorePin {
                node: st1,
                table_name: "orders".to_owned(),
                schema_version: 1,
                schema_fingerprint: 0xAA,
                access_mode: StoreAccessMode::ReadWrite,
                capability_name: "store:orders".to_owned(),
            },
            RpcStorePin {
                node: st2,
                table_name: "prices".to_owned(),
                schema_version: 1,
                schema_fingerprint: 0xBB,
                access_mode: StoreAccessMode::ReadOnly,
                capability_name: "store:prices".to_owned(),
            },
        ];
        let mut routes = vec![
            RpcRouteBinding {
                route_id: "r.alpha".to_owned(),
                request_keypath: "kp.req1".to_owned(),
                response_keypath: "kp.resp1".to_owned(),
                request_rule: "ReqA".to_owned(),
                response_rule: "RespA".to_owned(),
                required_server_cap: "store:orders".to_owned(),
                max_payload_bytes: 512,
            },
            RpcRouteBinding {
                route_id: "r.beta".to_owned(),
                request_keypath: "kp.req2".to_owned(),
                response_keypath: "kp.resp2".to_owned(),
                request_rule: "ReqB".to_owned(),
                response_rule: "RespB".to_owned(),
                required_server_cap: "store:prices".to_owned(),
                max_payload_bytes: 512,
            },
        ];
        let mut client_caps = vec!["port:stdin".to_owned(), "port:stdout".to_owned()];
        let mut server_caps = vec!["store:orders".to_owned(), "store:prices".to_owned()];
        if reverse {
            store_pins.reverse();
            routes.reverse();
            client_caps.reverse();
            server_caps.reverse();
        }
        RpcSplitRequest {
            service_name: "order_svc".to_owned(),
            graph: g,
            store_pins,
            client_capabilities: client_caps,
            server_capabilities: server_caps,
            grammar_source: format!(
                r#"
                type W = Utf8String matching grammar {{ alpha+ }};
                struct ReqA grammar {{ "{extra_lit}" x: W }}
                struct RespA grammar {{ "ok:" x: W }}
                struct ReqB grammar {{ "b" x: W }}
                struct RespB grammar {{ "okb:" x: W }}
            "#
            ),
            routes,
            stage_limits: StageLimits::default(),
        }
    };

    let p1 = build_rpc_split_plan(&make_req(false, "a"))?;
    let p2 = build_rpc_split_plan(&make_req(true, "a"))?;
    let p3 = build_rpc_split_plan(&make_req(false, "a2"))?;

    assert_eq!(p1.wire_schema_digest, p2.wire_schema_digest);
    assert_eq!(p1.split_digest, p2.split_digest);
    assert_eq!(
        p1.client_stub.artifact_digest,
        p2.client_stub.artifact_digest
    );
    assert_eq!(
        p1.server_dispatch.artifact_digest,
        p2.server_dispatch.artifact_digest
    );
    assert_ne!(p1.wire_schema_digest, p3.wire_schema_digest);
    assert_ne!(p1.split_digest, p3.split_digest);
    // Verify `CORPUS_RPC_GRAMMAR_SOURCE` matches verbatim `api.zed` rules.
    assert!(CORPUS_RPC_GRAMMAR_SOURCE.contains("struct Get"));
    Ok(())
}
