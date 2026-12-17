//! Real auto-split client/server RPC artifact compilation and wired native execution over
//! OS loopback TCP (`127.0.0.1:0`) and framed pipes (`R7-03b/rpc-split`, Corpus `#30`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::sync::mpsc;

use zed_codegen::OptLevel;
use zed_codegen::ssa_rpc_split::RpcNativeClientJit;
use zed_opt::rpc_cut::{RpcCutError, RpcGraph, solve_rpc_cut};
use zed_rt::persist_store::PersistStore;
use zed_rt::{
    DEFAULT_STACK_LIMIT, OwnedWord, ResourceFinalizerRegistry, RtContext, RtRpcClient, RtRpcError,
    RtRpcLoopbackServer, RtRpcPipeClient, RtRpcTcpClient, StoreValue, builtin_atom,
};
use zed_syntax::SyntaxMode;
use zed_syntax::user_grammar::GrammarExecError;

use crate::rpc_split::{
    CORPUS_30_ROUTE_ID, RpcBusStats, RpcLoopbackBus, RpcSanitizePolicy, RpcSplitError,
    RpcSplitPlan, RpcWireSchemaDigest, corpus_30_server_handler, open_corpus_30_price_store,
};
use crate::{
    CompileConfig, CompiledUnit, DiagFormat, DriverError, compile_source_with_mode, rt_err,
};

/// Physical wire transport selected for wired auto-split RPC execution (Rule T1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RpcTransportMode {
    /// Real OS loopback TCP socket (`127.0.0.1:0`) with dedicated server thread.
    LoopbackTcp,
    /// Deterministic in-memory framed `ZRPC` v2 byte pipe (zero OS socket overhead).
    DeterministicPipe,
}

/// Real compiled client and server partition artifacts produced from an [`RpcSplitPlan`].
pub struct CompiledSplitPartitions {
    /// Compiled client partition `.zed` unit (guaranteed zero server store capabilities).
    pub client_unit: CompiledUnit,
    /// Compiled server dispatch `.zed` unit (enforcing schema, capability, replay, and taint).
    pub server_unit: CompiledUnit,
    /// Native Cranelift JIT client stub invoking `zed_rt_rpc_*` C-ABI symbols.
    pub native_client_jit: RpcNativeClientJit,
    /// Pinned 32-byte wire schema digest shared by both partitions.
    pub wire_schema_digest: RpcWireSchemaDigest,
}

/// Server-side transactional state summary returned after wired RPC shutdown.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WiredServerSnapshot {
    /// Final `PersistStore` committed generation counter.
    pub store_generation: u64,
    /// Final per-item remaining stock counts from `prices`.
    pub item_stocks: BTreeMap<String, i64>,
    /// Server-side framed RPC bus telemetry.
    pub bus_stats: RpcBusStats,
    /// `true` iff `PersistStore::audit_unconsumed_txns()` passed cleanly.
    pub zero_unconsumed_txns: bool,
}

/// End-to-end report produced by [`run_corpus_30_wired_transport`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WiredCorpus30Report {
    /// Transport mode exercised (`LoopbackTcp` or `DeterministicPipe`).
    pub transport: RpcTransportMode,
    /// Newline-terminated canonical output matching `zed/corpus/30-client-server.out`.
    pub output: String,
    /// Requests sent through the native JIT stub over framed wire transport.
    pub rpc_requests: usize,
    /// Malformed lines rejected locally on the client without touching the wire.
    pub local_syntax_errors: usize,
    /// Client `RtHeap::live_objects()` verified after full release (guaranteed `0`).
    pub client_live_objects: u64,
    /// Final transactional server snapshot.
    pub server: WiredServerSnapshot,
}

/// Compiles partitioned client-stub and server-dispatch `.zed` sources plus native JIT client stub.
pub fn compile_split_partitions(
    plan: &RpcSplitPlan,
    mode: SyntaxMode,
    opt: OptLevel,
) -> Result<CompiledSplitPartitions, DriverError> {
    compile_split_partitions_with_config(plan, mode, opt, CompileConfig::default())
}

fn compile_split_partitions_with_config(
    plan: &RpcSplitPlan,
    mode: SyntaxMode,
    opt: OptLevel,
    config: CompileConfig,
) -> Result<CompiledSplitPartitions, DriverError> {
    let client_src = &plan.client_stub.zed_source;
    if client_src.contains("store:") || client_src.contains("#secret") {
        return Err(DriverError::Runtime(
            "client split partition leaked server store capability or #secret marker".to_owned(),
        ));
    }
    if !plan.server_dispatch.taint_boundary_enforced {
        return Err(DriverError::Runtime(
            "server split partition is missing `#untrusted` taint boundary enforcement".to_owned(),
        ));
    }
    let client_unit =
        compile_source_with_mode("rpc_client_partition.zed", client_src, config, mode)?;
    check_compiled_unit(&client_unit)?;
    let server_unit = compile_source_with_mode(
        "rpc_server_partition.zed",
        &plan.server_dispatch.zed_source,
        config,
        mode,
    )?;
    check_compiled_unit(&server_unit)?;
    let native_client_jit = RpcNativeClientJit::compile(opt)?;
    Ok(CompiledSplitPartitions {
        client_unit,
        server_unit,
        native_client_jit,
        wire_schema_digest: plan.wire_schema_digest,
    })
}

fn check_compiled_unit(unit: &CompiledUnit) -> Result<(), DriverError> {
    if unit.has_errors() {
        return Err(DriverError::CompileFailed {
            error_count: unit.diagnostics.error_count(),
            rendered: unit.render_diagnostics(DiagFormat::Plain),
        });
    }
    Ok(())
}

/// Fail-closed audit rejecting any RPC partition graph whose mandatory cut
/// carries `#secret` values or non-grammar-serializable capabilities.
pub fn check_rpc_cut_boundary(graph: &RpcGraph) -> Result<(), RpcCutError> {
    let _ = solve_rpc_cut(graph)?;
    Ok(())
}

/// Executes Corpus `#30` via native JIT client stubs over `ZRPC` v2 frames (TCP or pipe).
pub fn run_corpus_30_wired_transport(
    plan: &RpcSplitPlan,
    native_jit: &RpcNativeClientJit,
    input: &str,
    transport: RpcTransportMode,
    sanitize_policy: RpcSanitizePolicy,
) -> Result<WiredCorpus30Report, DriverError> {
    match transport {
        RpcTransportMode::LoopbackTcp => {
            let (server, snap_rx) =
                spawn_corpus_30_tcp_server(plan.clone(), sanitize_policy, None)?;
            let tcp = RtRpcTcpClient::connect(server.addr()).map_err(rt_err)?;
            finish_wired_corpus_30(
                transport,
                plan,
                native_jit,
                Box::new(tcp),
                input,
                Some(server),
                snap_rx,
            )
        }
        RpcTransportMode::DeterministicPipe => {
            let (store, reg) = open_corpus_30_price_store(&[]).map_err(rt_err)?;
            let (snap_tx, snap_rx) = mpsc::channel();
            let mut guard = PipeServerGuard {
                plan: plan.clone(),
                store: Some(store),
                reg,
                policy: sanitize_policy,
                bus_state: None,
                snap_tx,
            };
            let pipe = RtRpcPipeClient::new(move |req| guard.dispatch(req));
            finish_wired_corpus_30(
                transport,
                plan,
                native_jit,
                Box::new(pipe),
                input,
                None,
                snap_rx,
            )
        }
    }
}

/// Sends a single raw client RPC request through `native_jit` + `zed_rt_rpc_call`
/// using explicit `client_digest`, returning the UTF-8 response or failure atom code.
pub fn call_single_wired_rpc(
    native_jit: &RpcNativeClientJit,
    ctx: &mut RtContext,
    route_id: &str,
    client_digest: RpcWireSchemaDigest,
    payload: &str,
) -> Result<Result<String, u32>, DriverError> {
    let route_w = ctx.heap.alloc_rope_str_owned(route_id).map_err(rt_err)?;
    let Ok(digest_w) = ctx.heap.alloc_bytes_owned(client_digest.as_bytes()) else {
        let _ = ctx.heap.release(route_w);
        return Err(DriverError::Runtime("rpc digest alloc failed".to_owned()));
    };
    let Ok(payload_w) = ctx.heap.alloc_rope_str_owned(payload) else {
        let _ = (ctx.heap.release(digest_w), ctx.heap.release(route_w));
        return Err(DriverError::Runtime("rpc payload alloc failed".to_owned()));
    };
    let (result, resp_opt) =
        match native_jit.call_rpc_owned(ctx, &route_w, &digest_w, &payload_w, true) {
            Ok(resp_w) => (decode_rpc_response_word(ctx, &resp_w), Some(resp_w)),
            Err(e) => (Err(e.into()), None),
        };
    let rel_err = resp_opt
        .into_iter()
        .chain([payload_w, digest_w, route_w])
        .filter_map(|w| release_rpc_word(ctx, w).err())
        .next();
    match rel_err {
        Some(e) => result.and(Err(e)),
        None => result,
    }
}

fn decode_rpc_response_word(
    ctx: &RtContext,
    resp_w: &OwnedWord,
) -> Result<Result<String, u32>, DriverError> {
    if let Some(atom_code) = resp_w.as_atom() {
        return Ok(Err(atom_code));
    }
    let wref = resp_w.as_ref(&ctx.heap).map_err(rt_err)?;
    Ok(Ok(ctx.heap.inspect_rope_to_string(wref).map_err(rt_err)?))
}

fn release_rpc_word(ctx: &mut RtContext, owned: OwnedWord) -> Result<(), DriverError> {
    ctx.heap.release(owned).map_err(rt_err)
}

/// Spawns a real OS loopback TCP server bound to `127.0.0.1:0` running
/// `plan`'s server dispatcher over a fresh Corpus `#30` `PersistStore` with
/// explicit capability and `#untrusted` sanitization policies.
pub fn spawn_corpus_30_tcp_server(
    plan: RpcSplitPlan,
    sanitize_policy: RpcSanitizePolicy,
    granted_server_caps: Option<Vec<String>>,
) -> Result<(RtRpcLoopbackServer, mpsc::Receiver<WiredServerSnapshot>), DriverError> {
    let (snap_tx, snap_rx) = mpsc::channel();
    let server = RtRpcLoopbackServer::spawn_with_state(
        move || {
            let (store, reg) = match open_corpus_30_price_store(&[]) {
                Ok(pair) => pair,
                Err(e) => {
                    return Err(RtRpcError::Transport {
                        detail: e.to_string(),
                    });
                }
            };
            Ok((
                plan,
                store,
                reg,
                sanitize_policy,
                granted_server_caps,
                None::<ServerBusBox>,
            ))
        },
        move |st, req| {
            dispatch_owned_server_frame(
                &st.0,
                &mut st.1,
                &mut st.2,
                st.3,
                st.4.as_deref(),
                &mut st.5,
                req,
            )
        },
        move |st| {
            let stats = st.5.as_ref().map_or_else(RpcBusStats::default, |b| b.stats);
            let _ = snap_tx.send(snapshot_corpus_30_store(st.1, stats));
        },
    )
    .map_err(rt_err)?;
    Ok((server, snap_rx))
}

struct ServerBusBox {
    last_nonce: u64,
    stats: RpcBusStats,
}

fn dispatch_owned_server_frame(
    plan: &RpcSplitPlan,
    store: &mut PersistStore,
    reg: &mut ResourceFinalizerRegistry<PersistStore>,
    policy: RpcSanitizePolicy,
    caps_override: Option<&[String]>,
    state_slot: &mut Option<ServerBusBox>,
    req_bytes: &[u8],
) -> Result<Vec<u8>, RtRpcError> {
    let box_st = state_slot.get_or_insert_with(|| ServerBusBox {
        last_nonce: 0,
        stats: RpcBusStats::default(),
    });
    let req_frame = zed_rt::rt_decode_rpc_frame(req_bytes, zed_rt::RT_RPC_MAX_PAYLOAD_BYTES)?;
    if req_frame.nonce == 0 || req_frame.nonce <= box_st.last_nonce {
        box_st.stats.rejected_frames += 1;
        return Err(RtRpcError::ReplayDetected {
            last: box_st.last_nonce,
            actual: req_frame.nonce,
        });
    }
    let mut bus = RpcLoopbackBus::new(plan).with_sanitize_policy(policy);
    if let Some(caps) = caps_override {
        bus = bus.with_granted_server_caps(caps.iter().cloned());
    }
    let resp = bus.dispatch_server_frame(req_bytes, store, reg, corpus_30_server_handler);
    let delta = bus.stats();
    box_st.stats.txns_committed += delta.txns_committed;
    box_st.stats.txns_rolled_back += delta.txns_rolled_back;
    box_st.stats.rejected_frames += delta.rejected_frames;
    match resp {
        Ok(wire) => {
            box_st.last_nonce = req_frame.nonce;
            box_st.stats.frames_sent += 1;
            box_st.stats.frames_received += 1;
            Ok(wire)
        }
        Err(err) => Err(map_split_err_to_rt(err)),
    }
}

struct PipeServerGuard {
    plan: RpcSplitPlan,
    store: Option<PersistStore>,
    reg: ResourceFinalizerRegistry<PersistStore>,
    policy: RpcSanitizePolicy,
    bus_state: Option<ServerBusBox>,
    snap_tx: mpsc::Sender<WiredServerSnapshot>,
}

impl PipeServerGuard {
    fn dispatch(&mut self, req_bytes: &[u8]) -> Result<Vec<u8>, RtRpcError> {
        let Some(store) = self.store.as_mut() else {
            return Err(RtRpcError::Transport {
                detail: "pipe server store closed".to_owned(),
            });
        };
        dispatch_owned_server_frame(
            &self.plan,
            store,
            &mut self.reg,
            self.policy,
            None,
            &mut self.bus_state,
            req_bytes,
        )
    }
}

impl Drop for PipeServerGuard {
    fn drop(&mut self) {
        if let Some(store) = self.store.take() {
            let stats = self
                .bus_state
                .as_ref()
                .map_or_else(RpcBusStats::default, |b| b.stats);
            let _ = self.snap_tx.send(snapshot_corpus_30_store(store, stats));
        }
    }
}

fn finish_wired_corpus_30(
    transport: RpcTransportMode,
    plan: &RpcSplitPlan,
    native_jit: &RpcNativeClientJit,
    client: Box<dyn RtRpcClient>,
    input: &str,
    server_handle: Option<RtRpcLoopbackServer>,
    snap_rx: mpsc::Receiver<WiredServerSnapshot>,
) -> Result<WiredCorpus30Report, DriverError> {
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.set_rpc_client(client);
    let (output, rpc_requests, local_syntax_errors) =
        drive_corpus_30_client(plan, native_jit, &mut rt, input)?;
    let client_live_objects = rt.heap.live_objects();
    drop(rt.take_rpc_client());
    if let Some(srv) = server_handle {
        srv.shutdown();
    }
    let server = snap_rx.recv().map_err(rt_err)?;
    Ok(WiredCorpus30Report {
        transport,
        output,
        rpc_requests,
        local_syntax_errors,
        client_live_objects,
        server,
    })
}

fn drive_corpus_30_client(
    plan: &RpcSplitPlan,
    native_jit: &RpcNativeClientJit,
    rt: &mut RtContext,
    input: &str,
) -> Result<(String, usize, usize), DriverError> {
    let grammar = &plan.staged_grammar.compiled;
    let mut out = String::with_capacity(input.len() * 2);
    let mut rpc_requests = 0usize;
    let mut local_syntax_errors = 0usize;

    for line in input.lines() {
        match grammar.parse_text("Request", line) {
            Err(GrammarExecError::Syntax(err)) => {
                local_syntax_errors += 1;
                let _ = writeln!(out, "bad request at {}", err.pos);
            }
            Err(other) => return Err(rt_err(other)),
            Ok(doc) => {
                let canonical = grammar.serialize_text(&doc).map_err(rt_err)?;
                rpc_requests += 1;
                match call_single_wired_rpc(
                    native_jit,
                    rt,
                    CORPUS_30_ROUTE_ID,
                    plan.wire_schema_digest,
                    &canonical,
                )? {
                    Ok(resp_text) => {
                        let resp_doc =
                            grammar.parse_text("Response", &resp_text).map_err(rt_err)?;
                        let printed = grammar.serialize_text(&resp_doc).map_err(rt_err)?;
                        out.push_str(&printed);
                        out.push('\n');
                    }
                    Err(atom_code) => {
                        return Err(DriverError::Runtime(format!(
                            "wired Corpus #30 RPC call returned failure atom code {atom_code} (contractMismatch={})",
                            builtin_atom::CONTRACT_MISMATCH
                        )));
                    }
                }
            }
        }
    }
    Ok((out, rpc_requests, local_syntax_errors))
}

fn snapshot_corpus_30_store(store: PersistStore, bus_stats: RpcBusStats) -> WiredServerSnapshot {
    let mut item_stocks = BTreeMap::new();
    for key in ["apple", "pear", "plum"] {
        if let Ok(row) = store.get(key)
            && let Some(StoreValue::Int(stock)) = row.get("stock")
        {
            item_stocks.insert(key.to_owned(), *stock);
        }
    }
    let zero_unconsumed_txns = store.audit_unconsumed_txns().is_ok();
    let store_generation = store.generation();
    let _ = store.close();
    WiredServerSnapshot {
        store_generation,
        item_stocks,
        bus_stats,
        zero_unconsumed_txns,
    }
}

fn map_split_err_to_rt(err: RpcSplitError) -> RtRpcError {
    match err {
        RpcSplitError::SchemaMismatch { .. } => RtRpcError::SchemaMismatch,
        RpcSplitError::CapabilityDenied { detail, .. } => RtRpcError::CapabilityDenied { detail },
        RpcSplitError::ReplayDetected {
            expected_gt,
            actual,
        } => RtRpcError::ReplayDetected {
            last: expected_gt,
            actual,
        },
        RpcSplitError::UntrustedPayloadRejected { detail, .. } => {
            RtRpcError::UntrustedPayload { detail }
        }
        RpcSplitError::UnknownRoute { route } => RtRpcError::RouteMismatch {
            expected: route,
            actual: "<unknown>".to_owned(),
        },
        other => RtRpcError::MalformedFrame {
            detail: other.to_string(),
        },
    }
}

#[cfg(test)]
#[path = "rpc_split_wire_tests.rs"]
mod tests;
