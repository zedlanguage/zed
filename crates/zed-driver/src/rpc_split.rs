//! End-to-end auto-split client/server RPC codegen, bijective grammar wire
//! framing, capability/taint boundary enforcement, and deterministic loopback
//! execution over transactional [`zed_rt::persist_store::PersistStore`]
//! (`R7-03b/rpc-split`, `design/05-04 §4.6`, `design/05-05 §6.3`, Corpus `#30`).
//!
//! Composes directly with zero duplication:
//! - [`zed_opt::rpc_cut`] Dinic min-cut authority partitioner & `#contractMismatch` digest
//! - [`zed_syntax::user_grammar`] bijective parser/printer compilation (text & binary)
//! - [`zed_stage::grammar_mix`] compile-time staged grammar ZIR & BLAKE3 digests
//! - [`zed_check::store_schema`] compile-time pinned `store(...)` validation
//! - [`zed_rt::persist_store::PersistStore`] atomic WAL/snapshot transactional commits.

#![forbid(unsafe_code)]

mod bus;
mod codegen;
mod corpus30;
mod frame;
mod plan;
mod sanitize;
mod types;
mod validate;

pub use bus::{RpcBusStats, RpcLoopbackBus};
pub use codegen::{emit_corpus_30_monolithic_zed, emit_corpus_30_split_zed};
pub use corpus30::{
    CORPUS_30_ROUTE_ID, Corpus30ExecutionReport, Corpus30StoreSetup, corpus_30_server_handler,
    open_corpus_30_price_store, run_corpus_30_monolithic, run_corpus_30_split,
    validate_corpus_30_store_schema,
};
pub use frame::{
    MAX_RPC_WIRE_FRAME_BYTES, RPC_WIRE_HEADER_BYTES, RPC_WIRE_MAGIC, RPC_WIRE_VERSION,
    RpcFrameKind, RpcWireFrame, decode_wire_frame, decode_wire_frame_bounded, encode_wire_frame,
};
pub use plan::{build_corpus_30_split_plan, build_rpc_split_plan, build_zir_rpc_split_plan};
pub use sanitize::{RpcSanitizePolicy, RpcSanitizedRequest, sanitize_inbound_frame};
pub use types::{
    ClientStubArtifact, CompiledRouteCodec, DOM_RPC_ARTIFACT, DOM_RPC_FRAME_WIRE,
    DOM_RPC_SPLIT_PLAN, DOM_RPC_WIRE_SCHEMA, RpcRouteBinding, RpcSplitError, RpcSplitPlan,
    RpcSplitRequest, RpcStorePin, RpcTaintLabel, RpcWireCodecMode, RpcWireSchemaDigest,
    ServerDispatchArtifact,
};
