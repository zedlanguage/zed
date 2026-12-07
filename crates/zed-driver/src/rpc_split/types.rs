//! Core data types, BLAKE3 schema digests, capability/store pins, and fail-closed
//! error taxonomy for auto-split client/server RPC compilation (`R7-03b/rpc-split`).

#![forbid(unsafe_code)]

use std::fmt;

use thiserror::Error;
use zed_check::store_schema::{StoreAccessMode, ValidatedStoreSchema};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_opt::rpc_cut::{RpcCutError, RpcCutPlan, RpcGraph, RpcNodeId};
use zed_rt::persist_store::PersistError;
use zed_stage::StageLimits;
use zed_stage::grammar_mix::{GrammarMixError, StagedGrammarPlan};
use zed_syntax::user_grammar::{
    GrammarExecError, GrammarMode, GrammarParseError, GrammarVerifyError,
};

/// Canonical BLAKE3 domain tag for [`RpcWireSchemaDigest`] (`#rpcSchemaMismatch`).
pub const DOM_RPC_WIRE_SCHEMA: &str = "zed.driver.rpc_wire_schema.v1";

/// Canonical BLAKE3 domain tag for [`RpcSplitPlan::split_digest`].
pub const DOM_RPC_SPLIT_PLAN: &str = "zed.driver.rpc_split_plan.v1";

/// Canonical BLAKE3 domain tag for framed wire integrity checksums.
pub const DOM_RPC_FRAME_WIRE: &str = "zed.driver.rpc_wire_frame.v1";

/// Canonical BLAKE3 domain tag for generated client/server split artifacts.
pub const DOM_RPC_ARTIFACT: &str = "zed.driver.rpc_split_artifact.v1";

/// Canonical 32-byte BLAKE3 digest pinning an auto-split RPC wire protocol schema.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RpcWireSchemaDigest(pub [u8; 32]);

impl RpcWireSchemaDigest {
    /// Borrows the raw 32-byte digest.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Formats the digest as lowercase 64-character hex.
    #[must_use]
    pub fn to_hex(&self) -> String {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut out = String::with_capacity(64);
        for &b in &self.0 {
            out.push(HEX[(b >> 4) as usize] as char);
            out.push(HEX[(b & 0x0f) as usize] as char);
        }
        out
    }
}

impl fmt::Display for RpcWireSchemaDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}

/// Taint status attached to decoded payloads crossing the RPC server boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RpcTaintLabel {
    /// Trusted internal or explicitly sanitized payload (`#clean`).
    Clean,
    /// Untrusted client-supplied wire payload (`#untrusted`), requiring explicit
    /// boundary validation before reaching persistent server state.
    Untrusted,
}

/// Bijective wire encoding mode synthesized for an RPC boundary route.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RpcWireCodecMode {
    /// Canonical text `struct T grammar { ... }` codec.
    TextGrammar,
    /// Canonical binary `struct T grammar { ... }` wire codec.
    BinaryGrammar,
}

impl RpcWireCodecMode {
    /// Derives the wire codec mode from a verified [`GrammarMode`].
    #[inline]
    #[must_use]
    pub const fn from_grammar_mode(mode: GrammarMode) -> Self {
        match mode {
            GrammarMode::Text => Self::TextGrammar,
            GrammarMode::Binary => Self::BinaryGrammar,
        }
    }

    /// Stable discriminant tag for framed BLAKE3 hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::TextGrammar => 1,
            Self::BinaryGrammar => 2,
        }
    }
}

/// Server-pinned persistent `store(...)` table descriptor validated via `zed-check::store_schema`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RpcStorePin {
    /// Graph node representing this persistent table (must be `AuthorityPin::ServerOnly`).
    pub node: RpcNodeId,
    /// Canonical table/schema name.
    pub table_name: String,
    /// Pinned schema version (`>= 1`).
    pub schema_version: u64,
    /// Canonical 64-bit schema fingerprint from `zed_check::store_schema::ValidatedStoreSchema`.
    pub schema_fingerprint: u64,
    /// Access direction enforced on the server store binding.
    pub access_mode: StoreAccessMode,
    /// Required server-side capability token (e.g. `"store:prices"`).
    pub capability_name: String,
}

impl RpcStorePin {
    /// Constructs a server-pinned store descriptor directly from a validated
    /// `zed_check::store_schema::ValidatedStoreSchema`.
    #[must_use]
    pub fn from_validated(
        node: RpcNodeId,
        validated: &ValidatedStoreSchema,
        interner: &Interner,
        access_mode: StoreAccessMode,
    ) -> Self {
        let table_name = interner
            .resolve(validated.schema().name)
            .unwrap_or("")
            .to_owned();
        let capability_name = format!("store:{table_name}");
        Self {
            node,
            table_name,
            schema_version: validated.version(),
            schema_fingerprint: validated.fingerprint(),
            access_mode,
            capability_name,
        }
    }
}

/// Declarative binding tying a cut-crossing RPC route to its bijective request
/// and response grammar rules, server capability guard, and frame size cap.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RpcRouteBinding {
    /// Unique canonical route identifier (e.g. `"api.answer"`).
    pub route_id: String,
    /// Cut-edge keypath crossing from Client to Server.
    pub request_keypath: String,
    /// Cut-edge keypath crossing from Server back to Client.
    pub response_keypath: String,
    /// Grammar rule name decoding/encoding requests on this route.
    pub request_rule: String,
    /// Grammar rule name decoding/encoding responses on this route.
    pub response_rule: String,
    /// Server-side capability required to invoke this route (e.g. `"store:prices"`).
    pub required_server_cap: String,
    /// Maximum wire payload length in bytes (`>= 1`).
    pub max_payload_bytes: usize,
}

/// Complete specification driving end-to-end auto-split RPC compilation.
#[derive(Clone, Debug)]
pub struct RpcSplitRequest {
    /// Logical service identifier.
    pub service_name: String,
    /// Multi-tier client/server keypath dependency graph partitioned via Dinic min-cut.
    pub graph: RpcGraph,
    /// Server-pinned `store(...)` tables verified against the partition.
    pub store_pins: Vec<RpcStorePin>,
    /// Capabilities permitted on the client side (must never include server stores or secrets).
    pub client_capabilities: Vec<String>,
    /// Capabilities granted on the server side.
    pub server_capabilities: Vec<String>,
    /// Bijective `struct T grammar { ... }` specification for all cut-crossing messages.
    pub grammar_source: String,
    /// Cut-crossing RPC routes synthesized over `grammar_source`.
    pub routes: Vec<RpcRouteBinding>,
    /// Compile-time staging work/memory limits for `zed_stage::grammar_mix`.
    pub stage_limits: StageLimits,
}

/// Compiled and digest-pinned wire codec entry for one cut-crossing RPC route.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledRouteCodec {
    /// Unique canonical route identifier.
    pub route_id: String,
    /// Client-to-Server request keypath label.
    pub request_keypath: String,
    /// Server-to-Client response keypath label.
    pub response_keypath: String,
    /// Grammar rule name for requests.
    pub request_rule: String,
    /// Grammar rule name for responses.
    pub response_rule: String,
    /// Wire codec mode (`TextGrammar` or `BinaryGrammar`).
    pub wire_mode: RpcWireCodecMode,
    /// Route-specific BLAKE3 wire schema digest.
    pub wire_schema_digest: RpcWireSchemaDigest,
    /// Required server capability checked on dispatch.
    pub required_server_cap: String,
    /// Maximum accepted wire payload size in bytes.
    pub max_payload_bytes: usize,
    /// Taint label attached when client payloads enter the server dispatcher.
    pub taint_on_server_entry: RpcTaintLabel,
}

/// Deterministic generated client-side RPC stub artifact.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClientStubArtifact {
    /// Logical service identifier.
    pub service_name: String,
    /// Sorted route identifiers exposed to the client.
    pub route_ids: Vec<String>,
    /// Client-side capabilities (strictly disjoint from server stores and secrets).
    pub client_capabilities: Vec<String>,
    /// Pinned wire schema digest verified on connect and on every response frame.
    pub wire_schema_digest: RpcWireSchemaDigest,
    /// Underlying `zed_opt::rpc_cut` `#contractMismatch` handshake digest.
    pub handshake_digest: [u8; 32],
    /// Generated deterministic client stub Zed source.
    pub zed_source: String,
    /// Canonical BLAKE3 digest of this client artifact.
    pub artifact_digest: [u8; 32],
}

/// Deterministic generated server-side RPC dispatcher artifact.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ServerDispatchArtifact {
    /// Logical service identifier.
    pub service_name: String,
    /// Sorted route identifiers handled by the server.
    pub route_ids: Vec<String>,
    /// Server-side capabilities granted to handlers.
    pub server_capabilities: Vec<String>,
    /// Server-pinned `store(...)` tables owned exclusively by the server partition.
    pub store_pins: Vec<RpcStorePin>,
    /// Pinned wire schema digest verified on connect and on every request frame.
    pub wire_schema_digest: RpcWireSchemaDigest,
    /// Underlying `zed_opt::rpc_cut` `#contractMismatch` handshake digest.
    pub handshake_digest: [u8; 32],
    /// `true` iff every incoming client payload enters as `#untrusted` and is sanitized before store access.
    pub taint_boundary_enforced: bool,
    /// Generated deterministic server dispatcher Zed source.
    pub zed_source: String,
    /// Canonical BLAKE3 digest of this server artifact.
    pub artifact_digest: [u8; 32],
}

/// Complete certified auto-split client/server RPC plan.
#[derive(Clone, Debug)]
pub struct RpcSplitPlan {
    /// Logical service identifier.
    pub service_name: String,
    /// Certified Dinic min-cut partition plan from `zed_opt::rpc_cut`.
    pub cut_plan: RpcCutPlan,
    /// Staged bijective wire grammar (`parser_zir`, `printer_zir`, `CompiledUserGrammar`).
    pub staged_grammar: StagedGrammarPlan,
    /// Global pinned wire schema digest (`#rpcSchemaMismatch` protection).
    pub wire_schema_digest: RpcWireSchemaDigest,
    /// Canonically sorted per-route compiled wire codecs.
    pub routes: Vec<CompiledRouteCodec>,
    pub(crate) route_index: FastHashMap<String, usize>,
    /// Generated client-side stub artifact.
    pub client_stub: ClientStubArtifact,
    /// Generated server-side dispatcher artifact.
    pub server_dispatch: ServerDispatchArtifact,
    /// Canonical framed BLAKE3 digest over the complete split plan.
    pub split_digest: [u8; 32],
}

impl RpcSplitPlan {
    /// Looks up compiled route metadata by `route_id` in `O(1)` time with zero heap allocation.
    #[must_use]
    pub fn lookup_route(&self, route_id: &str) -> Option<&CompiledRouteCodec> {
        self.route_index
            .get(route_id)
            .and_then(|&idx| self.routes.get(idx))
    }

    /// Verifies a peer's global wire schema digest in `O(1)` time with zero heap allocation,
    /// failing closed with [`RpcSplitError::SchemaMismatch`] (`#rpcSchemaMismatch`).
    pub fn verify_wire_schema_digest(
        &self,
        peer_digest: RpcWireSchemaDigest,
    ) -> Result<(), RpcSplitError> {
        if self.wire_schema_digest == peer_digest {
            Ok(())
        } else {
            Err(RpcSplitError::SchemaMismatch {
                expected: self.wire_schema_digest,
                actual: peer_digest,
            })
        }
    }

    /// Looks up `route_id` and verifies its route-specific wire schema digest in `O(1)`
    /// time with zero heap allocation.
    pub fn verify_route_digest(
        &self,
        route_id: &str,
        peer_digest: RpcWireSchemaDigest,
    ) -> Result<&CompiledRouteCodec, RpcSplitError> {
        let Some(route) = self.lookup_route(route_id) else {
            return Err(RpcSplitError::UnknownRoute {
                route: route_id.to_owned(),
            });
        };
        if route.wire_schema_digest != peer_digest {
            return Err(RpcSplitError::SchemaMismatch {
                expected: route.wire_schema_digest,
                actual: peer_digest,
            });
        }
        Ok(route)
    }
}

/// Fail-closed error taxonomy for auto-split client/server RPC compilation and transport.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum RpcSplitError {
    /// Authority-constrained Dinic cut or `#contractMismatch` handshake failure.
    #[error("RPC cut error: {0}")]
    Cut(#[from] RpcCutError),
    /// User wire grammar failed to parse.
    #[error("RPC grammar parse error: {0}")]
    GrammarParse(#[from] GrammarParseError),
    /// User wire grammar failed static bijectivity/layout verification.
    #[error("RPC grammar verify error: {0}")]
    GrammarVerify(#[from] GrammarVerifyError),
    /// Wire grammar execution failure.
    #[error("RPC grammar execution error: {0}")]
    GrammarExec(#[from] GrammarExecError),
    /// Compile-time `grammar_mix` staging error (`StageLimits(W, M)` or ZIR error).
    #[error("RPC grammar staging error: {0}")]
    GrammarMix(#[from] GrammarMixError),
    /// Pinned `store(...)` schema validation failure.
    #[error("RPC store schema error: {detail}")]
    StoreSchema {
        /// Validation failure explanation.
        detail: String,
    },
    /// Server-side transactional [`zed_rt::persist_store::PersistStore`] failure.
    #[error("RPC persistent store error: {0}")]
    Persist(#[from] PersistError),
    /// Client/Server BLAKE3 wire schema digest mismatch (`#rpcSchemaMismatch`).
    #[error("RPC wire schema mismatch (#rpcSchemaMismatch): expected {expected}, got {actual}")]
    SchemaMismatch {
        /// Local pinned wire schema digest.
        expected: RpcWireSchemaDigest,
        /// Peer wire schema digest received on the wire.
        actual: RpcWireSchemaDigest,
    },
    /// Wire payload failed bijective grammar decoding or exceeded size limit (`#rpcWireDecodeError`).
    #[error("RPC wire decode error (#rpcWireDecodeError) on route `{route}`: {detail}")]
    WireDecode {
        /// Route identifier.
        route: String,
        /// Decode failure explanation.
        detail: String,
    },
    /// Capability or authority boundary violation (`#rpcCapabilityDenied`).
    #[error("RPC capability denied (#rpcCapabilityDenied) at `{boundary}`: {detail}")]
    CapabilityDenied {
        /// Boundary or route name.
        boundary: String,
        /// Explanation of denied capability.
        detail: String,
    },
    /// `#untrusted` client payload failed explicit server boundary sanitization.
    #[error("RPC untrusted payload rejected on route `{route}` field `{field}`: {detail}")]
    UntrustedPayloadRejected {
        /// Route identifier.
        route: String,
        /// Offending field or node name.
        field: String,
        /// Policy rejection reason.
        detail: String,
    },
    /// Wire frame referenced an undeclared RPC route.
    #[error("unknown RPC route `{route}`")]
    UnknownRoute {
        /// Undeclared route identifier.
        route: String,
    },
    /// Malformed, truncated, trailing, or checksum-tampered wire frame.
    #[error("malformed RPC wire frame: {detail}")]
    FrameMalformed {
        /// Framing failure explanation.
        detail: String,
    },
    /// Replayed, zero, or out-of-order monotonic wire frame nonce (`#rpcReplayDetected`).
    #[error(
        "RPC wire replay detected (#rpcReplayDetected): expected nonce > {expected_gt}, got {actual}"
    )]
    ReplayDetected {
        /// Highest previously accepted monotonic nonce on this boundary.
        expected_gt: u64,
        /// Nonce carried by the rejected frame.
        actual: u64,
    },
    /// Invalid auto-split request specification.
    #[error("invalid RPC split specification: {detail}")]
    InvalidSpec {
        /// Specification error explanation.
        detail: String,
    },
}
