//! Deterministic in-process framed client/server loopback transport (`RpcLoopbackBus`)
//! wiring client stub -> `user_grammar` wire encoder -> `RpcWireFrame` transport ->
//! schema handshake + capability check + `user_grammar` wire decoder + explicit
//! `#untrusted` sanitizer -> atomic response validation + [`PersistStore`] commit ->
//! response frame -> client.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_hash::FastHashSet;
use zed_opt::rpc_cut::check_contract_handshake;
use zed_rt::ResourceFinalizerRegistry;
use zed_rt::persist_store::{PersistStore, PersistTxn};
use zed_syntax::user_grammar::{CompiledUserGrammar, ParsedDocument};

use super::frame::{
    MAX_RPC_WIRE_FRAME_BYTES, RpcFrameKind, RpcWireFrame, build_checked_response_frame,
    canonicalize_wire_payload, decode_grammar_payload, encode_wire_frame, peek_wire_frame_header,
};
use super::sanitize::{RpcSanitizePolicy, RpcSanitizedRequest, sanitize_inbound_frame};
use super::types::{CompiledRouteCodec, RpcSplitError, RpcSplitPlan, RpcWireSchemaDigest};

/// Telemetry counters collected by [`RpcLoopbackBus`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RpcBusStats {
    /// Total client request frames encoded.
    pub frames_sent: u64,
    /// Total valid response frames decoded by the client.
    pub frames_received: u64,
    /// Cumulative request wire frame bytes sent.
    pub wire_bytes_sent: u64,
    /// Cumulative response wire frame bytes received.
    pub wire_bytes_received: u64,
    /// Server-side [`PersistStore`] transactions committed.
    pub txns_committed: u64,
    /// Server-side [`PersistStore`] transactions cleanly rolled back.
    pub txns_rolled_back: u64,
    /// Frames rejected fail-closed at either boundary.
    pub rejected_frames: u64,
}

/// Type-erased server RPC handler invoked inside [`RpcLoopbackBus::dispatch_server_frame`].
type RpcServerHandler<'h> = dyn FnMut(
        &RpcSanitizedRequest,
        &CompiledUserGrammar,
        &mut PersistTxn,
        &PersistStore,
    ) -> Result<(ParsedDocument, bool), RpcSplitError>
    + 'h;

/// Deterministic in-process client/server RPC transport bound to a certified [`RpcSplitPlan`].
pub struct RpcLoopbackBus<'a> {
    plan: &'a RpcSplitPlan,
    client_digest: RpcWireSchemaDigest,
    server_digest: RpcWireSchemaDigest,
    granted_server_caps: FastHashSet<String>,
    sanitize_policy: RpcSanitizePolicy,
    next_client_nonce: u64,
    last_server_rx_nonce: u64,
    last_client_rx_nonce: u64,
    pending_client_nonces: BTreeSet<u64>,
    stats: RpcBusStats,
}

const MAX_PENDING_CLIENT_NONCES: usize = 1024;

impl<'a> RpcLoopbackBus<'a> {
    /// Creates a loopback transport whose client and server both pin `plan.wire_schema_digest`
    /// and grants the server partition's declared capabilities.
    #[must_use]
    pub fn new(plan: &'a RpcSplitPlan) -> Self {
        let granted_server_caps: FastHashSet<String> = plan
            .server_dispatch
            .server_capabilities
            .iter()
            .cloned()
            .collect();
        Self {
            plan,
            client_digest: plan.wire_schema_digest,
            server_digest: plan.wire_schema_digest,
            granted_server_caps,
            sanitize_policy: RpcSanitizePolicy::default(),
            next_client_nonce: 1,
            last_server_rx_nonce: 0,
            last_client_rx_nonce: 0,
            pending_client_nonces: BTreeSet::new(),
            stats: RpcBusStats::default(),
        }
    }

    /// Overrides the client-side pinned wire schema digest (for `#rpcSchemaMismatch` tests).
    #[must_use]
    pub const fn with_client_digest(mut self, digest: RpcWireSchemaDigest) -> Self {
        self.client_digest = digest;
        self
    }

    /// Overrides the server-side pinned wire schema digest (for `#rpcSchemaMismatch` tests).
    #[must_use]
    pub const fn with_server_digest(mut self, digest: RpcWireSchemaDigest) -> Self {
        self.server_digest = digest;
        self
    }

    /// Replaces the granted server capability set (for `#rpcCapabilityDenied` tests).
    #[must_use]
    pub fn with_granted_server_caps(mut self, caps: impl IntoIterator<Item = String>) -> Self {
        self.granted_server_caps = caps.into_iter().collect();
        self
    }

    /// Configures the `#untrusted` server sanitization policy.
    #[must_use]
    pub const fn with_sanitize_policy(mut self, policy: RpcSanitizePolicy) -> Self {
        self.sanitize_policy = policy;
        self
    }

    /// Returns accumulated bus telemetry.
    #[must_use]
    pub const fn stats(&self) -> RpcBusStats {
        self.stats
    }

    /// Client stub: validates/canonicalizes `raw_payload` via `route.request_rule`
    /// and encodes it into a signed [`RpcWireFrame`].
    pub fn encode_client_request(
        &mut self,
        route_id: &str,
        raw_payload: &[u8],
    ) -> Result<Vec<u8>, RpcSplitError> {
        let route = self.require_route(route_id)?;
        let grammar = &self.plan.staged_grammar.compiled;
        let canonical =
            canonicalize_wire_payload(grammar, route, &route.request_rule, raw_payload)?;
        if canonical.len() > route.max_payload_bytes {
            self.stats.rejected_frames = self.stats.rejected_frames.saturating_add(1);
            return Err(RpcSplitError::WireDecode {
                route: route.route_id.clone(),
                detail: format!(
                    "client request payload {} bytes exceeds max_payload_bytes {}",
                    canonical.len(),
                    route.max_payload_bytes
                ),
            });
        }
        let nonce = self.next_client_nonce;
        self.next_client_nonce = self.next_client_nonce.saturating_add(1);
        let frame = RpcWireFrame {
            kind: RpcFrameKind::Request,
            nonce,
            schema_digest: self.client_digest,
            route_id: route.route_id.clone(),
            payload: canonical,
        };
        let wire = encode_wire_frame(&frame)?;
        if self.pending_client_nonces.len() >= MAX_PENDING_CLIENT_NONCES {
            let _ = self.pending_client_nonces.pop_first();
        }
        self.pending_client_nonces.insert(nonce);
        self.stats.frames_sent = self.stats.frames_sent.saturating_add(1);
        self.stats.wire_bytes_sent = self.stats.wire_bytes_sent.saturating_add(wire.len() as u64);
        Ok(wire)
    }

    /// Server dispatcher: decodes & verifies `wire_bytes`, enforces `#rpcSchemaMismatch`,
    /// checks server capabilities (`#rpcCapabilityDenied`), decodes via bijective wire
    /// grammar (`#rpcWireDecodeError`), sanitizes `#untrusted` fields, runs `handler`
    /// inside an atomic [`PersistTxn`], validates/encodes the response frame (`response_rule`
    /// & `max_payload_bytes`) strictly BEFORE committing `PersistTxn`, and returns canonical
    /// framed response wire bytes.
    pub fn dispatch_server_frame<F>(
        &mut self,
        wire_bytes: &[u8],
        store: &mut PersistStore,
        registry: &mut ResourceFinalizerRegistry<PersistStore>,
        mut handler: F,
    ) -> Result<Vec<u8>, RpcSplitError>
    where
        F: FnMut(
            &RpcSanitizedRequest,
            &CompiledUserGrammar,
            &mut PersistTxn,
            &PersistStore,
        ) -> Result<(ParsedDocument, bool), RpcSplitError>,
    {
        self.dispatch_server_frame_dyn(wire_bytes, store, registry, &mut handler)
    }

    fn dispatch_server_frame_dyn(
        &mut self,
        wire_bytes: &[u8],
        store: &mut PersistStore,
        registry: &mut ResourceFinalizerRegistry<PersistStore>,
        handler: &mut RpcServerHandler<'_>,
    ) -> Result<Vec<u8>, RpcSplitError> {
        let (route, nonce, sanitized) = match self.verify_and_sanitize_request(wire_bytes) {
            Ok(triple) => triple,
            Err(err) => {
                self.stats.rejected_frames = self.stats.rejected_frames.saturating_add(1);
                return Err(err);
            }
        };
        self.last_server_rx_nonce = nonce;
        self.run_server_txn(route, nonce, &sanitized, store, registry, handler)
    }

    fn verify_and_sanitize_request(
        &self,
        wire_bytes: &[u8],
    ) -> Result<(&'a CompiledRouteCodec, u64, RpcSanitizedRequest), RpcSplitError> {
        let hdr = peek_wire_frame_header(wire_bytes, MAX_RPC_WIRE_FRAME_BYTES)?;
        if hdr.kind != RpcFrameKind::Request {
            return Err(RpcSplitError::FrameMalformed {
                detail: "server dispatcher expected Request frame".to_owned(),
            });
        }
        if check_contract_handshake(
            *hdr.schema_digest.as_bytes(),
            *self.server_digest.as_bytes(),
        )
        .is_err()
        {
            return Err(RpcSplitError::SchemaMismatch {
                expected: self.server_digest,
                actual: hdr.schema_digest,
            });
        }
        let route = self.require_route(hdr.route_id)?;
        if hdr.payload_len > route.max_payload_bytes {
            return Err(RpcSplitError::WireDecode {
                route: route.route_id.clone(),
                detail: format!(
                    "server payload {} bytes exceeds max_payload_bytes {}",
                    hdr.payload_len, route.max_payload_bytes
                ),
            });
        }
        if hdr.nonce == 0 || hdr.nonce <= self.last_server_rx_nonce {
            return Err(RpcSplitError::ReplayDetected {
                expected_gt: self.last_server_rx_nonce,
                actual: hdr.nonce,
            });
        }
        if route.required_server_cap.trim().is_empty()
            || !self
                .granted_server_caps
                .contains(&route.required_server_cap)
        {
            return Err(RpcSplitError::CapabilityDenied {
                boundary: route.route_id.clone(),
                detail: format!(
                    "missing required server capability `{}`",
                    route.required_server_cap
                ),
            });
        }
        let grammar = &self.plan.staged_grammar.compiled;
        let payload_slice = &wire_bytes[hdr.route_end..hdr.body_end];
        let doc = decode_grammar_payload(grammar, route, &route.request_rule, payload_slice)?;
        let sanitized = sanitize_inbound_frame(
            &route.route_id,
            doc,
            route.taint_on_server_entry,
            self.sanitize_policy,
        )?;
        Ok((route, hdr.nonce, sanitized))
    }

    /// Client stub: verifies response frame integrity, monotonic nonce, & `#rpcSchemaMismatch`,
    /// then decodes response bytes via `route.response_rule`.
    pub fn decode_client_response(
        &mut self,
        expected_route_id: &str,
        wire_bytes: &[u8],
    ) -> Result<(ParsedDocument, Vec<u8>), RpcSplitError> {
        let (nonce, doc, payload) =
            match self.verify_client_response_frame(expected_route_id, wire_bytes) {
                Ok(triple) => triple,
                Err(err) => {
                    self.stats.rejected_frames = self.stats.rejected_frames.saturating_add(1);
                    return Err(err);
                }
            };
        self.last_client_rx_nonce = nonce;
        self.pending_client_nonces.retain(|&n| n > nonce);
        self.stats.frames_received = self.stats.frames_received.saturating_add(1);
        self.stats.wire_bytes_received = self
            .stats
            .wire_bytes_received
            .saturating_add(wire_bytes.len() as u64);
        Ok((doc, payload))
    }

    fn verify_client_response_frame(
        &self,
        expected_route_id: &str,
        wire_bytes: &[u8],
    ) -> Result<(u64, ParsedDocument, Vec<u8>), RpcSplitError> {
        let hdr = peek_wire_frame_header(wire_bytes, MAX_RPC_WIRE_FRAME_BYTES)?;
        if hdr.kind != RpcFrameKind::Response || hdr.route_id != expected_route_id {
            return Err(RpcSplitError::FrameMalformed {
                detail: format!(
                    "expected Response frame for route `{expected_route_id}`, got {:?} for `{}`",
                    hdr.kind, hdr.route_id
                ),
            });
        }
        if check_contract_handshake(
            *hdr.schema_digest.as_bytes(),
            *self.client_digest.as_bytes(),
        )
        .is_err()
        {
            return Err(RpcSplitError::SchemaMismatch {
                expected: self.client_digest,
                actual: hdr.schema_digest,
            });
        }
        let route = self.require_route(expected_route_id)?;
        if hdr.payload_len > route.max_payload_bytes {
            return Err(RpcSplitError::WireDecode {
                route: route.route_id.clone(),
                detail: "response payload exceeded max_payload_bytes".to_owned(),
            });
        }
        if hdr.nonce == 0
            || hdr.nonce <= self.last_client_rx_nonce
            || !self.pending_client_nonces.contains(&hdr.nonce)
        {
            return Err(RpcSplitError::ReplayDetected {
                expected_gt: self.last_client_rx_nonce,
                actual: hdr.nonce,
            });
        }
        let grammar = &self.plan.staged_grammar.compiled;
        let payload_slice = &wire_bytes[hdr.route_end..hdr.body_end];
        let doc = decode_grammar_payload(grammar, route, &route.response_rule, payload_slice)?;
        Ok((hdr.nonce, doc, payload_slice.to_vec()))
    }

    /// Executes a complete end-to-end client -> framed wire -> server `PersistStore` ->
    /// framed wire -> client RPC round-trip.
    pub fn call_roundtrip<F>(
        &mut self,
        route_id: &str,
        raw_request_payload: &[u8],
        store: &mut PersistStore,
        registry: &mut ResourceFinalizerRegistry<PersistStore>,
        mut handler: F,
    ) -> Result<(ParsedDocument, Vec<u8>), RpcSplitError>
    where
        F: FnMut(
            &RpcSanitizedRequest,
            &CompiledUserGrammar,
            &mut PersistTxn,
            &PersistStore,
        ) -> Result<(ParsedDocument, bool), RpcSplitError>,
    {
        self.call_roundtrip_dyn(route_id, raw_request_payload, store, registry, &mut handler)
    }

    fn call_roundtrip_dyn(
        &mut self,
        route_id: &str,
        raw_request_payload: &[u8],
        store: &mut PersistStore,
        registry: &mut ResourceFinalizerRegistry<PersistStore>,
        handler: &mut RpcServerHandler<'_>,
    ) -> Result<(ParsedDocument, Vec<u8>), RpcSplitError> {
        let req_wire = self.encode_client_request(route_id, raw_request_payload)?;
        let resp_wire = self.dispatch_server_frame_dyn(&req_wire, store, registry, handler)?;
        self.decode_client_response(route_id, &resp_wire)
    }

    fn require_route(&self, route_id: &str) -> Result<&'a CompiledRouteCodec, RpcSplitError> {
        self.plan
            .lookup_route(route_id)
            .ok_or_else(|| RpcSplitError::UnknownRoute {
                route: route_id.to_owned(),
            })
    }

    fn run_server_txn(
        &mut self,
        route: &CompiledRouteCodec,
        nonce: u64,
        sanitized: &RpcSanitizedRequest,
        store: &mut PersistStore,
        registry: &mut ResourceFinalizerRegistry<PersistStore>,
        handler: &mut RpcServerHandler<'_>,
    ) -> Result<Vec<u8>, RpcSplitError> {
        let mut txn = PersistTxn::begin(store, registry)?;
        let grammar = &self.plan.staged_grammar.compiled;
        let (resp_doc, should_commit) = match handler(sanitized, grammar, &mut txn, store) {
            Ok(pair) => pair,
            Err(err) => {
                let _ = txn.rollback(store, registry);
                self.stats.txns_rolled_back = self.stats.txns_rolled_back.saturating_add(1);
                return Err(err);
            }
        };
        let resp_wire = match build_checked_response_frame(
            grammar,
            route,
            nonce,
            &resp_doc,
            self.server_digest,
        ) {
            Ok(wire) => wire,
            Err(err) => {
                let _ = txn.rollback(store, registry);
                self.stats.txns_rolled_back = self.stats.txns_rolled_back.saturating_add(1);
                self.stats.rejected_frames = self.stats.rejected_frames.saturating_add(1);
                return Err(err);
            }
        };
        if should_commit {
            if let Err(err) = txn.commit(store, registry) {
                self.stats.txns_rolled_back = self.stats.txns_rolled_back.saturating_add(1);
                return Err(RpcSplitError::Persist(err));
            }
            self.stats.txns_committed = self.stats.txns_committed.saturating_add(1);
        } else {
            txn.rollback(store, registry)?;
            self.stats.txns_rolled_back = self.stats.txns_rolled_back.saturating_add(1);
        }
        Ok(resp_wire)
    }
}
