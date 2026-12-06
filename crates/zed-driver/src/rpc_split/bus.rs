//! Deterministic in-process framed client/server loopback transport (`RpcLoopbackBus`)
//! wiring client stub -> `user_grammar` wire encoder -> `RpcWireFrame` transport ->
//! schema handshake + capability check + `user_grammar` wire decoder + explicit
//! `#untrusted` sanitizer -> atomic response validation + [`PersistStore`] commit ->
//! response frame -> client.

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_opt::rpc_cut::check_contract_handshake;
use zed_rt::ResourceFinalizerRegistry;
use zed_rt::persist_store::{PersistStore, PersistTxn};
use zed_syntax::user_grammar::{CompiledUserGrammar, ParsedDocument};

use super::frame::{RpcFrameKind, RpcWireFrame, decode_wire_frame, encode_wire_frame};
use super::sanitize::{RpcSanitizePolicy, RpcSanitizedRequest, sanitize_untrusted_doc};
use super::types::{
    CompiledRouteCodec, RpcSplitError, RpcSplitPlan, RpcWireCodecMode, RpcWireSchemaDigest,
};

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
    stats: RpcBusStats,
}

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
        let frame = RpcWireFrame {
            kind: RpcFrameKind::Request,
            schema_digest: self.client_digest,
            route_id: route.route_id.clone(),
            payload: canonical,
        };
        let wire = encode_wire_frame(&frame)?;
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
        let (route, sanitized) = match self.verify_and_sanitize_request(wire_bytes) {
            Ok(pair) => pair,
            Err(err) => {
                self.stats.rejected_frames = self.stats.rejected_frames.saturating_add(1);
                return Err(err);
            }
        };
        self.run_server_txn(route, &sanitized, store, registry, handler)
    }

    fn verify_and_sanitize_request(
        &self,
        wire_bytes: &[u8],
    ) -> Result<(&'a CompiledRouteCodec, RpcSanitizedRequest), RpcSplitError> {
        let frame = decode_wire_frame(wire_bytes)?;
        if frame.kind != RpcFrameKind::Request {
            return Err(RpcSplitError::FrameMalformed {
                detail: "server dispatcher expected Request frame".to_owned(),
            });
        }
        if check_contract_handshake(
            *frame.schema_digest.as_bytes(),
            *self.server_digest.as_bytes(),
        )
        .is_err()
        {
            return Err(RpcSplitError::SchemaMismatch {
                expected: self.server_digest,
                actual: frame.schema_digest,
            });
        }
        let route = self.require_route(&frame.route_id)?;
        if frame.payload.len() > route.max_payload_bytes {
            return Err(RpcSplitError::WireDecode {
                route: route.route_id.clone(),
                detail: format!(
                    "server payload {} bytes exceeds max_payload_bytes {}",
                    frame.payload.len(),
                    route.max_payload_bytes
                ),
            });
        }
        if !route.required_server_cap.is_empty()
            && !self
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
        let doc = decode_grammar_payload(grammar, route, &route.request_rule, &frame.payload)?;
        let sanitized = sanitize_untrusted_doc(
            &route.route_id,
            doc,
            route.taint_on_server_entry,
            self.sanitize_policy,
        )?;
        Ok((route, sanitized))
    }

    /// Client stub: verifies response frame integrity & `#rpcSchemaMismatch`, then
    /// decodes response bytes via `route.response_rule`.
    pub fn decode_client_response(
        &mut self,
        expected_route_id: &str,
        wire_bytes: &[u8],
    ) -> Result<(ParsedDocument, Vec<u8>), RpcSplitError> {
        let (doc, payload) = match self.verify_client_response_frame(expected_route_id, wire_bytes)
        {
            Ok(pair) => pair,
            Err(err) => {
                self.stats.rejected_frames = self.stats.rejected_frames.saturating_add(1);
                return Err(err);
            }
        };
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
    ) -> Result<(ParsedDocument, Vec<u8>), RpcSplitError> {
        let frame = decode_wire_frame(wire_bytes)?;
        if frame.kind != RpcFrameKind::Response || frame.route_id != expected_route_id {
            return Err(RpcSplitError::FrameMalformed {
                detail: format!(
                    "expected Response frame for route `{expected_route_id}`, got {:?} for `{}`",
                    frame.kind, frame.route_id
                ),
            });
        }
        if frame.schema_digest != self.client_digest {
            return Err(RpcSplitError::SchemaMismatch {
                expected: self.client_digest,
                actual: frame.schema_digest,
            });
        }
        let route = self.require_route(expected_route_id)?;
        if frame.payload.len() > route.max_payload_bytes {
            return Err(RpcSplitError::WireDecode {
                route: route.route_id.clone(),
                detail: "response payload exceeded max_payload_bytes".to_owned(),
            });
        }
        let grammar = &self.plan.staged_grammar.compiled;
        let doc = decode_grammar_payload(grammar, route, &route.response_rule, &frame.payload)?;
        Ok((doc, frame.payload))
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
        let resp_wire =
            match build_checked_response_frame(grammar, route, &resp_doc, self.server_digest) {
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

fn build_checked_response_frame(
    grammar: &CompiledUserGrammar,
    route: &CompiledRouteCodec,
    resp_doc: &ParsedDocument,
    server_digest: RpcWireSchemaDigest,
) -> Result<Vec<u8>, RpcSplitError> {
    let actual_root = resp_doc.sym_str(resp_doc.root_rule);
    if actual_root != route.response_rule {
        return Err(RpcSplitError::WireDecode {
            route: route.route_id.clone(),
            detail: format!(
                "response root rule `{actual_root}` does not match route response_rule `{}`",
                route.response_rule
            ),
        });
    }
    let resp_payload = encode_grammar_payload(grammar, route, resp_doc)?;
    if resp_payload.len() > route.max_payload_bytes {
        return Err(RpcSplitError::WireDecode {
            route: route.route_id.clone(),
            detail: format!(
                "server response payload {} bytes exceeds max_payload_bytes {}",
                resp_payload.len(),
                route.max_payload_bytes
            ),
        });
    }
    let resp_frame = RpcWireFrame {
        kind: RpcFrameKind::Response,
        schema_digest: server_digest,
        route_id: route.route_id.clone(),
        payload: resp_payload,
    };
    encode_wire_frame(&resp_frame)
}

fn canonicalize_wire_payload(
    grammar: &CompiledUserGrammar,
    route: &CompiledRouteCodec,
    rule: &str,
    raw: &[u8],
) -> Result<Vec<u8>, RpcSplitError> {
    let doc = decode_grammar_payload(grammar, route, rule, raw)?;
    encode_grammar_payload(grammar, route, &doc)
}

fn decode_grammar_payload(
    grammar: &CompiledUserGrammar,
    route: &CompiledRouteCodec,
    rule: &str,
    raw: &[u8],
) -> Result<ParsedDocument, RpcSplitError> {
    match route.wire_mode {
        RpcWireCodecMode::TextGrammar => {
            let text = std::str::from_utf8(raw).map_err(|_| RpcSplitError::WireDecode {
                route: route.route_id.clone(),
                detail: "text RPC wire payload is not valid UTF-8".to_owned(),
            })?;
            grammar
                .parse_text(rule, text)
                .map_err(|e| RpcSplitError::WireDecode {
                    route: route.route_id.clone(),
                    detail: e.to_string(),
                })
        }
        RpcWireCodecMode::BinaryGrammar => {
            grammar
                .parse_bytes(rule, raw)
                .map_err(|e| RpcSplitError::WireDecode {
                    route: route.route_id.clone(),
                    detail: e.to_string(),
                })
        }
    }
}

fn encode_grammar_payload(
    grammar: &CompiledUserGrammar,
    route: &CompiledRouteCodec,
    doc: &ParsedDocument,
) -> Result<Vec<u8>, RpcSplitError> {
    let encoded = match route.wire_mode {
        RpcWireCodecMode::TextGrammar => grammar.serialize_text(doc).map(String::into_bytes),
        RpcWireCodecMode::BinaryGrammar => grammar.serialize_bytes(doc),
    };
    match encoded {
        Ok(bytes) => Ok(bytes),
        Err(err) => Err(RpcSplitError::WireDecode {
            route: route.route_id.clone(),
            detail: err.to_string(),
        }),
    }
}
