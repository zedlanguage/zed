//! Explicit `#untrusted -> #clean` server boundary payload sanitization
//! enforced on every decoded client RPC document prior to store execution.

#![forbid(unsafe_code)]

use zed_syntax::user_grammar::{ParsedDocument, ParsedNode, ParsedValueId, ScalarValue};

use super::types::{RpcSplitError, RpcTaintLabel};

/// Server-boundary validation policy enforced on every `#untrusted` decoded client
/// payload before it can touch a server-side [`zed_rt::persist_store::PersistStore`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RpcSanitizePolicy {
    /// Maximum UTF-8 token or raw byte-slice length permitted per leaf (`>= 1`).
    pub max_leaf_bytes: usize,
    /// When `true`, rejects negative signed integers on `#untrusted` client payloads.
    pub forbid_negative_ints: bool,
    /// When `true`, rejects ASCII control characters (`< 0x20` or `0x7F`) in text tokens.
    pub forbid_control_chars: bool,
}

impl Default for RpcSanitizePolicy {
    fn default() -> Self {
        Self {
            max_leaf_bytes: 256,
            forbid_negative_ints: true,
            forbid_control_chars: true,
        }
    }
}

/// Decoded client request proven to have crossed the explicit `#untrusted -> #clean`
/// server sanitization boundary.
#[derive(Clone, Debug)]
pub struct RpcSanitizedRequest {
    /// Target route identifier.
    pub route_id: String,
    /// Validated grammar document safe for server store handlers.
    pub doc: ParsedDocument,
    /// Original taint label at server entry (always [`RpcTaintLabel::Untrusted`]).
    pub entry_taint: RpcTaintLabel,
    /// Provenance marker confirming boundary sanitization succeeded (`RpcTaintLabel::Clean`).
    pub sanitized_taint: RpcTaintLabel,
}

/// Validates every leaf node inside `doc` iteratively against `policy`, rejecting
/// oversized tokens/byte slices, ASCII control bytes, and forbidden negative integers.
pub(super) fn sanitize_untrusted_doc(
    route_id: &str,
    doc: ParsedDocument,
    entry_taint: RpcTaintLabel,
    policy: RpcSanitizePolicy,
) -> Result<RpcSanitizedRequest, RpcSplitError> {
    for (idx, node) in doc.nodes.iter().enumerate() {
        match node {
            ParsedNode::Token { rule, .. } => {
                let s = doc.token_text(ParsedValueId(idx as u32)).unwrap_or("");
                if s.len() > policy.max_leaf_bytes {
                    return Err(RpcSplitError::UntrustedPayloadRejected {
                        route: route_id.to_owned(),
                        field: doc.sym_str(*rule).to_owned(),
                        detail: format!(
                            "token length {} exceeds max_leaf_bytes {}",
                            s.len(),
                            policy.max_leaf_bytes
                        ),
                    });
                }
                if policy.forbid_control_chars && s.bytes().any(|b| b < 0x20 || b == 0x7f) {
                    return Err(RpcSplitError::UntrustedPayloadRejected {
                        route: route_id.to_owned(),
                        field: doc.sym_str(*rule).to_owned(),
                        detail: "control byte rejected in untrusted text token".to_owned(),
                    });
                }
            }
            ParsedNode::Bytes { bytes_len, .. } => {
                if (*bytes_len as usize) > policy.max_leaf_bytes {
                    return Err(RpcSplitError::UntrustedPayloadRejected {
                        route: route_id.to_owned(),
                        field: "bytes".to_owned(),
                        detail: format!(
                            "byte slice length {bytes_len} exceeds max_leaf_bytes {}",
                            policy.max_leaf_bytes
                        ),
                    });
                }
            }
            ParsedNode::Scalar(ScalarValue::Int(v)) if policy.forbid_negative_ints && *v < 0 => {
                return Err(RpcSplitError::UntrustedPayloadRejected {
                    route: route_id.to_owned(),
                    field: "int".to_owned(),
                    detail: format!("negative integer {v} rejected by sanitizer policy"),
                });
            }
            _ => {}
        }
    }
    Ok(RpcSanitizedRequest {
        route_id: route_id.to_owned(),
        doc,
        entry_taint,
        sanitized_taint: RpcTaintLabel::Clean,
    })
}
