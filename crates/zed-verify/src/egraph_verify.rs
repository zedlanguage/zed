#![forbid(unsafe_code)]

//! Independent tiny-TCB e-graph union-explanation certificate schema, canonical
//! binary codec, step-by-step equational rewrite replayer, `@cryptosafe`/IEEE
//! float/`Wipe` safety verifier, and `TraceOrderCert` exact-version & trace
//! acyclicity preservation checker (`R7-02a/egraph-cert`,
//! `design/05-compilation-and-runtime/03-optimization-and-certs.md §7`).
//!
//! Intentionally depends ONLY on Layer 0/1/2 primitives (`zed-ds`, `zed-hash`,
//! `zed-intern`, `zed-num`, `zed-zir`) — never on `zed-opt`, `zed-domains`,
//! `zed-check`, `zed-stage`, `zed-codegen`, or `zed-kernel`.

mod analysis;
pub mod codec;
pub mod custom_rules;
pub mod decode;
pub mod error;
pub mod eval;
pub mod policy;
pub mod replay;
pub mod rules;
mod rules_match;
mod rules_match_pass4;
pub mod term;
mod trace_bind;
pub mod trace_preserve;
pub mod types;
mod uf;

/// Binary certificate kind discriminant for [`EGraphCert`] (`KIND_*` table).
pub const KIND_EGRAPH_CERT: u8 = 12;

/// Framed BLAKE3 domain tag for whole [`EGraphCert`] canonical digests.
pub const EGRAPH_CERT_HASH_TAG: &str = "zed.verify.egraph_cert.v1";

/// Framed BLAKE3 domain tag for canonical extracted/certificate term DAG digests.
pub const EGRAPH_TERM_HASH_TAG: &str = "zed.verify.egraph_term.v1";

/// Sentinel step reference inside [`CertJustification::Congruence`] indicating
/// that the corresponding child operands are already identical (`lhs_c == rhs_c`).
pub const SELF_EQUAL_STEP: u32 = u32::MAX;

/// Anti-OOM hard cap on terms inside one decoded or verified [`EGraphCert`].
pub const MAX_CERT_TERMS: usize = 250_000;

/// Anti-OOM hard cap on proof steps inside one decoded or verified [`EGraphCert`].
pub const MAX_CERT_STEPS: usize = 500_000;

/// Anti-OOM hard cap on operand arity of a single `AcMulti` or `Op` term.
pub const MAX_CERT_ARITY: usize = 4_096;

/// Anti-OOM hard cap on child-proof references or transitivity chain length.
pub const MAX_CERT_CHAIN_LEN: usize = 65_536;

/// Anti-OOM hard cap on preserved ZIR version-rank entries in a trace witness.
pub const MAX_CERT_PRESERVED_VERSIONS: usize = 250_000;

pub use codec::{compute_egraph_cert_digest, compute_term_dag_digest, encode_egraph_cert};
pub use decode::decode_egraph_cert;
pub use error::{EGraphTraceVerifyReport, EGraphVerifyError, EGraphVerifyReport};
pub use policy::{CertPat, CertPatNode, VerifiedCustomRule, VerifyPolicy};
pub use replay::verify_egraph_cert;
pub use term::{
    CertAcOp, CertBinOp, CertNode, CertSort, CertTermId, CertUnaryOp, SecretTaint, TotalityFact,
};
pub use trace_preserve::verify_egraph_cert_with_trace_order;
pub use types::{
    CertJustification, CertLawFlags, CertRewriteSafety, CertRuleGuard, CertStep, EGraphCert,
    TraceOrderPreservationWitness, VersionPreservationEntry,
};
