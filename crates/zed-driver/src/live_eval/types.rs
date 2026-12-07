//! Verified ZIR artifact, fail-closed [`LiveEvalError`], and read-only
//! [`LiveSlotSnapshot`] / [`LiveTableStats`] telemetry records (`design/05-08`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use thiserror::Error;
use zed_codegen::AtomTable;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, Value};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_stage::rt_compile::InputTaint;
use zed_verify::TraceOrderCert;
use zed_zir::{FuncId, ModuleRcPlan, ZirModule, encode_binary};

use crate::check_zero_leaks;
use crate::live_eval::cap::{ExecutionTier, FnSlotId};
use crate::value_codec::{format_owned_canonical, kernel_to_word};

/// Fail-closed error type for all Inverse-Futamura evaluation and live splicing APIs.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum LiveEvalError {
    /// Missing, revoked, insufficient, or security-violating capability (`#capDenied`).
    #[error("capability denied: {reason}")]
    CapDenied {
        /// Concrete security or capability refusal detail.
        reason: String,
    },
    /// Unverified, structurally malformed, RC-unbalanced, or cert-failing ZIR (`#invalidZir`).
    #[error("invalid ZIR artifact: {reason}")]
    InvalidZir {
        /// Concrete validation, RC balance, or TraceOrderCert refusal detail.
        reason: String,
    },
    /// Surface source failed front-end parse, resolve, check, or elaboration (`#compileFailed`).
    #[error("source compilation failed with {error_count} error(s):\n{rendered}")]
    CompileFailed {
        /// Count of error diagnostics emitted.
        error_count: usize,
        /// Rendered diagnostic output.
        rendered: String,
    },
    /// Invocation or replacement targeted a tombstoned slot (`#fnRemoved`).
    #[error("function slot {slot} has been removed")]
    FnRemoved {
        /// Tombstoned slot identifier.
        slot: FnSlotId,
    },
    /// Invocation or lookup targeted an unknown slot identifier (`#fnNotFound`).
    #[error("function slot {slot} does not exist")]
    SlotNotFound {
        /// Out-of-range slot identifier.
        slot: FnSlotId,
    },
    /// Caller supplied the wrong number of arguments (`#arityMismatch`).
    #[error("arity mismatch: expected {expected} argument(s), got {got}")]
    ArityMismatch {
        /// Declared parameter count.
        expected: usize,
        /// Supplied argument count.
        got: usize,
    },
    /// Metered ZIR evaluation exceeded work, memory, or stack limits (`#evalLimitExceeded`).
    #[error("evaluation limit exceeded: {reason}")]
    EvalLimitExceeded {
        /// Concrete budget exhaustion detail.
        reason: String,
    },
    /// Cranelift W^X native lowering failed (`#codegenFailed`).
    #[error("native W^X codegen failed: {reason}")]
    CodegenFailed {
        /// Concrete backend lowering detail.
        reason: String,
    },
    /// Value conversion or unsupported runtime operation failed (`#runtimeError`).
    #[error("live runtime error: {reason}")]
    RuntimeError {
        /// Concrete runtime detail.
        reason: String,
    },
    /// Native execution left leaked Perceus heap objects (`#heapLeak`).
    #[error("Perceus heap leak detected ({live_objects} live object(s))")]
    HeapLeak {
        /// Count of unreleased live heap objects.
        live_objects: u64,
    },
    /// Invoked [`crate::live_eval::LiveFnHandle`] no longer matches the slot's active version or signature (`#staleHandle`).
    #[error(
        "stale handle for {slot}: handle version {handle_version} != current version {current_version}"
    )]
    StaleHandle {
        /// Target slot identifier.
        slot: FnSlotId,
        /// Version recorded in the stale handle.
        handle_version: u64,
        /// Current live slot version.
        current_version: u64,
    },
}

impl LiveEvalError {
    /// Returns the canonical Zed failure atom tag for this error.
    #[inline]
    #[must_use]
    pub const fn failure_atom(&self) -> &'static str {
        match self {
            Self::CapDenied { .. } => "#capDenied",
            Self::InvalidZir { .. } => "#invalidZir",
            Self::CompileFailed { .. } => "#compileFailed",
            Self::FnRemoved { .. } => "#fnRemoved",
            Self::SlotNotFound { .. } => "#fnNotFound",
            Self::ArityMismatch { .. } => "#arityMismatch",
            Self::EvalLimitExceeded { .. } => "#evalLimitExceeded",
            Self::CodegenFailed { .. } => "#codegenFailed",
            Self::RuntimeError { .. } => "#runtimeError",
            Self::HeapLeak { .. } => "#heapLeak",
            Self::StaleHandle { .. } => "#staleHandle",
        }
    }
}

pub(crate) fn invalid_zir_err(reason: impl Into<String>) -> LiveEvalError {
    LiveEvalError::InvalidZir {
        reason: reason.into(),
    }
}

pub(crate) fn map_invalid_zir_err(err: impl std::fmt::Display) -> LiveEvalError {
    invalid_zir_err(err.to_string())
}

pub(crate) fn runtime_err(err: impl std::fmt::Display) -> LiveEvalError {
    LiveEvalError::RuntimeError {
        reason: err.to_string(),
    }
}

pub(crate) fn codegen_err(err: impl std::fmt::Display) -> LiveEvalError {
    LiveEvalError::CodegenFailed {
        reason: err.to_string(),
    }
}

pub(crate) const LIVE_BIN_MAGIC: [u8; 7] = *b"ZEDLIVE";
pub(crate) const LIVE_BIN_VERSION: u8 = 1;
pub(crate) const LIVE_BIN_HEADER_LEN: usize = 44;
pub(crate) const FLAG_USES_SECRET: u8 = 1 << 0;
pub(crate) const FLAG_UNTRUSTED: u8 = 1 << 1;
const DOM_LIVE_EVAL_ENV: &[u8] = b"zed.driver.live_eval.env.v1";

pub(crate) fn compute_envelope_digest(flags: u8, raw_zir: &[u8]) -> [u8; 32] {
    let mut h = Hasher::new(Domain::Zir);
    h.write_bytes(DOM_LIVE_EVAL_ENV);
    h.write_u8(LIVE_BIN_VERSION);
    h.write_u8(flags);
    h.write_u64(raw_zir.len() as u64);
    h.write_bytes(raw_zir);
    *h.finish().as_bytes()
}

pub(crate) fn unwrap_live_binary_envelope(
    bytes: &[u8],
) -> Result<(&[u8], bool, InputTaint), LiveEvalError> {
    if !bytes.starts_with(&LIVE_BIN_MAGIC) {
        return Err(invalid_zir_err("missing ZEDLIVE envelope"));
    }
    if bytes.len() < LIVE_BIN_HEADER_LEN {
        return Err(invalid_zir_err("truncated live-eval binary envelope"));
    }
    if bytes[7] != LIVE_BIN_VERSION {
        return Err(invalid_zir_err(format!(
            "unsupported live-eval binary envelope version {}",
            bytes[7]
        )));
    }
    let flags = bytes[8];
    if (flags & !(FLAG_USES_SECRET | FLAG_UNTRUSTED)) != 0 || bytes[9..12] != [0, 0, 0] {
        return Err(invalid_zir_err(
            "invalid live-eval binary envelope flags or reserved bytes",
        ));
    }
    let raw_zir = &bytes[LIVE_BIN_HEADER_LEN..];
    let expected = compute_envelope_digest(flags, raw_zir);
    if expected.as_slice() != &bytes[12..LIVE_BIN_HEADER_LEN] {
        return Err(invalid_zir_err(
            "live-eval binary envelope BLAKE3 digest mismatch",
        ));
    }
    let uses_secret = (flags & FLAG_USES_SECRET) != 0;
    let taint = if (flags & FLAG_UNTRUSTED) != 0 {
        InputTaint::Untrusted
    } else {
        InputTaint::Clean
    };
    Ok((raw_zir, uses_secret, taint))
}

/// Verified, content-addressed, RC-balanced, `TraceOrderCert`-certified `ZirModule`
/// artifact shared across all four Inverse-Futamura execution modes.
#[derive(Clone, Debug)]
pub struct VerifiedZirArtifact {
    pub(crate) module: ZirModule,
    pub(crate) rc_plan: ModuleRcPlan,
    pub(crate) trace_order_cert: TraceOrderCert,
    pub(crate) interner: Interner,
    pub(crate) atoms: AtomTable,
    pub(crate) kernel_atoms: BuiltinAtoms,
    pub(crate) entry_func: FuncId,
    pub(crate) entry_name: String,
    pub(crate) param_count: usize,
    pub(crate) sig_hash: Digest,
    pub(crate) alpha_hash: Digest,
    pub(crate) used_ports: BTreeSet<String>,
    pub(crate) uses_secret_or_cryptosafe: bool,
    pub(crate) source_taint: InputTaint,
}

impl VerifiedZirArtifact {
    /// Returns the verified canonical `ZirModule`.
    #[inline]
    #[must_use]
    pub const fn module(&self) -> &ZirModule {
        &self.module
    }

    /// Returns the independently verified Perceus `ModuleRcPlan`.
    #[inline]
    #[must_use]
    pub const fn rc_plan(&self) -> &ModuleRcPlan {
        &self.rc_plan
    }

    /// Returns the module-bound `TraceOrderCert`.
    #[inline]
    #[must_use]
    pub const fn trace_order_cert(&self) -> &TraceOrderCert {
        &self.trace_order_cert
    }

    /// Returns the symbol interner bound to this artifact.
    #[inline]
    #[must_use]
    pub const fn interner(&self) -> &Interner {
        &self.interner
    }

    /// Returns the built-in failure atom table synchronized with `interner`.
    #[inline]
    #[must_use]
    pub const fn atoms(&self) -> AtomTable {
        self.atoms
    }

    /// Returns the selected callable entry [`FuncId`].
    #[inline]
    #[must_use]
    pub const fn entry_func(&self) -> FuncId {
        self.entry_func
    }

    /// Returns the selected entry function's surface name.
    #[inline]
    #[must_use]
    pub fn entry_name(&self) -> &str {
        &self.entry_name
    }

    /// Returns the declared parameter count of the entry function.
    #[inline]
    #[must_use]
    pub const fn param_count(&self) -> usize {
        self.param_count
    }

    /// Returns the BLAKE3 hash of the entry's canonical type, effect, and ABI signature.
    #[inline]
    #[must_use]
    pub const fn sig_hash(&self) -> Digest {
        self.sig_hash
    }

    /// Returns the α-invariant BLAKE3 hash of the canonical `ZirModule`.
    #[inline]
    #[must_use]
    pub const fn alpha_hash(&self) -> Digest {
        self.alpha_hash
    }

    /// Returns the exact set of external port names referenced by `PortCall` nodes.
    #[inline]
    #[must_use]
    pub const fn used_ports(&self) -> &BTreeSet<String> {
        &self.used_ports
    }

    /// Returns `true` when the module touches `#secret` data or `@cryptosafe` scopes.
    #[inline]
    #[must_use]
    pub const fn uses_secret_or_cryptosafe(&self) -> bool {
        self.uses_secret_or_cryptosafe
    }

    /// Returns the security taint classification bound to this artifact.
    #[inline]
    #[must_use]
    pub const fn source_taint(&self) -> InputTaint {
        self.source_taint
    }

    /// Encodes the verified `ZirModule` wrapped in a versioned, BLAKE3-authenticated
    /// live-eval binary envelope preserving `@cryptosafe`/`#secret` and `#untrusted`
    /// security metadata across `to_binary_bytes() -> verify_zir_binary()` round-trips.
    pub fn to_binary_bytes(&self) -> Result<Vec<u8>, LiveEvalError> {
        let raw_zir = encode_binary(&self.module, &self.interner).map_err(map_invalid_zir_err)?;
        let mut flags = 0u8;
        if self.uses_secret_or_cryptosafe {
            flags |= FLAG_USES_SECRET;
        }
        if self.source_taint == InputTaint::Untrusted {
            flags |= FLAG_UNTRUSTED;
        }
        let digest = compute_envelope_digest(flags, &raw_zir);
        let mut out = Vec::with_capacity(LIVE_BIN_HEADER_LEN + raw_zir.len());
        out.extend_from_slice(&LIVE_BIN_MAGIC);
        out.push(LIVE_BIN_VERSION);
        out.push(flags);
        out.extend_from_slice(&[0u8; 3]);
        out.extend_from_slice(&digest);
        out.extend_from_slice(&raw_zir);
        Ok(out)
    }

    /// Formats a [`Value`] produced by this artifact in exact canonical AOT wire format
    /// while verifying zero Perceus heap leaks (`live_objects() == 0`).
    pub fn format_value_canonical(&self, val: &Value) -> Result<String, LiveEvalError> {
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        let word = kernel_to_word(&mut rt, val).map_err(runtime_err)?;
        let canon = format_owned_canonical(&rt, &word);
        rt.heap.release(word).map_err(runtime_err)?;
        if check_zero_leaks(&rt).is_err() {
            return Err(LiveEvalError::HeapLeak {
                live_objects: rt.heap.live_objects(),
            });
        }
        Ok(canon)
    }
}

/// Immutable read-only metadata snapshot of a [`crate::live_eval::LiveCodeTable`] slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LiveSlotSnapshot {
    /// Logical slot identifier.
    pub slot: FnSlotId,
    /// Strictly monotonic per-slot version counter (`>= 1`).
    pub version: u64,
    /// Canonical signature BLAKE3 digest.
    pub sig_hash: Digest,
    /// Canonical α-invariant ZIR BLAKE3 digest.
    pub alpha_hash: Digest,
    /// Active execution tier (`InterpretedZir` or `NativeCodePage`).
    pub tier: ExecutionTier,
    /// Epoch at which this version was published.
    pub epoch: u64,
    /// Observed invocation count on this slot.
    pub invocations: u64,
    /// Configured break-even promotion threshold $N_{\text{jit}}^*$.
    pub jit_threshold: u64,
    /// `true` once tombstoned via `live_remove_fn`.
    pub removed: bool,
}

/// Aggregate telemetry counters for [`crate::live_eval::LiveCodeTable`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LiveTableStats {
    /// Count of non-removed live slots.
    pub active_slots: usize,
    /// Count of tombstoned slots.
    pub removed_slots: usize,
    /// Count of currently active `NativeCodePage` instances in slots.
    pub live_code_pages: usize,
    /// Count of superseded W^X pages currently queued awaiting epoch drain.
    pub retired_code_pages: usize,
    /// Cumulative count of retired W^X pages unmapped and dropped on epoch drain.
    pub reclaimed_code_pages: u64,
    /// Cumulative count of automatic `InterpretedZir -> NativeCodePage` promotions.
    pub promotions: u64,
    /// Cumulative count of failed native promotion attempts that fell back to M3.
    pub promotion_failures: u64,
    /// Current monotonic code-table epoch.
    pub current_epoch: u64,
    /// Count of currently active [`crate::live_eval::EpochPin`] guards.
    pub active_epoch_pins: usize,
}
