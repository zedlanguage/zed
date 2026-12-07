//! Explicit capability tokens (`EvalCap`, `LivePatchCap`), multi-axis
//! [`ReactivityProfile`], [`LiveTableConfig`], [`FnSlotId`], [`ExecutionTier`],
//! and [`EpochPin`] (`design/05-08 §§1–2`, `design/05-07 §3.1`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::fmt;

use zed_codegen::OptLevel;
use zed_rt::DEFAULT_STACK_LIMIT;
use zed_stage::StageLimits;
use zed_stage::rt_compile::InputTaint;

use crate::live_eval::types::LiveEvalError;

/// Stable logical slot identifier in [`crate::live_eval::LiveCodeTable`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FnSlotId(pub u32);

impl fmt::Display for FnSlotId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "slot#{}", self.0)
    }
}

/// Unique monotonic identifier assigned to each immutable W^X [`crate::live_eval::WxCodePage`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct WxPageId(pub u64);

impl fmt::Display for WxPageId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "wx-page#{}", self.0)
    }
}

/// Active execution tier for a function registered in [`crate::live_eval::LiveCodeTable`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExecutionTier {
    /// Executed directly through the canonical iterative ZIR interpreter (`M3`).
    InterpretedZir,
    /// Executed natively from an immutable sealed W^X Cranelift code page (`M4`).
    NativeCodePage,
}

/// Explicit affine QSBR epoch pin handle preventing premature reclamation of retired
/// W^X code pages while in-flight activations may still reference them.
///
/// Consuming `pin` via [`crate::live_eval::LiveCodeTable::unpin_epoch`] prevents double-unpin
/// at compile time:
///
/// ```compile_fail
/// use zed_driver::{LiveCodeTable, LiveTableConfig};
/// let mut table = LiveCodeTable::new(LiveTableConfig::default());
/// let pin = table.pin_epoch();
/// let _ = table.unpin_epoch(pin);
/// let _ = table.unpin_epoch(pin);
/// ```
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EpochPin(pub(crate) u64);

impl EpochPin {
    /// Returns the pinned code-table epoch number.
    #[inline]
    #[must_use]
    pub const fn epoch(&self) -> u64 {
        self.0
    }
}

/// Named multi-axis reactivity tradeoff profile (`design/05-07 §3.1`, `05-08` Rule 2).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum ReactivityProfile {
    /// Minimal code footprint: delays native JIT promotion to conserve code pages.
    Tiny,
    /// Default general-purpose balance between compile latency and native speed.
    #[default]
    Balanced,
    /// High-throughput servers: promotes hot functions aggressively to native code.
    Throughput,
    /// Interactive IDE/REPL/playground: fast compile latency with responsive promotion.
    Playground,
}

impl ReactivityProfile {
    /// Returns the default break-even invocation threshold $N_{\text{jit}}^*$ for this profile.
    #[inline]
    #[must_use]
    pub const fn default_jit_threshold(self) -> u64 {
        match self {
            Self::Tiny => 32,
            Self::Balanced => 8,
            Self::Throughput => 2,
            Self::Playground => 4,
        }
    }

    /// Returns the profile-weighted native break-even invocation count
    /// $\lceil w \cdot C_{\text{codegen}} / (t_{\text{interp}} - t_{\text{native}}) \rceil$.
    #[must_use]
    pub const fn break_even_threshold(
        self,
        codegen_cost: u64,
        interp_cost: u64,
        native_cost: u64,
    ) -> u64 {
        if interp_cost <= native_cost {
            return u64::MAX;
        }
        let weight = match self {
            Self::Tiny => 4,
            Self::Balanced => 2,
            Self::Throughput | Self::Playground => 1,
        };
        let savings = interp_cost - native_cost;
        let weighted = codegen_cost.saturating_mul(weight);
        let thresh = weighted.div_ceil(savings);
        if thresh == 0 { 1 } else { thresh }
    }

    /// Returns the Cranelift backend optimization level matched to this profile.
    #[inline]
    #[must_use]
    pub const fn default_opt_level(self) -> OptLevel {
        match self {
            Self::Tiny | Self::Playground => OptLevel::Fast,
            Self::Balanced | Self::Throughput => OptLevel::Speed,
        }
    }
}

/// Configuration for [`crate::live_eval::LiveCodeTable`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LiveTableConfig {
    /// Active multi-axis reactivity profile governing tier promotion.
    pub profile: ReactivityProfile,
    /// Optional explicit override for $N_{\text{jit}}^*$ (`>= 1` when `Some`).
    pub jit_threshold_override: Option<u64>,
    /// Cranelift backend optimization level for compiled W^X pages.
    pub opt_level: OptLevel,
    /// Enables proof-driven lowering optimizations in `zed-codegen`.
    pub enable_proof_opts: bool,
    /// Maximum recursion depth enforced by both interpreter and native tiers.
    pub stack_limit: u32,
    /// Metered work and memory bounds for ZIR interpretation.
    pub eval_limits: StageLimits,
}

impl LiveTableConfig {
    /// Constructs a table configuration derived from `profile`.
    #[must_use]
    pub fn for_profile(profile: ReactivityProfile) -> Self {
        Self {
            profile,
            jit_threshold_override: None,
            opt_level: profile.default_opt_level(),
            enable_proof_opts: true,
            stack_limit: DEFAULT_STACK_LIMIT,
            eval_limits: StageLimits::default(),
        }
    }

    /// Overrides the automatic native promotion threshold $N_{\text{jit}}^*$.
    #[must_use]
    pub const fn with_jit_threshold(mut self, threshold: u64) -> Self {
        self.jit_threshold_override = Some(if threshold == 0 { 1 } else { threshold });
        self
    }

    /// Resolves the effective promotion threshold $N_{\text{jit}}^*$.
    #[inline]
    #[must_use]
    pub const fn effective_jit_threshold(self) -> u64 {
        match self.jit_threshold_override {
            Some(t) if t > 0 => t,
            _ => self.profile.default_jit_threshold(),
        }
    }
}

impl Default for LiveTableConfig {
    fn default() -> Self {
        Self::for_profile(ReactivityProfile::Balanced)
    }
}

/// Explicit capability token authorizing pure source/ZIR compilation and
/// interpretation (`design/05-08` Rule 3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvalCap {
    /// Stable monotonic capability grant identifier.
    pub(crate) grant_id: u64,
    /// Non-empty ASCII issuer tag without control characters.
    pub(crate) issuer: String,
    /// Upper ceiling on `StageLimits(W, M)` authorized by this token.
    pub(crate) max_limits: StageLimits,
    /// Explicit allowlist of external port names authorized for `PortCall`.
    pub(crate) allowed_ports: BTreeSet<String>,
    /// Authorizes evaluating `#secret` / `@cryptosafe` functions when clean.
    pub(crate) allow_secret_access: bool,
    /// Security taint classification inherited by code evaluated under this token.
    pub(crate) source_taint: InputTaint,
    /// `true` once revoked (immediately denies all future operations).
    pub(crate) revoked: bool,
}

impl EvalCap {
    /// Returns the capability grant identifier.
    #[inline]
    #[must_use]
    pub const fn grant_id(&self) -> u64 {
        self.grant_id
    }

    /// Returns the capability issuer label.
    #[inline]
    #[must_use]
    pub fn issuer(&self) -> &str {
        &self.issuer
    }

    /// Returns the authorized `StageLimits(W, M)` ceiling.
    #[inline]
    #[must_use]
    pub const fn max_limits(&self) -> StageLimits {
        self.max_limits
    }

    /// Returns the explicit allowlist of granted external port names.
    #[inline]
    #[must_use]
    pub const fn allowed_ports(&self) -> &BTreeSet<String> {
        &self.allowed_ports
    }

    /// Returns `true` iff this capability authorizes `#secret`/`@cryptosafe` execution.
    #[inline]
    #[must_use]
    pub const fn allow_secret_access(&self) -> bool {
        self.allow_secret_access
    }

    /// Returns the security taint level attached to this capability.
    #[inline]
    #[must_use]
    pub const fn source_taint(&self) -> InputTaint {
        self.source_taint
    }

    /// Returns `true` iff this token has been revoked.
    #[inline]
    #[must_use]
    pub const fn is_revoked(&self) -> bool {
        self.revoked
    }
    /// Creates a clean, pure capability token with zero external port grants.
    #[must_use]
    pub fn pure(grant_id: u64, issuer: impl Into<String>) -> Self {
        Self {
            grant_id,
            issuer: issuer.into(),
            max_limits: StageLimits::default(),
            allowed_ports: BTreeSet::new(),
            allow_secret_access: false,
            source_taint: InputTaint::Clean,
            revoked: false,
        }
    }

    /// Restricts or widens the authorized `StageLimits(W, M)` ceiling.
    #[must_use]
    pub const fn with_limits(mut self, limits: StageLimits) -> Self {
        self.max_limits = limits;
        self
    }

    /// Grants access to a specific named port (`grants(Z) <= grants(cap)`).
    #[must_use]
    pub fn with_port(mut self, port: impl Into<String>) -> Self {
        self.allowed_ports.insert(port.into());
        self
    }

    /// Configures whether `#secret` / `@cryptosafe` code may execute under a clean token.
    #[must_use]
    pub const fn with_secret_access(mut self, allow: bool) -> Self {
        self.allow_secret_access = allow;
        self
    }

    /// Sets the security taint classification of inputs evaluated under this token.
    #[must_use]
    pub const fn with_source_taint(mut self, taint: InputTaint) -> Self {
        self.source_taint = taint;
        self
    }

    /// Permanently revokes this evaluation capability.
    pub const fn revoke(&mut self) {
        self.revoked = true;
    }

    /// Validates that this token is active, well-formed, and covers `requested`.
    pub fn validate(&self, requested: StageLimits) -> Result<(), LiveEvalError> {
        if self.revoked {
            return Err(LiveEvalError::CapDenied {
                reason: format!("EvalCap #{} has been revoked", self.grant_id),
            });
        }
        if !valid_issuer(&self.issuer) {
            return Err(LiveEvalError::CapDenied {
                reason: "EvalCap issuer must be non-empty without control bytes".to_owned(),
            });
        }
        if requested.work_limit == 0 || requested.mem_limit_bytes == 0 {
            return Err(LiveEvalError::CapDenied {
                reason: "requested StageLimits must be non-zero".to_owned(),
            });
        }
        if requested.work_limit > self.max_limits.work_limit
            || requested.mem_limit_bytes > self.max_limits.mem_limit_bytes
        {
            return Err(LiveEvalError::CapDenied {
                reason: format!(
                    "requested limits (W={}, M={}) exceed EvalCap ceiling (W={}, M={})",
                    requested.work_limit,
                    requested.mem_limit_bytes,
                    self.max_limits.work_limit,
                    self.max_limits.mem_limit_bytes
                ),
            });
        }
        Ok(())
    }
}

/// Explicit capability token authorizing native W^X codegen and live
/// `LiveCodeTable` splicing/mutation (`design/05-08` Rule 3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LivePatchCap {
    /// Stable monotonic capability grant identifier.
    pub(crate) grant_id: u64,
    /// Non-empty ASCII issuer tag without control characters.
    pub(crate) issuer: String,
    /// Embedded evaluation authority governing verification and port containment.
    pub(crate) eval_cap: EvalCap,
    /// Authorizes lowering ZIR into executable W^X native code pages.
    pub(crate) allow_native_codegen: bool,
    /// Authorizes `live_add_fn`, `live_replace_fn`, and `live_remove_fn`.
    pub(crate) allow_table_mutation: bool,
    /// `true` once revoked (immediately denies all native splicing and mutations).
    pub(crate) revoked: bool,
}

impl LivePatchCap {
    /// Returns the capability grant identifier.
    #[inline]
    #[must_use]
    pub const fn grant_id(&self) -> u64 {
        self.grant_id
    }

    /// Returns the capability issuer label.
    #[inline]
    #[must_use]
    pub fn issuer(&self) -> &str {
        &self.issuer
    }

    /// Returns `true` iff native W^X codegen is authorized.
    #[inline]
    #[must_use]
    pub const fn allow_native_codegen(&self) -> bool {
        self.allow_native_codegen
    }

    /// Returns `true` iff `LiveCodeTable` slot mutations are authorized.
    #[inline]
    #[must_use]
    pub const fn allow_table_mutation(&self) -> bool {
        self.allow_table_mutation
    }

    /// Returns `true` iff this token has been revoked.
    #[inline]
    #[must_use]
    pub const fn is_revoked(&self) -> bool {
        self.revoked
    }
    /// Creates an active full live-patch capability backed by a clean pure [`EvalCap`].
    #[must_use]
    pub fn new(grant_id: u64, issuer: impl Into<String>) -> Self {
        let issuer_str = issuer.into();
        let eval_cap = EvalCap::pure(grant_id, issuer_str.clone());
        Self {
            grant_id,
            issuer: issuer_str,
            eval_cap,
            allow_native_codegen: true,
            allow_table_mutation: true,
            revoked: false,
        }
    }

    /// Replaces the embedded [`EvalCap`].
    #[must_use]
    pub fn with_eval_cap(mut self, eval_cap: EvalCap) -> Self {
        self.eval_cap = eval_cap;
        self
    }

    /// Enables or disables native W^X codegen authorization.
    #[must_use]
    pub const fn with_native_codegen(mut self, allow: bool) -> Self {
        self.allow_native_codegen = allow;
        self
    }

    /// Enables or disables `LiveCodeTable` slot mutation authorization.
    #[must_use]
    pub const fn with_table_mutation(mut self, allow: bool) -> Self {
        self.allow_table_mutation = allow;
        self
    }

    /// Permanently revokes this live-patch capability.
    pub const fn revoke(&mut self) {
        self.revoked = true;
    }

    /// Borrows the embedded [`EvalCap`].
    #[inline]
    #[must_use]
    pub const fn eval_cap(&self) -> &EvalCap {
        &self.eval_cap
    }

    fn validate_base(&self) -> Result<(), LiveEvalError> {
        if self.revoked {
            return Err(LiveEvalError::CapDenied {
                reason: format!("LivePatchCap #{} has been revoked", self.grant_id),
            });
        }
        if !valid_issuer(&self.issuer) {
            return Err(LiveEvalError::CapDenied {
                reason: "LivePatchCap issuer must be non-empty without control bytes".to_owned(),
            });
        }
        Ok(())
    }

    /// Verifies authority to compile ZIR into sealed W^X native pages.
    pub fn validate_native(&self) -> Result<(), LiveEvalError> {
        self.validate_base()?;
        self.eval_cap.validate(self.eval_cap.max_limits)?;
        if !self.allow_native_codegen {
            return Err(LiveEvalError::CapDenied {
                reason: "LivePatchCap does not grant native codegen authority".to_owned(),
            });
        }
        Ok(())
    }

    /// Verifies authority to mutate [`crate::live_eval::LiveCodeTable`] slots.
    pub fn validate_table_mutation(&self) -> Result<(), LiveEvalError> {
        self.validate_base()?;
        self.eval_cap.validate(self.eval_cap.max_limits)?;
        if !self.allow_table_mutation {
            return Err(LiveEvalError::CapDenied {
                reason: "LivePatchCap does not grant LiveCodeTable mutation authority".to_owned(),
            });
        }
        Ok(())
    }
}

fn valid_issuer(issuer: &str) -> bool {
    !issuer.trim().is_empty() && !issuer.bytes().any(|b| b.is_ascii_control())
}
