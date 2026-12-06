//! Capability grants, taint tags, target specifications, fallback policies, and
//! configuration hashing for runtime `compile` (`R7-01/rt-compile`,
//! `design/05-02 §3.2, §3.6, §3.7`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};

use crate::StageLimits;
use crate::mix::{EquivConfig, MixBudgetPolicy, MixConfig};
use crate::rt_compile::admit::{RtCompileError, RtCompileRefusal};
use crate::spec::SpecArg;

/// Explicit BLAKE3 domain tag for [`CompileTargetSpec::digest`].
pub const DOM_RT_COMPILE_TARGET: &[u8] = b"zed.stage.rt_compile.target.v1";

/// Explicit BLAKE3 domain tag for [`RtCompileConfig::opt_policy_digest`].
pub const DOM_RT_COMPILE_OPT_POLICY: &[u8] = b"zed.stage.rt_compile.opt_policy.v1";

const MAX_TARGET_ID_LEN: usize = 128;

/// Security taint classification on a runtime `compile` input or ZIR source.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum InputTaint {
    /// Explicitly clean or sanitized (`#clean`): eligible for compile-time specialization.
    #[default]
    Clean,
    /// Untrusted external input (`#untrusted`): refused fail-closed unless sanitized first.
    Untrusted,
    /// Secret / `@cryptosafe` input (`#secret`): unconditionally forbidden from codegen.
    Secret,
}

/// Static specialization input paired with its security taint classification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StaticInput {
    /// Concrete static argument or [`SpecArg::Dynamic`] placeholder.
    pub arg: SpecArg,
    /// Security taint classification enforced before specialization or caching.
    pub taint: InputTaint,
}

impl StaticInput {
    /// Constructs a clean static input (`#clean`).
    #[must_use]
    pub const fn clean(arg: SpecArg) -> Self {
        Self {
            arg,
            taint: InputTaint::Clean,
        }
    }

    /// Constructs a dynamic (unspecialized runtime) parameter placeholder.
    #[must_use]
    pub const fn dynamic() -> Self {
        Self {
            arg: SpecArg::Dynamic,
            taint: InputTaint::Clean,
        }
    }

    /// Constructs an untrusted static input (`#untrusted`, refused until sanitized).
    #[must_use]
    pub const fn untrusted(arg: SpecArg) -> Self {
        Self {
            arg,
            taint: InputTaint::Untrusted,
        }
    }

    /// Constructs a secret static input (`#secret`, unconditionally forbidden).
    #[must_use]
    pub const fn secret(arg: SpecArg) -> Self {
        Self {
            arg,
            taint: InputTaint::Secret,
        }
    }
}

/// Sanitized `#clean` static input carrying an explicit non-empty sanitizer witness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SanitizedInput {
    input: StaticInput,
    sanitizer_tag: String,
}

impl SanitizedInput {
    /// Explicitly sanitizes a `#clean` or `#untrusted` input into `#clean`.
    /// `#secret` inputs and empty sanitizer tags are always refused fail-closed.
    pub fn sanitize(
        input: StaticInput,
        sanitizer_tag: impl Into<String>,
    ) -> Result<Self, RtCompileError> {
        let tag = sanitizer_tag.into();
        if tag.trim().is_empty() || tag.bytes().any(|b| b.is_ascii_control()) {
            return Err(RtCompileRefusal::TaintedStaticInput { index: None }.into());
        }
        if input.taint == InputTaint::Secret {
            return Err(RtCompileRefusal::SecretInputForbidden { index: None }.into());
        }
        Ok(Self {
            input: StaticInput {
                arg: input.arg,
                taint: InputTaint::Clean,
            },
            sanitizer_tag: tag,
        })
    }

    /// Consumes this witness into a verified `#clean` [`StaticInput`].
    #[must_use]
    pub fn into_static_input(self) -> StaticInput {
        self.input
    }

    /// Returns the explicit sanitizer witness label.
    #[must_use]
    pub fn sanitizer_tag(&self) -> &str {
        &self.sanitizer_tag
    }
}

/// Explicit runtime compiler capability token required by `design/05-02 §3.6(3)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompileCapabilityGrant {
    /// Stable monotonic grant identifier.
    pub grant_id: u64,
    /// Non-empty capability issuer identifier.
    pub issuer: String,
    /// Upper ceiling on `StageLimits(W, M)` authorized by this grant.
    pub max_limits: StageLimits,
    /// Whether 2nd/3rd Futamura self-application projections are authorized.
    pub allow_futamura_self_app: bool,
    /// `true` once explicitly revoked (immediately blocks all future compilations).
    pub revoked: bool,
}

impl CompileCapabilityGrant {
    /// Creates an active compiler capability grant bounded by `max_limits`.
    #[must_use]
    pub fn new(grant_id: u64, issuer: impl Into<String>, max_limits: StageLimits) -> Self {
        Self {
            grant_id,
            issuer: issuer.into(),
            max_limits,
            allow_futamura_self_app: true,
            revoked: false,
        }
    }

    /// Configures whether 2nd/3rd Futamura self-application projections are allowed.
    #[must_use]
    pub const fn with_self_application(mut self, allow: bool) -> Self {
        self.allow_futamura_self_app = allow;
        self
    }

    /// Permanently revokes this capability token.
    pub const fn revoke(&mut self) {
        self.revoked = true;
    }

    /// Validates this capability against requested `limits` and self-application mode.
    pub fn validate_for(
        &self,
        limits: StageLimits,
        needs_self_app: bool,
    ) -> Result<(), RtCompileError> {
        if self.revoked {
            return Err(RtCompileRefusal::RevokedCompilerCapability {
                grant_id: self.grant_id,
            }
            .into());
        }
        if self.issuer.trim().is_empty() || self.issuer.bytes().any(|b| b.is_ascii_control()) {
            return Err(RtCompileRefusal::MissingCompilerCapability.into());
        }
        if limits.work_limit > self.max_limits.work_limit
            || limits.mem_limit_bytes > self.max_limits.mem_limit_bytes
        {
            return Err(RtCompileRefusal::CapabilityLimitsExceeded {
                requested_work: limits.work_limit,
                granted_work: self.max_limits.work_limit,
                requested_mem: limits.mem_limit_bytes,
                granted_mem: self.max_limits.mem_limit_bytes,
            }
            .into());
        }
        if needs_self_app && !self.allow_futamura_self_app {
            return Err(RtCompileRefusal::SelfApplicationNotGranted.into());
        }
        Ok(())
    }
}

/// Target ISA selector included in content-addressed [`crate::rt_compile::RtCompileKey`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TargetArch {
    /// 64-bit x86 (`x86_64`).
    X86_64,
    /// 64-bit ARM (`aarch64`).
    Aarch64,
    /// 64-bit RISC-V (`riscv64`).
    Riscv64,
    /// 32-bit WebAssembly (`wasm32`).
    Wasm32,
}

/// Target OS selector included in content-addressed [`crate::rt_compile::RtCompileKey`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TargetOs {
    /// Linux target.
    Linux,
    /// macOS target.
    Macos,
    /// Windows target.
    Windows,
    /// Freestanding / bare-metal target.
    Freestanding,
}

/// Backend optimization tier hashed into [`crate::rt_compile::RtCompileKey`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RtOptLevel {
    /// Fast compilation (minimal compile latency).
    Fast,
    /// Speed-optimized native codegen.
    #[default]
    Speed,
}

/// Target descriptor governing runtime `compile` specialization & cache keys.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CompileTargetSpec {
    /// Target CPU architecture.
    pub arch: TargetArch,
    /// Target operating system.
    pub os: TargetOs,
    /// Backend optimization tier.
    pub opt_level: RtOptLevel,
    /// Enable proof-driven backend lowering optimizations.
    pub enable_proof_opts: bool,
    /// Explicit canonical target triple / identifier (non-empty ASCII, no control chars).
    pub target_id: String,
}

impl CompileTargetSpec {
    /// Returns the canonical host target descriptor for the current build host.
    #[must_use]
    pub fn host_default() -> Self {
        let arch = host_arch();
        let os = host_os();
        Self {
            arch,
            os,
            opt_level: RtOptLevel::Speed,
            enable_proof_opts: true,
            target_id: format!("{}-{}-native", arch.tag_str(), os.tag_str()),
        }
    }

    /// Validates this target specification fail-closed.
    pub fn validate(&self) -> Result<(), RtCompileError> {
        if self.target_id.is_empty()
            || self.target_id.len() > MAX_TARGET_ID_LEN
            || !self.target_id.is_ascii()
            || self
                .target_id
                .bytes()
                .any(|b| b.is_ascii_control() || b.is_ascii_whitespace())
        {
            return Err(RtCompileRefusal::InvalidTarget {
                reason: "target_id must be 1..=128 printable non-whitespace ASCII bytes".to_owned(),
            }
            .into());
        }
        Ok(())
    }

    /// Computes a canonical domain-separated BLAKE3 digest over this target descriptor.
    #[must_use]
    pub fn digest(&self) -> Digest {
        let mut h = Hasher::new(Domain::Zir);
        h.write_bytes(DOM_RT_COMPILE_TARGET);
        h.write_u8(self.arch as u8);
        h.write_u8(self.os as u8);
        h.write_u8(self.opt_level as u8);
        h.write_u8(u8::from(self.enable_proof_opts));
        h.write_u64(self.target_id.len() as u64);
        h.write_bytes(self.target_id.as_bytes());
        h.finish()
    }
}

impl Default for CompileTargetSpec {
    fn default() -> Self {
        Self::host_default()
    }
}

impl TargetArch {
    /// Canonical lowercase architecture tag used in target identifiers.
    #[must_use]
    pub const fn tag_str(self) -> &'static str {
        match self {
            Self::X86_64 => "x86_64",
            Self::Aarch64 => "aarch64",
            Self::Riscv64 => "riscv64",
            Self::Wasm32 => "wasm32",
        }
    }
}

impl TargetOs {
    /// Canonical lowercase operating-system tag used in target identifiers.
    #[must_use]
    pub const fn tag_str(self) -> &'static str {
        match self {
            Self::Linux => "linux",
            Self::Macos => "macos",
            Self::Windows => "windows",
            Self::Freestanding => "freestanding",
        }
    }
}

const fn host_arch() -> TargetArch {
    #[cfg(target_arch = "aarch64")]
    {
        TargetArch::Aarch64
    }
    #[cfg(target_arch = "riscv64")]
    {
        TargetArch::Riscv64
    }
    #[cfg(target_arch = "wasm32")]
    {
        TargetArch::Wasm32
    }
    #[cfg(not(any(
        target_arch = "aarch64",
        target_arch = "riscv64",
        target_arch = "wasm32"
    )))]
    {
        TargetArch::X86_64
    }
}

const fn host_os() -> TargetOs {
    #[cfg(target_os = "macos")]
    {
        TargetOs::Macos
    }
    #[cfg(target_os = "windows")]
    {
        TargetOs::Windows
    }
    #[cfg(not(any(target_os = "macos", target_os = "windows")))]
    {
        TargetOs::Linux
    }
}

/// Policy on non-security specialization budget exhaustion or zero-progress staging.
/// Security, capability, taint, and invalid-ZIR checks ALWAYS fail closed regardless.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum FallbackPolicy {
    /// Fail closed on `StageLimits(W, M)` exhaustion.
    FailClosed,
    /// Fall back cleanly to unspecialized interpretation on budget exhaustion or zero progress.
    #[default]
    AllowInterpreterFallback,
}

/// Deterministic reason why runtime `compile` returned [`crate::rt_compile::RtCompileOutcome::Fallback`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FallbackReason {
    /// Partial evaluation exceeded explicit work bound `W`.
    WorkLimitExceeded {
        /// Configured `W` bound.
        limit: u64,
    },
    /// Partial evaluation exceeded explicit memory bound `M`.
    MemoryLimitExceeded {
        /// Configured `M` bound in bytes.
        limit: usize,
    },
    /// BTA / `mix` produced no specialization progress over the input module.
    NoSpecializationProgress,
}

/// Deterministic configuration governing runtime `compile` Futamura projections.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RtCompileConfig {
    /// Explicit partial-evaluation work (`W`) and memory (`M`) bounds.
    pub limits: StageLimits,
    /// Target ISA, OS, and backend optimization policy.
    pub target: CompileTargetSpec,
    /// Underlying direct memoized partial evaluation (`mix`) settings.
    pub mix_config: MixConfig,
    /// Behavior on non-security resource-budget exhaustion or zero progress.
    pub fallback_policy: FallbackPolicy,
    /// When `true` alongside [`FallbackPolicy::AllowInterpreterFallback`], return
    /// [`FallbackReason::NoSpecializationProgress`] instead of caching an unchanged module.
    pub require_specialization_progress: bool,
    /// Run proof-backed equivalence certification before caching/returning.
    pub verify_equivalence: bool,
    /// Configuration for equivalence verification when `verify_equivalence == true`.
    pub equiv_config: EquivConfig,
}

impl Default for RtCompileConfig {
    fn default() -> Self {
        let limits = StageLimits::default();
        Self {
            limits,
            target: CompileTargetSpec::host_default(),
            mix_config: MixConfig::default().with_limits(limits),
            fallback_policy: FallbackPolicy::AllowInterpreterFallback,
            require_specialization_progress: false,
            verify_equivalence: false,
            equiv_config: EquivConfig {
                limits,
                ..EquivConfig::default()
            },
        }
    }
}

impl RtCompileConfig {
    /// Synchronizes `limits` across `self.limits`, `mix_config`, `mix_config.bta`, and `equiv_config`.
    #[must_use]
    pub fn with_limits(mut self, limits: StageLimits) -> Self {
        self.limits = limits;
        self.mix_config = self.mix_config.with_limits(limits);
        self.equiv_config.limits = limits;
        self
    }

    /// Returns a [`MixConfig`] strictly synchronized with `self.limits`.
    #[must_use]
    pub const fn synced_mix_config(&self) -> MixConfig {
        self.mix_config.with_limits(self.limits)
    }

    /// Validates explicit `StageLimits(W, M)` and target specification fail-closed.
    pub fn validate(&self) -> Result<(), RtCompileError> {
        if self.limits.work_limit == 0 || self.limits.mem_limit_bytes == 0 {
            return Err(RtCompileRefusal::InvalidLimits {
                work_limit: self.limits.work_limit,
                mem_limit_bytes: self.limits.mem_limit_bytes,
            }
            .into());
        }
        self.target.validate()
    }

    /// Computes a canonical domain-separated BLAKE3 digest over the optimization & staging policy.
    #[must_use]
    pub fn opt_policy_digest(&self) -> Digest {
        let mc = self.synced_mix_config();
        let mut h = Hasher::new(Domain::Zir);
        h.write_bytes(DOM_RT_COMPILE_OPT_POLICY);
        h.write_u8(match mc.budget_policy {
            MixBudgetPolicy::AbortOnLimit => 0,
            MixBudgetPolicy::ResidualizeOnLimit => 1,
        });
        h.write_u64(mc.max_spec_depth as u64);
        h.write_u64(mc.max_spec_clones as u64);
        h.write_u8(u8::from(mc.enable_jones_trick));
        h.write_u8(u8::from(mc.enable_theta_unroll));
        h.write_u8(u8::from(mc.erase_proofs));
        h.write_u64(mc.bta.max_finite_domain_cardinality as u64);
        h.write_u32(u32::from(mc.bta.target_stage.0));
        h.write_u8(u8::from(mc.bta.reject_exported_proof_return));
        h.write_u8(match self.fallback_policy {
            FallbackPolicy::FailClosed => 0,
            FallbackPolicy::AllowInterpreterFallback => 1,
        });
        h.write_u8(u8::from(self.verify_equivalence));
        if self.verify_equivalence {
            h.write_u64(self.equiv_config.max_exhaustive_domain as u64);
            h.write_u64(self.equiv_config.probe_ints.len() as u64);
            for &probe in &self.equiv_config.probe_ints {
                h.write_bytes(&probe.to_le_bytes());
            }
        }
        h.write_u8(u8::from(self.require_specialization_progress));
        h.finish()
    }
}
