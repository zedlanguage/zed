//! Core identifiers, five-tier [`PortStratum`] lattice, four-axis
//! [`PortRetentionProfile`], [`RetainedPortAdapter`] protocol, and generation-checked
//! `O(1)` handle slot storage.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use thiserror::Error;

/// Domain-separation prefix for deterministic BLAKE3 [`super::PortRetentionPlan`] digests.
pub const PORT_PLAN_HASH_TAG: &[u8] = b"zed.rt.retained_port.plan.v1";

/// Stable numeric identifier for a capability port.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PortId(pub u32);

/// Stable numeric identifier for a port-submission call site.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SiteId(pub u32);

/// Opaque generation-tagged handle referencing a retained external port resource.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct HandleId(pub u64);

/// Content-addressed key uniquely identifying a retained static payload on a port.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RetainedKey {
    /// Target capability port identifier.
    pub port_id: PortId,
    /// Canonical 32-byte BLAKE3 digest of the lower-stratum static payload `S`.
    pub static_digest: [u8; 32],
}

impl RetainedKey {
    /// Creates a new content-addressed retained key.
    #[must_use]
    pub const fn new(port_id: PortId, static_digest: [u8; 32]) -> Self {
        Self {
            port_id,
            static_digest,
        }
    }

    /// Derives a uniform 64-bit table hash directly from the BLAKE3 digest and port ID.
    #[must_use]
    pub(super) fn table_hash(&self) -> u64 {
        let mut head = [0u8; 8];
        head.copy_from_slice(&self.static_digest[..8]);
        let base = u64::from_le_bytes(head);
        base ^ (u64::from(self.port_id.0).wrapping_mul(0x9E37_79B9_7F4A_7C15))
    }
}

/// Five-tier variability stratum lattice (`design/05-07 §2`).
///
/// Totally ordered as:
/// `Static < InitOnce < LoopInvariant(0) < LoopInvariant(1) < ... < WaveReactive(0) < ... < HotTransient`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PortStratum {
    /// Compile-time constant / stored-mode artifact (`S_0`).
    Static,
    /// Established once per session/run before waves begin (`I_1`).
    InitOnce,
    /// Invariant across inner loop/wave iterations at outer depth `d` (`L_d`).
    LoopInvariant(u16),
    /// Inside the hot-path transitive closure at wave depth `D` (`W_D`).
    WaveReactive(u16),
    /// Uncacheable hot-transient ceiling (`H_inf`).
    HotTransient,
}

impl PortStratum {
    /// Returns the canonical `(tier, depth)` ordering key.
    #[must_use]
    pub const fn sort_key(self) -> (u8, u16) {
        match self {
            Self::Static => (0, 0),
            Self::InitOnce => (1, 0),
            Self::LoopInvariant(d) => (2, d),
            Self::WaveReactive(d) => (3, d),
            Self::HotTransient => (4, 0),
        }
    }

    /// Returns `true` iff this stratum is eligible as a retained static payload `S`.
    #[must_use]
    pub const fn is_retainable_static(self) -> bool {
        matches!(self, Self::Static | Self::InitOnce | Self::LoopInvariant(_))
    }

    /// Lattice join (least upper bound) of two variability strata.
    #[must_use]
    pub fn join(self, other: Self) -> Self {
        if self >= other { self } else { other }
    }

    /// Stable human-readable label for `--remarks=reactive` explainability output.
    #[must_use]
    pub const fn tag_name(self) -> &'static str {
        match self {
            Self::Static => "Static",
            Self::InitOnce => "InitOnce",
            Self::LoopInvariant(_) => "LoopInvariant",
            Self::WaveReactive(_) => "WaveReactive",
            Self::HotTransient => "HotTransient",
        }
    }
}

impl Ord for PortStratum {
    fn cmp(&self, other: &Self) -> Ordering {
        self.sort_key().cmp(&other.sort_key())
    }
}

impl PartialOrd for PortStratum {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Non-overridable security and taint classification for a static port payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PortSafety {
    /// Clean, pure, trusted payload eligible for full retention up to budget.
    Clean,
    /// `#untrusted`-tainted payload bounded strictly by `max_untrusted_handles`.
    Untrusted,
    /// `@cryptosafe` or `#secret`-tainted payload; NEVER retained or handle-cached.
    SecretOrCryptosafe,
}

/// Named profile preset matching `design/05-07 §3.1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PortRetentionProfileKind {
    /// Size- and memory-constrained microcontrollers / minimal ELFs (`#tiny`).
    Tiny,
    /// Default balanced native deployment (`#balanced`).
    Balanced,
    /// High-throughput server / numerical / GPU pipelines (`#throughput`).
    Throughput,
    /// Interactive documentation playground / IDE / REPL (`#playground`).
    Playground,
    /// User-supplied custom resource budget and tradeoff weights.
    Custom,
}

/// Resource-bounded cross-port retention tradeoff profile (`design/05-07 §8.3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PortRetentionProfile {
    /// Profile preset tag.
    pub kind: PortRetentionProfileKind,
    /// Hard external device/host resource capacity cap `M_port_budget(P)`.
    pub port_resource_budget: u64,
    /// Marginal cycles saved required per external resource unit (`lambda_mem`).
    pub mem_weight: u64,
    /// Deterministic cap on simultaneously retained `#untrusted` handles.
    pub max_untrusted_handles: usize,
}

impl PortRetentionProfile {
    /// `#tiny` preset: small budget and steep memory weight keeping low-reuse calls immediate.
    #[must_use]
    pub const fn tiny() -> Self {
        Self {
            kind: PortRetentionProfileKind::Tiny,
            port_resource_budget: 1_024,
            mem_weight: 64,
            max_untrusted_handles: 4,
        }
    }

    /// `#balanced` preset (default): modest budget and balanced cycles-per-unit price.
    #[must_use]
    pub const fn balanced() -> Self {
        Self {
            kind: PortRetentionProfileKind::Balanced,
            port_resource_budget: 65_536,
            mem_weight: 2,
            max_untrusted_handles: 32,
        }
    }

    /// `#throughput` preset: large retention capacity for long-running pipelines.
    #[must_use]
    pub const fn throughput() -> Self {
        Self {
            kind: PortRetentionProfileKind::Throughput,
            port_resource_budget: 1_048_576,
            mem_weight: 1,
            max_untrusted_handles: 128,
        }
    }

    /// `#playground` preset: generous interactive capacity with fast early cutoff.
    #[must_use]
    pub const fn playground() -> Self {
        Self {
            kind: PortRetentionProfileKind::Playground,
            port_resource_budget: 262_144,
            mem_weight: 1,
            max_untrusted_handles: 64,
        }
    }

    /// Custom user-specified resource cap, memory weight, and untrusted handle cap.
    #[must_use]
    pub const fn custom(
        port_resource_budget: u64,
        mem_weight: u64,
        max_untrusted_handles: usize,
    ) -> Self {
        Self {
            kind: PortRetentionProfileKind::Custom,
            port_resource_budget,
            mem_weight,
            max_untrusted_handles,
        }
    }
}

impl Default for PortRetentionProfile {
    fn default() -> Self {
        Self::balanced()
    }
}

/// Deterministic staging lowering chosen by Rule 6 for a port call site.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PortRetentionAction {
    /// Pre-retain static (`S_0`) payload once and reuse across all invocations.
    RetainPortStatic,
    /// Retain `InitOnce` (`I_1`) payload once upon session arrival into a direct slot.
    RetainPortInitOnce,
    /// Retain loop-invariant (`L_d`) payload once per outer loop/pass at depth `d`.
    RetainPortLoop(u16),
    /// Execute directly through the immediate port submission path with zero handle caching.
    SubmitImmediate,
}

impl PortRetentionAction {
    /// Returns `true` iff this action retains an external handle across waves.
    #[must_use]
    pub const fn is_retained(self) -> bool {
        !matches!(self, Self::SubmitImmediate)
    }

    /// Stable human-readable label for `--remarks=reactive`.
    #[must_use]
    pub const fn tag_name(self) -> &'static str {
        match self {
            Self::RetainPortStatic => "RetainPortStatic",
            Self::RetainPortInitOnce => "RetainPortInitOnce",
            Self::RetainPortLoop(_) => "RetainPortLoop",
            Self::SubmitImmediate => "SubmitImmediate",
        }
    }
}

/// Fail-closed reason explaining why a port site remained on [`PortRetentionAction::SubmitImmediate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PortRetentionRejectReason {
    /// Capability port does not declare a verified commutation-law adapter.
    UnverifiedAdapter,
    /// Static payload is `@cryptosafe` or `#secret` tainted (retention forbidden).
    SecretOrCryptosafeRefused,
    /// Static payload stratum is not in `{Static, InitOnce, LoopInvariant}`.
    NonRetainableStaticStratum,
    /// Static stratum is not strictly lower than `max(stratum(d), stratum(hot))`.
    InsufficientStratumSeparation,
    /// Candidate supplied an invalid zero external resource cost.
    ZeroResourceCost,
    /// Candidate supplied `change_prob_ppm > 1_000_000`.
    InvalidChangeProbability,
    /// Failed the closed-form Rule-6 profitability inequality.
    Unprofitable,
    /// Exceeded `max_untrusted_handles` cap for `#untrusted` payloads.
    UntrustedHandleCapExceeded,
    /// Spilled transparently to immediate mode due to hard `port_resource_budget` cap.
    BudgetCapacitySpill,
}

/// Errors returned by retained-port adapters and [`super::RetainedHandlePool`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum RetainedPortError {
    /// Referenced handle does not exist in the adapter table.
    #[error("unknown retained port handle {0:?}")]
    UnknownHandle(HandleId),
    /// Referenced handle was already released (use-after-release or double-release).
    #[error("retained port handle {0:?} was already released")]
    HandleAlreadyReleased(HandleId),
    /// Attempted to retain a `@cryptosafe`/`#secret` payload explicitly.
    #[error("refused to retain @cryptosafe/#secret port payload")]
    SecretRetentionForbidden,
    /// Adapter rejected a payload or internal operation.
    #[error("retained port adapter error: {0}")]
    AdapterFailed(String),
}

/// Deterministic runtime telemetry collected by [`super::RetainedHandlePool`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RetainedPortStats {
    /// Number of external `retain(s)` calls executed.
    pub retain_count: u64,
    /// Number of content-addressed handle cache hits.
    pub cache_hit_count: u64,
    /// Number of incremental `patch(h, d)` calls executed.
    pub patch_count: u64,
    /// Number of `patch` calls skipped by narrow-waist early cutoff (`d_new == d_old`).
    pub early_cutoff_skips: u64,
    /// Number of retained `invoke(h, hot)` calls executed.
    pub invoke_count: u64,
    /// Number of immediate `submit_immediate(s, d, hot)` calls executed.
    pub immediate_count: u64,
    /// Number of deterministic LRU evictions triggered by budget or untrusted caps.
    pub eviction_count: u64,
    /// Total number of `release(h)` teardown calls executed.
    pub release_count: u64,
}

/// Cross-port `RetainedPort` staging adapter protocol (`design/05-07 §8.1`).
pub trait RetainedPortAdapter {
    /// Lower-stratum static or slowly-changing payload `S`.
    type StaticPayload;
    /// Wave-varying dynamic payload `D`.
    type DynamicPayload;
    /// Hot-transient per-invocation payload `H`.
    type HotPayload;
    /// Deterministic observable output `Out`.
    type Output: PartialEq + core::fmt::Debug;

    /// Returns the stable numeric identifier of this capability port.
    fn port_id(&self) -> PortId;

    /// Returns `true` iff this adapter carries a verified commutation law (`@law`).
    fn is_verified(&self) -> bool {
        true
    }

    /// Computes the canonical 32-byte BLAKE3 digest of `s` without heap allocation.
    fn static_digest(&self, s: &Self::StaticPayload) -> [u8; 32];

    /// Computes the canonical 32-byte BLAKE3 digest of `d` for early cutoff without heap allocation.
    fn dynamic_digest(&self, d: &Self::DynamicPayload) -> [u8; 32];

    /// Returns the external resource footprint `M_port(h)` for `s` (always `>= 1`).
    fn resource_cost(&self, s: &Self::StaticPayload) -> u64;

    /// Allocates and retains an external handle for `s` (`mustConsume`).
    fn retain(&mut self, s: &Self::StaticPayload) -> Result<HandleId, RetainedPortError>;

    /// Incrementally updates only the wave-varying dynamic state `d` on handle `h`.
    fn patch(&mut self, h: HandleId, d: &Self::DynamicPayload) -> Result<(), RetainedPortError>;

    /// Executes the port operation against retained handle `h` and hot payload `hot`.
    fn invoke(
        &mut self,
        h: HandleId,
        hot: &Self::HotPayload,
    ) -> Result<Self::Output, RetainedPortError>;

    /// Deterministically releases retained handle `h` (zero leaks).
    fn release(&mut self, h: HandleId) -> Result<(), RetainedPortError>;

    /// Immediate-mode oracle `submit_imm(s, d, hot) -> Out` for immediate lowering and commutation checks.
    fn submit_immediate(
        &mut self,
        s: &Self::StaticPayload,
        d: &Self::DynamicPayload,
        hot: &Self::HotPayload,
    ) -> Result<Self::Output, RetainedPortError>;

    /// Returns the current number of live external handles owned by this adapter.
    fn live_handles(&self) -> usize;
}

/// Computes a framed 32-byte BLAKE3 digest over a domain tag and byte payload.
#[must_use]
pub fn hash_port_payload(domain_tag: &[u8], bytes: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(&(domain_tag.len() as u64).to_le_bytes());
    h.update(domain_tag);
    h.update(&(bytes.len() as u64).to_le_bytes());
    h.update(bytes);
    *h.finalize().as_bytes()
}
