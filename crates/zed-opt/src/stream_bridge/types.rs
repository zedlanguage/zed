//! Data model, configuration, UMP Tier-0 `Elided::FusedStream` metadata,
//! diagnostic reports, and BLAKE3 certificates for `UMP-8D` stream fusion.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_ds::Id;
use zed_hash::{Digest, Hasher};
use zed_zir::{NodeId, ValueId, ZirError, ZirModule};

use crate::OptError;
use crate::stream_fuse::StreamFuseError;

/// Domain-separation tag for UMP Tier-0 `Elided::FusedStream` BLAKE3 certificates.
pub const UMP_TIER0_FUSED_STREAM_TAG: &str = "zed.opt.stream_bridge.ump_tier0_fused_stream.v1";

/// Configuration controlling `UMP-8D` stream pipeline normalization and fusion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StreamBridgeConfig {
    /// Maximum number of stream pipelines fused per module invocation.
    pub max_pipelines: usize,
    /// Maximum number of chained intermediate stages collapsed into one `Theta` loop.
    pub max_stages: usize,
    /// Allow fusing short-circuit consumers (`.any`, `.all`, `.none`, `.find`).
    pub enable_short_circuit: bool,
    /// Bridge and optimize attached `ZirModule::stream_plans` into `FusedPushPull`.
    pub enable_stream_plans: bool,
    /// Fail closed when any stage or consumer crosses a `ParBool`/`ParFork`/`DagSchedule` boundary.
    pub respect_par_boundaries: bool,
    /// Fail closed inside `@cryptosafe` functions/regions.
    pub respect_cryptosafe: bool,
    /// Fail closed on fuel-bounded loops (`ThetaLoopPlan` with `fuel` / `ForWithStops`).
    pub respect_fuel: bool,
}

impl Default for StreamBridgeConfig {
    fn default() -> Self {
        Self {
            max_pipelines: 256,
            max_stages: 32,
            enable_short_circuit: true,
            enable_stream_plans: true,
            respect_par_boundaries: true,
            respect_cryptosafe: true,
            respect_fuel: true,
        }
    }
}

/// Root source feeding a normalized UMP Tier-0 stream pipeline.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StreamSourceKind {
    /// Integer range (`start..<end` or `start..=end`), iterated directly in registers.
    Range {
        /// `true` for inclusive `start..=end`, `false` for exclusive `start..<end`.
        inclusive: bool,
    },
    /// Persistent array (`[T]`) indexed directly via `ArrayLen` / `ArrayGet`.
    Array,
    /// Byte buffer (`Bytes`) indexed directly via `BytesLen` / `BytesGet`.
    Bytes,
    /// UTF-8 byte facet (`s::bytes` / `StrBytes`), lowered to `StrByteLen` + `StrByteAt` (`0 B` heap).
    StrBytes,
    /// Unicode codepoint facet (`s::chars` / `StrCodepoints`).
    StrCodepoints,
    /// Delimited string split facet (`s.split(sep)` / `StrSplit`).
    StrSplit,
    /// Attached DBSP [`zed_zir::StreamPlan`] bridged into `FusedPushPull`.
    StreamPlanSource {
        /// Zero-based index inside `ZirModule::stream_plans`.
        plan_index: usize,
    },
}

impl StreamSourceKind {
    /// Canonical wire tag used in framed BLAKE3 certificate commitments.
    #[must_use]
    pub const fn tag_u8(self) -> u8 {
        match self {
            Self::Range { inclusive: false } => 1,
            Self::Range { inclusive: true } => 2,
            Self::Array => 3,
            Self::Bytes => 4,
            Self::StrBytes => 5,
            Self::StrCodepoints => 6,
            Self::StrSplit => 7,
            Self::StreamPlanSource { .. } => 8,
        }
    }
}

/// Intermediate stream transformation stage collapsed into a fused `Theta` body.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StreamStageOp {
    /// Predicate filter (`.where`): forwards `elem` iff `pred(elem)` is `true`.
    Where,
    /// Fused filter-and-map (`.whereMap`): forwards `map(elem)` iff `pred(elem)` is `true`.
    WhereMap,
    /// Unconditional element transform (`.map`): forwards `map(elem)`.
    Map,
}

impl StreamStageOp {
    /// Canonical wire tag used in framed BLAKE3 certificate commitments.
    #[must_use]
    pub const fn tag_u8(self) -> u8 {
        match self {
            Self::Where => 1,
            Self::WhereMap => 2,
            Self::Map => 3,
        }
    }
}

/// Terminal consumer terminating a fused UMP Tier-0 stream pipeline.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StreamTerminalKind {
    /// Existential short-circuit (`.any`): exits on first `true` witness.
    Any,
    /// Universal short-circuit (`.all`): exits on first `false` counterexample.
    All,
    /// Negated existential short-circuit (`.none`): exits on first `true` witness.
    None,
    /// First-match short-circuit (`.find`): exits on first `true` witness carrying `(true, elem)`.
    Find,
    /// Strict left fold (`.fold`): consumes all surviving elements into scalar/accumulator state.
    Fold,
    /// Attached `StreamPlan` push-pull fold/collect terminal.
    StreamPlanFused,
}

impl StreamTerminalKind {
    /// Returns `true` iff this terminal stops upstream evaluation immediately on witness/counterexample.
    #[must_use]
    pub const fn is_short_circuit(self) -> bool {
        matches!(self, Self::Any | Self::All | Self::None | Self::Find)
    }

    /// Canonical wire tag used in framed BLAKE3 certificate commitments.
    #[must_use]
    pub const fn tag_u8(self) -> u8 {
        match self {
            Self::Any => 1,
            Self::All => 2,
            Self::None => 3,
            Self::Find => 4,
            Self::Fold => 5,
            Self::StreamPlanFused => 6,
        }
    }
}

/// Explicit fail-closed reason why a candidate stream pipeline was NOT fused.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SkipReason {
    /// Intermediate stream/collection value escapes to another use or region result.
    EscapingIntermediate,
    /// Enclosing function or region is marked `@cryptosafe`.
    CryptosafeRegion,
    /// Loop carries a `@fuel` or `ForWithStops` sequential bound plan.
    FuelBoundedLoop,
    /// Stage predicate or transform performs an observable `PortCall` or impure effect.
    EffectfulPredicate,
    /// Stage or consumer crosses a `ParBool`, `ParFork`, or `DagSchedule` temporal boundary.
    ParTemporalBoundary,
    /// Short-circuit fusion disabled by [`StreamBridgeConfig::enable_short_circuit`].
    ShortCircuitDisabled,
    /// Pipeline exceeded [`StreamBridgeConfig::max_stages`] or [`StreamBridgeConfig::max_pipelines`].
    BudgetExhausted,
}

impl SkipReason {
    /// Canonical wire tag used in framed BLAKE3 certificate commitments.
    #[must_use]
    pub const fn tag_u8(self) -> u8 {
        match self {
            Self::EscapingIntermediate => 1,
            Self::CryptosafeRegion => 2,
            Self::FuelBoundedLoop => 3,
            Self::EffectfulPredicate => 4,
            Self::ParTemporalBoundary => 5,
            Self::ShortCircuitDisabled => 6,
            Self::BudgetExhausted => 7,
        }
    }
}

/// UMP Tier-0 `Elided::FusedStream` metadata attached to one elided intermediate stream.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElidedStreamMeta {
    /// Elided intermediate SSA value in the pre-fusion ZIR module.
    pub intermediate_value: ValueId,
    /// Elided producer node ID in the pre-fusion ZIR module.
    pub producer_node: NodeId,
    /// Root source kind feeding this pipeline.
    pub source_kind: StreamSourceKind,
    /// Ordered stage operations collapsed into the fused `Theta` loop.
    pub stages: Vec<StreamStageOp>,
    /// Terminal consumer kind.
    pub terminal: StreamTerminalKind,
    /// `true` iff non-escape (exclusive single-consumer use) was statically verified.
    pub non_escape_verified: bool,
    /// `true` iff exact short-circuit termination semantics were preserved.
    pub short_circuit_preserved: bool,
}

/// One fused stream pipeline site recorded in [`StreamBridgeReport`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StreamBridgeSite {
    /// Original consumer node ID before compaction.
    pub original_consumer: NodeId,
    /// Fused `Theta` / guarded `Gamma` node ID after compaction (if present).
    pub fused_node: Option<NodeId>,
    /// Root source kind for this fused pipeline.
    pub source_kind: StreamSourceKind,
    /// Ordered intermediate stage operations collapsed into this loop.
    pub stages: Vec<StreamStageOp>,
    /// Terminal consumer kind.
    pub terminal: StreamTerminalKind,
    /// Number of intermediate stream/collection allocations elided (`Elided::FusedStream`).
    pub elided_intermediates: usize,
    /// Per-intermediate UMP Tier-0 elision metadata.
    pub elided_meta: Vec<ElidedStreamMeta>,
}

/// One fail-closed skipped candidate recorded in [`StreamBridgeReport`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StreamBridgeSkip {
    /// Candidate consumer or producer node ID that was left untouched.
    pub node: NodeId,
    /// Exact fail-closed reason the site was skipped.
    pub reason: SkipReason,
}

/// Detailed summary report produced by [`super::fuse_stream_pipelines`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StreamBridgeReport {
    /// Successfully fused stream pipelines.
    pub fused_sites: Vec<StreamBridgeSite>,
    /// Candidate sites skipped by fail-closed safety guards.
    pub skipped_sites: Vec<StreamBridgeSkip>,
    /// Total intermediate streams elided under UMP Tier-0 (`Elided::FusedStream`).
    pub total_elided_streams: usize,
    /// Number of attached `ZirModule::stream_plans` collapsed into `FusedPushPull`.
    pub bridged_stream_plans: usize,
}

/// Cryptographic BLAKE3 certificate committing to a `UMP-8D` stream fusion pass.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StreamBridgeCert {
    /// α-invariant BLAKE3 digest of the input `ZirModule`.
    pub before_digest: Digest,
    /// α-invariant BLAKE3 digest of the fused output `ZirModule`.
    pub after_digest: Digest,
    /// Total UMP Tier-0 `Elided::FusedStream` intermediates eliminated.
    pub total_elided_streams: u32,
    /// Total short-circuit pipelines certified with early-exit witness preservation.
    pub short_circuit_sites: u32,
    /// Total sites skipped by fail-closed guards.
    pub skipped_count: u32,
    /// Framed BLAKE3 commitment over all certificate fields and per-site metadata.
    pub digest: Digest,
}

impl StreamBridgeCert {
    /// Computes the deterministic BLAKE3 commitment for `report` and digests.
    #[must_use]
    pub fn build(before_digest: Digest, after_digest: Digest, report: &StreamBridgeReport) -> Self {
        let total_elided_streams = u32::try_from(report.total_elided_streams).unwrap_or(u32::MAX);
        let short_circuit_sites = u32::try_from(
            report
                .fused_sites
                .iter()
                .filter(|s| s.terminal.is_short_circuit())
                .count(),
        )
        .unwrap_or(u32::MAX);
        let skipped_count = u32::try_from(report.skipped_sites.len()).unwrap_or(u32::MAX);
        let digest = compute_cert_digest(
            before_digest,
            after_digest,
            total_elided_streams,
            short_circuit_sites,
            skipped_count,
            report,
        );
        Self {
            before_digest,
            after_digest,
            total_elided_streams,
            short_circuit_sites,
            skipped_count,
            digest,
        }
    }

    /// Recomputes and verifies [`Self::digest`] against `report` in constant-structure `O(S)` time.
    #[must_use]
    pub fn verify(&self, report: &StreamBridgeReport) -> bool {
        let expected = compute_cert_digest(
            self.before_digest,
            self.after_digest,
            self.total_elided_streams,
            self.short_circuit_sites,
            self.skipped_count,
            report,
        );
        self.digest == expected
    }
}

fn compute_cert_digest(
    before_digest: Digest,
    after_digest: Digest,
    total_elided_streams: u32,
    short_circuit_sites: u32,
    skipped_count: u32,
    report: &StreamBridgeReport,
) -> Digest {
    let mut h = Hasher::with_domain(UMP_TIER0_FUSED_STREAM_TAG);
    h.write_digest(before_digest);
    h.write_digest(after_digest);
    h.write_u32(total_elided_streams);
    h.write_u32(short_circuit_sites);
    h.write_u32(skipped_count);
    h.write_u64(report.fused_sites.len() as u64);
    for site in &report.fused_sites {
        h.write_u8(site.source_kind.tag_u8());
        h.write_u8(site.terminal.tag_u8());
        h.write_u64(site.stages.len() as u64);
        for st in &site.stages {
            h.write_u8(st.tag_u8());
        }
        h.write_u64(site.elided_intermediates as u64);
    }
    h.write_u64(report.skipped_sites.len() as u64);
    for sk in &report.skipped_sites {
        h.write_u64(sk.node.index() as u64);
        h.write_u8(sk.reason.tag_u8());
    }
    h.finish()
}

/// Complete output returned by [`super::fuse_stream_pipelines`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StreamBridgeOutcome {
    /// Validated fused `ZirModule`.
    pub module: ZirModule,
    /// Detailed report of fused pipelines, elided UMP Tier-0 streams, and fail-closed skips.
    pub report: StreamBridgeReport,
    /// Certified BLAKE3 commitment over before/after modules and stream elisions.
    pub cert: StreamBridgeCert,
}

/// Errors returned by [`super::fuse_stream_pipelines`].
#[derive(Debug, Error)]
pub enum StreamBridgeError {
    /// Input or fused `ZirModule` failed structural validation.
    #[error("stream bridge ZIR validation failed: {0}")]
    InvalidZir(#[from] ZirError),
    /// Attached `StreamPlan` optimization failed validation or certification.
    #[error("attached StreamPlan bridge failed: {0}")]
    StreamPlan(#[from] StreamFuseError),
    /// ZIR rewrite compaction failed.
    #[error("stream bridge compaction failed: {0}")]
    Compaction(#[from] OptError),
}
