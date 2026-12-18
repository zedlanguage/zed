//! UMP-8A: Universal Multi-Carrier Producer-Consumer Deforestation & Algebraic Fusion.
//!
//! Extends Zed's Unified Memory Plan (UMP) so producer-consumer allocation
//! elision and algebraic deforestation operate uniformly across:
//! - **Byte buffers** (`Bytes`)
//! - **UTF-8 strings / ropes** (`Utf8String`)
//! - **Arrays and sequences** (`Array`, `Seq`)
//!
//! # Architecture
//! 1. **Phase 1 (`algebraic`) — Zero-Allocation Algebraic Carrier Laws:**
//!    - Nested slice collapse (`Slice(Slice(x, a, b), c, d) -> Slice(x, lo', hi')`)
//!      with exact clamped bounds and UTF-8 codepoint-boundary soundness.
//!    - Concat length folding (`Len(Concat(a, b)) -> Len(a) + Len(b)`).
//!    - Indexed slice projection (`Get(Slice(x, lo, hi), i) -> guarded Get(x, lo' + i)`)
//!      preserving exact `#outOfBounds` trap semantics and ASCII-guarded `StrByteAt`.
//! 2. **Phase 2 (`hoist` & `hoist_emit`) — Producer-Consumer Stream Hoisting:**
//!    - Recognizes non-escaping counted producer `Theta` loops building `Bytes`,
//!      `Utf8String`, `Array`, or `Seq` carriers feeding non-escaping counted
//!      consumers (including ASCII-proven `StrFromBytes` / `StrBytes` bridges) and
//!      fuses them into a single zero-allocation `Theta` (`ElidedCarrierPlan::FusedStream`).
//! 3. **Fail-Closed Safety & Certificates:**
//!    - Skips `@cryptosafe` functions, `@fuel`-bounded functions (when enabled),
//!      escaping carriers, impure/unknown uses, and UTF-8 boundary-unsafe patterns,
//!      recording every skipped site in [`CarrierFuseReport::skipped`].
//!    - Emits framed `Domain::Cert` BLAKE3 [`CarrierFuseCert`] records verifiable
//!      via [`verify_carrier_fuse_cert`].

#![forbid(unsafe_code)]

use std::fmt;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_zir::{FuncId, NodeId, RegionId, ZirError, ZirModule, validate_module};

mod algebraic;
mod analysis;
mod fanout;
mod fanout_guarded;
mod fanout_guarded_emit;
mod hoist;
mod hoist_emit;
mod rewrite;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_cov;
#[cfg(test)]
mod tests_cov_hoist;

/// Carrier family handled by UMP-8A deforestation and stream fusion.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CarrierKind {
    /// Immutable byte buffer (`Bytes`).
    Bytes,
    /// Immutable UTF-8 string / rope (`Str`).
    Utf8String,
    /// Immutable dense array (`Array<T>`).
    Array,
    /// Immutable sequence (`Seq<T>`).
    Seq,
}

impl CarrierKind {
    /// Stable 1-byte discriminant tag for framed certificate hashing.
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Bytes => 1,
            Self::Utf8String => 2,
            Self::Array => 3,
            Self::Seq => 4,
        }
    }
}

/// Algebraic deforestation law applied in Phase 1.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CarrierLawKind {
    /// `Slice(Slice(x, a, b), c, d) -> Slice(x, lo', hi')`.
    NestedSliceCollapse,
    /// `Len(Concat(a, b)) -> Len(a) + Len(b)`.
    ConcatLenFold,
    /// `Get(Slice(x, lo, hi), i) -> guarded Get(x, lo' + i)`.
    IndexedSliceProject,
}

impl CarrierLawKind {
    /// Stable 1-byte discriminant tag for framed certificate hashing.
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::NestedSliceCollapse => 1,
            Self::ConcatLenFold => 2,
            Self::IndexedSliceProject => 3,
        }
    }
}

/// Certified carrier-elision plan recorded by UMP-8A.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ElidedCarrierPlan {
    /// Producer `Theta` and consumer `Theta` fused into a single zero-allocation loop.
    FusedStream {
        /// Carrier family elided between producer and consumer.
        carrier: CarrierKind,
        /// Original producer `Theta` node ID.
        producer_theta: NodeId,
        /// Original consumer `Theta` node ID.
        consumer_theta: NodeId,
    },
    /// Algebraic deforestation law eliminating an intermediate carrier operation.
    AlgebraicDeforest {
        /// Carrier family targeted by the algebraic rewrite.
        carrier: CarrierKind,
        /// Algebraic law applied.
        law: CarrierLawKind,
        /// Root consumer node rewritten.
        root_node: NodeId,
    },
}

/// Fail-closed reason why a carrier site was left untouched.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SkipReason {
    /// Function carries `@cryptosafe` (constant-time preservation).
    CryptosafeFunc,
    /// Function is fuel-bounded (`@fuel`) and `respect_fuel` is enabled.
    FuelBoundedFunc,
    /// Carrier value escapes the defining region or function.
    CarrierEscapes,
    /// Carrier value is consumed by an impure or unrecognized operation.
    ImpureOrUnknownUse,
    /// UTF-8 byte/codepoint boundary equivalence could not be proven.
    Utf8BoundaryUnsafe,
}

/// Framed `Domain::Cert` BLAKE3 certificate for a single UMP-8A rewrite.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CarrierFuseCert {
    /// Function in which the rewrite occurred.
    pub func: FuncId,
    /// Carrier family transformed.
    pub carrier: CarrierKind,
    /// Specific algebraic or stream-fusion plan applied.
    pub plan: ElidedCarrierPlan,
    /// Non-escape of any elided intermediate carrier was verified.
    pub non_escape_verified: bool,
    /// UTF-8 codepoint/byte boundary equivalence was preserved.
    pub utf8_boundary_preserved: bool,
    /// Exact `#outOfBounds` trap semantics were preserved.
    pub bounds_trap_preserved: bool,
    /// Canonical framed `Domain::Cert` BLAKE3 digest over all certificate fields.
    pub digest: Digest,
}

/// Diagnostic record for a carrier site conservatively skipped by UMP-8A.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SkippedCarrierSite {
    /// Function containing the skipped site.
    pub func: FuncId,
    /// Node ID of the skipped carrier operation or loop.
    pub node: NodeId,
    /// Carrier family of the skipped site.
    pub carrier: CarrierKind,
    /// Reason the pass declined to rewrite this site.
    pub reason: SkipReason,
}

/// Counters summarizing all rewrites and skips performed by [`fuse_carriers`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CarrierFuseStats {
    /// Number of nested slice pairs collapsed.
    pub nested_slices_collapsed: usize,
    /// Number of `Len(Concat(a, b))` sites folded.
    pub concat_lens_folded: usize,
    /// Number of `Get(Slice(..), i)` sites projected.
    pub indexed_slices_projected: usize,
    /// Number of `Bytes` producer-consumer streams fused.
    pub bytes_streams_fused: usize,
    /// Number of `Utf8String` producer-consumer streams fused.
    pub str_streams_fused: usize,
    /// Number of `Array`/`Seq` producer-consumer streams fused.
    pub array_seq_streams_fused: usize,
    /// Number of carrier sites conservatively skipped.
    pub sites_skipped: usize,
}

impl CarrierFuseStats {
    /// Returns `true` if at least one algebraic or stream-fusion rewrite fired.
    #[must_use]
    pub const fn changed(&self) -> bool {
        self.nested_slices_collapsed > 0
            || self.concat_lens_folded > 0
            || self.indexed_slices_projected > 0
            || self.bytes_streams_fused > 0
            || self.str_streams_fused > 0
            || self.array_seq_streams_fused > 0
    }
}

/// Complete report returned by [`fuse_carriers`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CarrierFuseReport {
    /// Aggregate rewrite and skip counters.
    pub stats: CarrierFuseStats,
    /// Framed BLAKE3 certificates for every applied rewrite.
    pub certs: Vec<CarrierFuseCert>,
    /// Conservative skip records for non-rewritten carrier sites.
    pub skipped: Vec<SkippedCarrierSite>,
}

/// Configuration knobs for [`fuse_carriers`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CarrierFuseConfig {
    /// Master enable switch for UMP-8A.
    pub enabled: bool,
    /// Enable Phase 1 algebraic carrier deforestation laws.
    pub algebraic_laws: bool,
    /// Enable Phase 2 producer-consumer stream hoisting.
    pub hoist_producers: bool,
    /// Skip functions listed in `fuel_funcs` to preserve `@fuel` accounting.
    pub respect_fuel: bool,
    /// Set of `@fuel`-bounded function IDs to leave untouched.
    pub fuel_funcs: Vec<FuncId>,
}

impl Default for CarrierFuseConfig {
    fn default() -> Self {
        Self {
            enabled: true,
            algebraic_laws: true,
            hoist_producers: true,
            respect_fuel: true,
            fuel_funcs: Vec::new(),
        }
    }
}

impl CarrierFuseConfig {
    /// Default release configuration with all algebraic and hoisting laws enabled.
    #[must_use]
    pub fn release() -> Self {
        Self::default()
    }

    /// Disabled configuration (no-op pass).
    #[must_use]
    pub fn disabled() -> Self {
        Self {
            enabled: false,
            ..Self::default()
        }
    }
}

/// Error returned if input or output ZIR fails structural validation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CarrierFuseError {
    /// Underlying ZIR validation or builder error.
    InvalidZir(ZirError),
}

impl fmt::Display for CarrierFuseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidZir(err) => write!(f, "carrier_fuse invalid ZIR: {err}"),
        }
    }
}

impl std::error::Error for CarrierFuseError {}

impl From<ZirError> for CarrierFuseError {
    fn from(err: ZirError) -> Self {
        Self::InvalidZir(err)
    }
}

/// Verifies a [`CarrierFuseCert`] by recomputing its framed `Domain::Cert`
/// BLAKE3 digest and checking all safety flags.
#[must_use]
pub fn verify_carrier_fuse_cert(cert: &CarrierFuseCert) -> bool {
    let expected = rewrite::compute_cert_digest(
        cert.func,
        cert.carrier,
        cert.plan,
        cert.non_escape_verified,
        cert.utf8_boundary_preserved,
        cert.bounds_trap_preserved,
    );
    cert.non_escape_verified
        && cert.utf8_boundary_preserved
        && cert.bounds_trap_preserved
        && cert.digest == expected
}

/// Runs UMP-8A multi-carrier algebraic deforestation and producer-consumer
/// stream hoisting over `module`, returning a certified [`CarrierFuseReport`].
///
/// # Errors
/// Returns [`CarrierFuseError::InvalidZir`] if `module` fails ZIR validation
/// before or after rewriting.
pub fn fuse_carriers(
    module: &mut ZirModule,
    interner: &mut Interner,
    cfg: CarrierFuseConfig,
) -> Result<CarrierFuseReport, CarrierFuseError> {
    fuse_carriers_zir(module, interner, cfg).map_err(CarrierFuseError::from)
}

fn fuse_carriers_zir(
    module: &mut ZirModule,
    interner: &mut Interner,
    cfg: CarrierFuseConfig,
) -> Result<CarrierFuseReport, ZirError> {
    validate_module(module)?;
    let mut report = CarrierFuseReport::default();
    if !cfg.enabled {
        return Ok(report);
    }

    let func_entries: Vec<(FuncId, RegionId)> = module
        .funcs
        .iter_enumerated()
        .map(|(fid, fdef)| (fid, fdef.body))
        .collect();

    let mut any_pruned = false;
    for (fid, root_region) in func_entries {
        if module.is_cryptosafe_func(fid) {
            analysis::record_skipped_in_region_tree(
                module,
                fid,
                root_region,
                SkipReason::CryptosafeFunc,
                &mut report,
            );
            continue;
        }
        if cfg.respect_fuel && cfg.fuel_funcs.contains(&fid) {
            analysis::record_skipped_in_region_tree(
                module,
                fid,
                root_region,
                SkipReason::FuelBoundedFunc,
                &mut report,
            );
            continue;
        }

        let step = if cfg.algebraic_laws {
            algebraic::apply_algebraic_laws(module, interner, fid, root_region, &mut report)
        } else {
            Ok(())
        };
        let step = step.and_then(|()| {
            if cfg.hoist_producers {
                hoist::hoist_producer_consumer_carriers(module, fid, root_region, &mut report)
            } else {
                Ok(())
            }
        });
        step?;
        any_pruned |= rewrite::prune_dead_carrier_nodes(module, root_region);
    }

    rewrite::finalize_module(module, report.stats.changed() || any_pruned)?;
    Ok(report)
}
