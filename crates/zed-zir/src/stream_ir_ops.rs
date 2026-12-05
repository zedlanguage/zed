//! Typed streaming stage operators (`KeyExtractorOp`, `StreamMapOp`, `StreamPredOp`,
//! `StreamFoldOp`, `FusedChainStep`, `FusedTerminalFold`) for [`crate::stream_ir`]
//! (`R5-02a/stream-fuse`).

#![forbid(unsafe_code)]

use zed_hash::Digest;

use crate::stream_ir::StreamEffect;

/// Default failure atom tag emitted on checked `i64` arithmetic overflow in `Pure` stages.
pub const STREAM_DEFAULT_OVERFLOW_ATOM: u32 = 1;

/// Typed key extractor for an indexed `Arrangement` stage.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum KeyExtractorOp {
    /// Preserves the stream entry's existing key (`(k, v) -> k`).
    IdentityKey,
    /// Affine key projection `k -> slope * k + offset`.
    AffineKey {
        /// Multiplicative slope.
        slope: i64,
        /// Additive offset.
        offset: i64,
    },
    /// Euclidean modulo bucket key `k -> k.rem_euclid(modulus)`.
    ModBucket {
        /// Positive bucket modulus (`>= 1`).
        modulus: i64,
    },
    /// Promotes entry value to index key (`(k, v) -> v`).
    ValueAsKey,
    /// External custom key extractor committed by its α-invariant ZIR digest.
    CustomKey {
        /// Content digest of the custom key-projection lambda.
        op_hash: Digest,
    },
}

/// Typed per-entry transformation for streaming `Map` and `FlatMap` stages.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StreamMapOp {
    /// Identity `(k, v) -> (k, v)`.
    Identity,
    /// Value shift `(k, v) -> (k, v + delta)` with checked `i64` arithmetic.
    AddConst(i64),
    /// Value scale `(k, v) -> (k, v * factor)` with checked `i64` arithmetic.
    MulConst(i64),
    /// Checked integer division `(k, v) -> (k, v / divisor)` failing on `divisor == 0`.
    CheckedDivConst(i64),
    /// Key remap `(k, v) -> (slope * k + offset, v)` (key-injective iff `slope != 0`).
    KeyAffine {
        /// Key slope.
        slope: i64,
        /// Key offset.
        offset: i64,
    },
    /// Many-to-one key bucket remap `(k, v) -> (k.rem_euclid(modulus), v)` (never injective).
    KeyMod {
        /// Positive modulus (`>= 1`).
        modulus: i64,
    },
    /// Attaches a deterministic tag mix to entry values while preserving keys.
    TagValue(u32),
    /// Impure port-mediated transformation (`StreamEffect::Impure` required).
    ExternalPort {
        /// Logical port identifier.
        port_id: u32,
    },
}

impl StreamMapOp {
    /// Returns `true` iff this map operator provably preserves key uniqueness across
    /// distinct keys (value-only updates or `KeyAffine` with `slope != 0`).
    #[inline]
    #[must_use]
    pub const fn is_provably_key_injective(self) -> bool {
        match self {
            Self::Identity
            | Self::AddConst(_)
            | Self::MulConst(_)
            | Self::CheckedDivConst(_)
            | Self::TagValue(_) => true,
            Self::KeyAffine { slope, .. } => slope != 0,
            Self::KeyMod { .. } | Self::ExternalPort { .. } => false,
        }
    }

    /// Returns `true` iff `(k1, v1) != (k2, v2)` implies `op(k1, v1) != op(k2, v2)`,
    /// guaranteeing no two distinct Z-set entries can collide (for both static
    /// `Distinct` elision and push-pull fusion cancellation safety).
    #[inline]
    #[must_use]
    pub const fn is_pair_injective(self) -> bool {
        match self {
            Self::Identity | Self::AddConst(_) | Self::TagValue(_) => true,
            Self::MulConst(c) => c != 0,
            Self::KeyAffine { slope, .. } => slope != 0,
            Self::CheckedDivConst(_) | Self::KeyMod { .. } | Self::ExternalPort { .. } => false,
        }
    }

    /// Returns `true` iff this map operator executes per-row checked arithmetic or
    /// division that can emit a failure atom even on a `StreamEffect::Pure` stage.
    ///
    /// Note that batch-level Z-set consolidation can also overflow `i64` weights on
    /// any non-pair-injective map (e.g., [`Self::KeyMod`]); use
    /// [`Self::can_fail_stage`] when checking fusion failure-atom preservation.
    #[inline]
    #[must_use]
    pub const fn can_fail(self) -> bool {
        matches!(
            self,
            Self::AddConst(_)
                | Self::MulConst(_)
                | Self::CheckedDivConst(_)
                | Self::KeyAffine { .. }
                | Self::ExternalPort { .. }
        )
    }

    /// Returns `true` iff evaluating a `Map` stage with this operator can emit a
    /// failure atom either per-row ([`Self::can_fail`]) or during batch Z-set
    /// consolidation of colliding keys (`!self.is_pair_injective()`).
    #[inline]
    #[must_use]
    pub const fn can_fail_stage(self) -> bool {
        self.can_fail() || !self.is_pair_injective()
    }
}

/// Typed per-entry predicate for streaming `Where` stages.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StreamPredOp {
    /// Passes every entry unchanged.
    AlwaysTrue,
    /// Retains entries with `val > threshold`.
    ValueGt(i64),
    /// Retains entries with `val < threshold`.
    ValueLt(i64),
    /// Retains entries with `val.rem_euclid(modulus) == rem` (fails on `modulus == 0`).
    ValueModEq {
        /// Divisor modulus.
        modulus: i64,
        /// Target Euclidean remainder.
        rem: i64,
    },
    /// Retains entries with `key >= threshold`.
    KeyGe(i64),
    /// Retains entries with `key < threshold`.
    KeyLt(i64),
}

impl StreamPredOp {
    /// Returns `true` iff this predicate can emit a failure atom (e.g., `ValueModEq`
    /// with `modulus == 0` or `i64::MIN % -1`).
    #[inline]
    #[must_use]
    pub const fn can_fail(self) -> bool {
        matches!(self, Self::ValueModEq { .. })
    }
}

/// Typed associative/monotone terminal fold operator for streaming `Fold` stages.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StreamFoldOp {
    /// Checked weighted sum `Σ (val * weight)`.
    SumWeighted,
    /// Checked total signed multiplicity `Σ weight`.
    CountWeighted,
    /// Minimum value across positive-weight entries (`0` if empty).
    MinValue,
    /// Maximum value across positive-weight entries (`0` if empty).
    MaxValue,
}

impl StreamFoldOp {
    /// Returns `true` iff this fold can emit an overflow failure atom when converting
    /// its exact accumulated sum back to `i64`.
    #[inline]
    #[must_use]
    pub const fn can_fail(self) -> bool {
        matches!(self, Self::SumWeighted | Self::CountWeighted)
    }
}

/// One strictly ordered stage inside a fused [`crate::stream_ir::StreamStageKind::FusedPushPull`] pipeline.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FusedChainStep {
    /// Fused per-entry `Map` transformation.
    Map {
        /// Transformation operator.
        op: StreamMapOp,
        /// Original stage effect (`Pure` or `MayFailPure`; never `Impure`).
        effect: StreamEffect,
    },
    /// Fused per-entry `Where` filter.
    Where {
        /// Filter predicate.
        pred: StreamPredOp,
        /// Original stage effect (`Pure` or `MayFailPure`; never `Impure`).
        effect: StreamEffect,
    },
}

impl FusedChainStep {
    /// Returns the effect annotation carried by this fused step.
    #[inline]
    #[must_use]
    pub const fn effect(self) -> StreamEffect {
        match self {
            Self::Map { effect, .. } | Self::Where { effect, .. } => effect,
        }
    }
}

/// Fused terminal fold operator paired with its original stage effect.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FusedTerminalFold {
    /// Fold reduction operator.
    pub op: StreamFoldOp,
    /// Original `Fold` stage effect (`Pure` or `MayFailPure`; never `Impure`).
    pub effect: StreamEffect,
}
