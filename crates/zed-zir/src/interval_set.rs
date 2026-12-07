//! Canonical static interval-set ZIR test descriptors, compact binary encoding,
//! and 5-tier adaptive lowering strategy classification (`design/05-04 §5c`).
//!
//! Static interval-set tests (`x is int[r1, r2, ...]`, multi-range `match`
//! predicates, and PE-folded `x in s`) lower into `PrimOp::RangeContains` with
//! an unboxed compile-time `ConstVal::Bytes` descriptor (`EdgeFact::typed(ZirType::Unit)`),
//! preserving `O(1)` α-invariant hashing, lossless binary/text codecs, and
//! zero-allocation post-PE tree-shaking without mutating `PrimOp`/`NodeKind`.

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::builder::ModuleBuilder;
use crate::error::ZirError;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

/// 8-byte domain-separated magic prefix identifying a static `TestIntervalSet`
/// descriptor stored inside `ConstVal::Bytes`.
pub const INTERVAL_SET_SPEC_MAGIC: &[u8; 8] = b"ZEDIS\x01\x00\x00";
/// 8-byte marker passed as the `Unit`-typed 0th input of `PrimOp::SetMake`
/// when constructing a canonical runtime `IntervalSet`.
pub const INTERVAL_SET_MAKE_MAGIC: &[u8; 8] = b"ZEDIS_MK";

/// Maximum total span (`hi - lo + 1`) eligible for a 64-bit bitmask.
pub const ZIR_BITMASK64_MAX_SPAN: u128 = 64;

/// Maximum disjoint interval count eligible for inline linear unsigned checks.
pub const ZIR_LINEAR_MAX_INTERVALS: usize = 4;

/// Maximum bounded span (`hi - lo + 1`) eligible for a `.rodata` compact bitset.
pub const ZIR_RODATA_BITSET_MAX_SPAN: u128 = 4096;

/// Minimum prefix interval count required to split a dense low prefix from a sparse tail.
pub const ZIR_DENSE_PREFIX_MIN_INTERVALS: usize = 3;

/// Minimum gap (`tail_lo - prefix_hi`) required to trigger a dense-prefix split.
pub const ZIR_DENSE_PREFIX_MIN_GAP: u128 = 64;

/// Closed 64-bit signed integer interval `[lo, hi]` with `lo <= hi`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ZirInterval {
    /// Inclusive lower bound.
    pub lo: i64,
    /// Inclusive upper bound.
    pub hi: i64,
}

impl ZirInterval {
    /// Creates a closed interval `[lo, hi]`, returning `None` when `lo > hi`.
    #[must_use]
    pub const fn new(lo: i64, hi: i64) -> Option<Self> {
        if lo <= hi {
            Some(Self { lo, hi })
        } else {
            None
        }
    }

    /// Creates a singleton interval `[v, v]`.
    #[must_use]
    pub const fn singleton(v: i64) -> Self {
        Self { lo: v, hi: v }
    }

    /// Creates a closed interval from half-open `[lo, hi)` without underflow.
    #[must_use]
    pub const fn from_half_open(lo: i64, hi: i64) -> Option<Self> {
        if hi == i64::MIN || lo >= hi {
            None
        } else {
            Some(Self { lo, hi: hi - 1 })
        }
    }

    /// Returns `true` when `x` lies inside `[lo, hi]`.
    #[inline]
    #[must_use]
    pub const fn contains(self, x: i64) -> bool {
        x >= self.lo && x <= self.hi
    }

    /// Returns `true` when `self` covers the entire `i64` range.
    #[inline]
    #[must_use]
    pub const fn is_universal(self) -> bool {
        self.lo == i64::MIN && self.hi == i64::MAX
    }

    /// Returns `true` when sorted intervals `self` and `next` overlap or touch.
    #[inline]
    #[must_use]
    pub const fn touches_or_overlaps(self, next: Self) -> bool {
        self.hi == i64::MAX || self.hi.saturating_add(1) >= next.lo
    }

    /// Exact integer width `hi - lo + 1` in `u128`.
    #[inline]
    #[must_use]
    pub const fn width_u128(self) -> u128 {
        (self.hi as i128 - self.lo as i128 + 1) as u128
    }
}

/// Canonical static interval-set membership test descriptor.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TestIntervalSetSpec {
    /// Strictly sorted, disjoint, non-adjacent closed intervals (`hi_i + 1 < lo_{i+1}`).
    pub intervals: Vec<ZirInterval>,
    /// `true` for negated membership tests (`x is not T` / `x not in s`).
    pub negated: bool,
    /// `true` under `@cryptosafe` or `#secret` scrutinees, forbidding `.rodata`
    /// bitset loads, `br_table`, and secret-dependent branches (`design/05-04 §5c.2`).
    pub constant_time: bool,
}

/// Adaptive 5-tier static codegen strategy selected for a [`TestIntervalSetSpec`]
/// (`design/05-04 §5c.2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IntervalLoweringPlan {
    /// Tier 1: empty or universal set -> compile-time constant boolean.
    Trivial(bool),
    /// Tier 2: total span `<= 64` -> single-word 64-bit bitmask test.
    Bitmask64 {
        /// Inclusive base subtracted from `x` before unsigned range check.
        base: i64,
        /// Exact 64-bit membership mask (`bit i` = `base + i` in set).
        mask: u64,
        /// Whether final result is negated.
        negated: bool,
    },
    /// Tier 3: `K <= 4` disjoint intervals -> inline unsigned subtraction checks.
    Linear {
        /// Disjoint closed intervals (`1..=4`).
        intervals: Vec<ZirInterval>,
        /// Whether final result is negated.
        negated: bool,
    },
    /// Tier 4a: bounded span `<= 4096` -> zero-relocation `.rodata` compact bitset.
    RodataBitset {
        /// Inclusive base subtracted from `x`.
        base: i64,
        /// Exact integer span `hi - base + 1` (`<= 4096`).
        span: usize,
        /// Packed little-endian bitset bytes (`(span + 7) / 8` bytes).
        bytes: Vec<u8>,
        /// Whether final result is negated.
        negated: bool,
    },
    /// Tier 4b: dense low prefix (`<= 4096` span) split from sparse high tail.
    DensePrefixSplit {
        /// Strategy for `x <= split_hi` (always un-negated).
        prefix: Box<Self>,
        /// Inclusive upper bound of the dense low prefix.
        split_hi: i64,
        /// Strategy for `x > split_hi` (always un-negated).
        tail: Box<Self>,
        /// Whether final result is negated.
        negated: bool,
    },
    /// Tier 5: sparse `K > 4` disjoint intervals -> iterative balanced `O(log K)` search.
    BinarySearch {
        /// Sorted disjoint closed intervals (`K > 4`).
        intervals: Vec<ZirInterval>,
        /// Whether final result is negated.
        negated: bool,
    },
}

impl TestIntervalSetSpec {
    /// Constructs a canonical normalized descriptor from arbitrary closed intervals.
    #[must_use]
    pub fn new(intervals: Vec<ZirInterval>, negated: bool) -> Self {
        let mut clean: Vec<ZirInterval> =
            intervals.into_iter().filter(|iv| iv.lo <= iv.hi).collect();
        normalize_zir_intervals(&mut clean);
        Self {
            intervals: clean,
            negated,
            constant_time: false,
        }
    }

    /// Returns a copy with `negated` set to `negated`.
    #[must_use]
    pub fn with_negated(mut self, negated: bool) -> Self {
        self.negated = negated;
        self
    }

    /// Returns a copy with `constant_time` set to `constant_time`.
    #[must_use]
    pub const fn with_constant_time(mut self, constant_time: bool) -> Self {
        self.constant_time = constant_time;
        self
    }

    /// Returns `true` when `x` belongs to the un-negated interval union.
    #[inline]
    #[must_use]
    pub fn contains_raw(&self, x: i64) -> bool {
        if self.intervals.len() <= ZIR_LINEAR_MAX_INTERVALS {
            return self.intervals.iter().any(|iv| iv.contains(x));
        }
        let idx = self.intervals.partition_point(|iv| iv.hi < x);
        self.intervals.get(idx).is_some_and(|iv| iv.contains(x))
    }

    /// Evaluates this test on an `i64` integer (applying `self.negated`).
    #[inline]
    #[must_use]
    pub fn eval_i64(&self, x: i64) -> bool {
        self.contains_raw(x) ^ self.negated
    }

    /// Evaluates this test on a non-`i64` runtime value (`false` for `is T`, `true` for `is not T`).
    #[inline]
    #[must_use]
    pub const fn eval_non_int(&self) -> bool {
        self.negated
    }

    /// Exact total integer count across all disjoint intervals.
    #[must_use]
    pub fn total_len(&self) -> u128 {
        self.intervals
            .iter()
            .fold(0u128, |acc, iv| acc.saturating_add(iv.width_u128()))
    }

    /// Encodes this canonical descriptor into a deterministic `ConstVal::Bytes` payload.
    #[must_use]
    pub fn encode(&self) -> Vec<u8> {
        let count = u32::try_from(self.intervals.len()).unwrap_or(u32::MAX);
        let mut out = Vec::with_capacity(16 + self.intervals.len().saturating_mul(16));
        out.extend_from_slice(INTERVAL_SET_SPEC_MAGIC);
        let flags = u8::from(self.negated) | (u8::from(self.constant_time) << 1);
        out.push(flags);
        out.extend_from_slice(&[0u8; 3]);
        out.extend_from_slice(&count.to_le_bytes());
        for iv in &self.intervals {
            out.extend_from_slice(&iv.lo.to_le_bytes());
            out.extend_from_slice(&iv.hi.to_le_bytes());
        }
        out
    }

    /// Decodes and validates a canonical descriptor from a `ConstVal::Bytes` payload.
    #[must_use]
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 16 || &bytes[..8] != INTERVAL_SET_SPEC_MAGIC {
            return None;
        }
        let flags = bytes[8];
        if flags > 3 || bytes[9..12] != [0, 0, 0] {
            return None;
        }
        let count = u32::from_le_bytes([bytes[12], bytes[13], bytes[14], bytes[15]]) as usize;
        let expected_len = 16usize.checked_add(count.checked_mul(16)?)?;
        if bytes.len() != expected_len {
            return None;
        }
        let mut intervals: Vec<ZirInterval> = Vec::with_capacity(count);
        for i in 0..count {
            let off = 16 + i * 16;
            let lo = i64::from_le_bytes(bytes[off..off + 8].try_into().ok()?);
            let hi = i64::from_le_bytes(bytes[off + 8..off + 16].try_into().ok()?);
            if lo > hi {
                return None;
            }
            if let Some(prev) = intervals.last().copied()
                && prev.touches_or_overlaps(ZirInterval { lo, hi })
            {
                return None;
            }
            intervals.push(ZirInterval { lo, hi });
        }
        Some(Self {
            intervals,
            negated: (flags & 1) != 0,
            constant_time: (flags & 2) != 0,
        })
    }

    /// Selects the optimal 5-tier adaptive static codegen strategy (`design/05-04 §5c.2`).
    #[must_use]
    pub fn classify_strategy(&self) -> IntervalLoweringPlan {
        classify_slice(&self.intervals, self.negated, true)
    }
}

fn classify_slice(
    ivs: &[ZirInterval],
    negated: bool,
    allow_prefix_split: bool,
) -> IntervalLoweringPlan {
    if ivs.is_empty() {
        return IntervalLoweringPlan::Trivial(negated);
    }
    if ivs.len() == 1 && ivs[0].is_universal() {
        return IntervalLoweringPlan::Trivial(!negated);
    }
    let base = ivs[0].lo;
    let last_hi = ivs[ivs.len() - 1].hi;
    let total_span = (last_hi as i128 - base as i128 + 1) as u128;

    if total_span <= ZIR_BITMASK64_MAX_SPAN {
        let mut mask = 0u64;
        for &iv in ivs {
            let start = (iv.lo as i128 - base as i128) as u32;
            let end = (iv.hi as i128 - base as i128) as u32;
            for bit in start..=end {
                mask |= 1u64 << bit;
            }
        }
        return IntervalLoweringPlan::Bitmask64 {
            base,
            mask,
            negated,
        };
    }

    if ivs.len() <= ZIR_LINEAR_MAX_INTERVALS {
        return IntervalLoweringPlan::Linear {
            intervals: ivs.to_vec(),
            negated,
        };
    }

    if total_span <= ZIR_RODATA_BITSET_MAX_SPAN {
        return build_rodata_bitset(ivs, base, total_span as usize, negated);
    }

    if allow_prefix_split && let Some(split_idx) = find_dense_prefix_split(ivs) {
        let prefix_ivs = &ivs[..split_idx];
        let tail_ivs = &ivs[split_idx..];
        let split_hi = prefix_ivs[prefix_ivs.len() - 1].hi;
        let prefix_span = (split_hi as i128 - prefix_ivs[0].lo as i128 + 1) as usize;
        let prefix = if prefix_span as u128 <= ZIR_BITMASK64_MAX_SPAN {
            classify_slice(prefix_ivs, false, false)
        } else {
            build_rodata_bitset(prefix_ivs, prefix_ivs[0].lo, prefix_span, false)
        };
        let tail = classify_slice(tail_ivs, false, false);
        return IntervalLoweringPlan::DensePrefixSplit {
            prefix: Box::new(prefix),
            split_hi,
            tail: Box::new(tail),
            negated,
        };
    }

    IntervalLoweringPlan::BinarySearch {
        intervals: ivs.to_vec(),
        negated,
    }
}

fn build_rodata_bitset(
    ivs: &[ZirInterval],
    base: i64,
    span: usize,
    negated: bool,
) -> IntervalLoweringPlan {
    let mut bytes = vec![0u8; span.div_ceil(8)];
    for &iv in ivs {
        let start = (iv.lo as i128 - base as i128) as usize;
        let end = (iv.hi as i128 - base as i128) as usize;
        for bit in start..=end {
            bytes[bit >> 3] |= 1u8 << (bit & 7);
        }
    }
    IntervalLoweringPlan::RodataBitset {
        base,
        span,
        bytes,
        negated,
    }
}

fn find_dense_prefix_split(ivs: &[ZirInterval]) -> Option<usize> {
    let base = ivs[0].lo;
    let mut best = None;
    for p in ZIR_DENSE_PREFIX_MIN_INTERVALS..ivs.len() {
        let pref_hi = ivs[p - 1].hi;
        let pref_span = (pref_hi as i128 - base as i128 + 1) as u128;
        if pref_span > ZIR_RODATA_BITSET_MAX_SPAN {
            break;
        }
        let gap = (ivs[p].lo as i128 - pref_hi as i128) as u128;
        if gap > ZIR_DENSE_PREFIX_MIN_GAP {
            best = Some(p);
        }
    }
    best
}

pub use crate::interval_set_ops::{
    normalize_zir_intervals, zir_intervals_diff, zir_intervals_intersect, zir_intervals_union,
};

/// Returns `true` when `bytes` is a valid static `TestIntervalSet` payload.
#[inline]
#[must_use]
pub fn is_interval_set_spec_bytes(bytes: &[u8]) -> bool {
    bytes.len() >= 16
        && &bytes[..8] == INTERVAL_SET_SPEC_MAGIC
        && TestIntervalSetSpec::decode(bytes).is_some()
}

/// Returns `true` when `bytes` is the [`INTERVAL_SET_MAKE_MAGIC`] constructor marker.
#[inline]
#[must_use]
pub fn is_interval_set_make_marker(bytes: &[u8]) -> bool {
    bytes == INTERVAL_SET_MAKE_MAGIC
}

/// Returns `true` when `vid` is a `ConstVal::Bytes(INTERVAL_SET_MAKE_MAGIC)` marker.
#[must_use]
pub fn is_interval_set_make_value(module: &ZirModule, vid: ValueId) -> bool {
    let Some(vdef) = module.values.get(vid) else {
        return false;
    };
    let ValueOrigin::NodeOutput { node, index: 0 } = vdef.origin else {
        return false;
    };
    let Some(NodeKind::Const(cid)) = module.nodes.get(node).map(|n| n.kind) else {
        return false;
    };
    matches!(module.const_val(cid), Some(ConstVal::Bytes(b)) if is_interval_set_make_marker(b))
}

/// Decodes a static [`TestIntervalSetSpec`] if `vid` is defined by a
/// `NodeKind::Const(ConstVal::Bytes(b))` carrying a valid descriptor.
#[must_use]
pub fn decode_test_interval_set_value(
    module: &ZirModule,
    vid: ValueId,
) -> Option<TestIntervalSetSpec> {
    let vdef = module.values.get(vid)?;
    let ValueOrigin::NodeOutput { node, index: 0 } = vdef.origin else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.get(node)?.kind else {
        return None;
    };
    let ConstVal::Bytes(bytes) = module.const_val(cid)? else {
        return None;
    };
    TestIntervalSetSpec::decode(bytes)
}

/// Emits a zero-allocation static `TestIntervalSet` test node into `builder`
/// (`PrimOp::RangeContains(spec_const, scrut) -> Bool`).
pub fn emit_test_interval_set(
    builder: &mut ModuleBuilder,
    region: RegionId,
    scrut: ValueId,
    spec: &TestIntervalSetSpec,
    span: Span,
) -> Result<(NodeId, ValueId), ZirError> {
    let (_, spec_val) = builder.emit_const(
        region,
        ConstVal::Bytes(spec.encode()),
        EdgeFact::typed(ZirType::Unit),
        span,
    )?;
    builder.emit_prim(
        region,
        PrimOp::RangeContains,
        &[spec_val, scrut],
        EdgeFact::typed(ZirType::Bool),
        span,
    )
}
