//! Bit-identical parallel `f64` tree reductions (`CanonicalTree`, `Compensated`
//! Neumaier tree, and `ExactF64Acc` 34-limb superaccumulator).
//!
//! Every leaf reduction runs completely allocation-free on fixed stack storage
//! and matches `zed-opt`'s `CanonicalF64Tree`, `NeumaierF64Tree`, `fold_f64`,
//! and `zed-rt`'s `CanonicalF64Sum` / `ExactF64Acc` bit-for-bit across all
//! worker counts and heartbeat modes.

#![forbid(unsafe_code)]

use crate::heartbeat::{HeartbeatScheduler, WorkerCtx, canonical_tree_split};
use crate::pam_f64::ExactF64Acc;
use crate::pam_monoid::canon_f64;
use crate::par_fold::MAX_CANON_DEPTH;
use crate::word::CANON_NAN_BITS;

/// Minimum sequential leaf grain size for allocation-free `f64` leaf loops.
const F64_LEAF_GRAIN: usize = 64;

/// Fixed height capacity for leaf bit-mask reducers covering any 64-bit slice.
const LEAF_HEIGHT: usize = MAX_CANON_DEPTH;

/// Built-in IEEE-754 `f64` reduction operators supported on Zed's canonical tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum F64ReduceOp {
    /// IEEE-754 addition with canonical NaN and exact additive identity `-0.0`.
    Add,
    /// IEEE-754 multiplication with canonical NaN and exact identity `1.0`.
    Mul,
    /// IEEE 754-2019 NaN-propagating `minimum` (`-0.0 < +0.0`, no empty identity).
    Min,
    /// IEEE 754-2019 NaN-propagating `maximum` (`-0.0 < +0.0`, no empty identity).
    Max,
}

impl F64ReduceOp {
    /// Returns the exact empty-sequence identity (`Some(-0.0)` for `Add`,
    /// `Some(1.0)` for `Mul`, `None` for `Min`/`Max`).
    #[inline]
    #[must_use]
    pub const fn empty_identity(self) -> Option<f64> {
        match self {
            Self::Add => Some(-0.0),
            Self::Mul => Some(1.0),
            Self::Min | Self::Max => None,
        }
    }

    /// Combines two canonicalized `f64` values and canonicalizes any NaN result.
    #[inline]
    #[must_use]
    pub fn apply(self, a: f64, b: f64) -> f64 {
        match self {
            Self::Add => canon_f64(a + b),
            Self::Mul => canon_f64(a * b),
            Self::Min => f64_min_ieee(a, b),
            Self::Max => f64_max_ieee(a, b),
        }
    }
}

/// IEEE 754-2019 `minimum`: propagates canonical quiet NaN and orders `-0.0 < +0.0`.
#[inline]
#[must_use]
pub fn f64_min_ieee(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        f64::from_bits(CANON_NAN_BITS)
    } else if a < b || (a == b && a.is_sign_negative()) {
        a
    } else {
        b
    }
}

/// IEEE 754-2019 `maximum`: propagates canonical quiet NaN and orders `-0.0 < +0.0`.
#[inline]
#[must_use]
pub fn f64_max_ieee(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        f64::from_bits(CANON_NAN_BITS)
    } else if a > b || (a == b && a.is_sign_positive()) {
        a
    } else {
        b
    }
}

/// Unrounded `(sum, comp)` carrier for Neumaier compensated canonical-tree summation.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct NeumaierPair {
    /// Running primary IEEE-754 sum.
    pub sum: f64,
    /// Accumulated rounding-error compensation term.
    pub comp: f64,
}

impl NeumaierPair {
    /// Constructs a leaf carrier `(value, 0.0)`.
    #[inline]
    #[must_use]
    pub const fn from_f64(value: f64) -> Self {
        Self {
            sum: value,
            comp: 0.0,
        }
    }

    /// Combines two unrounded `(sum, comp)` pairs using Neumaier's compensated rule
    /// (bit-identical to `zed-opt`'s `NeumaierF64Tree`).
    #[inline]
    #[must_use]
    pub fn combine(self, other: Self) -> Self {
        let s = self.sum + other.sum;
        let err = if self.sum.abs() >= other.sum.abs() {
            (self.sum - s) + other.sum
        } else {
            (other.sum - s) + self.sum
        };
        Self {
            sum: s,
            comp: (self.comp + other.comp) + err,
        }
    }

    /// Applies the final compensation term (preserving `-0.0` when `comp == 0.0`)
    /// and canonicalizes any NaN payload to `CANON_NAN_BITS`.
    #[inline]
    #[must_use]
    pub fn finish(self) -> f64 {
        canon_f64(if self.sum.is_finite() && self.comp != 0.0 {
            self.sum + self.comp
        } else {
            self.sum
        })
    }
}

/// Parallel canonical binary-decomposition `f64` reduction over `values`.
///
/// Bit-identical to `CanonicalF64Sum` (for `Add`) and `zed-opt`'s
/// `CanonicalF64Tree` / `fold_f64` across all worker counts and heartbeat modes.
/// Returns `op.empty_identity()` when `values` is empty.
#[must_use]
pub fn par_fold_f64_canonical(
    sched: &HeartbeatScheduler,
    values: &[f64],
    op: F64ReduceOp,
) -> Option<f64> {
    par_fold_f64_canonical_with_init(sched, values, op, None)
}

/// Parallel canonical binary-decomposition `f64` reduction with an optional
/// explicit initial accumulator `init` (matching `zed-opt::fold_f64`).
#[must_use]
pub fn par_fold_f64_canonical_with_init(
    sched: &HeartbeatScheduler,
    values: &[f64],
    op: F64ReduceOp,
    init: Option<f64>,
) -> Option<f64> {
    if values.is_empty() {
        return init.map(canon_f64).or_else(|| op.empty_identity());
    }
    let grain = sched.config().min_grain.max(F64_LEAF_GRAIN);
    let reduced = if values.len() <= grain || sched.worker_count() <= 1 {
        reduce_f64_canonical_leaf(values, op)
    } else {
        sched.scope(|ctx| par_fold_f64_canonical_ctx(ctx, values, op))
    };
    Some(match init {
        Some(i) => op.apply(canon_f64(i), reduced),
        None => reduced,
    })
}

/// Parallel Neumaier compensated `f64` summation on Zed's canonical tree.
///
/// Matches `zed-opt`'s `NeumaierF64Tree` bit-for-bit across all worker counts
/// and heartbeat modes (`-0.0` on empty input).
#[must_use]
pub fn par_fold_f64_compensated(sched: &HeartbeatScheduler, values: &[f64]) -> f64 {
    par_fold_f64_compensated_with_init(sched, values, None)
}

/// Parallel Neumaier compensated `f64` summation with optional initial value `init`
/// (bit-identical to `zed-opt::fold_f64(FoldPolicy::CompensatedFloat)`).
#[must_use]
pub fn par_fold_f64_compensated_with_init(
    sched: &HeartbeatScheduler,
    values: &[f64],
    init: Option<f64>,
) -> f64 {
    if values.is_empty() {
        return init.map_or(-0.0, canon_f64);
    }
    let grain = sched.config().min_grain.max(F64_LEAF_GRAIN);
    let pair = if values.len() <= grain || sched.worker_count() <= 1 {
        reduce_f64_neumaier_leaf(values)
    } else {
        sched.scope(|ctx| par_fold_f64_neumaier_ctx(ctx, values))
    };
    let combined = match init {
        Some(i) => NeumaierPair::from_f64(canon_f64(i)).combine(pair),
        None => pair,
    };
    combined.finish()
}

/// Parallel exact 34-limb superaccumulator `f64` summation returning the
/// nearest-even IEEE-754 `f64` result (`-0.0` on empty input).
///
/// Order-invariant (identical under any input permutation) and bit-identical to
/// [`ExactF64Acc`] across all worker counts and heartbeat modes.
#[must_use]
pub fn par_fold_f64_exact(sched: &HeartbeatScheduler, values: &[f64]) -> f64 {
    par_fold_f64_exact_acc(sched, values).to_f64()
}

/// Parallel exact 34-limb superaccumulator `f64` reduction returning the raw
/// [`ExactF64Acc`] for further associative merging without intermediate rounding.
#[must_use]
pub fn par_fold_f64_exact_acc(sched: &HeartbeatScheduler, values: &[f64]) -> ExactF64Acc {
    if values.is_empty() {
        return ExactF64Acc::identity();
    }
    let grain = sched.config().min_grain.max(F64_LEAF_GRAIN);
    if values.len() <= grain || sched.worker_count() <= 1 {
        let mut acc = ExactF64Acc::identity();
        for &v in values {
            acc = acc.combine(&ExactF64Acc::from_f64(v));
        }
        return acc;
    }
    sched.scope(|ctx| par_fold_f64_exact_ctx(ctx, values))
}

#[derive(Clone, Copy)]
enum F64Frame<'a, R: Copy> {
    RightPending(&'a [f64]),
    LeftReady(R),
}

/// Zero-allocation canonical leaf reduction (`slice.len() >= 1`).
fn reduce_f64_canonical_leaf(slice: &[f64], op: F64ReduceOp) -> f64 {
    let mut blocks = [0.0f64; LEAF_HEIGHT];
    let mut mask = 0u64;
    for &raw in slice {
        let mut cur = canon_f64(raw);
        let mut h = 0usize;
        while (mask >> h) & 1 != 0 {
            mask &= !(1u64 << h);
            cur = op.apply(blocks[h], cur);
            h += 1;
        }
        blocks[h] = cur;
        mask |= 1u64 << h;
    }
    let low = mask.trailing_zeros() as usize;
    mask &= mask - 1;
    let mut acc = blocks[low];
    while mask != 0 {
        let h = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        acc = op.apply(blocks[h], acc);
    }
    acc
}

/// Zero-allocation Neumaier leaf reduction (`slice.len() >= 1`).
fn reduce_f64_neumaier_leaf(slice: &[f64]) -> NeumaierPair {
    let mut blocks = [NeumaierPair::from_f64(0.0); LEAF_HEIGHT];
    let mut mask = 0u64;
    for &raw in slice {
        let mut cur = NeumaierPair::from_f64(raw);
        let mut h = 0usize;
        while (mask >> h) & 1 != 0 {
            mask &= !(1u64 << h);
            cur = blocks[h].combine(cur);
            h += 1;
        }
        blocks[h] = cur;
        mask |= 1u64 << h;
    }
    let low = mask.trailing_zeros() as usize;
    mask &= mask - 1;
    let mut acc = blocks[low];
    while mask != 0 {
        let h = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        acc = blocks[h].combine(acc);
    }
    acc
}

pub(crate) fn par_fold_f64_canonical_ctx(
    ctx: &WorkerCtx<'_>,
    slice: &[f64],
    op: F64ReduceOp,
) -> f64 {
    let grain = ctx.min_grain().max(F64_LEAF_GRAIN);
    let mut frames: [Option<F64Frame<'_, f64>>; MAX_CANON_DEPTH] = [None; MAX_CANON_DEPTH];
    let mut sp = 0usize;
    let mut cur_slice = slice;
    loop {
        let mut cur_val = loop {
            if cur_slice.len() <= grain {
                break reduce_f64_canonical_leaf(cur_slice, op);
            }
            let p = canonical_tree_split(cur_slice.len());
            let (left, right) = cur_slice.split_at(p);
            if ctx.should_promote_coarse(right.len()) {
                let (lo, ro) = ctx.join_forced_promote(
                    |c| par_fold_f64_canonical_ctx(c, left, op),
                    |c| par_fold_f64_canonical_ctx(c, right, op),
                );
                break op.apply(lo, ro);
            }
            ctx.record_inline_join();
            frames[sp] = Some(F64Frame::RightPending(right));
            sp += 1;
            cur_slice = left;
        };
        loop {
            if sp == 0 {
                return cur_val;
            }
            sp -= 1;
            if let Some(frame) = frames[sp].take() {
                match frame {
                    F64Frame::LeftReady(left_val) => {
                        cur_val = op.apply(left_val, cur_val);
                    }
                    F64Frame::RightPending(right_slice) => {
                        frames[sp] = Some(F64Frame::LeftReady(cur_val));
                        sp += 1;
                        cur_slice = right_slice;
                        break;
                    }
                }
            }
        }
    }
}

pub(crate) fn par_fold_f64_neumaier_ctx(ctx: &WorkerCtx<'_>, slice: &[f64]) -> NeumaierPair {
    let grain = ctx.min_grain().max(F64_LEAF_GRAIN);
    let mut frames: [Option<F64Frame<'_, NeumaierPair>>; MAX_CANON_DEPTH] = [None; MAX_CANON_DEPTH];
    let mut sp = 0usize;
    let mut cur_slice = slice;
    loop {
        let mut cur_val = loop {
            if cur_slice.len() <= grain {
                break reduce_f64_neumaier_leaf(cur_slice);
            }
            let p = canonical_tree_split(cur_slice.len());
            let (left, right) = cur_slice.split_at(p);
            if ctx.should_promote_coarse(right.len()) {
                let (lo, ro) = ctx.join_forced_promote(
                    |c| par_fold_f64_neumaier_ctx(c, left),
                    |c| par_fold_f64_neumaier_ctx(c, right),
                );
                break lo.combine(ro);
            }
            ctx.record_inline_join();
            frames[sp] = Some(F64Frame::RightPending(right));
            sp += 1;
            cur_slice = left;
        };
        loop {
            if sp == 0 {
                return cur_val;
            }
            sp -= 1;
            if let Some(frame) = frames[sp].take() {
                match frame {
                    F64Frame::LeftReady(left_val) => {
                        cur_val = left_val.combine(cur_val);
                    }
                    F64Frame::RightPending(right_slice) => {
                        frames[sp] = Some(F64Frame::LeftReady(cur_val));
                        sp += 1;
                        cur_slice = right_slice;
                        break;
                    }
                }
            }
        }
    }
}

pub(crate) fn par_fold_f64_exact_ctx(ctx: &WorkerCtx<'_>, slice: &[f64]) -> ExactF64Acc {
    let grain = ctx.min_grain().max(F64_LEAF_GRAIN);
    let mut pending: [Option<&[f64]>; MAX_CANON_DEPTH] = [None; MAX_CANON_DEPTH];
    let mut sp = 0usize;
    let mut acc = ExactF64Acc::identity();
    let mut cur = slice;
    loop {
        while cur.len() > grain {
            let p = canonical_tree_split(cur.len());
            let (left, right) = cur.split_at(p);
            if ctx.should_promote_coarse(right.len()) {
                let (la, ra) = ctx.join_forced_promote(
                    |c| par_fold_f64_exact_ctx(c, left),
                    |c| par_fold_f64_exact_ctx(c, right),
                );
                acc = acc.combine(&la.combine(&ra));
                cur = &[];
                break;
            }
            ctx.record_inline_join();
            pending[sp] = Some(right);
            sp += 1;
            cur = left;
        }
        for &v in cur {
            acc = acc.combine(&ExactF64Acc::from_f64(v));
        }
        if sp == 0 {
            return acc;
        }
        sp -= 1;
        cur = pending[sp].take().unwrap_or(&[]);
    }
}
