//! Iterative reference executors for [`FoldPlan`]s.
//!
//! - [`CanonicalTreeReducer`]: generic binary-decomposition tree
//!   (`reduce_tree(x[0..n]) = op(reduce_tree(x[0..p]), reduce_tree(x[p..n]))`,
//!   `p` = largest power of two strictly below `n`) in `O(n)` combines and
//!   `O(log n)` space, combining leftover blocks right to left.
//! - [`CanonicalF64Tree`] / [`NeumaierF64Tree`]: allocation-free `f64` trees
//!   bit-identical to the kernel and runtime reducers, canonicalizing every NaN.
//! - [`execute_plan`] / [`fold_f64`]: policy-directed drivers honoring
//!   [`AccumulatorSide`] and non-identity initial accumulators.

use thiserror::Error;
use zed_num::CanonF64;

use crate::fold_plan::{
    AccumulatorSide, FoldCarrier, FoldPlan, FoldPlanError, FoldPolicy, MonoidOp,
};
use crate::fold_plan_exact::ExactF64Accumulator;
pub use crate::fold_plan_exact::exact_dot_f32;
pub use crate::fold_plan_f32::{CanonicalF32Tree, NeumaierF32Tree, fold_f32, fold_f32_exact};

/// Returns `true` iff canonical-tree / unordered execution reverses leaf order
/// and places `init` on the right (`AccumulatorSide::Right` with a
/// non-commutative combiner).
///
/// Shared by [`execute_plan`], [`fold_f64`], and [`fold_f32`]: commutative
/// combiners (including IEEE `f64`/`f32` `+`, `*`, `min`, `max`) keep forward
/// leaf order so irregular trees stay bit-identical across all executors.
#[must_use]
pub const fn canonical_tree_reverses(plan: &FoldPlan) -> bool {
    matches!(plan.side, AccumulatorSide::Right) && !plan.spec.props.commutative
}

/// Maximum tree height tracked by the fixed-capacity `f64` reducers (`n < 2^64`).
const MAX_HEIGHT: usize = 64;

/// Generic iterative canonical balanced-tree reducer.
#[derive(Clone, Debug)]
pub struct CanonicalTreeReducer<T> {
    blocks: Vec<(u32, T)>,
}

impl<T> Default for CanonicalTreeReducer<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> CanonicalTreeReducer<T> {
    /// Creates an empty reducer.
    #[must_use]
    pub const fn new() -> Self {
        Self { blocks: Vec::new() }
    }

    /// Returns `true` when no element has been pushed.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.blocks.is_empty()
    }

    /// Pushes the next element in sequence order, merging equal-height blocks.
    pub fn push<E>(
        &mut self,
        value: T,
        combine: &mut impl FnMut(T, T) -> Result<T, E>,
    ) -> Result<(), E> {
        let mut height = 0u32;
        let mut cur = value;
        while let Some((_, left)) = self.blocks.pop_if(|(h, _)| *h == height) {
            cur = combine(left, cur)?;
            height = height.saturating_add(1);
        }
        self.blocks.push((height, cur));
        Ok(())
    }

    /// Combines the remaining power-of-two blocks right to left (smallest upward).
    pub fn finish<E>(self, combine: &mut impl FnMut(T, T) -> Result<T, E>) -> Result<Option<T>, E> {
        let mut iter = self.blocks.into_iter().rev().map(|(_, v)| v);
        let Some(mut acc) = iter.next() else {
            return Ok(None);
        };
        for left in iter {
            acc = combine(left, acc)?;
        }
        Ok(Some(acc))
    }

    /// Evaluates the current prefix reduction without consuming the tree,
    /// combining active power-of-two blocks right to left (for canonical prefix scans).
    pub fn current_prefix<E>(
        &self,
        combine: &mut impl FnMut(T, T) -> Result<T, E>,
    ) -> Result<Option<T>, E>
    where
        T: Clone,
    {
        let mut iter = self.blocks.iter().rev().map(|(_, v)| v.clone());
        let Some(mut acc) = iter.next() else {
            return Ok(None);
        };
        for left in iter {
            acc = combine(left, acc)?;
        }
        Ok(Some(acc))
    }
}

/// Reduces `items` on the canonical balanced tree (`None` when empty).
pub fn reduce_canonical_tree<T, E>(
    items: impl IntoIterator<Item = T>,
    mut combine: impl FnMut(T, T) -> Result<T, E>,
) -> Result<Option<T>, E> {
    let mut tree = CanonicalTreeReducer::new();
    for item in items {
        tree.push(item, &mut combine)?;
    }
    tree.finish(&mut combine)
}

/// Reduces `items` strictly left to right (`None` when empty).
pub fn reduce_left_to_right<T, E>(
    items: impl IntoIterator<Item = T>,
    mut combine: impl FnMut(T, T) -> Result<T, E>,
) -> Result<Option<T>, E> {
    let mut iter = items.into_iter();
    let Some(mut acc) = iter.next() else {
        return Ok(None);
    };
    for next in iter {
        acc = combine(acc, next)?;
    }
    Ok(Some(acc))
}

/// Errors produced by the generic [`execute_plan`] driver.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum FoldExecError<E> {
    /// The user combiner failed.
    #[error("fold combiner failed: {0}")]
    Combine(E),
    /// The policy requires the dedicated `f64` executor ([`fold_f64`]).
    #[error("policy {0:?} requires the dedicated f64 executor")]
    RequiresF64Executor(FoldPolicy),
}

/// Executes `plan` over `items` with optional initial accumulator `init`.
///
/// Sequence semantics are `acc' = op(acc, x)` for [`AccumulatorSide::Left`]
/// and `acc' = op(x, acc)` for [`AccumulatorSide::Right`]. Tree and unordered
/// policies reassociate (valid because plans only select them for associative
/// combiners) and apply `init` once at the matching end. Returns `Ok(None)` for
/// empty input without `init` (callers substitute the plan identity).
pub fn execute_plan<T, E>(
    plan: &FoldPlan,
    mut items: Vec<T>,
    init: Option<T>,
    mut combine: impl FnMut(T, T) -> Result<T, E>,
) -> Result<Option<T>, FoldExecError<E>> {
    let right = matches!(plan.side, AccumulatorSide::Right);
    match plan.policy {
        FoldPolicy::CompensatedFloat | FoldPolicy::ExactAccumulator => {
            Err(FoldExecError::RequiresF64Executor(plan.policy))
        }
        FoldPolicy::LeftToRight => {
            let mut acc = init;
            for x in items {
                acc = Some(match acc {
                    None => x,
                    Some(a) if right => combine(x, a).map_err(FoldExecError::Combine)?,
                    Some(a) => combine(a, x).map_err(FoldExecError::Combine)?,
                });
            }
            Ok(acc)
        }
        FoldPolicy::CanonicalTree | FoldPolicy::UnorderedAssociative => {
            let reverse = canonical_tree_reverses(plan);
            if reverse {
                items.reverse();
            }
            let reduced =
                reduce_canonical_tree(items, &mut combine).map_err(FoldExecError::Combine)?;
            match (init, reduced) {
                (None, r) => Ok(r),
                (Some(i), None) => Ok(Some(i)),
                (Some(i), Some(r)) if reverse => {
                    combine(r, i).map(Some).map_err(FoldExecError::Combine)
                }
                (Some(i), Some(r)) => combine(i, r).map(Some).map_err(FoldExecError::Combine),
            }
        }
    }
}

#[inline]
fn canon(value: f64) -> f64 {
    CanonF64::new(value).get()
}

/// Allocation-free canonical balanced-tree `f64` reducer for a fixed combiner.
#[derive(Clone, Copy, Debug)]
pub struct CanonicalF64Tree {
    blocks: [f64; MAX_HEIGHT],
    mask: u64,
    op: fn(f64, f64) -> f64,
}

impl CanonicalF64Tree {
    /// Creates an empty reducer combining with `op` (each result NaN-canonicalized).
    #[must_use]
    pub const fn new(op: fn(f64, f64) -> f64) -> Self {
        Self {
            blocks: [0.0; MAX_HEIGHT],
            mask: 0,
            op,
        }
    }

    /// Returns the number of elements pushed so far.
    #[must_use]
    pub const fn len(&self) -> u64 {
        self.mask
    }

    /// Returns `true` when zero elements have been pushed.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.mask == 0
    }

    /// Pushes the next element in sequence order.
    pub fn push(&mut self, value: f64) {
        let mut cur = canon(value);
        let mut h = 0usize;
        while h < MAX_HEIGHT && (self.mask >> h) & 1 != 0 {
            self.mask &= !(1u64 << h);
            cur = canon((self.op)(self.blocks[h], cur));
            h += 1;
        }
        if h < MAX_HEIGHT {
            self.blocks[h] = cur;
            self.mask |= 1u64 << h;
        }
    }

    /// Combines active blocks right to left (`None` when empty).
    #[must_use]
    pub fn finish(&self) -> Option<f64> {
        let mut rem = self.mask;
        if rem == 0 {
            return None;
        }
        let mut acc = self.blocks[rem.trailing_zeros() as usize];
        rem &= rem - 1;
        while rem != 0 {
            let h = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            acc = canon((self.op)(self.blocks[h], acc));
        }
        Some(acc)
    }

    /// Evaluates the current prefix reduction without consuming the tree (for canonical scans).
    #[must_use]
    pub fn current_prefix(&self) -> Option<f64> {
        self.finish()
    }
}

/// Allocation-free Neumaier compensated summation on the canonical tree.
#[derive(Clone, Copy, Debug)]
pub struct NeumaierF64Tree {
    blocks: [(f64, f64); MAX_HEIGHT],
    mask: u64,
}

impl Default for NeumaierF64Tree {
    fn default() -> Self {
        Self::new()
    }
}

fn neumaier_combine((s1, c1): (f64, f64), (s2, c2): (f64, f64)) -> (f64, f64) {
    let s = s1 + s2;
    let err = if s1.abs() >= s2.abs() {
        (s1 - s) + s2
    } else {
        (s2 - s) + s1
    };
    (s, (c1 + c2) + err)
}

impl NeumaierF64Tree {
    /// Creates an empty compensated reducer.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            blocks: [(0.0, 0.0); MAX_HEIGHT],
            mask: 0,
        }
    }

    /// Returns the number of elements pushed so far.
    #[must_use]
    pub const fn len(&self) -> u64 {
        self.mask
    }

    /// Returns `true` when zero elements have been pushed.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.mask == 0
    }

    /// Pushes one leaf `(value, 0.0)` in sequence order.
    pub fn push(&mut self, value: f64) {
        let mut cur = (value, 0.0f64);
        let mut h = 0usize;
        while h < MAX_HEIGHT && (self.mask >> h) & 1 != 0 {
            self.mask &= !(1u64 << h);
            cur = neumaier_combine(self.blocks[h], cur);
            h += 1;
        }
        if h < MAX_HEIGHT {
            self.blocks[h] = cur;
            self.mask |= 1u64 << h;
        }
    }

    /// Returns the combined unrounded `(sum, compensation)` pair right to left.
    #[must_use]
    pub fn finish_pair(&self) -> Option<(f64, f64)> {
        let mut rem = self.mask;
        if rem == 0 {
            return None;
        }
        let mut acc = self.blocks[rem.trailing_zeros() as usize];
        rem &= rem - 1;
        while rem != 0 {
            let h = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            acc = neumaier_combine(self.blocks[h], acc);
        }
        Some(acc)
    }

    /// Combines blocks right to left and applies the final compensation
    /// (preserving `-0.0` when the error term is zero; `None` when empty).
    #[must_use]
    pub fn finish(&self) -> Option<f64> {
        let (s, c) = self.finish_pair()?;
        Some(canon(if s.is_finite() && c != 0.0 { s + c } else { s }))
    }
}

fn f64_add(a: f64, b: f64) -> f64 {
    a + b
}

fn f64_mul(a: f64, b: f64) -> f64 {
    a * b
}

/// IEEE 754-2019 `minimum`: NaN-propagating with `-0.0 < +0.0`.
fn f64_min(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        f64::NAN
    } else if a < b || (a == b && a.is_sign_negative()) {
        a
    } else {
        b
    }
}

/// IEEE 754-2019 `maximum`: NaN-propagating with `-0.0 < +0.0`.
fn f64_max(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        f64::NAN
    } else if a > b || (a == b && a.is_sign_positive()) {
        a
    } else {
        b
    }
}

fn f64_op(op: MonoidOp) -> Option<fn(f64, f64) -> f64> {
    match op {
        MonoidOp::Add => Some(f64_add),
        MonoidOp::Mul => Some(f64_mul),
        MonoidOp::Min => Some(f64_min),
        MonoidOp::Max => Some(f64_max),
        _ => None,
    }
}

/// Executes an `f64` plan bit-identically to the kernel and runtime reducers.
///
/// Every supported `f64` combiner is commutative, so [`AccumulatorSide`] does
/// not affect the result. Tree, unordered, and compensated policies combine a
/// non-identity `init` once as `op(init, reduced)`; the exact accumulator adds
/// `init` exactly. Empty input yields `init`, else the plan identity (`-0.0` for
/// `+`, `1.0` for `*`), else `Ok(None)` (`#empty`) for `min`/`max`.
pub fn fold_f64(
    plan: &FoldPlan,
    values: &[f64],
    init: Option<f64>,
) -> Result<Option<f64>, FoldPlanError> {
    let spec = plan.spec;
    if spec.carrier != FoldCarrier::F64 {
        return Err(FoldPlanError::CarrierMismatch {
            expected: FoldCarrier::F64,
            found: spec.carrier,
        });
    }
    let op = f64_op(spec.op).ok_or(FoldPlanError::UnsupportedCombiner {
        op: spec.op,
        carrier: spec.carrier,
    })?;
    let reduced = match plan.policy {
        FoldPolicy::LeftToRight => {
            let mut acc = init.map(canon);
            for &x in values {
                acc = Some(acc.map_or_else(|| canon(x), |a| canon(op(a, x))));
            }
            return Ok(acc.or_else(|| empty_identity(spec.op)));
        }
        FoldPolicy::ExactAccumulator | FoldPolicy::CompensatedFloat if spec.op != MonoidOp::Add => {
            return Err(FoldPlanError::PolicyRejected {
                policy: plan.policy,
                op: spec.op,
                carrier: spec.carrier,
                reason: "compensated and exact accumulation apply only to f64 addition",
            });
        }
        FoldPolicy::ExactAccumulator => {
            let mut acc = ExactF64Accumulator::identity();
            for &x in init.iter().chain(values) {
                acc.push(x);
            }
            return Ok(Some(acc.to_f64()));
        }
        FoldPolicy::CompensatedFloat => {
            let mut tree = NeumaierF64Tree::new();
            values.iter().for_each(|&x| tree.push(x));
            return Ok(match (init, tree.finish_pair()) {
                (Some(i), Some(pair)) => {
                    let (s, c) = neumaier_combine((canon(i), 0.0), pair);
                    Some(canon(if s.is_finite() && c != 0.0 { s + c } else { s }))
                }
                (Some(i), None) => Some(canon(i)),
                (None, Some((s, c))) => {
                    Some(canon(if s.is_finite() && c != 0.0 { s + c } else { s }))
                }
                (None, None) => Some(-0.0),
            });
        }
        FoldPolicy::CanonicalTree | FoldPolicy::UnorderedAssociative => {
            let mut tree = CanonicalF64Tree::new(op);
            values.iter().for_each(|&x| tree.push(x));
            tree.finish()
        }
    };
    Ok(match (init, reduced) {
        (Some(i), Some(r)) => Some(canon(op(canon(i), r))),
        (Some(i), None) => Some(canon(i)),
        (None, Some(r)) => Some(r),
        (None, None) => empty_identity(spec.op),
    })
}

fn empty_identity(op: MonoidOp) -> Option<f64> {
    match op {
        MonoidOp::Add => Some(-0.0),
        MonoidOp::Mul => Some(1.0),
        _ => None,
    }
}
