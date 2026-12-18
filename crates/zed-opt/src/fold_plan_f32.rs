//! Dedicated `f32` canonical balanced-tree, Neumaier compensated, exact-superaccumulator,
//! and sequential fold executors.
//!
//! Shares [`super::fold_plan_exec::canonical_tree_reverses`] with
//! `execute_plan` and `fold_f64` so all three executors agree bit-for-bit on
//! every combiner, carrier, initial accumulator, and [`super::fold_plan::AccumulatorSide`].

use zed_num::CanonF32;

use crate::fold_plan::{FoldCarrier, FoldPlan, FoldPlanError, FoldPolicy, MonoidOp};
use crate::fold_plan_exact::ExactF64Accumulator;

/// Maximum tree height tracked by [`CanonicalF32Tree`] and [`NeumaierF32Tree`] (`n < 2^64`).
const MAX_HEIGHT: usize = 64;

#[inline]
fn canon_f32(value: f32) -> f32 {
    CanonF32::new(value).get()
}

/// Allocation-free canonical balanced-tree `f32` reducer for a fixed combiner.
#[derive(Clone, Copy, Debug)]
pub struct CanonicalF32Tree {
    blocks: [f32; MAX_HEIGHT],
    mask: u64,
    op: fn(f32, f32) -> f32,
}

impl CanonicalF32Tree {
    /// Creates an empty reducer combining with `op` (each result NaN-canonicalized).
    #[must_use]
    pub const fn new(op: fn(f32, f32) -> f32) -> Self {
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
    pub fn push(&mut self, value: f32) {
        let mut cur = canon_f32(value);
        let mut h = 0usize;
        while h < MAX_HEIGHT && (self.mask >> h) & 1 != 0 {
            self.mask &= !(1u64 << h);
            cur = canon_f32((self.op)(self.blocks[h], cur));
            h += 1;
        }
        if h < MAX_HEIGHT {
            self.blocks[h] = cur;
            self.mask |= 1u64 << h;
        }
    }

    /// Combines active blocks right to left (`None` when empty).
    #[must_use]
    pub fn finish(&self) -> Option<f32> {
        let mut rem = self.mask;
        if rem == 0 {
            return None;
        }
        let mut acc = self.blocks[rem.trailing_zeros() as usize];
        rem &= rem - 1;
        while rem != 0 {
            let h = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            acc = canon_f32((self.op)(self.blocks[h], acc));
        }
        Some(acc)
    }

    /// Evaluates the current prefix reduction without consuming the tree (for canonical scans).
    #[must_use]
    pub fn current_prefix(&self) -> Option<f32> {
        self.finish()
    }
}

/// Allocation-free Neumaier compensated summation on the canonical `f32` tree.
#[derive(Clone, Copy, Debug)]
pub struct NeumaierF32Tree {
    blocks: [(f32, f32); MAX_HEIGHT],
    mask: u64,
}

impl Default for NeumaierF32Tree {
    fn default() -> Self {
        Self::new()
    }
}

fn neumaier_f32_combine((s1, c1): (f32, f32), (s2, c2): (f32, f32)) -> (f32, f32) {
    let s = s1 + s2;
    let err = if s1.abs() >= s2.abs() {
        (s1 - s) + s2
    } else {
        (s2 - s) + s1
    };
    (s, (c1 + c2) + err)
}

impl NeumaierF32Tree {
    /// Creates an empty compensated `f32` reducer.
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

    /// Pushes one leaf `(value, 0.0f32)` in sequence order.
    pub fn push(&mut self, value: f32) {
        let mut cur = (value, 0.0f32);
        let mut h = 0usize;
        while h < MAX_HEIGHT && (self.mask >> h) & 1 != 0 {
            self.mask &= !(1u64 << h);
            cur = neumaier_f32_combine(self.blocks[h], cur);
            h += 1;
        }
        if h < MAX_HEIGHT {
            self.blocks[h] = cur;
            self.mask |= 1u64 << h;
        }
    }

    /// Combines blocks right to left and applies final compensation (`None` when empty).
    #[must_use]
    pub fn finish(&self) -> Option<f32> {
        let mut rem = self.mask;
        if rem == 0 {
            return None;
        }
        let mut acc = self.blocks[rem.trailing_zeros() as usize];
        rem &= rem - 1;
        while rem != 0 {
            let h = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            acc = neumaier_f32_combine(self.blocks[h], acc);
        }
        let (s, c) = acc;
        Some(canon_f32(if s.is_finite() && c != 0.0 { s + c } else { s }))
    }
}

/// Sums `values` (with optional `init`) in the exact 34-limb superaccumulator
/// and rounds once directly to nearest-even `f32` (zero double rounding).
#[must_use]
pub fn fold_f32_exact(values: &[f32], init: Option<f32>) -> f32 {
    let mut acc = ExactF64Accumulator::identity();
    for &x in init.iter().chain(values) {
        acc.push_f32(x);
    }
    acc.to_f32()
}

fn f32_add(a: f32, b: f32) -> f32 {
    a + b
}

fn f32_mul(a: f32, b: f32) -> f32 {
    a * b
}

/// IEEE 754-2019 `minimum`: NaN-propagating with `-0.0 < +0.0`.
fn f32_min(a: f32, b: f32) -> f32 {
    if a.is_nan() || b.is_nan() {
        f32::NAN
    } else if a < b || (a == b && a.is_sign_negative()) {
        a
    } else {
        b
    }
}

/// IEEE 754-2019 `maximum`: NaN-propagating with `-0.0 < +0.0`.
fn f32_max(a: f32, b: f32) -> f32 {
    if a.is_nan() || b.is_nan() {
        f32::NAN
    } else if a > b || (a == b && a.is_sign_positive()) {
        a
    } else {
        b
    }
}

fn f32_op(op: MonoidOp) -> Option<fn(f32, f32) -> f32> {
    match op {
        MonoidOp::Add => Some(f32_add),
        MonoidOp::Mul => Some(f32_mul),
        MonoidOp::Min => Some(f32_min),
        MonoidOp::Max => Some(f32_max),
        _ => None,
    }
}

fn empty_f32_identity(op: MonoidOp) -> Option<f32> {
    match op {
        MonoidOp::Add => Some(-0.0),
        MonoidOp::Mul => Some(1.0),
        _ => None,
    }
}

/// Executes an `f32` plan bit-identically to [`super::fold_plan_exec::execute_plan`]
/// and the canonical balanced-tree contract.
///
/// Every supported `f32` combiner is commutative, so [`super::fold_plan::AccumulatorSide`]
/// never reverses leaf order (`canonical_tree_reverses(plan) == false`), and
/// `init` combines once as `op(init, reduced)`. Empty input yields `init`, else
/// the plan identity (`-0.0f32` for `+`, `1.0f32` for `*`), else `Ok(None)`
/// (`#empty`) for `min`/`max`.
pub fn fold_f32(
    plan: &FoldPlan,
    values: &[f32],
    init: Option<f32>,
) -> Result<Option<f32>, FoldPlanError> {
    let spec = plan.spec;
    if spec.carrier != FoldCarrier::F32 {
        return Err(FoldPlanError::CarrierMismatch {
            expected: FoldCarrier::F32,
            found: spec.carrier,
        });
    }
    let op = f32_op(spec.op).ok_or(FoldPlanError::UnsupportedCombiner {
        op: spec.op,
        carrier: spec.carrier,
    })?;
    let reduced = match plan.policy {
        FoldPolicy::LeftToRight => {
            let mut acc = init.map(canon_f32);
            for &x in values {
                acc = Some(acc.map_or_else(|| canon_f32(x), |a| canon_f32(op(a, x))));
            }
            return Ok(acc.or_else(|| empty_f32_identity(spec.op)));
        }
        FoldPolicy::ExactAccumulator | FoldPolicy::CompensatedFloat => {
            return Err(FoldPlanError::PolicyRejected {
                policy: plan.policy,
                op: spec.op,
                carrier: spec.carrier,
                reason: "compensated and exact accumulation apply only to f64 addition",
            });
        }
        FoldPolicy::CanonicalTree | FoldPolicy::UnorderedAssociative => {
            let mut tree = CanonicalF32Tree::new(op);
            values.iter().for_each(|&x| tree.push(x));
            tree.finish()
        }
    };
    Ok(match (init, reduced) {
        (Some(i), Some(r)) => Some(canon_f32(op(canon_f32(i), r))),
        (Some(i), None) => Some(canon_f32(i)),
        (None, Some(r)) => Some(r),
        (None, None) => empty_f32_identity(spec.op),
    })
}

#[cfg(test)]
#[path = "fold_plan_exact_f32_tests.rs"]
mod exact_f32_tests;
