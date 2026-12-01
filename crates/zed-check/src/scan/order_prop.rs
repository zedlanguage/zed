//! Static [`OrderRelation`] preservation for monotonic prefix scans (`R3-02b2`).
//!
//! Proves when consecutive outputs of a prefix scan (`y[0], y[1], ...`) are
//! non-decreasing (`stable_asc`), strictly increasing (`strict_asc`),
//! non-increasing (`stable_desc`), or strictly decreasing (`strict_desc`) using
//! exact integer domain bounds from `zed-types` / `zed-domains`.

use zed_domains::Bound;
use zed_num::Int;
use zed_types::{TypeArena, TypeId, TypeNode};
use zed_zir::{AssociativeCombiner, AtomicCombiner, ScanMonoidOp, ScanScalarCarrier, ScanSemiring};

use crate::order::{OrderKeyId, OrderRelation, SeqOrderFact};

/// Static numeric-bound summary of the step increment or affine coefficients
/// passed into [`derive_scan_output_order`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ScanOrderInputs {
    /// Lower/upper integer bounds on the element increment `g(x)` (if known exact `int`).
    pub rhs_bounds: Option<(Bound, Bound)>,
    /// Lower/upper integer bounds on the initial accumulator seed (if known exact `int`).
    pub seed_bounds: Option<(Bound, Bound)>,
    /// Constant integer multiplier `a` for `AffineLinear(AddMul)` (`a * acc + b(x)`), if constant.
    pub affine_const_a: Option<Int>,
    /// `true` iff the step adds `-g(x)` (`acc - g(x)`), inverting the sign of `rhs_bounds`.
    pub negated_rhs: bool,
    /// `true` iff receiver, seed, or step body can surface failure atoms.
    pub has_atoms: bool,
    /// `true` iff output sequence length is statically guaranteed `<= 1`.
    pub output_trivial: bool,
}

/// Extracts exact integer `(lo, hi)` interval bounds for `ty` if every value of
/// `ty` is an exact `int` (iteratively flattening finite `Union`s of `Int`s).
#[must_use]
pub(crate) fn int_type_bounds(arena: &TypeArena, root: TypeId) -> Option<(Bound, Bound)> {
    let mut stack = vec![root];
    let mut lo: Option<Bound> = None;
    let mut hi: Option<Bound> = None;
    while let Some(ty) = stack.pop() {
        match arena.get(ty) {
            Some(TypeNode::Int(dom)) => {
                let iv = dom.interval();
                let (Some(iv_lo), Some(iv_hi)) = (iv.lo(), iv.hi()) else {
                    return None;
                };
                let (iv_lo, iv_hi) = (iv_lo.clone(), iv_hi.clone());
                lo = Some(match lo {
                    None => iv_lo,
                    Some(prev) => min_lo_bound(prev, iv_lo),
                });
                hi = Some(match hi {
                    None => iv_hi,
                    Some(prev) => max_hi_bound(prev, iv_hi),
                });
            }
            Some(TypeNode::Union(members)) if !members.is_empty() => {
                stack.extend(members.iter().copied());
            }
            _ => return None,
        }
    }
    lo.zip(hi)
}

/// Derives the static output [`SeqOrderFact`] guaranteed by a prefix scan with
/// `combiner` and static bound metadata `inputs`.
///
/// Soundness invariants:
/// - Any failure atom (`inputs.has_atoms`) immediately returns [`SeqOrderFact::Unknown`].
/// - IEEE floating-point carriers (`F64`/`F32`) never claim order relations (NaN safety).
/// - Output sequences statically bounded to length `<= 1` return [`SeqOrderFact::Trivial`].
#[must_use]
pub fn derive_scan_output_order(
    combiner: &AssociativeCombiner,
    inputs: &ScanOrderInputs,
) -> SeqOrderFact {
    if inputs.has_atoms {
        return SeqOrderFact::Unknown;
    }
    if inputs.output_trivial {
        return SeqOrderFact::Trivial;
    }
    let AssociativeCombiner::Single(atom) = combiner else {
        return SeqOrderFact::Unknown;
    };
    let rel = match *atom {
        AtomicCombiner::DirectMonoid { op, carrier } => {
            derive_direct_monoid_order(op, carrier, inputs)
        }
        AtomicCombiner::AffineLinear { semiring, carrier } => {
            derive_affine_order(semiring, carrier, inputs)
        }
        AtomicCombiner::MatrixAffine { .. }
        | AtomicCombiner::FiniteStateMap { .. }
        | AtomicCombiner::SequentialFallback { .. } => None,
    };
    match rel {
        Some(r) => SeqOrderFact::Ordered(r),
        None => SeqOrderFact::Unknown,
    }
}

fn derive_direct_monoid_order(
    op: ScanMonoidOp,
    carrier: ScanScalarCarrier,
    inputs: &ScanOrderInputs,
) -> Option<OrderRelation> {
    if !carrier.is_exact() {
        return None;
    }
    match (op, carrier) {
        (ScanMonoidOp::Add, ScanScalarCarrier::Int) => {
            let (raw_lo, raw_hi) = inputs.rhs_bounds.as_ref()?;
            let (lo, hi) = if inputs.negated_rhs {
                (negate_bound(raw_hi), negate_bound(raw_lo))
            } else {
                (raw_lo.clone(), raw_hi.clone())
            };
            if bound_ge(&lo, 1) {
                Some(OrderRelation::strict_asc(OrderKeyId::identity()))
            } else if bound_ge(&lo, 0) {
                Some(OrderRelation::stable_asc(OrderKeyId::identity()))
            } else if bound_le(&hi, -1) {
                Some(OrderRelation::strict_desc(OrderKeyId::identity()))
            } else if bound_le(&hi, 0) {
                Some(OrderRelation::stable_desc(OrderKeyId::identity()))
            } else {
                None
            }
        }
        (ScanMonoidOp::Mul, ScanScalarCarrier::Int) => {
            let (rhs_lo, _) = inputs.rhs_bounds.as_ref()?;
            let (seed_lo, _) = inputs.seed_bounds.as_ref()?;
            if bound_ge(seed_lo, 1) && bound_ge(rhs_lo, 2) {
                Some(OrderRelation::strict_asc(OrderKeyId::identity()))
            } else if bound_ge(seed_lo, 0) && bound_ge(rhs_lo, 1) {
                Some(OrderRelation::stable_asc(OrderKeyId::identity()))
            } else {
                None
            }
        }
        (
            ScanMonoidOp::Max,
            ScanScalarCarrier::Int | ScanScalarCarrier::Rat | ScanScalarCarrier::Bool,
        ) => Some(OrderRelation::stable_asc(OrderKeyId::identity())),
        (
            ScanMonoidOp::Min,
            ScanScalarCarrier::Int | ScanScalarCarrier::Rat | ScanScalarCarrier::Bool,
        ) => Some(OrderRelation::stable_desc(OrderKeyId::identity())),
        (ScanMonoidOp::Or, ScanScalarCarrier::Bool) => {
            Some(OrderRelation::stable_asc(OrderKeyId::identity()))
        }
        (ScanMonoidOp::And, ScanScalarCarrier::Bool) => {
            Some(OrderRelation::stable_desc(OrderKeyId::identity()))
        }
        _ => None,
    }
}

fn derive_affine_order(
    semiring: ScanSemiring,
    carrier: ScanScalarCarrier,
    inputs: &ScanOrderInputs,
) -> Option<OrderRelation> {
    if semiring != ScanSemiring::AddMul || carrier != ScanScalarCarrier::Int {
        return None;
    }
    let a = inputs.affine_const_a.as_ref()?;
    let (b_lo, _) = inputs.rhs_bounds.as_ref()?;
    let (seed_lo, _) = inputs.seed_bounds.as_ref()?;
    let one = Int::from(1);
    let two = Int::from(2);
    if *a >= one && bound_ge(seed_lo, 0) && bound_ge(b_lo, 0) {
        if bound_ge(b_lo, 1) || (*a >= two && bound_ge(seed_lo, 1)) {
            Some(OrderRelation::strict_asc(OrderKeyId::identity()))
        } else {
            Some(OrderRelation::stable_asc(OrderKeyId::identity()))
        }
    } else {
        None
    }
}

fn bound_ge(b: &Bound, threshold: i64) -> bool {
    matches!(b, Bound::Finite(v) if *v >= Int::from(threshold))
}

fn bound_le(b: &Bound, threshold: i64) -> bool {
    matches!(b, Bound::Finite(v) if *v <= Int::from(threshold))
}

fn negate_bound(b: &Bound) -> Bound {
    match b {
        Bound::NegInf => Bound::PosInf,
        Bound::PosInf => Bound::NegInf,
        Bound::Finite(v) => Bound::Finite(v.neg()),
    }
}

fn min_lo_bound(a: Bound, b: Bound) -> Bound {
    match (a, b) {
        (Bound::NegInf, _) | (_, Bound::NegInf) => Bound::NegInf,
        (Bound::PosInf, x) | (x, Bound::PosInf) => x,
        (Bound::Finite(x), Bound::Finite(y)) => Bound::Finite(if x <= y { x } else { y }),
    }
}

fn max_hi_bound(a: Bound, b: Bound) -> Bound {
    match (a, b) {
        (Bound::PosInf, _) | (_, Bound::PosInf) => Bound::PosInf,
        (Bound::NegInf, x) | (x, Bound::NegInf) => x,
        (Bound::Finite(x), Bound::Finite(y)) => Bound::Finite(if x >= y { x } else { y }),
    }
}
