//! Algebraic soundness validation and error types for canonical ZIR [`ScanPlan`]s.

use thiserror::Error;
use zed_hash::Digest;

use crate::error::ZirError;
use crate::scan::{
    AssociativeCombiner, AtomicCombiner, ScanCombineSlot, ScanExecutionStrategy, ScanIdentity,
    ScanMonoidOp, ScanPlan, ScanScalarCarrier, ScanSemiring,
};

/// Maximum state-space cardinality supported by `ScanFSM` transition-table scans.
pub const MAX_FSM_STATES: u32 = 64;

/// Maximum coupled-recurrence vector dimension supported by `MatrixAffine` scans.
pub const MAX_MATRIX_DIM: u8 = 8;

/// Validation or lowering error for a ZIR prefix scan plan.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ScanError {
    /// Stored framed BLAKE3 digest does not match recomputed plan content.
    #[error("scan plan digest mismatch: stored {stored}, computed {computed}")]
    DigestMismatch {
        /// Digest stored on the plan.
        stored: Digest,
        /// Recomputed canonical digest.
        computed: Digest,
    },
    /// Monoid operator is not defined over the declared scalar carrier.
    #[error("invalid scan monoid operator {op:?} for carrier {carrier:?}")]
    InvalidCarrierOp {
        /// Binary operator.
        op: ScanMonoidOp,
        /// Scalar carrier.
        carrier: ScanScalarCarrier,
    },
    /// Semiring is not exact-associative over the declared scalar carrier.
    #[error("invalid exact semiring {semiring:?} for carrier {carrier:?}")]
    InvalidSemiringCarrier {
        /// Declared semiring.
        semiring: ScanSemiring,
        /// Declared scalar carrier.
        carrier: ScanScalarCarrier,
    },
    /// `BlellochParallel` requires an exact bit-for-bit associative combiner.
    #[error("BlellochParallel strategy requires an exact associative combiner")]
    NonAssociativeParallelStrategy,
    /// `CanonicalTreeScan` cannot execute an opaque sequential fallback without a binary combiner.
    #[error("CanonicalTreeScan strategy cannot execute an opaque SequentialFallback combiner")]
    FallbackRequiresSequentialStrategy,
    /// Tupled slot declared a carrier that disagrees with its atomic combiner's carrier.
    #[error("tupled slot {slot} carrier {declared:?} disagrees with combiner carrier {expected:?}")]
    SlotCarrierMismatch {
        /// Slot index.
        slot: u32,
        /// Carrier declared on [`ScanCombineSlot::carrier`].
        declared: ScanScalarCarrier,
        /// Carrier required by [`ScanCombineSlot::combiner`].
        expected: ScanScalarCarrier,
    },
    /// Proof flags disagree with combiner algebraic laws.
    #[error("proof flags violate combiner algebraic laws: {0}")]
    InvalidAlgebraicProof(&'static str),
    /// Declared identity element does not match the combiner's algebraic identity.
    #[error("scan identity {found:?} does not match expected {expected:?}")]
    InvalidIdentity {
        /// Expected canonical identity.
        expected: Box<ScanIdentity>,
        /// Found identity.
        found: Box<ScanIdentity>,
    },
    /// Tupled combiner must contain at least one accumulator slot.
    #[error("tupled scan combiner must contain at least one slot")]
    EmptyTupleCombiner,
    /// Slot index does not match its positional index in `Tupled(slots)`.
    #[error("tupled slot {pos} declared mismatched slot_index {found}")]
    SlotIndexMismatch {
        /// Expected positional index.
        pos: usize,
        /// Declared `slot_index`.
        found: u32,
    },
    /// Slot dependency references an out-of-range slot index.
    #[error("tupled slot {slot} depends on out-of-range slot {dep} (arity {arity})")]
    DependencyOutOfRange {
        /// Dependent slot index.
        slot: u32,
        /// Referenced slot index.
        dep: u32,
        /// Total slot count.
        arity: usize,
    },
    /// Tupled slot dependency graph contains a cycle (must lift coupled cycles to `MatrixAffine`).
    #[error(
        "tupled scan combiner has cyclic slot dependencies; lift coupled cycle to MatrixAffine"
    )]
    CyclicSlotDependency,
    /// Matrix affine dimension out of `1..=MAX_MATRIX_DIM`.
    #[error("matrix affine dimension {dim} outside 1..={MAX_MATRIX_DIM}")]
    InvalidMatrixDim {
        /// Declared dimension.
        dim: u8,
    },
    /// Finite-state accumulator state count out of `1..=MAX_FSM_STATES`.
    #[error("finite-state scan cardinality {states} outside 1..={MAX_FSM_STATES}")]
    InvalidFsmStates {
        /// Declared state count.
        states: u32,
    },
    /// Generated ZIR module failed structural validation.
    #[error("lowered scan ZIR module failed validation: {0}")]
    LoweringModuleInvalid(#[from] ZirError),
}

/// Returns `true` iff `(op, carrier)` is a well-typed scan monoid pair.
#[must_use]
pub const fn is_valid_monoid_pair(op: ScanMonoidOp, carrier: ScanScalarCarrier) -> bool {
    use ScanMonoidOp::{Add, And, BitAnd, BitOr, BitXor, Concat, Max, Min, Mul, Or, Xor};
    use ScanScalarCarrier::{Array, Bool, Bytes, F32, F64, Int, Rat, Str};
    matches!(
        (op, carrier),
        (Add | Mul | Min | Max, Int | Rat | F64 | F32)
            | (BitAnd | BitOr | BitXor, Int)
            | (And | Or | Xor | Min | Max, Bool)
            | (Concat, Str | Bytes | Array)
    )
}

/// Returns `true` iff `(op, carrier)` is bit-for-bit associative across every
/// binary tree association (permitting exact Blelloch parallel prefix scan).
#[must_use]
pub const fn is_exact_associative_monoid(op: ScanMonoidOp, carrier: ScanScalarCarrier) -> bool {
    use ScanMonoidOp::{Add, And, BitAnd, BitOr, BitXor, Concat, Max, Min, Mul, Or, Xor};
    use ScanScalarCarrier::{Array, Bool, Bytes, F32, F64, Int, Rat, Str};
    matches!(
        (op, carrier),
        (Add | Mul, Int | Rat)
            | (Min | Max, Int | Rat | Bool | F64 | F32)
            | (BitAnd | BitOr | BitXor, Int)
            | (And | Or | Xor, Bool)
            | (Concat, Str | Bytes | Array)
    )
}

/// Returns `true` iff `semiring` is exact and distributive over `carrier`.
#[must_use]
pub const fn is_valid_semiring_carrier(semiring: ScanSemiring, carrier: ScanScalarCarrier) -> bool {
    use ScanScalarCarrier::{Bool, Int, Rat};
    use ScanSemiring::{AddMul, MaxAdd, MaxMin, MinAdd, OrAnd};
    matches!(
        (semiring, carrier),
        (AddMul | MaxAdd | MinAdd, Int | Rat) | (MaxMin, Int | Rat | Bool) | (OrAnd, Bool)
    )
}

/// Returns the canonical explicit identity element for `(op, carrier)`.
#[must_use]
pub const fn canonical_monoid_identity(
    op: ScanMonoidOp,
    carrier: ScanScalarCarrier,
) -> ScanIdentity {
    use ScanMonoidOp::{Add, And, BitAnd, BitOr, BitXor, Concat, Max, Min, Mul, Or, Xor};
    use ScanScalarCarrier::{Array, Bool, Bytes, F32, F64, Int, Rat, Str};
    match (op, carrier) {
        (Add | BitOr | BitXor, Int) => ScanIdentity::IntZero,
        (Mul, Int) => ScanIdentity::IntOne,
        (BitAnd, Int) => ScanIdentity::IntMinusOne,
        (Add, Rat) => ScanIdentity::RatZero,
        (Mul, Rat) => ScanIdentity::RatOne,
        (Add, F64 | F32) => ScanIdentity::FloatNegZero,
        (Mul, F64 | F32) => ScanIdentity::FloatOne,
        (Min, F64 | F32) => ScanIdentity::FloatPosInf,
        (Max, F64 | F32) => ScanIdentity::FloatNegInf,
        (And | Min, Bool) => ScanIdentity::BoolTrue,
        (Or | Xor | Max, Bool) => ScanIdentity::BoolFalse,
        (Concat, Str) => ScanIdentity::EmptyStr,
        (Concat, Bytes) => ScanIdentity::EmptyBytes,
        (Concat, Array) => ScanIdentity::EmptyArray,
        _ => ScanIdentity::NoIdentity,
    }
}

/// Independently validates every algebraic, structural, dependency, identity,
/// proof-flag, and BLAKE3 digest invariant of `plan`.
pub fn validate_scan_plan(plan: &ScanPlan) -> Result<(), ScanError> {
    let computed = plan.compute_digest();
    if computed != plan.digest {
        return Err(ScanError::DigestMismatch {
            stored: plan.digest,
            computed,
        });
    }

    let props = match &plan.combiner {
        AssociativeCombiner::Single(atom) => validate_atomic(*atom)?,
        AssociativeCombiner::Tupled(slots) => validate_tupled_slots(slots)?,
    };

    if plan.identity != props.expected_id {
        return Err(ScanError::InvalidIdentity {
            expected: Box::new(props.expected_id),
            found: Box::new(plan.identity.clone()),
        });
    }

    if plan.strategy == ScanExecutionStrategy::BlellochParallel && !props.exact_assoc {
        return Err(ScanError::NonAssociativeParallelStrategy);
    }
    if plan.strategy == ScanExecutionStrategy::CanonicalTreeScan && props.has_fallback {
        return Err(ScanError::FallbackRequiresSequentialStrategy);
    }

    validate_proof_flags(plan, &props)?;
    Ok(())
}

struct ValidatedCombinerProps {
    exact_assoc: bool,
    commutative: bool,
    idempotent: bool,
    has_fallback: bool,
    expected_id: ScanIdentity,
}

fn validate_atomic(atom: AtomicCombiner) -> Result<ValidatedCombinerProps, ScanError> {
    match atom {
        AtomicCombiner::DirectMonoid { op, carrier } => {
            if !is_valid_monoid_pair(op, carrier) {
                return Err(ScanError::InvalidCarrierOp { op, carrier });
            }
            Ok(ValidatedCombinerProps {
                exact_assoc: is_exact_associative_monoid(op, carrier),
                commutative: !matches!(op, ScanMonoidOp::Concat),
                idempotent: matches!(
                    op,
                    ScanMonoidOp::Min
                        | ScanMonoidOp::Max
                        | ScanMonoidOp::And
                        | ScanMonoidOp::Or
                        | ScanMonoidOp::BitAnd
                        | ScanMonoidOp::BitOr
                ),
                has_fallback: false,
                expected_id: canonical_monoid_identity(op, carrier),
            })
        }
        AtomicCombiner::AffineLinear { semiring, carrier } => {
            if !is_valid_semiring_carrier(semiring, carrier) {
                return Err(ScanError::InvalidSemiringCarrier { semiring, carrier });
            }
            Ok(ValidatedCombinerProps {
                exact_assoc: true,
                commutative: false,
                idempotent: false,
                has_fallback: false,
                expected_id: ScanIdentity::AffineIdentity(semiring),
            })
        }
        AtomicCombiner::MatrixAffine {
            semiring,
            carrier,
            dim,
        } => {
            if !is_valid_semiring_carrier(semiring, carrier) {
                return Err(ScanError::InvalidSemiringCarrier { semiring, carrier });
            }
            if dim == 0 || dim > MAX_MATRIX_DIM {
                return Err(ScanError::InvalidMatrixDim { dim });
            }
            Ok(ValidatedCombinerProps {
                exact_assoc: true,
                commutative: false,
                idempotent: false,
                has_fallback: false,
                expected_id: ScanIdentity::MatrixIdentity { dim, semiring },
            })
        }
        AtomicCombiner::FiniteStateMap { states } => {
            if states == 0 || states > MAX_FSM_STATES {
                return Err(ScanError::InvalidFsmStates { states });
            }
            Ok(ValidatedCombinerProps {
                exact_assoc: true,
                commutative: false,
                idempotent: false,
                has_fallback: false,
                expected_id: ScanIdentity::FsmIdentity { states },
            })
        }
        AtomicCombiner::SequentialFallback { .. } => Ok(ValidatedCombinerProps {
            exact_assoc: false,
            commutative: false,
            idempotent: false,
            has_fallback: true,
            expected_id: ScanIdentity::NoIdentity,
        }),
    }
}

fn atomic_declared_carrier(atom: AtomicCombiner) -> Option<ScanScalarCarrier> {
    match atom {
        AtomicCombiner::DirectMonoid { carrier, .. }
        | AtomicCombiner::AffineLinear { carrier, .. }
        | AtomicCombiner::MatrixAffine { carrier, .. }
        | AtomicCombiner::SequentialFallback { carrier } => Some(carrier),
        AtomicCombiner::FiniteStateMap { .. } => None,
    }
}

fn validate_tupled_slots(slots: &[ScanCombineSlot]) -> Result<ValidatedCombinerProps, ScanError> {
    if slots.is_empty() {
        return Err(ScanError::EmptyTupleCombiner);
    }
    let n = slots.len();
    let mut all_exact_assoc = true;
    let mut all_commutative = true;
    let mut all_idempotent = true;
    let mut any_fallback = false;
    let mut ids = Vec::with_capacity(n);
    let mut in_deg = vec![0usize; n];
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];

    for (pos, slot) in slots.iter().enumerate() {
        if slot.slot_index as usize != pos {
            return Err(ScanError::SlotIndexMismatch {
                pos,
                found: slot.slot_index,
            });
        }
        if let Some(expected) = atomic_declared_carrier(slot.combiner)
            && slot.carrier != expected
        {
            return Err(ScanError::SlotCarrierMismatch {
                slot: slot.slot_index,
                declared: slot.carrier,
                expected,
            });
        }
        let slot_props = validate_atomic(slot.combiner)?;
        if slot.identity != slot_props.expected_id {
            return Err(ScanError::InvalidIdentity {
                expected: Box::new(slot_props.expected_id),
                found: Box::new(slot.identity.clone()),
            });
        }
        all_exact_assoc &= slot_props.exact_assoc;
        all_commutative &= slot_props.commutative;
        all_idempotent &= slot_props.idempotent;
        any_fallback |= slot_props.has_fallback;
        ids.push(slot.identity.clone());

        for &dep in &slot.depends_on_slots {
            let dep_idx = dep as usize;
            if dep_idx >= n {
                return Err(ScanError::DependencyOutOfRange {
                    slot: slot.slot_index,
                    dep,
                    arity: n,
                });
            }
            adj[dep_idx].push(pos);
            in_deg[pos] += 1;
        }
    }

    verify_dag_acyclic(&adj, &mut in_deg)?;
    Ok(ValidatedCombinerProps {
        exact_assoc: all_exact_assoc,
        commutative: all_commutative,
        idempotent: all_idempotent,
        has_fallback: any_fallback,
        expected_id: ScanIdentity::Tuple(ids),
    })
}

fn verify_dag_acyclic(adj: &[Vec<usize>], in_deg: &mut [usize]) -> Result<(), ScanError> {
    let mut queue: Vec<usize> = in_deg
        .iter()
        .enumerate()
        .filter_map(|(idx, &d)| (d == 0).then_some(idx))
        .collect();
    let mut visited = 0usize;
    while let Some(u) = queue.pop() {
        visited += 1;
        for &v in &adj[u] {
            in_deg[v] -= 1;
            if in_deg[v] == 0 {
                queue.push(v);
            }
        }
    }
    if visited != in_deg.len() {
        return Err(ScanError::CyclicSlotDependency);
    }
    Ok(())
}

fn validate_proof_flags(plan: &ScanPlan, props: &ValidatedCombinerProps) -> Result<(), ScanError> {
    if plan.proof.associative && !props.exact_assoc {
        return Err(ScanError::InvalidAlgebraicProof(
            "cannot assert associativity for non-associative combiner",
        ));
    }
    if plan.proof.commutative && !props.commutative {
        return Err(ScanError::InvalidAlgebraicProof(
            "cannot assert commutativity for non-commutative combiner",
        ));
    }
    if plan.proof.idempotent && !props.idempotent {
        return Err(ScanError::InvalidAlgebraicProof(
            "cannot assert idempotence for non-idempotent combiner",
        ));
    }
    let has_id = !identity_contains_missing(&plan.identity);
    if plan.proof.has_identity != has_id {
        return Err(ScanError::InvalidAlgebraicProof(
            "proof.has_identity disagrees with plan.identity",
        ));
    }
    if plan.proof.strictly_increasing && !plan.proof.monotone_non_decreasing {
        return Err(ScanError::InvalidAlgebraicProof(
            "strictly_increasing requires monotone_non_decreasing",
        ));
    }
    Ok(())
}

fn identity_contains_missing(root: &ScanIdentity) -> bool {
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        match id {
            ScanIdentity::NoIdentity => return true,
            ScanIdentity::Tuple(elems) => stack.extend(elems.iter()),
            _ => {}
        }
    }
    false
}
