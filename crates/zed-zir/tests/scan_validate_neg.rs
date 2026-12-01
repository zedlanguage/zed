//! Negative algebraic-soundness validation tests for ZIR [`ScanPlan`]s (`R3-02b2`).

use zed_hash::Digest;
use zed_zir::{
    AssociativeCombiner, AtomicCombiner, MAX_FSM_STATES, MAX_MATRIX_DIM, ScanAlgebraicProof,
    ScanCombineSlot, ScanDirection, ScanError, ScanExecutionStrategy, ScanIdentity, ScanMonoidOp,
    ScanPlan, ScanScalarCarrier, ScanSemiring, canonical_monoid_identity,
    is_exact_associative_monoid, validate_scan_plan,
};

fn proof_for_monoid(op: ScanMonoidOp, carrier: ScanScalarCarrier) -> ScanAlgebraicProof {
    ScanAlgebraicProof {
        associative: is_exact_associative_monoid(op, carrier),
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
        has_identity: !matches!(
            canonical_monoid_identity(op, carrier),
            ScanIdentity::NoIdentity
        ),
        monotone_non_decreasing: false,
        strictly_increasing: false,
    }
}

fn assoc_proof(has_identity: bool) -> ScanAlgebraicProof {
    ScanAlgebraicProof {
        associative: true,
        commutative: false,
        idempotent: false,
        has_identity,
        monotone_non_decreasing: false,
        strictly_increasing: false,
    }
}

#[test]
fn validate_rejects_every_unsound_or_malformed_scan_plan() {
    let mut tampered = ScanPlan::new(
        ScanDirection::Inclusive,
        AssociativeCombiner::Single(AtomicCombiner::DirectMonoid {
            op: ScanMonoidOp::Add,
            carrier: ScanScalarCarrier::Int,
        }),
        ScanExecutionStrategy::BlellochParallel,
        ScanIdentity::IntZero,
        proof_for_monoid(ScanMonoidOp::Add, ScanScalarCarrier::Int),
    );
    tampered.digest = Digest::from_bytes([7; 32]);
    assert!(matches!(
        validate_scan_plan(&tampered),
        Err(ScanError::DigestMismatch { .. })
    ));

    let bad_op = ScanPlan::new(
        ScanDirection::Inclusive,
        AssociativeCombiner::Single(AtomicCombiner::DirectMonoid {
            op: ScanMonoidOp::BitAnd,
            carrier: ScanScalarCarrier::F64,
        }),
        ScanExecutionStrategy::SequentialLeftToRight,
        ScanIdentity::NoIdentity,
        ScanAlgebraicProof::default(),
    );
    assert!(matches!(
        validate_scan_plan(&bad_op),
        Err(ScanError::InvalidCarrierOp { .. })
    ));

    let bad_sr = ScanPlan::new(
        ScanDirection::Inclusive,
        AssociativeCombiner::Single(AtomicCombiner::AffineLinear {
            semiring: ScanSemiring::AddMul,
            carrier: ScanScalarCarrier::F64,
        }),
        ScanExecutionStrategy::BlellochParallel,
        ScanIdentity::AffineIdentity(ScanSemiring::AddMul),
        assoc_proof(true),
    );
    assert!(matches!(
        validate_scan_plan(&bad_sr),
        Err(ScanError::InvalidSemiringCarrier { .. })
    ));

    let bad_mat_sr = ScanPlan::new(
        ScanDirection::Inclusive,
        AssociativeCombiner::Single(AtomicCombiner::MatrixAffine {
            semiring: ScanSemiring::OrAnd,
            carrier: ScanScalarCarrier::Int,
            dim: 2,
        }),
        ScanExecutionStrategy::BlellochParallel,
        ScanIdentity::MatrixIdentity {
            dim: 2,
            semiring: ScanSemiring::OrAnd,
        },
        assoc_proof(true),
    );
    assert!(matches!(
        validate_scan_plan(&bad_mat_sr),
        Err(ScanError::InvalidSemiringCarrier { .. })
    ));

    let float_blelloch = ScanPlan::new(
        ScanDirection::Inclusive,
        AssociativeCombiner::Single(AtomicCombiner::DirectMonoid {
            op: ScanMonoidOp::Add,
            carrier: ScanScalarCarrier::F64,
        }),
        ScanExecutionStrategy::BlellochParallel,
        ScanIdentity::FloatNegZero,
        proof_for_monoid(ScanMonoidOp::Add, ScanScalarCarrier::F64),
    );
    assert_eq!(
        validate_scan_plan(&float_blelloch),
        Err(ScanError::NonAssociativeParallelStrategy)
    );

    let fallback_tree = ScanPlan::new(
        ScanDirection::Inclusive,
        AssociativeCombiner::Single(AtomicCombiner::SequentialFallback {
            carrier: ScanScalarCarrier::Int,
        }),
        ScanExecutionStrategy::CanonicalTreeScan,
        ScanIdentity::NoIdentity,
        ScanAlgebraicProof::default(),
    );
    assert_eq!(
        validate_scan_plan(&fallback_tree),
        Err(ScanError::FallbackRequiresSequentialStrategy)
    );

    let wrong_id = ScanPlan::new(
        ScanDirection::Inclusive,
        AssociativeCombiner::Single(AtomicCombiner::DirectMonoid {
            op: ScanMonoidOp::Add,
            carrier: ScanScalarCarrier::Int,
        }),
        ScanExecutionStrategy::BlellochParallel,
        ScanIdentity::IntOne,
        proof_for_monoid(ScanMonoidOp::Add, ScanScalarCarrier::Int),
    );
    assert!(matches!(
        validate_scan_plan(&wrong_id),
        Err(ScanError::InvalidIdentity { .. })
    ));

    let bad_dim = ScanPlan::new(
        ScanDirection::Inclusive,
        AssociativeCombiner::Single(AtomicCombiner::MatrixAffine {
            semiring: ScanSemiring::AddMul,
            carrier: ScanScalarCarrier::Int,
            dim: MAX_MATRIX_DIM + 1,
        }),
        ScanExecutionStrategy::BlellochParallel,
        ScanIdentity::MatrixIdentity {
            dim: MAX_MATRIX_DIM + 1,
            semiring: ScanSemiring::AddMul,
        },
        assoc_proof(true),
    );
    assert!(matches!(
        validate_scan_plan(&bad_dim),
        Err(ScanError::InvalidMatrixDim { .. })
    ));

    let bad_fsm = ScanPlan::new(
        ScanDirection::Inclusive,
        AssociativeCombiner::Single(AtomicCombiner::FiniteStateMap {
            states: MAX_FSM_STATES + 1,
        }),
        ScanExecutionStrategy::BlellochParallel,
        ScanIdentity::FsmIdentity {
            states: MAX_FSM_STATES + 1,
        },
        assoc_proof(true),
    );
    assert!(matches!(
        validate_scan_plan(&bad_fsm),
        Err(ScanError::InvalidFsmStates { .. })
    ));
}

#[test]
fn validate_rejects_bad_tupled_slots_and_forged_proof_flags() {
    let empty = ScanPlan::new(
        ScanDirection::Inclusive,
        AssociativeCombiner::Tupled(Vec::new()),
        ScanExecutionStrategy::BlellochParallel,
        ScanIdentity::Tuple(Vec::new()),
        assoc_proof(true),
    );
    assert_eq!(
        validate_scan_plan(&empty),
        Err(ScanError::EmptyTupleCombiner)
    );

    let mk_slot = |idx, carrier, id, deps| ScanCombineSlot {
        slot_index: idx,
        carrier,
        combiner: AtomicCombiner::DirectMonoid {
            op: ScanMonoidOp::Add,
            carrier: ScanScalarCarrier::Int,
        },
        identity: id,
        depends_on_slots: deps,
    };

    let bad_idx = ScanPlan::new(
        ScanDirection::Inclusive,
        AssociativeCombiner::Tupled(vec![mk_slot(
            1,
            ScanScalarCarrier::Int,
            ScanIdentity::IntZero,
            vec![],
        )]),
        ScanExecutionStrategy::BlellochParallel,
        ScanIdentity::Tuple(vec![ScanIdentity::IntZero]),
        assoc_proof(true),
    );
    assert!(matches!(
        validate_scan_plan(&bad_idx),
        Err(ScanError::SlotIndexMismatch { .. })
    ));

    let bad_carrier = ScanPlan::new(
        ScanDirection::Inclusive,
        AssociativeCombiner::Tupled(vec![mk_slot(
            0,
            ScanScalarCarrier::Bool,
            ScanIdentity::IntZero,
            vec![],
        )]),
        ScanExecutionStrategy::BlellochParallel,
        ScanIdentity::Tuple(vec![ScanIdentity::IntZero]),
        assoc_proof(true),
    );
    assert!(matches!(
        validate_scan_plan(&bad_carrier),
        Err(ScanError::SlotCarrierMismatch { .. })
    ));

    let bad_slot_id = ScanPlan::new(
        ScanDirection::Inclusive,
        AssociativeCombiner::Tupled(vec![mk_slot(
            0,
            ScanScalarCarrier::Int,
            ScanIdentity::IntOne,
            vec![],
        )]),
        ScanExecutionStrategy::BlellochParallel,
        ScanIdentity::Tuple(vec![ScanIdentity::IntOne]),
        assoc_proof(true),
    );
    assert!(matches!(
        validate_scan_plan(&bad_slot_id),
        Err(ScanError::InvalidIdentity { .. })
    ));

    let bad_dep = ScanPlan::new(
        ScanDirection::Inclusive,
        AssociativeCombiner::Tupled(vec![mk_slot(
            0,
            ScanScalarCarrier::Int,
            ScanIdentity::IntZero,
            vec![4],
        )]),
        ScanExecutionStrategy::BlellochParallel,
        ScanIdentity::Tuple(vec![ScanIdentity::IntZero]),
        assoc_proof(true),
    );
    assert!(matches!(
        validate_scan_plan(&bad_dep),
        Err(ScanError::DependencyOutOfRange { .. })
    ));

    let cyclic = ScanPlan::new(
        ScanDirection::Inclusive,
        AssociativeCombiner::Tupled(vec![
            mk_slot(0, ScanScalarCarrier::Int, ScanIdentity::IntZero, vec![1]),
            mk_slot(1, ScanScalarCarrier::Int, ScanIdentity::IntZero, vec![0]),
        ]),
        ScanExecutionStrategy::BlellochParallel,
        ScanIdentity::Tuple(vec![ScanIdentity::IntZero, ScanIdentity::IntZero]),
        assoc_proof(true),
    );
    assert_eq!(
        validate_scan_plan(&cyclic),
        Err(ScanError::CyclicSlotDependency)
    );

    let forged_cases = [
        ScanPlan::new(
            ScanDirection::Inclusive,
            AssociativeCombiner::Single(AtomicCombiner::DirectMonoid {
                op: ScanMonoidOp::Add,
                carrier: ScanScalarCarrier::F64,
            }),
            ScanExecutionStrategy::CanonicalTreeScan,
            ScanIdentity::FloatNegZero,
            ScanAlgebraicProof {
                associative: true,
                has_identity: true,
                ..ScanAlgebraicProof::default()
            },
        ),
        ScanPlan::new(
            ScanDirection::Inclusive,
            AssociativeCombiner::Single(AtomicCombiner::DirectMonoid {
                op: ScanMonoidOp::Concat,
                carrier: ScanScalarCarrier::Str,
            }),
            ScanExecutionStrategy::BlellochParallel,
            ScanIdentity::EmptyStr,
            ScanAlgebraicProof {
                associative: true,
                commutative: true,
                has_identity: true,
                ..ScanAlgebraicProof::default()
            },
        ),
        ScanPlan::new(
            ScanDirection::Inclusive,
            AssociativeCombiner::Single(AtomicCombiner::DirectMonoid {
                op: ScanMonoidOp::Add,
                carrier: ScanScalarCarrier::Int,
            }),
            ScanExecutionStrategy::BlellochParallel,
            ScanIdentity::IntZero,
            ScanAlgebraicProof {
                associative: true,
                idempotent: true,
                has_identity: true,
                ..ScanAlgebraicProof::default()
            },
        ),
        ScanPlan::new(
            ScanDirection::Inclusive,
            AssociativeCombiner::Single(AtomicCombiner::DirectMonoid {
                op: ScanMonoidOp::Add,
                carrier: ScanScalarCarrier::Int,
            }),
            ScanExecutionStrategy::BlellochParallel,
            ScanIdentity::IntZero,
            ScanAlgebraicProof {
                associative: true,
                has_identity: false,
                ..ScanAlgebraicProof::default()
            },
        ),
        ScanPlan::new(
            ScanDirection::Inclusive,
            AssociativeCombiner::Single(AtomicCombiner::DirectMonoid {
                op: ScanMonoidOp::Add,
                carrier: ScanScalarCarrier::Int,
            }),
            ScanExecutionStrategy::BlellochParallel,
            ScanIdentity::IntZero,
            ScanAlgebraicProof {
                associative: true,
                has_identity: true,
                monotone_non_decreasing: false,
                strictly_increasing: true,
                ..ScanAlgebraicProof::default()
            },
        ),
    ];
    for forged in forged_cases {
        assert!(matches!(
            validate_scan_plan(&forged),
            Err(ScanError::InvalidAlgebraicProof(_))
        ));
    }
}
