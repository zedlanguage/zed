//! Positive validation, RVSDG lowering, and α-hash determinism tests for ZIR
//! prefix scans across every combiner kind and direction (`R3-02b2`).

use std::error::Error;

use zed_intern::Interner;
use zed_zir::{
    AssociativeCombiner, AtomicCombiner, BlellochPhase, ScanAlgebraicProof, ScanCombineSlot,
    ScanDirection, ScanExecutionStrategy, ScanIdentity, ScanMonoidOp, ScanPlan, ScanScalarCarrier,
    ScanSemiring, canonical_monoid_identity, is_exact_associative_monoid, is_valid_monoid_pair,
    is_valid_semiring_carrier, lower_scan_plan_to_zir, validate_module, validate_scan_plan,
};

type TestResult = Result<(), Box<dyn Error>>;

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
fn validate_and_lower_all_direct_monoids_and_float_canonical_tree() -> TestResult {
    let cases = [
        (
            ScanMonoidOp::Add,
            ScanScalarCarrier::Int,
            ScanExecutionStrategy::BlellochParallel,
        ),
        (
            ScanMonoidOp::Mul,
            ScanScalarCarrier::Int,
            ScanExecutionStrategy::BlellochParallel,
        ),
        (
            ScanMonoidOp::Min,
            ScanScalarCarrier::Int,
            ScanExecutionStrategy::BlellochParallel,
        ),
        (
            ScanMonoidOp::Max,
            ScanScalarCarrier::Int,
            ScanExecutionStrategy::BlellochParallel,
        ),
        (
            ScanMonoidOp::BitAnd,
            ScanScalarCarrier::Int,
            ScanExecutionStrategy::BlellochParallel,
        ),
        (
            ScanMonoidOp::BitOr,
            ScanScalarCarrier::Int,
            ScanExecutionStrategy::BlellochParallel,
        ),
        (
            ScanMonoidOp::BitXor,
            ScanScalarCarrier::Int,
            ScanExecutionStrategy::BlellochParallel,
        ),
        (
            ScanMonoidOp::Add,
            ScanScalarCarrier::Rat,
            ScanExecutionStrategy::BlellochParallel,
        ),
        (
            ScanMonoidOp::Mul,
            ScanScalarCarrier::Rat,
            ScanExecutionStrategy::BlellochParallel,
        ),
        (
            ScanMonoidOp::And,
            ScanScalarCarrier::Bool,
            ScanExecutionStrategy::BlellochParallel,
        ),
        (
            ScanMonoidOp::Or,
            ScanScalarCarrier::Bool,
            ScanExecutionStrategy::BlellochParallel,
        ),
        (
            ScanMonoidOp::Xor,
            ScanScalarCarrier::Bool,
            ScanExecutionStrategy::BlellochParallel,
        ),
        (
            ScanMonoidOp::Min,
            ScanScalarCarrier::Bool,
            ScanExecutionStrategy::BlellochParallel,
        ),
        (
            ScanMonoidOp::Max,
            ScanScalarCarrier::Bool,
            ScanExecutionStrategy::BlellochParallel,
        ),
        (
            ScanMonoidOp::Add,
            ScanScalarCarrier::F64,
            ScanExecutionStrategy::CanonicalTreeScan,
        ),
        (
            ScanMonoidOp::Mul,
            ScanScalarCarrier::F32,
            ScanExecutionStrategy::CanonicalTreeScan,
        ),
        (
            ScanMonoidOp::Min,
            ScanScalarCarrier::F64,
            ScanExecutionStrategy::BlellochParallel,
        ),
        (
            ScanMonoidOp::Max,
            ScanScalarCarrier::F32,
            ScanExecutionStrategy::BlellochParallel,
        ),
        (
            ScanMonoidOp::Concat,
            ScanScalarCarrier::Str,
            ScanExecutionStrategy::BlellochParallel,
        ),
        (
            ScanMonoidOp::Concat,
            ScanScalarCarrier::Bytes,
            ScanExecutionStrategy::BlellochParallel,
        ),
        (
            ScanMonoidOp::Concat,
            ScanScalarCarrier::Array,
            ScanExecutionStrategy::BlellochParallel,
        ),
    ];
    let mut interner = Interner::new();
    for (op, carrier, strat) in cases {
        assert!(is_valid_monoid_pair(op, carrier));
        assert_eq!(
            carrier.is_exact(),
            !matches!(carrier, ScanScalarCarrier::F64 | ScanScalarCarrier::F32)
        );
        for dir in [ScanDirection::Inclusive, ScanDirection::Exclusive] {
            let plan = ScanPlan::new(
                dir,
                AssociativeCombiner::Single(AtomicCombiner::DirectMonoid { op, carrier }),
                strat,
                canonical_monoid_identity(op, carrier),
                proof_for_monoid(op, carrier),
            );
            assert!(plan.verify_digest());
            assert_eq!(plan.accumulator_arity(), 1);
            assert!(plan.is_parallelizable());
            validate_scan_plan(&plan)?;
            let lowered = lower_scan_plan_to_zir(&plan, &mut interner)?;
            validate_module(&lowered.module)?;
            assert!(lowered.verify_digest(&interner));
            let lowered2 = lower_scan_plan_to_zir(&plan, &mut interner)?;
            assert_eq!(lowered.digest, lowered2.digest);
            if strat == ScanExecutionStrategy::CanonicalTreeScan {
                assert_eq!(
                    lowered.phases,
                    vec![
                        BlellochPhase::Lift,
                        BlellochPhase::TreeReduce,
                        BlellochPhase::Project,
                    ]
                );
            } else {
                assert_eq!(
                    lowered.phases,
                    vec![
                        BlellochPhase::Lift,
                        BlellochPhase::Upsweep,
                        BlellochPhase::Downsweep,
                        BlellochPhase::Project,
                    ]
                );
            }
        }
    }
    Ok(())
}

#[test]
fn validate_and_lower_affine_matrix_fsm_fallback_and_tupled() -> TestResult {
    let mut interner = Interner::new();
    let semirings = [
        (ScanSemiring::AddMul, ScanScalarCarrier::Int),
        (ScanSemiring::AddMul, ScanScalarCarrier::Rat),
        (ScanSemiring::MaxAdd, ScanScalarCarrier::Int),
        (ScanSemiring::MinAdd, ScanScalarCarrier::Int),
        (ScanSemiring::MaxMin, ScanScalarCarrier::Int),
        (ScanSemiring::OrAnd, ScanScalarCarrier::Bool),
    ];
    for (semiring, carrier) in semirings {
        assert!(is_valid_semiring_carrier(semiring, carrier));
        let plan = ScanPlan::new(
            ScanDirection::Inclusive,
            AssociativeCombiner::Single(AtomicCombiner::AffineLinear { semiring, carrier }),
            ScanExecutionStrategy::BlellochParallel,
            ScanIdentity::AffineIdentity(semiring),
            assoc_proof(true),
        );
        let lowered = lower_scan_plan_to_zir(&plan, &mut interner)?;
        validate_module(&lowered.module)?;
        assert!(lowered.verify_digest(&interner));
    }

    let mat_plan = ScanPlan::new(
        ScanDirection::Exclusive,
        AssociativeCombiner::Single(AtomicCombiner::MatrixAffine {
            semiring: ScanSemiring::AddMul,
            carrier: ScanScalarCarrier::Int,
            dim: 2,
        }),
        ScanExecutionStrategy::BlellochParallel,
        ScanIdentity::MatrixIdentity {
            dim: 2,
            semiring: ScanSemiring::AddMul,
        },
        assoc_proof(true),
    );
    let mat_ir = lower_scan_plan_to_zir(&mat_plan, &mut interner)?;
    validate_module(&mat_ir.module)?;
    assert!(mat_ir.verify_digest(&interner));

    let fsm_plan = ScanPlan::new(
        ScanDirection::Inclusive,
        AssociativeCombiner::Single(AtomicCombiner::FiniteStateMap { states: 4 }),
        ScanExecutionStrategy::BlellochParallel,
        ScanIdentity::FsmIdentity { states: 4 },
        assoc_proof(true),
    );
    let fsm_ir = lower_scan_plan_to_zir(&fsm_plan, &mut interner)?;
    validate_module(&fsm_ir.module)?;
    assert!(fsm_ir.verify_digest(&interner));

    let seq_plan = ScanPlan::new(
        ScanDirection::Inclusive,
        AssociativeCombiner::Single(AtomicCombiner::SequentialFallback {
            carrier: ScanScalarCarrier::Int,
        }),
        ScanExecutionStrategy::SequentialLeftToRight,
        ScanIdentity::NoIdentity,
        ScanAlgebraicProof::default(),
    );
    assert!(!seq_plan.is_parallelizable());
    let seq_ir = lower_scan_plan_to_zir(&seq_plan, &mut interner)?;
    validate_module(&seq_ir.module)?;
    assert_eq!(seq_ir.phases, vec![BlellochPhase::SequentialStep]);

    let slots = vec![
        ScanCombineSlot {
            slot_index: 0,
            carrier: ScanScalarCarrier::Int,
            combiner: AtomicCombiner::DirectMonoid {
                op: ScanMonoidOp::Add,
                carrier: ScanScalarCarrier::Int,
            },
            identity: ScanIdentity::IntZero,
            depends_on_slots: Vec::new(),
        },
        ScanCombineSlot {
            slot_index: 1,
            carrier: ScanScalarCarrier::Int,
            combiner: AtomicCombiner::AffineLinear {
                semiring: ScanSemiring::MaxAdd,
                carrier: ScanScalarCarrier::Int,
            },
            identity: ScanIdentity::AffineIdentity(ScanSemiring::MaxAdd),
            depends_on_slots: vec![0],
        },
    ];
    let tup_plan = ScanPlan::new(
        ScanDirection::Inclusive,
        AssociativeCombiner::Tupled(slots),
        ScanExecutionStrategy::BlellochParallel,
        ScanIdentity::Tuple(vec![
            ScanIdentity::IntZero,
            ScanIdentity::AffineIdentity(ScanSemiring::MaxAdd),
        ]),
        assoc_proof(true),
    );
    assert_eq!(tup_plan.accumulator_arity(), 2);
    let tup_ir = lower_scan_plan_to_zir(&tup_plan, &mut interner)?;
    validate_module(&tup_ir.module)?;
    assert!(tup_ir.verify_digest(&interner));

    // IEEE 754-2019 float min/max exact identities (+inf / -inf) on F64 & F32.
    for (op, carrier, expected_id) in [
        (
            ScanMonoidOp::Min,
            ScanScalarCarrier::F64,
            ScanIdentity::FloatPosInf,
        ),
        (
            ScanMonoidOp::Max,
            ScanScalarCarrier::F64,
            ScanIdentity::FloatNegInf,
        ),
        (
            ScanMonoidOp::Min,
            ScanScalarCarrier::F32,
            ScanIdentity::FloatPosInf,
        ),
        (
            ScanMonoidOp::Max,
            ScanScalarCarrier::F32,
            ScanIdentity::FloatNegInf,
        ),
    ] {
        assert_eq!(canonical_monoid_identity(op, carrier), expected_id);
        let fp = ScanPlan::new(
            ScanDirection::Inclusive,
            AssociativeCombiner::Single(AtomicCombiner::DirectMonoid { op, carrier }),
            ScanExecutionStrategy::BlellochParallel,
            expected_id,
            ScanAlgebraicProof {
                associative: true,
                commutative: true,
                idempotent: true,
                has_identity: true,
                monotone_non_decreasing: false,
                strictly_increasing: false,
            },
        );
        let ir = lower_scan_plan_to_zir(&fp, &mut interner)?;
        validate_module(&ir.module)?;
        assert!(ir.verify_digest(&interner));
    }

    // Tamper checks on ScanLoweredIr::verify_digest (plan fields & kernel FuncIds).
    let mut bad_plan = tup_ir.clone();
    bad_plan.plan.direction = ScanDirection::Exclusive;
    assert!(!bad_plan.verify_digest(&interner));
    let mut bad_fn = tup_ir.clone();
    std::mem::swap(&mut bad_fn.lift_fn, &mut bad_fn.combine_fn);
    assert!(!bad_fn.verify_digest(&interner));
    Ok(())
}

#[test]
fn fsm_lift_depends_on_input_elem_modulo_states() -> TestResult {
    use zed_zir::{NodeKind, PrimOp};
    let mut interner = Interner::new();
    let plan = ScanPlan::new(
        ScanDirection::Inclusive,
        AssociativeCombiner::Single(AtomicCombiner::FiniteStateMap { states: 4 }),
        ScanExecutionStrategy::BlellochParallel,
        ScanIdentity::FsmIdentity { states: 4 },
        assoc_proof(true),
    );
    let lowered = lower_scan_plan_to_zir(&plan, &mut interner)?;
    validate_module(&lowered.module)?;
    let has_add = lowered
        .module
        .nodes
        .as_slice()
        .iter()
        .any(|n| matches!(n.kind, NodeKind::Prim(PrimOp::Add)));
    let has_mod = lowered
        .module
        .nodes
        .as_slice()
        .iter()
        .any(|n| matches!(n.kind, NodeKind::Prim(PrimOp::Mod)));
    assert!(
        has_add && has_mod,
        "FSM lift must compute (s + elem) mod states"
    );
    Ok(())
}
