//! Differential parity verification between two-pass Blelloch parallel prefix
//! scans and strict left-to-right sequential scans across direct monoids, all
//! 5 exact semiring affine combiners, `MatrixAffine` (Fibonacci & 2-state
//! Kadane), `ScanFSM` transition tables, and tupled multi-accumulators (`R3-02b2`).

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_zir::{
    AffineElem, ApplyTarget, AssociativeCombiner, AtomicCombiner, ConstVal, ExtInt, FsmMap,
    NodeKind, PrimOp, ScanAlgebraicProof, ScanCombineSlot, ScanDirection, ScanExecutionStrategy,
    ScanIdentity, ScanMonoidOp, ScanPlan, ScanScalarCarrier, ScanSemiring, SemiringMatrix, ZirType,
    affine_identity, apply_affine, apply_fsm, apply_matrix, blelloch_scan_monoid, compose_affine,
    compose_fsm, compose_matrix, fsm_identity, lower_scan_plan_to_zir, matrix_identity,
    sequential_scan_monoid, validate_module,
};

#[test]
fn differential_blelloch_vs_sequential_across_all_combiners_and_lengths() {
    for n in 0..=33usize {
        for dir in [ScanDirection::Inclusive, ScanDirection::Exclusive] {
            let strs: Vec<String> = (0..n).map(|i| format!("s{i}_")).collect();
            let (bp, bt) =
                blelloch_scan_monoid(dir, &strs, String::new(), |a, b| format!("{a}{b}"));
            let (sp, st) =
                sequential_scan_monoid(dir, &strs, String::new(), |a, b| format!("{a}{b}"));
            assert_eq!((bp, bt), (sp, st));

            for sr in [
                ScanSemiring::AddMul,
                ScanSemiring::MaxAdd,
                ScanSemiring::MinAdd,
                ScanSemiring::MaxMin,
                ScanSemiring::OrAnd,
            ] {
                let elems: Vec<AffineElem<ExtInt>> = (0..n)
                    .map(|i| {
                        let v = (i as i64 % 7) - 3;
                        let a = if sr == ScanSemiring::OrAnd {
                            ExtInt::finite(i64::from(i % 2 == 0))
                        } else {
                            ExtInt::finite(v)
                        };
                        let b = if sr == ScanSemiring::OrAnd {
                            ExtInt::finite(i64::from(i % 3 == 0))
                        } else {
                            ExtInt::finite(v + 2)
                        };
                        AffineElem::new(a, b)
                    })
                    .collect();
                let id = affine_identity(sr);
                let (bp, bt) =
                    blelloch_scan_monoid(dir, &elems, id.clone(), |l, r| compose_affine(sr, l, r));
                let (sp, st) =
                    sequential_scan_monoid(dir, &elems, id, |l, r| compose_affine(sr, l, r));
                assert_eq!(bp, sp);
                assert_eq!(bt, st);
                let seed = ExtInt::finite(1);
                for (b_el, s_el) in bp.iter().zip(sp.iter()) {
                    assert_eq!(apply_affine(sr, b_el, &seed), apply_affine(sr, s_el, &seed));
                }
            }
        }
    }
}

#[test]
fn differential_matrix_kadane_fibonacci_fsm_and_tupled() {
    // 2-state Kadane via 3x3 MaxAdd tropical matrix scan vs direct scalar recurrence.
    let data = [-2i64, 1, -3, 4, -1, 2, 1, -5, 4];
    let mats: Vec<SemiringMatrix> = data
        .iter()
        .map(|&x| {
            let fx = ExtInt::finite(x);
            let f0 = ExtInt::finite(0);
            let ni = ExtInt::NegInf;
            SemiringMatrix::new(
                3,
                vec![
                    fx.clone(),
                    ni.clone(),
                    fx.clone(),
                    fx.clone(),
                    f0.clone(),
                    fx,
                    ni.clone(),
                    ni,
                    f0,
                ],
            )
            .unwrap_or_else(|| matrix_identity(3, ScanSemiring::MaxAdd))
        })
        .collect();
    let (prefixes, _) = blelloch_scan_monoid(
        ScanDirection::Inclusive,
        &mats,
        matrix_identity(3, ScanSemiring::MaxAdd),
        |l, r| compose_matrix(ScanSemiring::MaxAdd, l, r),
    );
    let init_vec = [ExtInt::NegInf, ExtInt::NegInf, ExtInt::finite(0)];
    let mut cur = i64::MIN / 2;
    let mut best = i64::MIN / 2;
    for (i, &x) in data.iter().enumerate() {
        cur = (cur + x).max(x);
        best = best.max(cur);
        let state = apply_matrix(ScanSemiring::MaxAdd, &prefixes[i], &init_vec);
        assert_eq!(state[0].as_finite(), Some(&Int::from(cur)));
        assert_eq!(state[1].as_finite(), Some(&Int::from(best)));
    }

    // Coupled Fibonacci matrix scan [[0, 1], [1, 1]].
    let fib_step = SemiringMatrix::new(
        2,
        vec![
            ExtInt::finite(0),
            ExtInt::finite(1),
            ExtInt::finite(1),
            ExtInt::finite(1),
        ],
    )
    .unwrap_or_else(|| matrix_identity(2, ScanSemiring::AddMul));
    let fib_steps = vec![fib_step; 10];
    let (fib_p, _) = blelloch_scan_monoid(
        ScanDirection::Inclusive,
        &fib_steps,
        matrix_identity(2, ScanSemiring::AddMul),
        |l, r| compose_matrix(ScanSemiring::AddMul, l, r),
    );
    let seed = [ExtInt::finite(0), ExtInt::finite(1)];
    let expected = [1i64, 1, 2, 3, 5, 8, 13, 21, 34, 55];
    for (i, &exp) in expected.iter().enumerate() {
        let out = apply_matrix(ScanSemiring::AddMul, &fib_p[i], &seed);
        assert_eq!(out[0].as_finite(), Some(&Int::from(exp)));
    }

    // ScanFSM 4-state non-commutative transition composition.
    let fsm_elems = vec![
        FsmMap {
            table: vec![1, 2, 3, 0],
        },
        FsmMap {
            table: vec![0, 3, 1, 2],
        },
        FsmMap {
            table: vec![2, 2, 0, 1],
        },
        FsmMap {
            table: vec![3, 1, 2, 0],
        },
        FsmMap {
            table: vec![1, 0, 3, 2],
        },
    ];
    let (bf, btot) = blelloch_scan_monoid(
        ScanDirection::Inclusive,
        &fsm_elems,
        fsm_identity(4),
        compose_fsm,
    );
    let (sf, stot) = sequential_scan_monoid(
        ScanDirection::Inclusive,
        &fsm_elems,
        fsm_identity(4),
        compose_fsm,
    );
    assert_eq!((bf.clone(), btot), (sf, stot));
    for start in 0..4u32 {
        let expected_end = fsm_elems.iter().fold(start, |st, f| apply_fsm(f, st));
        assert_eq!(apply_fsm(&bf[4], start), expected_end);
    }

    // Tupled product monoid (sum, count, max).
    let nums = [3i64, -1, 7, 2, 9, -4, 5];
    let lifted: Vec<(i64, i64, i64)> = nums.iter().map(|&x| (x, 1, x)).collect();
    let (btup, btot) = blelloch_scan_monoid(
        ScanDirection::Inclusive,
        &lifted,
        (0, 0, i64::MIN),
        |l, r| (l.0 + r.0, l.1 + r.1, l.2.max(r.2)),
    );
    let (stup, stot) = sequential_scan_monoid(
        ScanDirection::Inclusive,
        &lifted,
        (0, 0, i64::MIN),
        |l, r| (l.0 + r.0, l.1 + r.1, l.2.max(r.2)),
    );
    assert_eq!((btup, btot), (stup, stot));
}

#[test]
fn ext_int_and_matrix_boundary_semantics() {
    assert!(ExtInt::NegInf < ExtInt::finite(-100));
    assert!(ExtInt::finite(100) < ExtInt::PosInf);
    assert_eq!(ExtInt::NegInf.as_finite(), None);
    assert_eq!(ExtInt::PosInf.as_finite(), None);
    assert_eq!(
        ExtInt::NegInf.semiring_add(&ExtInt::finite(5), ScanSemiring::AddMul),
        ExtInt::NegInf
    );
    assert_eq!(
        ExtInt::PosInf.semiring_add(&ExtInt::finite(5), ScanSemiring::AddMul),
        ExtInt::PosInf
    );
    assert_eq!(
        ExtInt::finite(0).semiring_mul(&ExtInt::PosInf, ScanSemiring::AddMul),
        ExtInt::finite(0)
    );
    assert_eq!(
        ExtInt::NegInf.semiring_mul(&ExtInt::finite(3), ScanSemiring::AddMul),
        ExtInt::NegInf
    );
    assert_eq!(
        ExtInt::PosInf.semiring_mul(&ExtInt::finite(3), ScanSemiring::AddMul),
        ExtInt::PosInf
    );
    assert_eq!(
        ExtInt::NegInf.semiring_mul(&ExtInt::NegInf, ScanSemiring::AddMul),
        ExtInt::PosInf
    );
    assert_eq!(
        ExtInt::PosInf.semiring_mul(&ExtInt::PosInf, ScanSemiring::AddMul),
        ExtInt::PosInf
    );
    assert_eq!(
        ExtInt::NegInf.semiring_mul(&ExtInt::PosInf, ScanSemiring::AddMul),
        ExtInt::NegInf
    );
    assert_eq!(
        ExtInt::NegInf.semiring_mul(&ExtInt::finite(-3), ScanSemiring::AddMul),
        ExtInt::PosInf
    );
    assert_eq!(
        ExtInt::PosInf.semiring_mul(&ExtInt::finite(-3), ScanSemiring::AddMul),
        ExtInt::NegInf
    );
    assert_eq!(
        ExtInt::finite(-3).semiring_mul(&ExtInt::NegInf, ScanSemiring::AddMul),
        ExtInt::PosInf
    );
    assert_eq!(
        ExtInt::finite(-3).semiring_mul(&ExtInt::PosInf, ScanSemiring::AddMul),
        ExtInt::NegInf
    );
    assert_eq!(
        ExtInt::PosInf.semiring_mul(&ExtInt::finite(1), ScanSemiring::MaxAdd),
        ExtInt::PosInf
    );
    assert_eq!(
        ExtInt::NegInf.semiring_mul(&ExtInt::finite(1), ScanSemiring::MinAdd),
        ExtInt::NegInf
    );
    assert_eq!(
        ExtInt::PosInf.semiring_add(&ExtInt::NegInf, ScanSemiring::OrAnd),
        ExtInt::finite(1)
    );
    assert_eq!(
        ExtInt::NegInf.semiring_mul(&ExtInt::PosInf, ScanSemiring::OrAnd),
        ExtInt::finite(0)
    );
    assert!(SemiringMatrix::new(2, vec![ExtInt::finite(1)]).is_none());
    let id2 = matrix_identity(2, ScanSemiring::AddMul);
    assert_eq!(id2.get(0, 0), Some(&ExtInt::finite(1)));
    assert_eq!(id2.get(2, 0), None);
}

#[test]
fn lowered_zir_lifted_identity_extended_tropical_and_ieee_float_extrema()
-> Result<(), Box<dyn Error>> {
    let mut interner = Interner::new();
    let proof_basic = ScanAlgebraicProof {
        associative: true,
        commutative: false,
        idempotent: false,
        has_identity: true,
        monotone_non_decreasing: false,
        strictly_increasing: false,
    };
    let slot_add = |idx| ScanCombineSlot {
        slot_index: idx,
        carrier: ScanScalarCarrier::Int,
        combiner: AtomicCombiner::DirectMonoid {
            op: ScanMonoidOp::Add,
            carrier: ScanScalarCarrier::Int,
        },
        identity: ScanIdentity::IntZero,
        depends_on_slots: Vec::new(),
    };
    let plans = [
        ScanPlan::new(
            ScanDirection::Exclusive,
            AssociativeCombiner::Tupled(vec![slot_add(0), slot_add(1)]),
            ScanExecutionStrategy::BlellochParallel,
            ScanIdentity::Tuple(vec![ScanIdentity::IntZero, ScanIdentity::IntZero]),
            proof_basic,
        ),
        ScanPlan::new(
            ScanDirection::Exclusive,
            AssociativeCombiner::Single(AtomicCombiner::AffineLinear {
                semiring: ScanSemiring::MaxMin,
                carrier: ScanScalarCarrier::Int,
            }),
            ScanExecutionStrategy::BlellochParallel,
            ScanIdentity::AffineIdentity(ScanSemiring::MaxMin),
            proof_basic,
        ),
        ScanPlan::new(
            ScanDirection::Inclusive,
            AssociativeCombiner::Single(AtomicCombiner::MatrixAffine {
                semiring: ScanSemiring::MaxAdd,
                carrier: ScanScalarCarrier::Int,
                dim: 2,
            }),
            ScanExecutionStrategy::BlellochParallel,
            ScanIdentity::MatrixIdentity {
                dim: 2,
                semiring: ScanSemiring::MaxAdd,
            },
            proof_basic,
        ),
        ScanPlan::new(
            ScanDirection::Inclusive,
            AssociativeCombiner::Single(AtomicCombiner::MatrixAffine {
                semiring: ScanSemiring::MinAdd,
                carrier: ScanScalarCarrier::Int,
                dim: 2,
            }),
            ScanExecutionStrategy::BlellochParallel,
            ScanIdentity::MatrixIdentity {
                dim: 2,
                semiring: ScanSemiring::MinAdd,
            },
            proof_basic,
        ),
        ScanPlan::new(
            ScanDirection::Inclusive,
            AssociativeCombiner::Single(AtomicCombiner::MatrixAffine {
                semiring: ScanSemiring::MaxMin,
                carrier: ScanScalarCarrier::Int,
                dim: 2,
            }),
            ScanExecutionStrategy::BlellochParallel,
            ScanIdentity::MatrixIdentity {
                dim: 2,
                semiring: ScanSemiring::MaxMin,
            },
            proof_basic,
        ),
        ScanPlan::new(
            ScanDirection::Inclusive,
            AssociativeCombiner::Single(AtomicCombiner::FiniteStateMap { states: 4 }),
            ScanExecutionStrategy::BlellochParallel,
            ScanIdentity::FsmIdentity { states: 4 },
            proof_basic,
        ),
    ];
    for plan in &plans {
        let ir = lower_scan_plan_to_zir(plan, &mut interner)?;
        validate_module(&ir.module)?;
        assert!(ir.verify_digest(&interner));
        let drv_body = ir.module.funcs.get(ir.driver_fn).ok_or("driver")?.body;
        let drv_reg = ir.module.regions.get(drv_body).ok_or("drv_reg")?;
        let gamma_br = drv_reg
            .nodes
            .iter()
            .find_map(|&nid| match ir.module.nodes.get(nid)?.kind {
                NodeKind::Gamma { branches } => Some(ir.module.gamma_branches(branches)?[1]),
                _ => None,
            })
            .ok_or("driver missing gamma")?;
        let br_reg = ir.module.regions.get(gamma_br).ok_or("br_reg")?;
        let calls_lift = br_reg.nodes.iter().any(|&nid| {
            matches!(
                ir.module.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::Apply { target }) if target == ApplyTarget::Direct(ir.lift_fn)
            )
        });
        assert!(
            !calls_lift,
            "driver br_run must emit lifted identity, not lift_fn(seed)"
        );
    }

    // Tropical/bottleneck lifted carrier uses extended (Int, Int) pairs with exact +/-inf tags.
    let mm_ir = lower_scan_plan_to_zir(&plans[1], &mut interner)?;
    let lift_body = mm_ir.module.funcs.get(mm_ir.lift_fn).ok_or("lift")?.body;
    let lift_res = mm_ir
        .module
        .regions
        .get(lift_body)
        .ok_or("lift_reg")?
        .results[0];
    let ext_pair = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    assert_eq!(
        mm_ir.module.edge_fact(lift_res).ok_or("fact")?.ty,
        ZirType::Tuple(vec![ext_pair.clone(), ext_pair])
    );
    assert!(
        mm_ir
            .module
            .consts
            .values()
            .any(|c| *c == ConstVal::Int(Int::from(1)))
    );
    let ma_ir = lower_scan_plan_to_zir(&plans[2], &mut interner)?;
    assert!(
        ma_ir
            .module
            .consts
            .values()
            .any(|c| *c == ConstVal::Int(Int::from(-1)))
    );

    // Float Min/Max lowering emits IEEE 754-2019 NaN-propagating & signed-zero-ordered Gammas.
    let float_proof = ScanAlgebraicProof {
        associative: true,
        commutative: true,
        idempotent: true,
        has_identity: true,
        monotone_non_decreasing: false,
        strictly_increasing: false,
    };
    for (op, carrier, id, expect_neg) in [
        (
            ScanMonoidOp::Min,
            ScanScalarCarrier::F64,
            ScanIdentity::FloatPosInf,
            true,
        ),
        (
            ScanMonoidOp::Max,
            ScanScalarCarrier::F64,
            ScanIdentity::FloatNegInf,
            false,
        ),
        (
            ScanMonoidOp::Min,
            ScanScalarCarrier::F32,
            ScanIdentity::FloatPosInf,
            true,
        ),
        (
            ScanMonoidOp::Max,
            ScanScalarCarrier::F32,
            ScanIdentity::FloatNegInf,
            false,
        ),
    ] {
        let plan = ScanPlan::new(
            ScanDirection::Inclusive,
            AssociativeCombiner::Single(AtomicCombiner::DirectMonoid { op, carrier }),
            ScanExecutionStrategy::BlellochParallel,
            id,
            float_proof,
        );
        let ir = lower_scan_plan_to_zir(&plan, &mut interner)?;
        validate_module(&ir.module)?;
        let comb_body = ir.module.funcs.get(ir.combine_fn).ok_or("comb")?.body;
        let comb_nodes = &ir.module.regions.get(comb_body).ok_or("comb_reg")?.nodes;
        let has_prim = |p: PrimOp| {
            comb_nodes
                .iter()
                .any(|&n| ir.module.nodes.get(n).map(|x| x.kind) == Some(NodeKind::Prim(p)))
        };
        let gammas = comb_nodes
            .iter()
            .filter(|&&n| {
                matches!(
                    ir.module.nodes.get(n).map(|x| x.kind),
                    Some(NodeKind::Gamma { .. })
                )
            })
            .count();
        assert!(has_prim(PrimOp::Ne) && has_prim(PrimOp::Eq) && has_prim(PrimOp::And));
        assert!(has_prim(PrimOp::Add) && has_prim(PrimOp::Neg) == expect_neg);
        assert!(gammas >= 4);
    }
    Ok(())
}
