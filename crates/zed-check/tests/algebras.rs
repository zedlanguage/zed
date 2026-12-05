//! Comprehensive conformance, negative-control, and exact Cayley–Dickson
//! reference test suite for `R6-02a/div-alg` (`design/04-05 §8.1`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::algebras::{
    AlgebraBinOp, AlgebraType, AlgebraUnaryOp, DivisionAlgebraKind, E_ALG_CARRIER_MISMATCH,
    E_ALG_FLOAT_LAW_REASSOC, E_ALG_INVALID_OP, E_ALG_NONASSOC_REDUCTION, E_ALG_NONCOMMUTATIVE_DIV,
    E_ALG_UNIT_MISMATCH, ReductionDecision, ReductionKind, ReductionOp, ScalarCarrier,
    algebra_flags, check_algebra_binary, check_algebra_unary, check_component_units,
    check_reassociation_allowed, check_reduction_op, embed_same_carrier,
};
use zed_check::unit_check::UnitCheckEnv;
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;

type TestRes = Result<(), Box<dyn Error>>;

fn mk_env() -> Result<(UnitCheckEnv, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let env = UnitCheckEnv::with_prelude(&mut interner)?;
    Ok((env, interner))
}

#[test]
fn algebra_flags_truth_table_and_float_reassociation_guards() -> TestRes {
    let sp = Span::synthetic();
    let all_kinds = [
        DivisionAlgebraKind::Real,
        DivisionAlgebraKind::Complex,
        DivisionAlgebraKind::Quat,
        DivisionAlgebraKind::Oct,
    ];
    let all_carriers = [
        ScalarCarrier::Int,
        ScalarCarrier::Rat,
        ScalarCarrier::F16,
        ScalarCarrier::Bf16,
        ScalarCarrier::F32,
        ScalarCarrier::F64,
    ];

    for kind in all_kinds {
        assert_eq!(kind.dimension(), 1u8 << kind.cayley_dickson_rank());
        assert_eq!(kind.imag_dim(), kind.dimension() - 1);
        for carrier in all_carriers {
            let f = algebra_flags(kind, carrier);
            assert!(f.add_comm && f.add_assoc && f.alternative && f.power_assoc);
            assert_eq!(f.exact_ring_laws, carrier.is_exact());
            assert_eq!(
                f.mul_comm,
                matches!(
                    kind,
                    DivisionAlgebraKind::Real | DivisionAlgebraKind::Complex
                )
            );
            assert_eq!(f.mul_assoc, kind != DivisionAlgebraKind::Oct);
            assert_eq!(
                f.has_div,
                matches!(
                    kind,
                    DivisionAlgebraKind::Real | DivisionAlgebraKind::Complex
                ) && carrier != ScalarCarrier::Int
            );
            assert_eq!(f.is_field, f.has_div);
            assert_eq!(
                f.is_skew_field,
                kind == DivisionAlgebraKind::Quat && carrier != ScalarCarrier::Int
            );

            // Float carriers NEVER license reassociation or commutation without explicit opt-in!
            if carrier.is_float() {
                assert!(!f.exact_ring_laws);
                assert!(!f.licenses_add_reassociation(false));
                assert!(!f.licenses_mul_reassociation(false));
                assert!(!f.licenses_mul_commutation(false));
                assert!(f.licenses_add_reassociation(true));
                assert_eq!(
                    f.licenses_mul_reassociation(true),
                    kind != DivisionAlgebraKind::Oct
                );
                assert_eq!(
                    f.licenses_mul_commutation(true),
                    matches!(
                        kind,
                        DivisionAlgebraKind::Real | DivisionAlgebraKind::Complex
                    )
                );
            } else {
                assert!(f.exact_ring_laws);
                assert!(f.licenses_add_reassociation(false));
                assert_eq!(
                    f.licenses_mul_reassociation(false),
                    kind != DivisionAlgebraKind::Oct
                );
            }
            assert_eq!(
                f.requires_ordered_mul_reduction(),
                kind == DivisionAlgebraKind::Quat
            );
            assert_eq!(
                f.rejects_unordered_mul_reduction(),
                kind == DivisionAlgebraKind::Oct
            );

            let ty = AlgebraType {
                kind,
                carrier,
                unit: None,
            };
            assert_eq!(ty.flags(), f);

            // Reassociation guard checks.
            let add_no_opt = check_reassociation_allowed(&ty, ReductionOp::Add, false, sp);
            let mul_no_opt = check_reassociation_allowed(&ty, ReductionOp::Mul, false, sp);
            let mul_opt = check_reassociation_allowed(&ty, ReductionOp::Mul, true, sp);
            if carrier.is_float() {
                assert_eq!(
                    add_no_opt.err().map(|d| d.code.0),
                    Some(E_ALG_FLOAT_LAW_REASSOC)
                );
                assert!(check_reassociation_allowed(&ty, ReductionOp::Add, true, sp).is_ok());
            } else {
                assert!(add_no_opt.is_ok());
            }
            if kind == DivisionAlgebraKind::Oct {
                assert_eq!(
                    mul_no_opt.err().map(|d| d.code.0),
                    Some(E_ALG_NONASSOC_REDUCTION)
                );
                assert_eq!(
                    mul_opt.err().map(|d| d.code.0),
                    Some(E_ALG_NONASSOC_REDUCTION)
                );
            } else if carrier.is_float() {
                assert_eq!(
                    mul_no_opt.err().map(|d| d.code.0),
                    Some(E_ALG_FLOAT_LAW_REASSOC)
                );
                assert!(mul_opt.is_ok());
            } else {
                assert!(mul_no_opt.is_ok());
            }
        }
    }

    assert_eq!(ScalarCarrier::from_name("i32"), Some(ScalarCarrier::Int));
    assert_eq!(ScalarCarrier::from_name("rat"), Some(ScalarCarrier::Rat));
    assert_eq!(ScalarCarrier::from_name("f16"), Some(ScalarCarrier::F16));
    assert_eq!(ScalarCarrier::from_name("bf16"), Some(ScalarCarrier::Bf16));
    assert_eq!(ScalarCarrier::from_name("f32"), Some(ScalarCarrier::F32));
    assert_eq!(ScalarCarrier::from_name("f64"), Some(ScalarCarrier::F64));
    assert_eq!(ScalarCarrier::from_name("bool"), None);
    Ok(())
}

#[test]
fn upward_embedding_division_restrictions_and_reduction_ordering_laws() -> TestRes {
    let (env, int) = mk_env()?;
    let sp = Span::synthetic();

    // Same-carrier upward embedding: T -> complex(T) -> quat(T) -> oct(T).
    let rf64 = AlgebraType::real(ScalarCarrier::F64);
    let cf64 = AlgebraType::complex(ScalarCarrier::F64);
    let qf64 = AlgebraType::quat(ScalarCarrier::F64);
    let of64 = AlgebraType::oct(ScalarCarrier::F64);
    let cf32 = AlgebraType::complex(ScalarCarrier::F32);

    assert_eq!(
        embed_same_carrier(&rf64, &cf64, sp).map_err(|d| d.headline)?,
        (DivisionAlgebraKind::Complex, ScalarCarrier::F64)
    );
    assert_eq!(
        embed_same_carrier(&cf64, &qf64, sp).map_err(|d| d.headline)?,
        (DivisionAlgebraKind::Quat, ScalarCarrier::F64)
    );
    assert_eq!(
        embed_same_carrier(&qf64, &of64, sp).map_err(|d| d.headline)?,
        (DivisionAlgebraKind::Oct, ScalarCarrier::F64)
    );

    // Mismatched carrier (`complex(f32) * f64`) statically rejected!
    let mismatch = check_algebra_binary(AlgebraBinOp::Mul, &cf32, &rf64, &env, &int, sp)
        .err()
        .ok_or("expected carrier mismatch")?;
    assert_eq!(mismatch.code.0, E_ALG_CARRIER_MISMATCH);
    assert_eq!(mismatch.repairs.len(), 2);

    // `/` allowed on `T` and `complex(T)` (`rat`/float), statically rejected on `quat` & `oct` & `int`!
    assert_eq!(
        check_algebra_binary(AlgebraBinOp::Div, &cf64, &rf64, &env, &int, sp)
            .map_err(|d| d.headline)?,
        cf64
    );
    for (lhs, rhs) in [
        (&qf64, &qf64),
        (&qf64, &cf64),
        (&of64, &of64),
        (&rf64, &of64),
    ] {
        let err = check_algebra_binary(AlgebraBinOp::Div, lhs, rhs, &env, &int, sp)
            .err()
            .ok_or("expected quat/oct `/` rejection")?;
        assert_eq!(err.code.0, E_ALG_NONCOMMUTATIVE_DIV);
        assert!(
            err.repairs
                .iter()
                .any(|r| r.edits[0].replacement == "a * inv(b)")
        );
        assert!(
            err.repairs
                .iter()
                .any(|r| r.edits[0].replacement == "inv(b) * a")
        );
    }
    let int_div = check_algebra_binary(
        AlgebraBinOp::Div,
        &AlgebraType::complex(ScalarCarrier::Int),
        &AlgebraType::real(ScalarCarrier::Int),
        &env,
        &int,
        sp,
    )
    .err()
    .ok_or("expected int `/` rejection")?;
    assert_eq!(int_div.code.0, E_ALG_INVALID_OP);

    // Reduction/fold ordering laws:
    let q_rat = AlgebraType::quat(ScalarCarrier::Rat);
    let o_rat = AlgebraType::oct(ScalarCarrier::Rat);
    let c_rat = AlgebraType::complex(ScalarCarrier::Rat);
    assert_eq!(
        check_reduction_op(
            &c_rat,
            ReductionKind::UnorderedReduce,
            ReductionOp::Mul,
            false,
            sp
        )
        .map_err(|d| d.headline)?,
        ReductionDecision::CommutativeAssociative
    );
    assert_eq!(
        check_reduction_op(
            &cf64,
            ReductionKind::UnorderedReduce,
            ReductionOp::Mul,
            false,
            sp
        )
        .map_err(|d| d.headline)?,
        ReductionDecision::SequentialFoldOnly
    );
    assert_eq!(
        check_reduction_op(
            &cf64,
            ReductionKind::UnorderedReduce,
            ReductionOp::Add,
            false,
            sp
        )
        .map_err(|d| d.headline)?,
        ReductionDecision::SequentialFoldOnly
    );
    assert_eq!(
        check_reduction_op(
            &c_rat,
            ReductionKind::UnorderedReduce,
            ReductionOp::Add,
            false,
            sp
        )
        .map_err(|d| d.headline)?,
        ReductionDecision::CommutativeAssociative
    );
    assert_eq!(
        check_reduction_op(
            &q_rat,
            ReductionKind::UnorderedReduce,
            ReductionOp::Mul,
            false,
            sp
        )
        .map_err(|d| d.headline)?,
        ReductionDecision::OrderedAssociativeReadsLevelOrder
    );
    assert_eq!(
        check_reduction_op(
            &qf64,
            ReductionKind::UnorderedReduce,
            ReductionOp::Mul,
            false,
            sp
        )
        .map_err(|d| d.headline)?,
        ReductionDecision::SequentialFoldOnly
    );
    assert_eq!(
        check_reduction_op(
            &qf64,
            ReductionKind::UnorderedReduce,
            ReductionOp::Mul,
            true,
            sp
        )
        .map_err(|d| d.headline)?,
        ReductionDecision::OrderedAssociativeReadsLevelOrder
    );
    let oct_err = check_reduction_op(
        &o_rat,
        ReductionKind::UnorderedReduce,
        ReductionOp::Mul,
        true,
        sp,
    )
    .err()
    .ok_or("expected oct `>< (*)` rejection")?;
    assert_eq!(oct_err.code.0, E_ALG_NONASSOC_REDUCTION);
    assert!(
        oct_err
            .repairs
            .iter()
            .any(|r| r.edits[0].replacement == "foldl")
    );
    assert!(
        oct_err
            .repairs
            .iter()
            .any(|r| r.edits[0].replacement == "foldr")
    );
    // `oct` with `foldl`/`foldr` or `>< (+)` is valid!
    assert_eq!(
        check_reduction_op(
            &o_rat,
            ReductionKind::OrderedFoldL,
            ReductionOp::Mul,
            false,
            sp
        )
        .map_err(|d| d.headline)?,
        ReductionDecision::SequentialFoldOnly
    );
    assert_eq!(
        check_reduction_op(
            &o_rat,
            ReductionKind::OrderedFoldR,
            ReductionOp::Mul,
            false,
            sp
        )
        .map_err(|d| d.headline)?,
        ReductionDecision::SequentialFoldOnly
    );
    assert_eq!(
        check_reduction_op(
            &o_rat,
            ReductionKind::UnorderedReduce,
            ReductionOp::Add,
            false,
            sp
        )
        .map_err(|d| d.headline)?,
        ReductionDecision::CommutativeAssociative
    );
    Ok(())
}

#[test]
fn unit_grading_on_division_algebras_and_unary_binary_propagation() -> TestRes {
    let (mut env, mut int) = mk_env()?;
    let sp = Span::synthetic();
    let u_v = env
        .resolve_unit_text("V", &mut int, sp)
        .map_err(|d| d.headline)?;
    let u_a = env
        .resolve_unit_text("A", &mut int, sp)
        .map_err(|d| d.headline)?;
    let u_w = env
        .resolve_unit_text("W", &mut int, sp)
        .map_err(|d| d.headline)?;
    let u_c = env
        .resolve_unit_text("°C", &mut int, sp)
        .map_err(|d| d.headline)?;

    // Identical re & im units succeed (`complex(f64) with units("V")`).
    let cv = check_component_units(
        DivisionAlgebraKind::Complex,
        ScalarCarrier::F64,
        Some(&u_v),
        &[Some(&u_v)],
        &env,
        &int,
        sp,
    )
    .map_err(|d| d.headline)?;
    assert!(
        cv.format_type(&env, &int)
            .contains("complex(f64) with units")
    );
    assert_eq!(
        AlgebraType::real(ScalarCarrier::Int).format_type(&env, &int),
        "int"
    );
    assert_eq!(
        AlgebraType::quat(ScalarCarrier::Rat).format_type(&env, &int),
        "quat(rat)"
    );
    assert_eq!(
        AlgebraType::oct(ScalarCarrier::F32).format_type(&env, &int),
        "oct(f32)"
    );

    // Differing re/im units MUST be rejected (`re^2 - im^2` requires `u^2 = w^2 => u = w`).
    let diff_im = check_component_units(
        DivisionAlgebraKind::Complex,
        ScalarCarrier::F64,
        Some(&u_v),
        &[Some(&u_a)],
        &env,
        &int,
        sp,
    )
    .err()
    .ok_or("expected differing re/im unit rejection")?;
    assert_eq!(diff_im.code.0, E_ALG_UNIT_MISMATCH);

    // Wrong imaginary dimension (`quat` needs 3, `oct` needs 7) and non-linear unit (`°C`) rejected.
    assert_eq!(
        check_component_units(
            DivisionAlgebraKind::Quat,
            ScalarCarrier::F64,
            Some(&u_v),
            &[Some(&u_v), Some(&u_v)],
            &env,
            &int,
            sp,
        )
        .err()
        .map(|d| d.code.0),
        Some(E_ALG_INVALID_OP)
    );
    assert_eq!(
        check_component_units(
            DivisionAlgebraKind::Complex,
            ScalarCarrier::F64,
            Some(&u_c),
            &[Some(&u_c)],
            &env,
            &int,
            sp,
        )
        .err()
        .map(|d| d.code.0),
        Some(E_ALG_UNIT_MISMATCH)
    );

    // Unary unit rules: `conj`/`re`/`im`/`abs`/`-` preserve; `normSq` squares; `inv` inverts!
    for op in [AlgebraUnaryOp::Neg, AlgebraUnaryOp::Conj] {
        let out = check_algebra_unary(op, &cv, &env, &int, sp).map_err(|d| d.headline)?;
        assert_eq!(out, cv);
    }
    for op in [AlgebraUnaryOp::Re, AlgebraUnaryOp::Im, AlgebraUnaryOp::Abs] {
        let out = check_algebra_unary(op, &cv, &env, &int, sp).map_err(|d| d.headline)?;
        assert_eq!(out.kind, DivisionAlgebraKind::Real);
        assert_eq!(out.unit, Some(u_v.clone()));
    }
    let nsq =
        check_algebra_unary(AlgebraUnaryOp::NormSq, &cv, &env, &int, sp).map_err(|d| d.headline)?;
    assert_eq!(nsq.kind, DivisionAlgebraKind::Real);
    assert_eq!(
        nsq.unit.as_ref().map(|u| &u.vec),
        Some(&u_v.vec.pow(&Rat::from_int(Int::from(2))))
    );
    let inv_cv =
        check_algebra_unary(AlgebraUnaryOp::Inv, &cv, &env, &int, sp).map_err(|d| d.headline)?;
    assert_eq!(inv_cv.kind, DivisionAlgebraKind::Complex);
    assert_eq!(inv_cv.unit.as_ref().map(|u| &u.vec), Some(&u_v.vec.inv()));
    // `cv * inv(cv)` cancels unit back to dimensionless `None`!
    let prod_one = check_algebra_binary(AlgebraBinOp::Mul, &cv, &inv_cv, &env, &int, sp)
        .map_err(|d| d.headline)?;
    assert_eq!(prod_one.unit, None);

    // `complex(V) * complex(A) -> complex(W)` (exact base-unit vector equality)!
    let ca = AlgebraType::complex(ScalarCarrier::F64).with_unit(Some(u_a.clone()));
    let cw = check_algebra_binary(AlgebraBinOp::Mul, &cv, &ca, &env, &int, sp)
        .map_err(|d| d.headline)?;
    assert_eq!(cw.unit.as_ref().map(|u| &u.vec), Some(&u_w.vec));
    // `complex(W) / complex(A) -> complex(V)` and `unitless / V -> V^-1` and `V / V -> unitless`.
    let div_back = check_algebra_binary(AlgebraBinOp::Div, &cw, &ca, &env, &int, sp)
        .map_err(|d| d.headline)?;
    assert_eq!(div_back.unit.as_ref().map(|u| &u.vec), Some(&u_v.vec));
    let one_over_v = check_algebra_binary(
        AlgebraBinOp::Div,
        &AlgebraType::real(ScalarCarrier::F64),
        &cv,
        &env,
        &int,
        sp,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(
        one_over_v.unit.as_ref().map(|u| &u.vec),
        Some(&u_v.vec.inv())
    );
    let v_over_v = check_algebra_binary(AlgebraBinOp::Div, &cv, &cv, &env, &int, sp)
        .map_err(|d| d.headline)?;
    assert_eq!(v_over_v.unit, None);
    let v_over_one = check_algebra_binary(
        AlgebraBinOp::Div,
        &cv,
        &AlgebraType::real(ScalarCarrier::F64),
        &env,
        &int,
        sp,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(v_over_one.unit.as_ref().map(|u| &u.vec), Some(&u_v.vec));

    // Add/Sub reject differing units; `PowInt` scales unit (`0` cancels, negative on `int` rejected).
    assert_eq!(
        check_algebra_binary(AlgebraBinOp::Add, &cv, &ca, &env, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_ALG_UNIT_MISMATCH)
    );
    assert_eq!(
        check_algebra_binary(AlgebraBinOp::Sub, &cv, &ca, &env, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_ALG_UNIT_MISMATCH)
    );
    assert_eq!(
        check_algebra_binary(AlgebraBinOp::Sub, &cv, &cv, &env, &int, sp)
            .map_err(|d| d.headline)?
            .unit,
        Some(u_v.clone())
    );
    let ri = AlgebraType::real(ScalarCarrier::Int);
    assert_eq!(
        check_algebra_binary(AlgebraBinOp::PowInt(0), &cv, &ri, &env, &int, sp)
            .map_err(|d| d.headline)?
            .unit,
        None
    );
    assert_eq!(
        check_algebra_binary(AlgebraBinOp::PowInt(1), &cv, &ri, &env, &int, sp)
            .map_err(|d| d.headline)?
            .unit,
        Some(u_v.clone())
    );
    assert_eq!(
        check_algebra_binary(AlgebraBinOp::PowInt(3), &cv, &ri, &env, &int, sp)
            .map_err(|d| d.headline)?
            .unit
            .as_ref()
            .map(|u| &u.vec),
        Some(&u_v.vec.pow(&Rat::from_int(Int::from(3))))
    );
    // Negative controls on `PowInt`: non-int / non-real exponent and unit-bearing exponent rejected.
    let u_s = env
        .resolve_unit_text("s", &mut int, sp)
        .map_err(|d| d.headline)?;
    assert_eq!(
        check_algebra_binary(AlgebraBinOp::PowInt(2), &cv, &cv, &env, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_ALG_INVALID_OP)
    );
    assert_eq!(
        check_algebra_binary(
            AlgebraBinOp::PowInt(2),
            &cv,
            &AlgebraType::real(ScalarCarrier::F64),
            &env,
            &int,
            sp
        )
        .err()
        .map(|d| d.code.0),
        Some(E_ALG_INVALID_OP)
    );
    assert_eq!(
        check_algebra_binary(
            AlgebraBinOp::PowInt(2),
            &cv,
            &ri.clone().with_unit(Some(u_s)),
            &env,
            &int,
            sp
        )
        .err()
        .map(|d| d.code.0),
        Some(E_ALG_UNIT_MISMATCH)
    );
    let ci = AlgebraType::complex(ScalarCarrier::Int);
    assert_eq!(
        check_algebra_binary(AlgebraBinOp::PowInt(-1), &ci, &ri, &env, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_ALG_INVALID_OP)
    );
    assert_eq!(
        check_algebra_unary(AlgebraUnaryOp::Abs, &ci, &env, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_ALG_INVALID_OP)
    );
    assert_eq!(
        check_algebra_unary(AlgebraUnaryOp::Inv, &ci, &env, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_ALG_INVALID_OP)
    );
    Ok(())
}
