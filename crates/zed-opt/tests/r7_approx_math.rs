//! Integration & adversarial tests for `zed_opt::bilinear_lower` (`R7-02b/approx-math`):
//! - All 5 checked-in `BilinearCert` templates verified via `zed_verify::verify_bilinear_cert`
//!   and evaluated against schoolbook via `zed_verify::eval_bilinear_cert_exact`
//! - Forged/corrupted `BilinearCert` fail-closed rejection
//! - `D > 1` ring-incompatibility rejection (`ToomCook3Way` `D=6`, `DeGrooteQuat8Mul` `D=2` on
//!   `GeneralCommRing` and non-coprime `ModRing`, acceptance on `ExactInt`, `ExactRat`, coprime `ModRing`)
//! - Strassen–Winograd `@equivalent` crossover boundary (`n < crossover` -> `KeepSchoolbook`)
//! - Strict IEEE float Strassen refused by default; `@approx` float Strassen certified via 4-entry
//!   `zed_verify::fptaylor` DAG proofs (both `F64` and `F32`, `Abs`, `Rel`, `Both`)
//! - Adversarial rejections (`budget < u`, `@cryptosafe`, unsupported float format, budget overflow,
//!   complexity floors: tensor-rank search, border-rank, galactic `> 2^48`, invalid problem size)
//! - End-to-end `zed-opt` certified decision -> `zed-codegen::approx_math` native JIT execution!

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::OptLevel;
use zed_codegen::approx_math::{
    ApproxBudget, ApproxDomain, ApproxFloatKind, ApproxMathError, ApproxMathOp, BilinearKernelKind,
    NewtonFuncKind, NewtonStrategy, PolyEvalScheme, RemezFuncKind, RemezSpec,
    compile_approx_kernel_jit, emit_approx_kernel_object, eval_de_groote_quat_i64_ref,
    eval_gauss_complex_i64_ref, eval_karatsuba_2limb_i64_ref, eval_strassen_2x2_f32_ref,
    eval_strassen_2x2_f64_ref, eval_strassen_2x2_i64_ref, exec_bilinear_f32_jit,
    exec_bilinear_f64_jit, exec_bilinear_i64_jit, inspect_approx_kernel_codegen,
    plan_bilinear_kernel, select_newton_plan, select_remez_plan, synthesize_pwl_lut,
};
use zed_codegen::strategy::TargetKind;
use zed_num::{Int, Rat};
use zed_opt::bilinear_lower::{
    AlgebraicCarrier, BilinearLowerError, BilinearLoweringDecision, BilinearLoweringPolicy,
    BilinearSchemeKind, FloatStrassenSpec, MAX_ZED_COLLECTION_LEN, SchoolbookReason,
    build_strassen_winograd_entry_dag, checked_in_template_cert, de_groote_quat_8mul_cert,
    eval_bilinear_cert_exact, gauss_complex_cert, karatsuba_2limb_cert, strassen_winograd_2x2_cert,
    toom_cook_3way_cert, verify_and_lower_bilinear, verify_custom_bilinear_cert,
    verify_float_strassen_fptaylor, verify_float_strassen_fptaylor_for_size,
};
use zed_verify::fptaylor::{ErrorBudget, FpFormat, RatInterval};
use zed_verify::{RingScope, verify_bilinear_cert};

type TestRes = Result<(), Box<dyn Error>>;

fn rat_frac(n: i64, d: i64) -> Rat {
    Rat::new(Int::from(n), Int::from(d)).unwrap_or_else(|_| Rat::zero())
}

fn iv(lo: i64, hi: i64) -> RatInterval {
    RatInterval::new(Rat::from_int(Int::from(lo)), Rat::from_int(Int::from(hi)))
        .unwrap_or_else(|| RatInterval::point(Rat::zero()))
}

#[test]
fn all_five_checked_in_bilinear_certs_replay_and_match_exact_arithmetic() -> TestRes {
    let certs = [
        (BilinearSchemeKind::GaussComplex3Mul, gauss_complex_cert()),
        (
            BilinearSchemeKind::DeGrooteQuat8Mul,
            de_groote_quat_8mul_cert(),
        ),
        (BilinearSchemeKind::Karatsuba2Limb, karatsuba_2limb_cert()),
        (BilinearSchemeKind::ToomCook3Way, toom_cook_3way_cert()),
        (
            BilinearSchemeKind::StrassenWinograd2x2,
            strassen_winograd_2x2_cert(),
        ),
    ];

    for (scheme, cert) in certs {
        assert_eq!(cert, checked_in_template_cert(scheme));
        let report = verify_bilinear_cert(&cert)?;
        assert_eq!(report.rank_count, scheme.expected_rank());
        assert_eq!(cert.scale, Int::from(scheme.expected_scale_denom()));
        if scheme.expected_scale_denom() == 1 {
            assert_eq!(report.ring_scope, RingScope::AllCommutativeRings);
        } else {
            assert_eq!(
                report.ring_scope,
                RingScope::RequiresInvertibleScale(Int::from(scheme.expected_scale_denom()))
            );
        }
    }

    // Exact polynomial/algebraic point evaluation via eval_bilinear_cert_exact:
    let gc = gauss_complex_cert();
    assert!(matches!(
        eval_bilinear_cert_exact(&gc, &[Int::from(1)], &[Int::from(1), Int::from(2)]),
        Err(BilinearLowerError::InvalidProblemSize { .. })
    ));
    let gc_out = eval_bilinear_cert_exact(
        &gc,
        &[Int::from(7), Int::from(-5)],
        &[Int::from(3), Int::from(11)],
    )?;
    assert_eq!(gc_out, vec![Int::from(76), Int::from(62)]);

    let kc = karatsuba_2limb_cert();
    let kc_out = eval_bilinear_cert_exact(
        &kc,
        &[Int::from(4), Int::from(-9)],
        &[Int::from(6), Int::from(5)],
    )?;
    assert_eq!(kc_out, vec![Int::from(24), Int::from(-34), Int::from(-45)]);

    let tc = toom_cook_3way_cert();
    let a = [Int::from(2), Int::from(-3), Int::from(5)];
    let b = [Int::from(7), Int::from(11), Int::from(-13)];
    let tc_out = eval_bilinear_cert_exact(&tc, &a, &b)?;
    // (2 - 3x + 5x^2)(7 + 11x - 13x^2) = 14 + x - 24x^2 + 94x^3 - 65x^4
    assert_eq!(
        tc_out,
        vec![
            Int::from(14),
            Int::from(1),
            Int::from(-24),
            Int::from(94),
            Int::from(-65)
        ]
    );

    let qc = de_groote_quat_8mul_cert();
    let qa = [Int::from(2), Int::from(-3), Int::from(5), Int::from(-7)];
    let qb = [Int::from(11), Int::from(13), Int::from(-17), Int::from(19)];
    let q_out = eval_bilinear_cert_exact(&qc, &qa, &qb)?;
    let q_ref = eval_de_groote_quat_i64_ref([2, -3, 5, -7], [11, 13, -17, 19]);
    let q_ref_ints: Vec<Int> = q_ref.into_iter().map(Int::from).collect();
    assert_eq!(q_out, q_ref_ints);

    let sc = strassen_winograd_2x2_cert();
    let sa = [Int::from(3), Int::from(-4), Int::from(5), Int::from(6)];
    let sb = [Int::from(-2), Int::from(7), Int::from(8), Int::from(-9)];
    let s_out = eval_bilinear_cert_exact(&sc, &sa, &sb)?;
    let s_ref = eval_strassen_2x2_i64_ref([3, -4, 5, 6], [-2, 7, 8, -9]);
    let s_ref_ints: Vec<Int> = s_ref.into_iter().map(Int::from).collect();
    assert_eq!(s_out, s_ref_ints);
    Ok(())
}

#[test]
fn ring_compatibility_and_forged_cert_fail_closed() -> TestRes {
    let policy = BilinearLoweringPolicy::standard(64, false);

    // D = 1 schemes succeed on GeneralCommRing and any ModRing(m >= 2).
    for scheme in [
        BilinearSchemeKind::GaussComplex3Mul,
        BilinearSchemeKind::Karatsuba2Limb,
        BilinearSchemeKind::StrassenWinograd2x2,
    ] {
        for carrier in [
            AlgebraicCarrier::ExactInt,
            AlgebraicCarrier::ExactRat,
            AlgebraicCarrier::GeneralCommRing,
            AlgebraicCarrier::ModRing { modulus: 12 },
        ] {
            let dec = verify_and_lower_bilinear(scheme, &carrier, 128, &policy)?;
            assert!(matches!(
                dec,
                BilinearLoweringDecision::LowerToScheme {
                    float_bundle: None,
                    ..
                }
            ));
        }
    }

    // D = 2 (DeGroote) & D = 6 (ToomCook3Way) rejected on GeneralCommRing and non-coprime ModRing.
    let err_dg_comm = verify_and_lower_bilinear(
        BilinearSchemeKind::DeGrooteQuat8Mul,
        &AlgebraicCarrier::GeneralCommRing,
        16,
        &policy,
    );
    assert!(matches!(
        err_dg_comm,
        Err(BilinearLowerError::RingIncompatibility {
            scheme: BilinearSchemeKind::DeGrooteQuat8Mul,
            ..
        })
    ));

    let err_dg_mod4 = verify_and_lower_bilinear(
        BilinearSchemeKind::DeGrooteQuat8Mul,
        &AlgebraicCarrier::ModRing { modulus: 4 },
        16,
        &policy,
    );
    assert!(matches!(
        err_dg_mod4,
        Err(BilinearLowerError::RingIncompatibility { .. })
    ));

    let err_tc_mod12 = verify_and_lower_bilinear(
        BilinearSchemeKind::ToomCook3Way,
        &AlgebraicCarrier::ModRing { modulus: 12 },
        16,
        &policy,
    );
    assert!(matches!(
        err_tc_mod12,
        Err(BilinearLowerError::RingIncompatibility {
            scheme: BilinearSchemeKind::ToomCook3Way,
            ..
        })
    ));

    // Degenerate ModRing(modulus < 2) and non-positive scale fail closed.
    assert!(!AlgebraicCarrier::ModRing { modulus: 1 }.supports_exact_scale(&Int::one()));
    assert!(!AlgebraicCarrier::ExactInt.supports_exact_scale(&Int::zero()));
    assert!(!AlgebraicCarrier::StrictIeeeF64.supports_exact_scale(&Int::one()));

    // Coprime moduli succeed (mod 7 coprime to both 2 and 6; mod 9 coprime to 2).
    assert!(
        verify_and_lower_bilinear(
            BilinearSchemeKind::DeGrooteQuat8Mul,
            &AlgebraicCarrier::ModRing { modulus: 9 },
            16,
            &policy
        )
        .is_ok()
    );
    assert!(
        verify_and_lower_bilinear(
            BilinearSchemeKind::ToomCook3Way,
            &AlgebraicCarrier::ModRing { modulus: 7 },
            16,
            &policy
        )
        .is_ok()
    );

    // Forged/corrupted BilinearCert fails verification immediately.
    let mut forged = strassen_winograd_2x2_cert();
    forged.w[0].value = Int::from(99);
    let err_forged = verify_custom_bilinear_cert(
        &forged,
        BilinearSchemeKind::StrassenWinograd2x2,
        &AlgebraicCarrier::ExactInt,
        &policy,
    );
    assert!(matches!(
        err_forged,
        Err(BilinearLowerError::CertVerification(_))
    ));

    // verify_custom_bilinear_cert also rejects StrictIeeeF32 and ApproxFloat carriers.
    let clean = gauss_complex_cert();
    assert!(matches!(
        verify_custom_bilinear_cert(
            &clean,
            BilinearSchemeKind::GaussComplex3Mul,
            &AlgebraicCarrier::StrictIeeeF32,
            &policy
        ),
        Err(BilinearLowerError::StrictFloatForbidden { .. })
    ));
    let dummy_spec = FloatStrassenSpec {
        format: FpFormat::F64,
        budget: ErrorBudget::Abs(rat_frac(1, 1_000_000)),
        a_domain: iv(-1, 1),
        b_domain: iv(-1, 1),
    };
    assert!(matches!(
        verify_custom_bilinear_cert(
            &clean,
            BilinearSchemeKind::GaussComplex3Mul,
            &AlgebraicCarrier::ApproxFloat(dummy_spec),
            &policy
        ),
        Err(BilinearLowerError::ApproxFloatUnsupportedScheme { .. })
    ));
    Ok(())
}

#[test]
fn strassen_crossover_strict_float_and_fptaylor_approx_gating() -> TestRes {
    let policy = BilinearLoweringPolicy::standard(64, false);

    // Below @equivalent crossover -> KeepSchoolbook.
    let small = verify_and_lower_bilinear(
        BilinearSchemeKind::StrassenWinograd2x2,
        &AlgebraicCarrier::ExactInt,
        32,
        &policy,
    )?;
    assert!(matches!(
        small,
        BilinearLoweringDecision::KeepSchoolbook {
            reason: SchoolbookReason::BelowEquivalentCrossover,
            problem_size: 32,
            crossover_n: 64,
            ..
        }
    ));

    // Strict IEEE floats are ALWAYS refused (no silent Strassen on default f64/f32).
    for strict in [
        AlgebraicCarrier::StrictIeeeF64,
        AlgebraicCarrier::StrictIeeeF32,
    ] {
        assert_eq!(
            strict.tag(),
            if strict == AlgebraicCarrier::StrictIeeeF64 {
                5
            } else {
                6
            }
        );
        let err = verify_and_lower_bilinear(
            BilinearSchemeKind::StrassenWinograd2x2,
            &strict,
            128,
            &policy,
        );
        assert!(matches!(
            err,
            Err(BilinearLowerError::StrictFloatForbidden { .. })
        ));
    }

    // @approx f64 Strassen with FPTaylor verification succeeds (Abs, Rel on positive domain, Both).
    let f64_abs_spec = FloatStrassenSpec {
        format: FpFormat::F64,
        budget: ErrorBudget::Abs(rat_frac(1, 1_000_000_000)),
        a_domain: iv(-2, 2),
        b_domain: iv(-2, 2),
    };
    let small_policy = BilinearLoweringPolicy::standard(2, false);
    let tile = verify_float_strassen_fptaylor(&f64_abs_spec, &small_policy)?;
    let mut relaxed = f64_abs_spec.clone();
    relaxed.budget = ErrorBudget::Abs(Rat::one());
    assert_ne!(
        tile.bundle_digest,
        verify_float_strassen_fptaylor(&relaxed, &small_policy)?.bundle_digest
    );
    assert!(matches!(
        verify_float_strassen_fptaylor_for_size(&relaxed, 1, &small_policy),
        Err(BilinearLowerError::InvalidProblemSize { size: 1 })
    ));
    let lower_mod = |modulus| {
        verify_and_lower_bilinear(
            BilinearSchemeKind::StrassenWinograd2x2,
            &AlgebraicCarrier::ModRing { modulus },
            2,
            &small_policy,
        )
    };
    assert_ne!(lower_mod(7)?, lower_mod(11)?);
    let dec_f64 = verify_and_lower_bilinear(
        BilinearSchemeKind::StrassenWinograd2x2,
        &AlgebraicCarrier::ApproxFloat(f64_abs_spec.clone()),
        128,
        &policy,
    )?;
    let BilinearLoweringDecision::LowerToScheme {
        float_bundle: Some(bundle_f64),
        rank_count,
        ..
    } = dec_f64
    else {
        return Err("expected LowerToScheme with FPTaylor bundle".into());
    };
    assert_eq!(rank_count, 7);
    assert_eq!(bundle_f64.format, FpFormat::F64);
    assert!(bundle_f64.max_abs_error > Rat::zero());
    assert!(bundle_f64.max_abs_error <= rat_frac(1, 1_000_000_000));
    assert_eq!(bundle_f64.max_rel_error, None); // 0 in [-2, 2]

    // Well-separated positive domain [10, 11] avoids Strassen subtraction zero-enclosure,
    // yielding finite proved relative error under Both & Rel budgets!
    let f32_both_spec = FloatStrassenSpec {
        format: FpFormat::F32,
        budget: ErrorBudget::Both {
            abs: rat_frac(1, 10),
            rel: rat_frac(1, 1_000),
        },
        a_domain: iv(10, 11),
        b_domain: iv(10, 11),
    };
    let bundle_f32 = verify_float_strassen_fptaylor(&f32_both_spec, &policy)?;
    assert_eq!(bundle_f32.format, FpFormat::F32);
    assert!(bundle_f32.max_rel_error.is_some());

    let f64_rel_spec = FloatStrassenSpec {
        format: FpFormat::F64,
        budget: ErrorBudget::Rel(rat_frac(1, 1_000_000_000)),
        a_domain: iv(10, 11),
        b_domain: iv(10, 11),
    };
    let bundle_rel = verify_float_strassen_fptaylor(&f64_rel_spec, &policy)?;
    assert!(bundle_rel.max_rel_error.is_some());

    // Direct DAG construction check across all 4 entries.
    for entry_idx in 0..4 {
        let dag = build_strassen_winograd_entry_dag(entry_idx, FpFormat::F64, &iv(1, 2), &iv(1, 2));
        assert!(dag.nodes.len() >= 25);
    }

    // Negative controls:
    // (a) @cryptosafe forbids @approx float Strassen
    let crypto_policy = BilinearLoweringPolicy::standard(64, true);
    assert!(matches!(
        verify_float_strassen_fptaylor(&f64_abs_spec, &crypto_policy),
        Err(BilinearLowerError::CryptosafeApproxForbidden)
    ));
    // (b) budget < unit roundoff u rejected
    let sub_u_spec = FloatStrassenSpec {
        format: FpFormat::F32,
        budget: ErrorBudget::Abs(rat_frac(1, 1_000_000_000)),
        a_domain: iv(1, 2),
        b_domain: iv(1, 2),
    };
    assert!(matches!(
        verify_float_strassen_fptaylor(&sub_u_spec, &policy),
        Err(BilinearLowerError::BudgetBelowUnitRoundoff {
            format: FpFormat::F32
        })
    ));
    // (c) budget >= u but smaller than actual Strassen rounding error rejected by FPTaylor
    let too_tight_spec = FloatStrassenSpec {
        format: FpFormat::F32,
        budget: ErrorBudget::Abs(FpFormat::F32.unit_roundoff()),
        a_domain: iv(-10, 10),
        b_domain: iv(-10, 10),
    };
    assert!(matches!(
        verify_float_strassen_fptaylor(&too_tight_spec, &policy),
        Err(BilinearLowerError::FpTaylorVerification(_))
    ));
    // (d) unsupported float format (F16) rejected
    let f16_spec = FloatStrassenSpec {
        format: FpFormat::F16,
        budget: ErrorBudget::Abs(rat_frac(1, 10)),
        a_domain: iv(1, 2),
        b_domain: iv(1, 2),
    };
    assert!(matches!(
        verify_float_strassen_fptaylor(&f16_spec, &policy),
        Err(BilinearLowerError::UnsupportedFloatFormat {
            format: FpFormat::F16
        })
    ));
    // (e) @approx on non-Strassen scheme rejected, and @cryptosafe / < u fail closed even below crossover
    assert!(matches!(
        verify_and_lower_bilinear(
            BilinearSchemeKind::GaussComplex3Mul,
            &AlgebraicCarrier::ApproxFloat(f64_abs_spec.clone()),
            128,
            &policy
        ),
        Err(BilinearLowerError::ApproxFloatUnsupportedScheme { .. })
    ));
    assert!(matches!(
        verify_and_lower_bilinear(
            BilinearSchemeKind::StrassenWinograd2x2,
            &AlgebraicCarrier::ApproxFloat(f64_abs_spec),
            16,
            &crypto_policy
        ),
        Err(BilinearLowerError::CryptosafeApproxForbidden)
    ));
    assert!(matches!(
        verify_and_lower_bilinear(
            BilinearSchemeKind::StrassenWinograd2x2,
            &AlgebraicCarrier::ApproxFloat(sub_u_spec),
            16,
            &policy
        ),
        Err(BilinearLowerError::BudgetBelowUnitRoundoff {
            format: FpFormat::F32
        })
    ));
    Ok(())
}

#[test]
fn complexity_floors_and_problem_size_guards_fail_closed() {
    let mut p_rank = BilinearLoweringPolicy::standard(64, false);
    p_rank.allow_tensor_rank_search = true;
    assert!(matches!(
        p_rank.validate(),
        Err(BilinearLowerError::ComplexityFloorViolation { .. })
    ));

    let mut p_border = BilinearLoweringPolicy::standard(64, false);
    p_border.allow_border_rank = true;
    assert!(matches!(
        p_border.validate(),
        Err(BilinearLowerError::ComplexityFloorViolation { .. })
    ));

    let p_small = BilinearLoweringPolicy::standard(1, false);
    assert!(matches!(
        p_small.validate(),
        Err(BilinearLowerError::ComplexityFloorViolation { .. })
    ));

    let p_galactic = BilinearLoweringPolicy::standard(MAX_ZED_COLLECTION_LEN + 1, false);
    assert!(matches!(
        p_galactic.validate(),
        Err(BilinearLowerError::ComplexityFloorViolation { .. })
    ));

    let valid = BilinearLoweringPolicy::standard(64, false);
    assert!(matches!(
        verify_and_lower_bilinear(
            BilinearSchemeKind::GaussComplex3Mul,
            &AlgebraicCarrier::ExactInt,
            0,
            &valid
        ),
        Err(BilinearLowerError::InvalidProblemSize { size: 0 })
    ));
    assert!(matches!(
        verify_and_lower_bilinear(
            BilinearSchemeKind::GaussComplex3Mul,
            &AlgebraicCarrier::ExactInt,
            MAX_ZED_COLLECTION_LEN + 1,
            &valid
        ),
        Err(BilinearLowerError::InvalidProblemSize { .. })
    ));
    assert_eq!(BilinearSchemeKind::ALL.len(), 5);
}

#[test]
fn end_to_end_certified_bilinear_to_codegen_jit_execution() -> TestRes {
    let policy = BilinearLoweringPolicy::standard(64, false);

    // 1. Exact i64 Gauss, Karatsuba, de Groote, Strassen certified in zed-opt -> JIT in zed-codegen
    let i64_cases = [
        (
            BilinearSchemeKind::GaussComplex3Mul,
            BilinearKernelKind::GaussComplexI64,
            "e2e_gauss_i64",
        ),
        (
            BilinearSchemeKind::DeGrooteQuat8Mul,
            BilinearKernelKind::DeGrooteQuatI64,
            "e2e_degroote_i64",
        ),
        (
            BilinearSchemeKind::Karatsuba2Limb,
            BilinearKernelKind::Karatsuba2LimbI64,
            "e2e_karatsuba_i64",
        ),
        (
            BilinearSchemeKind::StrassenWinograd2x2,
            BilinearKernelKind::StrassenWinograd2x2I64,
            "e2e_strassen_i64",
        ),
    ];

    for (scheme, kkind, sym) in i64_cases {
        let dec = verify_and_lower_bilinear(scheme, &AlgebraicCarrier::ExactInt, 128, &policy)?;
        assert!(matches!(
            dec,
            BilinearLoweringDecision::LowerToScheme { .. }
        ));
        let plan = plan_bilinear_kernel(sym, kkind, TargetKind::X86_64Avx2, false, false)?;
        let jit = compile_approx_kernel_jit(&plan, OptLevel::Speed)?;
        match kkind {
            BilinearKernelKind::GaussComplexI64 => {
                let a = [7i64, -5, 13, 29];
                let b = [3i64, 11, -17, 19];
                let mut out = [0i64; 4];
                exec_bilinear_i64_jit(&jit, &a, &b, &mut out)?;
                assert_eq!(&out[0..2], &eval_gauss_complex_i64_ref([7, -5], [3, 11]));
                assert_eq!(&out[2..4], &eval_gauss_complex_i64_ref([13, 29], [-17, 19]));
            }
            BilinearKernelKind::DeGrooteQuatI64 => {
                let a = [2i64, -3, 5, -7];
                let b = [11i64, 13, -17, 19];
                let mut out = [0i64; 4];
                exec_bilinear_i64_jit(&jit, &a, &b, &mut out)?;
                assert_eq!(out, eval_de_groote_quat_i64_ref(a, b));
            }
            BilinearKernelKind::Karatsuba2LimbI64 => {
                let a = [4i64, -9];
                let b = [6i64, 5];
                let mut out = [0i64; 3];
                exec_bilinear_i64_jit(&jit, &a, &b, &mut out)?;
                assert_eq!(out, eval_karatsuba_2limb_i64_ref(a, b));
            }
            BilinearKernelKind::StrassenWinograd2x2I64 => {
                let a = [3i64, -4, 5, 6];
                let b = [-2i64, 7, 8, -9];
                let mut out = [0i64; 4];
                exec_bilinear_i64_jit(&jit, &a, &b, &mut out)?;
                assert_eq!(out, eval_strassen_2x2_i64_ref(a, b));
            }
            _ => {}
        }
    }

    // 2. @approx f64 & f32 Strassen certified by FPTaylor -> JIT execution strictly within proved error bound!
    let f64_spec = FloatStrassenSpec {
        format: FpFormat::F64,
        budget: ErrorBudget::Abs(rat_frac(1, 1_000_000_000)),
        a_domain: iv(-2, 2),
        b_domain: iv(-2, 2),
    };
    let dec64 = verify_and_lower_bilinear(
        BilinearSchemeKind::StrassenWinograd2x2,
        &AlgebraicCarrier::ApproxFloat(f64_spec),
        128,
        &policy,
    )?;
    assert!(matches!(
        dec64,
        BilinearLoweringDecision::LowerToScheme {
            float_bundle: Some(_),
            ..
        }
    ));
    let plan64 = plan_bilinear_kernel(
        "e2e_strassen_f64",
        BilinearKernelKind::StrassenWinograd2x2F64,
        TargetKind::X86_64Avx2,
        true,
        false,
    )?;
    let jit64 = compile_approx_kernel_jit(&plan64, OptLevel::Speed)?;
    let a64 = [1.25f64, -1.75, 0.5, 1.875];
    let b64 = [-0.625f64, 1.125, -1.5, 0.75];
    let mut out64 = [0.0f64; 4];
    exec_bilinear_f64_jit(&jit64, &a64, &b64, &mut out64)?;
    let ref64 = eval_strassen_2x2_f64_ref(a64, b64);
    for i in 0..4 {
        assert!((out64[i] - ref64[i]).abs() <= 1e-9);
    }

    let plan32 = plan_bilinear_kernel(
        "e2e_strassen_f32",
        BilinearKernelKind::StrassenWinograd2x2F32,
        TargetKind::X86_64Avx2,
        true,
        false,
    )?;
    let jit32 = compile_approx_kernel_jit(&plan32, OptLevel::Speed)?;
    let a32 = [1.25f32, -1.75, 0.5, 1.875];
    let b32 = [-0.625f32, 1.125, -1.5, 0.75];
    let mut out32 = [0.0f32; 4];
    exec_bilinear_f32_jit(&jit32, &a32, &b32, &mut out32)?;
    let ref32 = eval_strassen_2x2_f32_ref(a32, b32);
    for i in 0..4 {
        assert!((out32[i] - ref32[i]).abs() <= 1e-4);
    }
    Ok(())
}

#[test]
fn forged_approx_plans_and_raw_nan_domains_fail_closed() -> TestRes {
    let avx2 = TargetKind::X86_64Avx2;
    let bad_dom = ApproxDomain {
        lo: f64::NEG_INFINITY,
        hi: 0.0,
    };
    assert!(matches!(
        select_remez_plan(
            "bad_dom_r",
            RemezSpec {
                func: RemezFuncKind::Exp,
                float_kind: ApproxFloatKind::F64,
                domain: bad_dom,
                budget: ApproxBudget::Rel(1e-3),
                scheme: PolyEvalScheme::Horner,
            },
            avx2,
            false
        ),
        Err(ApproxMathError::InvalidDomain { .. })
    ));
    assert!(matches!(
        synthesize_pwl_lut(
            "bad_dom_p",
            RemezFuncKind::Exp,
            ApproxFloatKind::F64,
            ApproxDomain {
                lo: f64::NAN,
                hi: f64::NAN,
            },
            ApproxBudget::Abs(1e-2),
            avx2,
            false
        ),
        Err(ApproxMathError::InvalidDomain { .. })
    ));

    let dom = ApproxDomain::new(-0.2, 0.2)?;
    let base_remez = select_remez_plan(
        "ok_r",
        RemezSpec {
            func: RemezFuncKind::Exp,
            float_kind: ApproxFloatKind::F64,
            domain: dom,
            budget: ApproxBudget::Abs(1e-3),
            scheme: PolyEvalScheme::Horner,
        },
        avx2,
        false,
    )?;
    let mut p = base_remez.clone();
    p.symbol = "1bad".to_string();
    assert!(matches!(
        compile_approx_kernel_jit(&p, OptLevel::Speed),
        Err(ApproxMathError::InvalidSymbol { .. })
    ));
    assert!(matches!(
        emit_approx_kernel_object(&p, OptLevel::Speed),
        Err(ApproxMathError::InvalidSymbol { .. })
    ));
    assert!(matches!(
        inspect_approx_kernel_codegen(&p, OptLevel::Speed),
        Err(ApproxMathError::InvalidSymbol { .. })
    ));
    let mut p = base_remez.clone();
    p.is_cryptosafe = true;
    assert!(matches!(
        compile_approx_kernel_jit(&p, OptLevel::Speed),
        Err(ApproxMathError::CryptosafeApproxForbidden)
    ));
    let mut p = base_remez.clone();
    if let ApproxMathOp::RemezPoly { domain, .. } = &mut p.op {
        domain.lo = f64::NAN;
    }
    assert!(matches!(
        compile_approx_kernel_jit(&p, OptLevel::Speed),
        Err(ApproxMathError::InvalidDomain { .. })
    ));
    let mut p = base_remez.clone();
    if let ApproxMathOp::RemezPoly { coeffs_bits, .. } = &mut p.op {
        coeffs_bits.clear();
    }
    assert!(matches!(
        compile_approx_kernel_jit(&p, OptLevel::Speed),
        Err(ApproxMathError::SliceLengthMismatch {
            expected: 1,
            got: 0
        })
    ));
    let mut p = base_remez;
    if let ApproxMathOp::RemezPoly { coeffs_bits, .. } = &mut p.op {
        coeffs_bits[0] = f64::NAN.to_bits();
    }
    assert!(matches!(
        compile_approx_kernel_jit(&p, OptLevel::Speed),
        Err(ApproxMathError::InvalidBudget { .. })
    ));

    let base_pwl = synthesize_pwl_lut(
        "ok_p",
        RemezFuncKind::Exp,
        ApproxFloatKind::F64,
        dom,
        ApproxBudget::Abs(1e-2),
        avx2,
        false,
    )?;
    let mut p = base_pwl.clone();
    p.is_cryptosafe = true;
    assert!(matches!(
        compile_approx_kernel_jit(&p, OptLevel::Speed),
        Err(ApproxMathError::CryptosafeApproxForbidden)
    ));
    let mut p = base_pwl.clone();
    if let ApproxMathOp::PwlLut { domain, .. } = &mut p.op {
        domain.hi = f64::INFINITY;
    }
    assert!(matches!(
        compile_approx_kernel_jit(&p, OptLevel::Speed),
        Err(ApproxMathError::InvalidDomain { .. })
    ));
    let mut p = base_pwl.clone();
    if let ApproxMathOp::PwlLut { table, .. } = &mut p.op {
        table.segments = 0;
    }
    assert!(matches!(
        compile_approx_kernel_jit(&p, OptLevel::Speed),
        Err(ApproxMathError::SliceLengthMismatch { .. })
    ));
    let mut p = base_pwl.clone();
    if let ApproxMathOp::PwlLut { table, .. } = &mut p.op {
        table.segments = 5000;
    }
    assert!(matches!(
        compile_approx_kernel_jit(&p, OptLevel::Speed),
        Err(ApproxMathError::SliceLengthMismatch { .. })
    ));
    let mut p = base_pwl.clone();
    if let ApproxMathOp::PwlLut { table, .. } = &mut p.op {
        table.entries_f64.clear();
    }
    assert!(matches!(
        compile_approx_kernel_jit(&p, OptLevel::Speed),
        Err(ApproxMathError::SliceLengthMismatch { .. })
    ));
    let mut p = base_pwl.clone();
    if let ApproxMathOp::PwlLut { table, .. } = &mut p.op {
        table.entries_f32.clear();
    }
    assert!(matches!(
        compile_approx_kernel_jit(&p, OptLevel::Speed),
        Err(ApproxMathError::SliceLengthMismatch { .. })
    ));
    let mut p = base_pwl.clone();
    if let ApproxMathOp::PwlLut { table, .. } = &mut p.op {
        table.lo = f64::NAN;
    }
    assert!(matches!(
        compile_approx_kernel_jit(&p, OptLevel::Speed),
        Err(ApproxMathError::InvalidDomain { .. })
    ));
    let mut p = base_pwl;
    if let ApproxMathOp::PwlLut { table, .. } = &mut p.op {
        table.inv_step = f64::INFINITY;
    }
    assert!(matches!(
        compile_approx_kernel_jit(&p, OptLevel::Speed),
        Err(ApproxMathError::InvalidDomain { .. })
    ));

    let base_nr = select_newton_plan(
        "ok_n",
        NewtonFuncKind::Rcp,
        ApproxFloatKind::F64,
        ApproxBudget::Rel(1e-3),
        avx2,
        false,
    )?;
    let mut p = base_nr.clone();
    p.is_cryptosafe = true;
    assert!(matches!(
        compile_approx_kernel_jit(&p, OptLevel::Speed),
        Err(ApproxMathError::CryptosafeApproxForbidden)
    ));
    let mut p = base_nr;
    if let ApproxMathOp::NewtonRefine { strategy, .. } = &mut p.op {
        *strategy = NewtonStrategy::Refined { iterations: 9 };
    }
    assert!(matches!(
        compile_approx_kernel_jit(&p, OptLevel::Speed),
        Err(ApproxMathError::InvalidBudget { .. })
    ));

    let base_bl = plan_bilinear_kernel(
        "ok_b",
        BilinearKernelKind::StrassenWinograd2x2F64,
        avx2,
        true,
        false,
    )?;
    let mut p = base_bl.clone();
    p.is_cryptosafe = true;
    assert!(matches!(
        compile_approx_kernel_jit(&p, OptLevel::Speed),
        Err(ApproxMathError::CryptosafeApproxForbidden)
    ));
    let mut p = base_bl;
    if let ApproxMathOp::Bilinear { approx_opt_in, .. } = &mut p.op {
        *approx_opt_in = false;
    }
    assert!(matches!(
        compile_approx_kernel_jit(&p, OptLevel::Speed),
        Err(ApproxMathError::StrictFloatBilinearForbidden { .. })
    ));
    Ok(())
}
