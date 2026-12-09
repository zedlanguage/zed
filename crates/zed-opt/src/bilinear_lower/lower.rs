//! Fail-closed `BilinearCert` exact-ring lowering and `@approx` + `FPTaylor`-checked
//! floating-point Strassen–Winograd verifier (`R7-02b/approx-math`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Hasher};
use zed_num::{Int, Rat};
use zed_verify::fptaylor::{
    ErrorBudget, FpFormat, FpNode, FpOp, FpTaylorCert, FpTaylorDag, RatInterval, certify_fptaylor,
    verify_fptaylor_cert, verify_fptaylor_dag,
};
use zed_verify::{BilinearCert, BilinearReport, RingScope, verify_bilinear_cert};

use super::strassen_rec::{check_recursive_budget, recursive_strassen_error_bounds};

use super::templates::{checked_in_template_cert, strassen_winograd_2x2_cert};
use super::types::{
    AlgebraicCarrier, BILINEAR_LOWER_DOMAIN, BilinearLowerError, BilinearLoweringDecision,
    BilinearLoweringPolicy, BilinearSchemeKind, FLOAT_STRASSEN_DOMAIN, FloatStrassenCertBundle,
    FloatStrassenSpec, MAX_ZED_COLLECTION_LEN, SchoolbookReason,
};

fn validate_approx_budget_ge_unit(
    format: FpFormat,
    budget: &ErrorBudget,
) -> Result<(), BilinearLowerError> {
    if !matches!(format, FpFormat::F32 | FpFormat::F64) {
        return Err(BilinearLowerError::UnsupportedFloatFormat { format });
    }
    let u = format.unit_roundoff();
    let ok = match budget {
        ErrorBudget::Abs(a) => *a >= u,
        ErrorBudget::Rel(r) => *r >= u,
        ErrorBudget::Both { abs, rel } => *abs >= u && *rel >= u,
    };
    if !ok {
        return Err(BilinearLowerError::BudgetBelowUnitRoundoff { format });
    }
    Ok(())
}

/// Constructs the exact topologically ordered [`FpTaylorDag`] for output entry
/// `entry_idx` (`0..4`: `c00, c01, c10, c11`) of 2x2 Strassen–Winograd matrix
/// multiplication in `format` over bounded intervals `a_dom` and `b_dom`.
#[must_use]
pub fn build_strassen_winograd_entry_dag(
    entry_idx: usize,
    format: FpFormat,
    a_dom: &RatInterval,
    b_dom: &RatInterval,
) -> FpTaylorDag {
    let mut dag = FpTaylorDag::new();
    let a: [u32; 4] = std::array::from_fn(|i| {
        dag.push(FpNode::new(
            FpOp::Input {
                index: i as u32,
                domain: a_dom.clone(),
            },
            format,
        ))
    });
    let b: [u32; 4] = std::array::from_fn(|i| {
        dag.push(FpNode::new(
            FpOp::Input {
                index: (i + 4) as u32,
                domain: b_dom.clone(),
            },
            format,
        ))
    });
    let [a0, a1, a2, a3] = a;
    let [b0, b1, b2, b3] = b;

    // Winograd 15-addition schedule (matching strassen_winograd_2x2_cert 1-to-1).
    let s1 = dag.push(FpNode::new(FpOp::Add(a2, a3), format));
    let s2 = dag.push(FpNode::new(FpOp::Sub(s1, a0), format));
    let s3 = dag.push(FpNode::new(FpOp::Sub(a0, a2), format));
    let s4 = dag.push(FpNode::new(FpOp::Sub(a1, s2), format));

    let t1 = dag.push(FpNode::new(FpOp::Sub(b1, b0), format));
    let t2 = dag.push(FpNode::new(FpOp::Sub(b3, t1), format));
    let t3 = dag.push(FpNode::new(FpOp::Sub(b3, b1), format));
    let t4 = dag.push(FpNode::new(FpOp::Sub(t2, b2), format));

    let p0 = dag.push(FpNode::new(FpOp::Mul(a0, b0), format));
    let p1 = dag.push(FpNode::new(FpOp::Mul(a1, b2), format));
    let p2 = dag.push(FpNode::new(FpOp::Mul(s1, t1), format));
    let p3 = dag.push(FpNode::new(FpOp::Mul(s2, t2), format));
    let p4 = dag.push(FpNode::new(FpOp::Mul(s3, t3), format));
    let p5 = dag.push(FpNode::new(FpOp::Mul(s4, b3), format));
    let p6 = dag.push(FpNode::new(FpOp::Mul(a3, t4), format));

    let u2 = dag.push(FpNode::new(FpOp::Add(p0, p3), format));
    match entry_idx {
        0 => {
            let _ = dag.push(FpNode::new(FpOp::Add(p0, p1), format));
        }
        1 => {
            let u4 = dag.push(FpNode::new(FpOp::Add(u2, p2), format));
            let _ = dag.push(FpNode::new(FpOp::Add(u4, p5), format));
        }
        2 => {
            let u3 = dag.push(FpNode::new(FpOp::Add(u2, p4), format));
            let _ = dag.push(FpNode::new(FpOp::Sub(u3, p6), format));
        }
        _ => {
            let u3 = dag.push(FpNode::new(FpOp::Add(u2, p4), format));
            let _ = dag.push(FpNode::new(FpOp::Add(u3, p2), format));
        }
    }
    dag
}

fn certify_strassen_entry(
    entry_idx: usize,
    spec: &FloatStrassenSpec,
) -> Result<(FpTaylorCert, Rat, Option<Rat>), BilinearLowerError> {
    let dag =
        build_strassen_winograd_entry_dag(entry_idx, spec.format, &spec.a_domain, &spec.b_domain);
    let report = verify_fptaylor_dag(&dag, &spec.budget)?;
    let cert = certify_fptaylor(&dag, spec.budget.clone())?;
    let _ = verify_fptaylor_cert(&dag, &cert)?;
    Ok((cert, report.total_abs_error, report.total_rel_error))
}

/// Independently verifies `@approx` float Strassen–Winograd for a single `2x2`
/// scalar tile (`problem_size = 2`) by replaying both the exact `BilinearCert`
/// and 4 `zed-verify::fptaylor` DAG error-bound proofs (`c0..c3`).
pub fn verify_float_strassen_fptaylor(
    spec: &FloatStrassenSpec,
    policy: &BilinearLoweringPolicy,
) -> Result<FloatStrassenCertBundle, BilinearLowerError> {
    verify_float_strassen_fptaylor_for_size(spec, 2, policy)
}

/// Independently verifies `@approx` float Strassen–Winograd for an arbitrary
/// `problem_size x problem_size` matrix multiplication (`2 <= problem_size <= 2^48`)
/// by replaying the `BilinearCert` + 4 `2x2` `FPTaylor` DAG proofs AND certifying
/// the exact rational multi-level recursive Winograd error bound against `spec.budget`.
pub fn verify_float_strassen_fptaylor_for_size(
    spec: &FloatStrassenSpec,
    problem_size: u64,
    policy: &BilinearLoweringPolicy,
) -> Result<FloatStrassenCertBundle, BilinearLowerError> {
    policy.validate()?;
    if !(2..=MAX_ZED_COLLECTION_LEN).contains(&problem_size) {
        return Err(BilinearLowerError::InvalidProblemSize { size: problem_size });
    }
    if policy.is_cryptosafe {
        return Err(BilinearLowerError::CryptosafeApproxForbidden);
    }
    validate_approx_budget_ge_unit(spec.format, &spec.budget)?;

    let bcert = strassen_winograd_2x2_cert();
    let breport = verify_bilinear_cert(&bcert)?;

    let (c0, a0, r0) = certify_strassen_entry(0, spec)?;
    let (c1, a1, r1) = certify_strassen_entry(1, spec)?;
    let (c2, a2, r2) = certify_strassen_entry(2, spec)?;
    let (c3, a3, r3) = certify_strassen_entry(3, spec)?;

    let mut max_abs = a0;
    for a in [a1, a2, a3] {
        if a > max_abs {
            max_abs = a;
        }
    }
    let mut max_rel = r0;
    for r in [r1, r2, r3] {
        max_rel = match (max_rel, r) {
            (Some(cur), Some(val)) => Some(if val > cur { val } else { cur }),
            _ => None,
        };
    }

    if problem_size > 2 {
        let (rec_abs, rec_rel) = recursive_strassen_error_bounds(
            spec,
            problem_size,
            policy.strassen_crossover_n,
            &max_abs,
        )?;
        check_recursive_budget(spec, &rec_abs, rec_rel.as_ref())?;
        max_abs = rec_abs;
        max_rel = rec_rel;
    }

    let entry_certs = [c0, c1, c2, c3];
    let mut h = Hasher::with_domain(FLOAT_STRASSEN_DOMAIN);
    h.write_u8(u8::from(matches!(spec.format, FpFormat::F64)));
    if problem_size > 2 {
        h.write_u64(problem_size);
        h.write_u64(policy.strassen_crossover_n);
    }
    h.write_bytes(breport.cert_digest.as_bytes());
    for c in &entry_certs {
        h.write_bytes(zed_verify::fptaylor::fptaylor_cert_digest(c).as_bytes());
    }
    h.write_str(&max_abs.to_string());
    if let Some(rel) = &max_rel {
        h.write_str(&rel.to_string());
    }
    let bundle_digest = *h.finish().as_bytes();
    Ok(FloatStrassenCertBundle {
        format: spec.format,
        bilinear_cert_digest: breport.cert_digest,
        entry_certs,
        max_abs_error: max_abs,
        max_rel_error: max_rel,
        bundle_digest,
    })
}

fn digest_lower_decision(
    scheme: BilinearSchemeKind,
    carrier: &AlgebraicCarrier,
    problem_size: u64,
    cert_digest: Digest,
    bundle_digest: Option<[u8; 32]>,
) -> [u8; 32] {
    let mut h = Hasher::with_domain(BILINEAR_LOWER_DOMAIN);
    h.write_bytes(&[1, scheme.tag(), carrier.tag()]);
    if let AlgebraicCarrier::ModRing { modulus } = carrier {
        h.write_u64(*modulus);
    }
    h.write_u64(problem_size);
    h.write_bytes(cert_digest.as_bytes());
    if let Some(bd) = bundle_digest {
        h.write_u8(1);
        h.write_bytes(&bd);
    } else {
        h.write_u8(0);
    }
    *h.finish().as_bytes()
}

fn digest_schoolbook_decision(problem_size: u64, crossover_n: u64) -> [u8; 32] {
    let mut h = Hasher::with_domain(BILINEAR_LOWER_DOMAIN);
    h.write_u8(2);
    h.write_u64(problem_size);
    h.write_u64(crossover_n);
    *h.finish().as_bytes()
}

/// Verifies an arbitrary caller-supplied [`BilinearCert`] through
/// `zed_verify::verify_bilinear_cert` and checks exact carrier ring compatibility.
pub fn verify_custom_bilinear_cert(
    cert: &BilinearCert,
    scheme: BilinearSchemeKind,
    carrier: &AlgebraicCarrier,
    policy: &BilinearLoweringPolicy,
) -> Result<BilinearReport, BilinearLowerError> {
    policy.validate()?;
    let report = verify_bilinear_cert(cert)?;
    match carrier {
        AlgebraicCarrier::StrictIeeeF64 | AlgebraicCarrier::StrictIeeeF32 => {
            return Err(BilinearLowerError::StrictFloatForbidden { scheme });
        }
        AlgebraicCarrier::ApproxFloat(_) => {
            return Err(BilinearLowerError::ApproxFloatUnsupportedScheme { scheme });
        }
        _ => {}
    }
    let required_scale = match &report.ring_scope {
        RingScope::AllCommutativeRings => Int::one(),
        RingScope::RequiresInvertibleScale(d) => d.clone(),
    };
    if !carrier.supports_exact_scale(&required_scale) {
        return Err(BilinearLowerError::RingIncompatibility {
            scheme,
            required_scale,
        });
    }
    Ok(report)
}

/// Independently replays the checked-in [`BilinearCert`] for `scheme` via
/// `zed_verify::verify_bilinear_cert`, enforces complexity floors, ring scope,
/// `@equivalent` Strassen crossover, strict IEEE float protection, and (for
/// `@approx` float Strassen) `FPTaylor` error-bound verification.
pub fn verify_and_lower_bilinear(
    scheme: BilinearSchemeKind,
    carrier: &AlgebraicCarrier,
    problem_size: u64,
    policy: &BilinearLoweringPolicy,
) -> Result<BilinearLoweringDecision, BilinearLowerError> {
    policy.validate()?;
    if !(2..=MAX_ZED_COLLECTION_LEN).contains(&problem_size) {
        return Err(BilinearLowerError::InvalidProblemSize { size: problem_size });
    }
    if matches!(
        carrier,
        AlgebraicCarrier::StrictIeeeF64 | AlgebraicCarrier::StrictIeeeF32
    ) {
        return Err(BilinearLowerError::StrictFloatForbidden { scheme });
    }
    if let AlgebraicCarrier::ApproxFloat(spec) = carrier {
        if !matches!(scheme, BilinearSchemeKind::StrassenWinograd2x2) {
            return Err(BilinearLowerError::ApproxFloatUnsupportedScheme { scheme });
        }
        if policy.is_cryptosafe {
            return Err(BilinearLowerError::CryptosafeApproxForbidden);
        }
        validate_approx_budget_ge_unit(spec.format, &spec.budget)?;
    }
    if matches!(scheme, BilinearSchemeKind::StrassenWinograd2x2)
        && problem_size < policy.strassen_crossover_n
    {
        return Ok(BilinearLoweringDecision::KeepSchoolbook {
            reason: SchoolbookReason::BelowEquivalentCrossover,
            problem_size,
            crossover_n: policy.strassen_crossover_n,
            decision_digest: digest_schoolbook_decision(problem_size, policy.strassen_crossover_n),
        });
    }

    if let AlgebraicCarrier::ApproxFloat(spec) = carrier {
        let bundle = verify_float_strassen_fptaylor_for_size(spec, problem_size, policy)?;
        let cert_digest = bundle.bilinear_cert_digest;
        let decision_digest = digest_lower_decision(
            scheme,
            carrier,
            problem_size,
            cert_digest,
            Some(bundle.bundle_digest),
        );
        return Ok(BilinearLoweringDecision::LowerToScheme {
            scheme,
            cert_digest,
            rank_count: scheme.expected_rank(),
            scale_denom: Int::one(),
            ring_scope: RingScope::AllCommutativeRings,
            float_bundle: Some(Box::new(bundle)),
            decision_digest,
        });
    }

    let cert = checked_in_template_cert(scheme);
    let report = verify_custom_bilinear_cert(&cert, scheme, carrier, policy)?;
    let decision_digest =
        digest_lower_decision(scheme, carrier, problem_size, report.cert_digest, None);
    Ok(BilinearLoweringDecision::LowerToScheme {
        scheme,
        cert_digest: report.cert_digest,
        rank_count: report.rank_count,
        scale_denom: cert.scale,
        ring_scope: report.ring_scope,
        float_bundle: None,
        decision_digest,
    })
}
