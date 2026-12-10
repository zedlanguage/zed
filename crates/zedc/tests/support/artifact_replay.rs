//! Proof summaries and replay must refuse incomplete or inconsistent compiler evidence.
#![forbid(unsafe_code)]
use super::*;
use zed_driver::{CompileConfig, compile_source};
use zed_hash::Digest;

#[test]
fn incomplete_state_cannot_produce_or_replay_a_bundle() -> Result<()> {
    let mut unit = compile_source(
        "incomplete",
        "@ensure(true) main() -> int = 0;",
        CompileConfig::default(),
    )?;
    let subjects = Subjects::collect(&unit)?;
    let bundle = subjects.issue(&unit)?;
    let trace = unit.trace_order_cert.as_mut().unwrap();
    trace.module_alpha_hash = Digest::ZERO;
    assert!(summary(&unit, String::new()).is_err());
    let wrong = subjects.issue(&unit)?;
    assert!(subjects.replay(&unit, &wrong).is_err());
    unit.trace_order_cert = None;
    assert!(summary(&unit, String::new()).is_err());
    assert!(subjects.issue(&unit).is_err());
    unit.staged.residual.as_mut().unwrap().residual_module.entry = Some(zed_zir::FuncId(u32::MAX));
    assert!(summary(&unit, String::new()).is_err());
    assert!(Subjects::collect(&unit).is_err());
    unit.staged.residual = None;
    assert!(subjects.replay(&unit, &bundle).is_err());
    assert!(summary(&unit, String::new()).is_err());
    assert!(Subjects::collect(&unit).is_err());
    Ok(())
}

#[test]
fn missing_subjects_and_missing_witnesses_fail_closed() -> Result<()> {
    use zed_syntax::ast::ExprId;
    let mut unit = compile_source(
        "obligations",
        "@ensure(true) main() -> int = 0;",
        CompileConfig::default(),
    )?;
    let subjects = Subjects::collect(&unit)?;
    let mut bundle = subjects.issue(&unit)?;
    bundle.witnesses.clear();
    assert!(
        subjects
            .replay(&unit, &bundle)
            .unwrap_err()
            .to_string()
            .contains("missing proof witness")
    );
    let rec = &mut unit.staged.typed.contracts.obligations[0];
    rec.expr_id = None;
    assert!(Subjects::collect(&unit).is_err());
    unit.staged.typed.contracts.obligations[0].expr_id = Some(ExprId(u32::MAX));
    assert!(Subjects::collect(&unit).is_err());
    Ok(())
}

#[test]
fn verified_sites_share_only_identical_budgets_and_reject_empty_graphs() -> Result<()> {
    let source = concat!(
        include_str!("wire_witnesses.zed"),
        "@require(x >= 0) @ensure(x + 1 > 0) inc(x: int) -> int = x + 1;",
        "@ensure(true) sample(unused: f64) -> int = 0;",
        "main() -> int = inc(41);",
    );
    let mut unit = compile_source("certificates", source, CompileConfig::default())?;
    ensure!(!unit.has_errors(), "{:?}", unit.diagnostics);
    let subjects = Subjects::collect(&unit)?;
    let bundle = subjects.issue(&unit)?;
    subjects.replay(&unit, &bundle)?;
    let site = unit
        .staged
        .typed
        .contracts
        .approximate
        .iter()
        .find(|s| s.spec.abs_err.is_some() && s.spec.rel_err.is_some())
        .unwrap()
        .clone();
    unit.staged.typed.contracts.approximate.push(site.clone());
    let duplicate = Subjects::collect(&unit)?;
    assert_eq!(duplicate.issue(&unit)?, bundle);
    let sites = &mut unit.staged.typed.contracts.approximate;
    sites.last_mut().unwrap().spec.rel_err = None;
    assert!(
        Subjects::collect(&unit)
            .err()
            .unwrap()
            .to_string()
            .contains("multiple budgets")
    );
    unit.staged
        .typed
        .contracts
        .approximate
        .last_mut()
        .unwrap()
        .spec
        .abs_err = None;
    assert!(Subjects::collect(&unit).is_err());
    unit.staged.typed.contracts.approximate = vec![site];
    unit.staged.typed.contracts.approximate[0].dag.nodes.clear();
    assert!(Subjects::collect(&unit)?.issue(&unit).is_err());
    Ok(())
}

#[test]
fn placement_requirements_retain_the_target_in_checked_evidence() -> Result<()> {
    let unit = compile_source(
        "placement",
        "@require(@target(#gpu)) f() -> int = 42; main() -> int = f();",
        CompileConfig::default(),
    )?;
    ensure!(!unit.has_errors(), "{:?}", unit.diagnostics);
    let targets = &unit.staged.typed.contracts.required_targets;
    assert_eq!(targets.len(), 1);
    assert_eq!(unit.interner.resolve(targets[0].1), Some("gpu"));
    Ok(())
}

#[test]
fn missing_source_is_reported_before_writing_a_proof() {
    let missing = Path::new("absent-proof-source-test-dir").join("subject.zed");
    let proof = missing.with_extension("proof");
    let error = update_proof_artifact(&missing, &proof, false, false).unwrap_err();
    assert!(matches!(
        error.downcast_ref::<zed_driver::DriverError>(),
        Some(zed_driver::DriverError::Io(_))
    ));
    assert!(!proof.exists());
}

#[test]
fn linear_cert_replay_rejects_mismatched_and_forged_witnesses() -> Result<()> {
    use zed_verify::{
        FarkasCert, FarkasStep, LinearIneq, LinearProblem, LinearWitness, OmegaVerdict,
        OmegaWorkBudget, ProofTerm, VarDomain, WitnessKind, encode_linear_witness,
        prove_omega_contradiction,
    };

    let src = concat!(
        "@ensure(!(x >= 1 && y >= 1 && 2 * x + 3 * y <= 4))\n",
        "f(x: int, y: int) -> int = x + y;\n",
        "@require(2 * (a + b) <= 5) @ensure(a + b <= 2)\n",
        "cut(a: int, b: int) -> int = a + b;\n",
        "main() -> int = f(2, 3) + cut(1, 1);\n",
    );
    let mut unit = compile_source("farkas_replay", src, CompileConfig::default())?;
    ensure!(!unit.has_errors(), "{:?}", unit.diagnostics);

    // 1. Uncached fallback path in `goals::collect_with_linear` re-proves & verifies cleanly.
    unit.proof_discharge.certificates.clear();
    let subjects = Subjects::collect(&unit)?;
    let bundle = subjects.issue(&unit)?;
    subjects.replay(&unit, &bundle)?;

    // 2. Corrupt payload fails decode in `bundle::replay`.
    let mut bad_decode = bundle.clone();
    if let Some(w) = bad_decode
        .witnesses
        .iter_mut()
        .find(|w| w.kind == WitnessKind::LinearCert)
    {
        w.payload = vec![0xff, 0x00];
    }
    assert!(subjects.replay(&unit, &bad_decode).is_err());

    // 3. Different valid contradiction problem triggers `linear problem mismatch`.
    let dummy_prob = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![LinearIneq::from_pairs(&[], -1)],
        goal: None,
    };
    let OmegaVerdict::Proved {
        cert: dummy_cert, ..
    } = prove_omega_contradiction(
        &dummy_prob.premises,
        &dummy_prob.domains,
        OmegaWorkBudget::DEFAULT,
    )
    else {
        anyhow::bail!("expected dummy proof");
    };
    let mut swapped = bundle.clone();
    if let Some(w) = swapped
        .witnesses
        .iter_mut()
        .find(|w| w.kind == WitnessKind::LinearCert)
    {
        w.payload = encode_linear_witness(&LinearWitness {
            problem: dummy_prob,
            cert: dummy_cert,
        });
    }
    let err = subjects.replay(&unit, &swapped).unwrap_err().to_string();
    assert!(err.contains("linear problem mismatch"), "{err}");

    // 4. Same problem with forged FarkasCert fails `verify_linear_certificate` inside `bundle::replay`.
    let mut forged = bundle.clone();
    if let Some(w) = forged
        .witnesses
        .iter_mut()
        .find(|w| w.kind == WitnessKind::LinearCert)
    {
        let mut decoded = zed_verify::decode_linear_witness(&w.payload)?;
        decoded.cert = FarkasCert {
            steps: vec![FarkasStep::Premise(0)],
        };
        w.payload = encode_linear_witness(&decoded);
    }
    assert!(subjects.replay(&unit, &forged).is_err());

    // 5. Tampered cached ProofTerm fails `Goal::witness` via `verify_omega_certificate`.
    let mut bad_cached = compile_source("farkas_cached", src, CompileConfig::default())?;
    for ob in &mut bad_cached.proof_discharge.certificates {
        if let zed_driver::DischargedCert::ProofKernel { proof_term, .. } = &mut ob.cert {
            *proof_term = ProofTerm::Eval {
                domains: Vec::new(),
                max_points: 1,
            };
        }
    }
    assert!(Subjects::collect(&bad_cached)?.issue(&bad_cached).is_err());
    Ok(())
}
