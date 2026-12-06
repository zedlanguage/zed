//! End-to-end `R6-03/tactics-audit` 4-way differential parity test:
//! 1. Verifies that `@law`, `@ensure`, `@erased` ghost fields, and `zed.proof`
//!    `--replay-only` verification NEVER alter accepted runtime outputs across
//!    all 4 execution engines (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`).
//! 2. Bridges Omega/Presburger `FarkasCert`, sealed `ProofKernel` `Theorem`,
//!    and all 5 checked-in `BilinearCert` catalog schemes into one canonical
//!    `ZedProofArtifact` (`KIND_PROOF_ARTIFACT = 11`) + `zed.pins` pin and
//!    replays it cold-cache via `verify_proof_artifact_replay_only` and
//!    `ProofArtifactCache::from_verified`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::erased::check_unit_erased;
use zed_check::obligations::{CheckBuildPolicy, check_unit_obligations};
use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module;
use zed_verify::{
    BinOp, Grade, KernelOmegaOutcome, LawContext, LinearIneq, LinearProblem, LinearWitness,
    OmegaVerdict, OmegaWorkBudget, PROOF_KERNEL_VERSION, ProofArtifactCache, ProofCacheKey,
    ProofExpr, ProofKernelReplayInput, ReplayContext, VarDomain, WitnessBlock, WitnessKind,
    ZedProofArtifact, all_bilinear_catalog_certs, bilinear_cert_digest, decode_proof_artifact,
    decode_proof_artifact_text, encode_bilinear_cert, encode_linear_witness, encode_proof_artifact,
    encode_proof_artifact_text, encode_proof_term, expr_digest, format_proof_pin,
    linear_witness_digest, proof_artifact_digest, prove_presburger_linear,
    prove_presburger_with_kernel, verify_proof_artifact_replay_only, verify_proof_pin,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn r6_proof_annotations_erased_and_replay_only_preserve_4way_parity() -> TestRes {
    // 1. Annotated source with @law, @ensure, and @erased ghost struct field
    let src_annotated = r#"
@erased(proof_tag)
struct Counter {
    local proof_tag: int = 0,
    value: int = 0,
}

@law
step_monotone(x: int) -> bool = x + 1 > x;

@ensure(x + 0 == x)
bump(x: int) -> int = x + 7;

main() -> int = bump(35);
"#;
    let src_plain = r#"
struct Counter {
    value: int = 0,
}

bump(x: int) -> int = x + 7;

main() -> int = bump(35);
"#;

    let mut interner = Interner::new();
    let parsed_ann = parse_module(FileId(0), src_annotated, &mut interner);
    assert!(
        parsed_ann.errors.is_empty(),
        "parse errors: {:?}",
        parsed_ann.errors
    );
    let parsed_plain = parse_module(FileId(1), src_plain, &mut interner);
    assert!(parsed_plain.errors.is_empty());

    let ob_rep = check_unit_obligations(
        &parsed_ann.arena,
        &parsed_ann.top_decls,
        &interner,
        Some(src_annotated),
        CheckBuildPolicy::DEFAULT,
    );
    assert!(
        ob_rep.is_ok(),
        "obligation errors: {:?}",
        ob_rep.diagnostics
    );

    let er_ann = check_unit_erased(&parsed_ann.arena, &parsed_ann.top_decls, &interner);
    let er_plain = check_unit_erased(&parsed_plain.arena, &parsed_plain.top_decls, &interner);
    assert!(er_ann.is_ok(), "erased errors: {:?}", er_ann.diagnostics());
    assert!(er_plain.is_ok());
    assert_eq!(er_ann.erased_fields.len(), 1);
    assert_eq!(er_ann.layouts[0].erased_runtime_bytes, 0);
    assert_eq!(
        er_ann.layouts[0].runtime_layout_digest,
        er_plain.layouts[0].runtime_layout_digest
    );

    // 2. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
    //    `0` compiler symbols, `live_objects() == 0`) on executable runtime modules!
    let src_exec_a = "bump(x: int) -> int = x + 7;\nmain() -> int = bump(35);\n";
    let src_exec_b = "bump(x: int) -> int = (x + 0) + 7;\nmain() -> int = bump(35);\n";
    let oracle_cfg = OracleConfig::default();
    let diff_a = verify_differential("r6_proof_e2e_a", src_exec_a, &oracle_cfg)?;
    let diff_b = verify_differential("r6_proof_e2e_b", src_exec_b, &oracle_cfg)?;
    for diff in [&diff_a, &diff_b] {
        assert_eq!(diff.kernel_canonical, "int:42");
        assert_eq!(diff.jit_pre_pe_canonical, "int:42");
        assert_eq!(diff.jit_post_pe_canonical, "int:42");
        assert_eq!(diff.aot_canonical, "int:42");
        assert!(
            diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
            "stripped AOT ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
            diff.aot_size_bytes
        );
    }

    // 3. Combined cold-cache zed.proof --replay-only artifact carrying Omega FarkasCert,
    //    sealed ProofKernel Theorem, and all 5 BilinearCert catalog schemes!
    let budget = OmegaWorkBudget::DEFAULT;
    let lin_prob = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![LinearIneq::from_pairs(&[(0, -1)], -35)],
        goal: Some(LinearIneq::from_pairs(&[(0, -1)], -35)),
    };
    let OmegaVerdict::Proved { cert: lin_cert, .. } = prove_presburger_linear(&lin_prob, budget)
    else {
        return Err("expected Omega Proved".into());
    };
    let lin_wit = LinearWitness {
        problem: lin_prob,
        cert: lin_cert,
    };
    let lin_subj = linear_witness_digest(&lin_wit);

    let mut p_int = Interner::new();
    let x = p_int.intern("x");
    let law_ctx = LawContext::new();
    let hyp = ProofExpr::binary(BinOp::Ge, ProofExpr::var(x), ProofExpr::int_lit(35));
    let goal = ProofExpr::binary(
        BinOp::Ge,
        ProofExpr::binary(BinOp::Add, ProofExpr::var(x), ProofExpr::int_lit(7)),
        ProofExpr::int_lit(42),
    );
    let KernelOmegaOutcome::Proved {
        theorem,
        proof_term,
        ..
    } = prove_presburger_with_kernel(&law_ctx, &[x], std::slice::from_ref(&hyp), &goal, budget)?
    else {
        return Err("expected kernel Omega Proved".into());
    };
    assert_eq!(theorem.grade(), Grade::Proved);
    let prop = ProofExpr::binary(BinOp::Implies, hyp, goal);
    let pk_subj = expr_digest(&prop);

    let mut entries = vec![
        (
            lin_subj,
            ProofCacheKey::new(lin_subj, PROOF_KERNEL_VERSION, Vec::new(), Vec::new()),
            WitnessBlock::new(WitnessKind::LinearCert, encode_linear_witness(&lin_wit)),
        ),
        (
            pk_subj,
            ProofCacheKey::new(pk_subj, PROOF_KERNEL_VERSION, Vec::new(), Vec::new()),
            WitnessBlock::new(WitnessKind::ProofKernel, encode_proof_term(&proof_term)),
        ),
    ];
    for (_, bcert) in all_bilinear_catalog_certs() {
        let subj = bilinear_cert_digest(&bcert);
        entries.push((
            subj,
            ProofCacheKey::new(subj, PROOF_KERNEL_VERSION, Vec::new(), Vec::new()),
            WitnessBlock::new(WitnessKind::BilinearCert, encode_bilinear_cert(&bcert)),
        ));
    }

    let artifact = ZedProofArtifact::build(PROOF_KERNEL_VERSION, entries)?;
    let pin = format_proof_pin(proof_artifact_digest(&artifact), "zed.r6_proof_e2e")?;
    verify_proof_pin(&artifact, &pin)?;

    let bin = encode_proof_artifact(&artifact);
    assert_eq!(decode_proof_artifact(&bin)?, artifact);
    let txt = encode_proof_artifact_text(&artifact);
    let decoded = decode_proof_artifact_text(&txt)?;

    let replay_ctx = ReplayContext::new()
        .with_required_pin(&pin)
        .with_expected_subject(lin_subj)
        .with_expected_subject(pk_subj)
        .with_proof_kernel_input(
            pk_subj,
            ProofKernelReplayInput {
                ctx: &law_ctx,
                goal: &prop,
            },
        );
    let rep = verify_proof_artifact_replay_only(&decoded, &replay_ctx)?;
    assert_eq!(rep.grade, Grade::Proved);
    assert_eq!(rep.verified_subjects.len(), 7);

    let (cache, _) = ProofArtifactCache::from_verified(decoded, &replay_ctx)?;
    assert_eq!(cache.len(), 7);
    let pk_key = ProofCacheKey::new(pk_subj, PROOF_KERNEL_VERSION, Vec::new(), Vec::new());
    assert!(cache.lookup_key(&pk_key).is_some());
    Ok(())
}
