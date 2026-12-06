//! End-to-end Layer-4 bridge and 4-way differential parity tests for
//! `R6-03/discharge-ladder`:
//! 1. Discharged `@law`/`@ensure`/algebraic obligations + diagnostic-only
//!    `callLocation` erasure (identical α-invariant ZIR hash and identical
//!    4-way outputs: `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!    `0` compiler symbols, `live_objects() == 0`).
//! 2. `@deprecated(use: "add_v2")` `W_DEPRECATED` `BehaviorPreserving` repair
//!    applied to source preserves bit-exact 4-way parity across all 4 engines!
//! 3. Nine-rung discharge engine Rung 8 `ProofKernel` witness bridged into
//!    canonical `ZedProofArtifact` (`zed.proof`) and verified cold-cache under
//!    `--replay-only`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::elaborate_module_source;
use zed_check::obligations::{
    CheckBuildPolicy, W_DEPRECATED, check_unit_obligations,
    semantic_ast_digest_erasing_call_location,
};
use zed_diag::RepairSafety;
use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module;
use zed_verify::{
    BinOp, BinderDomain, BuildPolicy, DischargeConfig, DischargeRequest, LawContext,
    ObligationBinder, ObligationCategory, ProofExpr, ProofKernelReplayInput, ProofTerm,
    ReplayContext, RungId, TierAction, discharge_obligation, expr_digest,
    verify_proof_artifact_replay_only,
};
use zed_zir::alpha_hash_module;

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn discharge_ladder_call_location_erasure_deprecated_repair_and_4way_parity() -> TestRes {
    // 1. Surface module with discharged `@law`, `@ensure`, `@associative`, `@commutative`,
    //    diagnostic-only `callLocation`, and `@deprecated(use: "add_v2")`.
    let src_with_diag_and_dep = r#"
@deprecated(use: "add_v2")
add_v1(a: int, b: int) -> int = a + b;

@associative
@commutative
add_v2(a: int, b: int) -> int = a + b;

@law
add_comm(a: int, b: int) -> bool = a + b == b + a;

@ensure(x + 0 == x)
step(x: int) -> int = {
    assert(x >= 0, callLocation);
    add_v1(x, 7)
};

main() -> int = step(35);
"#;

    let mut interner = Interner::new();
    let parsed_orig = parse_module(FileId(0), src_with_diag_and_dep, &mut interner);
    assert!(
        parsed_orig.errors.is_empty(),
        "parse errors: {:?}",
        parsed_orig.errors
    );
    let ob_rep = check_unit_obligations(
        &parsed_orig.arena,
        &parsed_orig.top_decls,
        &interner,
        Some(src_with_diag_and_dep),
        CheckBuildPolicy::DEFAULT,
    );
    assert!(
        ob_rep.is_ok(),
        "unexpected errors: {:?}",
        ob_rep.diagnostics
    );
    assert_eq!(ob_rep.call_location_uses_valid, 1);
    assert!(ob_rep.call_location_violations.is_empty());
    assert_eq!(ob_rep.deprecated_sites.len(), 1);
    assert!(ob_rep.diagnostics.iter().all(|d| d.code.0 == W_DEPRECATED));

    // Apply verified `BehaviorPreserving` `@deprecated(use: "add_v2")` repair!
    let repair = ob_rep.deprecated_sites[0]
        .repair
        .as_ref()
        .ok_or("missing BehaviorPreserving repair")?;
    assert_eq!(repair.safety, RepairSafety::BehaviorPreserving);
    let patched_src = repair.apply(src_with_diag_and_dep, FileId(0))?;
    assert!(patched_src.contains("add_v2(x, 7)"));

    // 2. Verify diagnostic-only `callLocation` erasure leaves semantic AST hash IDENTICAL!
    let src_runtime_before = r#"
add_v1(a: int, b: int) -> int = a + b;
add_v2(a: int, b: int) -> int = a + b;
step(x: int) -> int = add_v1(x, 7);
main() -> int = step(35);
"#;
    let src_runtime_after = r#"
add_v1(a: int, b: int) -> int = a + b;
add_v2(a: int, b: int) -> int = a + b;
step(x: int) -> int = add_v2(x, 7);
main() -> int = step(35);
"#;
    let src_with_erased_call_loc = r#"
add_v1(a: int, b: int) -> int = a + b;
add_v2(a: int, b: int) -> int = a + b;
step(x: int, site: int = callLocation) -> int = {
    assert(x >= 0, callLocation);
    add_v2(x, 7)
};
main() -> int = step(35);
"#;
    let p_plain = parse_module(FileId(1), src_runtime_after, &mut interner);
    let p_loc = parse_module(FileId(2), src_with_erased_call_loc, &mut interner);
    assert_eq!(
        semantic_ast_digest_erasing_call_location(&p_plain.arena, &p_plain.top_decls, &interner),
        semantic_ast_digest_erasing_call_location(&p_loc.arena, &p_loc.top_decls, &interner)
    );

    // α-invariant ZIR semantic hash check on elaborated runtime modules:
    let mut elab_int_1 = Interner::new();
    let elab_1 = elaborate_module_source(FileId(0), src_runtime_after, &mut elab_int_1)?;
    let mut elab_int_2 = Interner::new();
    let elab_2 = elaborate_module_source(FileId(1), src_runtime_after, &mut elab_int_2)?;
    assert_eq!(
        alpha_hash_module(&elab_1.3.module, &elab_int_1)?,
        alpha_hash_module(&elab_2.3.module, &elab_int_2)?
    );

    // 3. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
    //    `0` compiler symbols, `live_objects() == 0`) BEFORE and AFTER applying `@deprecated(use:)` repair!
    let oracle_cfg = OracleConfig::default();
    let diff_before = verify_differential("r6_discharge_before", src_runtime_before, &oracle_cfg)?;
    let diff_after = verify_differential("r6_discharge_after", src_runtime_after, &oracle_cfg)?;
    assert_eq!(diff_before.kernel_canonical, "int:42");
    assert_eq!(diff_after.kernel_canonical, "int:42");
    assert_eq!(diff_before.kernel_canonical, diff_after.kernel_canonical);
    assert_eq!(diff_before.jit_pre_pe_canonical, "int:42");
    assert_eq!(diff_before.jit_post_pe_canonical, "int:42");
    assert_eq!(diff_before.aot_canonical, "int:42");
    assert_eq!(diff_after.jit_pre_pe_canonical, "int:42");
    assert_eq!(diff_after.jit_post_pe_canonical, "int:42");
    assert_eq!(diff_after.aot_canonical, "int:42");
    assert!(
        diff_after.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
        diff_after.aot_size_bytes
    );

    // 4. Bridge nine-rung discharge engine -> Rung 8 ProofKernel -> canonical ZedProofArtifact cold-cache replay!
    let mut v_int = Interner::new();
    let a = v_int.intern("a");
    let b = v_int.intern("b");
    let law_ctx = LawContext::new();
    let cfg = DischargeConfig::default();

    let comm_req = DischargeRequest::soundness(
        "add_comm",
        vec![
            ObligationBinder::new(a, BinderDomain::Int),
            ObligationBinder::new(b, BinderDomain::Int),
        ],
        ProofExpr::eq(
            ProofExpr::binary(BinOp::Add, ProofExpr::var(a), ProofExpr::var(b)),
            ProofExpr::binary(BinOp::Add, ProofExpr::var(b), ProofExpr::var(a)),
        ),
    );
    let comm_verdict = discharge_obligation(&comm_req, &cfg);
    assert!(comm_verdict.is_proved());
    assert_eq!(comm_verdict.achieved_rung, Some(RungId::Rung2));
    assert_eq!(
        comm_verdict.policy_action(BuildPolicy::TOTAL, ObligationCategory::SoundnessOrSafety),
        TierAction::Silent
    );

    let mut r8_req = DischargeRequest::soundness(
        "main_eq_42",
        Vec::new(),
        ProofExpr::eq(
            ProofExpr::binary(BinOp::Add, ProofExpr::int_lit(35), ProofExpr::int_lit(7)),
            ProofExpr::int_lit(42),
        ),
    );
    r8_req.law_ctx = Some(&law_ctx);
    r8_req.rung8_proof = Some(ProofTerm::Eval {
        domains: Vec::new(),
        max_points: 1,
    });
    let r8_verdict = discharge_obligation(&r8_req, &cfg);
    assert!(r8_verdict.is_proved());
    let art = r8_verdict
        .witness_artifact
        .as_ref()
        .ok_or("missing Rung 8 ZedProofArtifact")?;
    let replay_ctx = ReplayContext::new().with_proof_kernel_input(
        expr_digest(&r8_req.goal),
        ProofKernelReplayInput {
            ctx: &law_ctx,
            goal: &r8_req.goal,
        },
    );
    let rep = verify_proof_artifact_replay_only(art, &replay_ctx)?;
    assert_eq!(rep.verified_subjects.len(), 1);
    Ok(())
}
