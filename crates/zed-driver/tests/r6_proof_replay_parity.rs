//! End-to-end Layer-4 bridge and 4-way differential parity tests for
//! `R6-03/proof-replay`:
//! 1. `@erased` ghost fields verified by `zed-check::erased::check_unit_erased`
//!    erase to `0` runtime bytes with identical `runtime_layout_digest` to a
//!    plain struct without `@erased` fields, and pass 4-way differential parity
//!    (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!    `0` compiler symbols, `live_objects() == 0`).
//! 2. Frontend `CostCert` + `ProofKernel` + `BilinearCert` bridged into a
//!    canonical `ZedProofArtifact` (`zed.proof`), pinned via `zed.pins`
//!    `proof <blake3> <pkg>`, round-tripped through binary + text codecs,
//!    verified cold-cache under `--replay-only`, and reused across a
//!    `LinearMap` -> `PamMap` provider swap with zero re-checking.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::check_module_source;
use zed_check::cost_check::{
    CheckedCostFn, CostCheckConfig, CostClaim as CheckClaim, CostClaimKind as CheckKind,
    CostExpr as CheckExpr, CostMonomial as CheckMono, SizeVar as CheckVar, check_unit_cost_plan,
};
use zed_check::erased::{
    ErasedInterfacePredicate, ErasedInterfaceSpec, ErasedProviderSpec,
    check_erased_interface_conformance, check_unit_erased, filter_runtime_fields,
};
use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_span::{FileId, Span};
use zed_syntax::parse_module;
use zed_verify::{
    BinOp, CostBoundsSummary, CostCert, CostClaim, CostClaimKind, CostExpr, CostMonomial, CostTerm,
    ExpFactor, Grade, LawContext, MemoryContract, PROOF_KERNEL_VERSION, ProofArtifactCache,
    ProofCacheKey, ProofExpr, ProofKernelReplayInput, ProofTerm, ReplayContext, SizeVar,
    WitnessBlock, WitnessKind, ZedProofArtifact, cost_cert_digest, decode_proof_artifact,
    decode_proof_artifact_text, encode_cost_cert, encode_proof_artifact,
    encode_proof_artifact_text, encode_proof_term, expr_digest, format_proof_pin,
    proof_artifact_digest, verify_proof_artifact_replay_only,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bridge_var(v: CheckVar) -> SizeVar {
    match v {
        CheckVar::Param(i) => SizeVar::Param(i),
        CheckVar::Len(i) => SizeVar::Len(i),
        CheckVar::Card(i) => SizeVar::Card(i),
        CheckVar::ShapeDim(i, a) => SizeVar::ShapeDim(i, a),
        CheckVar::FieldSize(i, s) => SizeVar::FieldSize(i, s),
    }
}

fn bridge_mono(m: &CheckMono) -> CostMonomial {
    CostMonomial {
        poly: m.poly.iter().map(|&(v, p)| (bridge_var(v), p)).collect(),
        logs: m.logs.iter().map(|&(v, l)| (bridge_var(v), l)).collect(),
        exps: m
            .exps
            .iter()
            .map(|e| ExpFactor {
                var: bridge_var(e.var),
                var_power: e.var_power,
                base: e.base.clone(),
            })
            .collect(),
    }
}

fn bridge_expr(e: &CheckExpr) -> CostExpr {
    match e {
        CheckExpr::Unbounded => CostExpr::Unbounded,
        CheckExpr::Sum(ts) => CostExpr::Sum(
            ts.iter()
                .map(|t| CostTerm {
                    coeff: t.coeff.clone(),
                    monomial: bridge_mono(&t.monomial),
                })
                .collect(),
        ),
    }
}

fn checked_fn_to_cert(cf: &CheckedCostFn, unit_cost_required: bool) -> CostCert {
    CostCert {
        subject_digest: cf.subject_digest,
        unit_cost_required,
        summary: CostBoundsSummary {
            work_lb: bridge_expr(&cf.facets.work_lb),
            work_ub: bridge_expr(&cf.facets.cost_with_multipliers),
            depth_ub: bridge_expr(&cf.facets.depth_with_multipliers),
            alloc_bytes_ub: bridge_expr(&cf.facets.alloc_bytes_ub),
            stack_bytes_ub: cf.facets.stack_bytes_ub,
            fused: cf.facets.fused,
            preallocated_bytes: cf.facets.preallocated_bytes,
        },
        work_claim: cf.work_claim.as_ref().map(|c: &CheckClaim| CostClaim {
            kind: match c.kind {
                CheckKind::BigO => CostClaimKind::BigO,
                CheckKind::LittleO => CostClaimKind::LittleO,
                CheckKind::AtMost => CostClaimKind::AtMost,
            },
            bound: bridge_expr(&c.bound),
        }),
        depth_claim: cf.depth_claim.as_ref().map(|c: &CheckClaim| CostClaim {
            kind: match c.kind {
                CheckKind::BigO => CostClaimKind::BigO,
                CheckKind::LittleO => CostClaimKind::LittleO,
                CheckKind::AtMost => CostClaimKind::AtMost,
            },
            bound: bridge_expr(&c.bound),
        }),
        super_linearithmic_reason: cf.super_linearithmic_reason.clone(),
        memory_contract: MemoryContract {
            noalloc: cf.memory_contract.noalloc,
            preallocated_bytes: cf.memory_contract.preallocated_bytes,
            fused: cf.memory_contract.fused,
            stack_bytes_limit: cf.memory_contract.stack_bytes_limit,
        },
    }
}

fn tag_digest(s: &str) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("r6.proof_replay.parity");
    h.write_str(s);
    h.finish()
}

#[test]
fn erased_zero_byte_erasure_proof_artifact_replay_and_4way_parity() -> TestRes {
    // 1. Source carrying `@erased(absorbed)` ghost state + `@ensure` reading `h.absorbed`.
    let src_with_erased = r#"
@erased(absorbed)
struct Hasher {
    local absorbed: int = 0,
    state: int = 0,
}

@ensure(h.absorbed >= 0)
step_hasher(h: Hasher, x: int) -> Hasher =
    h with { state = h.state * 31 + x, absorbed = h.absorbed + 1 };
"#;

    // 2. Post-erasure runtime source (identical runtime struct layout & `@cost(O(1)) @noalloc`).
    let src_runtime_erased = r#"
@cost(#required);

@cost(O(1))
@noalloc
O(x: int) -> int = x;

struct Hasher {
    state: int = 0,
}

@cost(O(1))
@noalloc
step_hasher(h: Hasher, x: int) -> Hasher =
    h with { state = h.state * 31 + x };

@cost(O(1))
@noalloc
main() -> (int, int) = {
    local h0: Hasher = { state: 1 };
    local h1 = step_hasher(h0, 7);
    local h2 = step_hasher(h1, 11);
    (h1.state, h2.state)
};
"#;

    let src_plain = r#"
struct Hasher {
    state: int = 0,
}

step_hasher(h: Hasher, x: int) -> Hasher =
    h with { state = h.state * 31 + x };

main() -> (int, int) = {
    local h0: Hasher = { state: 1 };
    local h1 = step_hasher(h0, 7);
    local h2 = step_hasher(h1, 11);
    (h1.state, h2.state)
};
"#;

    // Verify `@erased` spec discipline & 0-byte runtime layout invariance
    let mut interner = Interner::new();
    let p_erased = parse_module(FileId(0), src_with_erased, &mut interner);
    assert!(p_erased.errors.is_empty());
    let rep_erased = check_unit_erased(&p_erased.arena, &p_erased.top_decls, &interner);
    assert!(
        rep_erased.is_ok(),
        "erased refusals: {:?}",
        rep_erased.refusals
    );

    let (p_rt, resolved_rt, typed_rt) =
        check_module_source(FileId(1), src_runtime_erased, &mut interner);
    assert!(!typed_rt.has_errors(), "type errors: {:?}", typed_rt.diags);
    let rep_rt = check_unit_erased(&p_rt.arena, &p_rt.top_decls, &interner);
    assert!(rep_rt.is_ok());

    let hasher_sym = interner.intern("Hasher");
    let absorbed_sym = interner.intern("absorbed");
    let state_sym = interner.intern("state");
    let plan_erased = rep_erased
        .layout_for(hasher_sym)
        .ok_or("missing erased Hasher plan")?;
    let plan_rt = rep_rt
        .layout_for(hasher_sym)
        .ok_or("missing runtime Hasher plan")?;
    assert_eq!(plan_erased.erased_runtime_bytes, 0);
    assert_eq!(plan_erased.total_runtime_bytes, plan_rt.total_runtime_bytes);
    assert_eq!(
        plan_erased.runtime_layout_digest,
        plan_rt.runtime_layout_digest
    );
    assert_eq!(
        filter_runtime_fields(plan_erased, &[(absorbed_sym, 1u8), (state_sym, 2u8)]),
        vec![(state_sym, 2u8)]
    );

    // Bridge checked cost certs + interface-pinned ProofKernel cert into canonical `zed.proof`
    let cost_report = check_unit_cost_plan(
        &p_rt.arena,
        &p_rt.top_decls,
        &resolved_rt,
        &interner,
        CostCheckConfig { strict_mode: true },
    );
    assert!(
        cost_report.is_ok(),
        "cost refusals: {:?}",
        cost_report.refusals
    );

    // Interface + provider swap check (`LinearMap` vs `PamMap`) feeding `ProofCacheKey`
    let map_sym = interner.intern("Map");
    let get_sym = interner.intern("get");
    let contains_sym = interner.intern("contains");
    let law_d = tag_digest("law::map_get_after_insert");
    let iface = ErasedInterfaceSpec {
        name: map_sym,
        runtime_members: vec![get_sym],
        erased_predicates: vec![ErasedInterfacePredicate {
            name: contains_sym,
            param_names: vec![interner.intern("k")],
            signature_digest: tag_digest("pred::contains"),
            span: Span::synthetic(),
        }],
        law_obligations: vec![("get_after_insert".to_owned(), law_d)],
    };
    let linear_prov = ErasedProviderSpec {
        name: interner.intern("LinearMap"),
        impl_digest: tag_digest("impl::LinearMap"),
        runtime_members: vec![get_sym],
        erased_predicate_impls: vec![(contains_sym, true, Span::synthetic())],
        proved_laws: vec![law_d],
        span: Span::synthetic(),
    };
    let pam_prov = ErasedProviderSpec {
        name: interner.intern("PamMap"),
        impl_digest: tag_digest("impl::PamMap"),
        runtime_members: vec![get_sym],
        erased_predicate_impls: vec![(contains_sym, true, Span::synthetic())],
        proved_laws: vec![law_d],
        span: Span::synthetic(),
    };
    check_erased_interface_conformance(&iface, &linear_prov, &interner)
        .map_err(|e| format!("LinearMap error: {e:?}"))?;
    check_erased_interface_conformance(&iface, &pam_prov, &interner)
        .map_err(|e| format!("PamMap error: {e:?}"))?;

    let iface_digest = iface.interface_digest(&interner);
    let law_ctx = LawContext::new();
    let goal = ProofExpr::eq(
        ProofExpr::binary(BinOp::Add, ProofExpr::int_lit(38), ProofExpr::int_lit(0)),
        ProofExpr::int_lit(38),
    );
    let goal_d = expr_digest(&goal);
    let key_linear = ProofCacheKey::from_interface_provider(
        goal_d,
        Vec::new(),
        vec![iface_digest],
        linear_prov.impl_digest,
    );
    let key_pam = ProofCacheKey::from_interface_provider(
        goal_d,
        Vec::new(),
        vec![iface_digest],
        pam_prov.impl_digest,
    );
    assert_eq!(key_linear, key_pam);

    let mut entries = vec![(
        goal_d,
        key_linear,
        WitnessBlock::new(
            WitnessKind::ProofKernel,
            encode_proof_term(&ProofTerm::Eval {
                domains: Vec::new(),
                max_points: 1,
            }),
        ),
    )];
    let mut cost_inputs = Vec::with_capacity(cost_report.functions.len());
    for cf in &cost_report.functions {
        let cert = checked_fn_to_cert(cf, cost_report.unit_cost_required);
        let key = ProofCacheKey::new(
            cf.subject_digest,
            PROOF_KERNEL_VERSION,
            Vec::new(),
            vec![iface_digest],
        );
        cost_inputs.push((cf.subject_digest, cost_cert_digest(&cert)));
        entries.push((
            cf.subject_digest,
            key,
            WitnessBlock::new(WitnessKind::CostCert, encode_cost_cert(&cert)),
        ));
    }

    let artifact = ZedProofArtifact::build(PROOF_KERNEL_VERSION, entries)?;
    let bin = encode_proof_artifact(&artifact);
    let txt = encode_proof_artifact_text(&artifact);
    assert_eq!(decode_proof_artifact(&bin)?, artifact);
    assert_eq!(decode_proof_artifact_text(&txt)?, artifact);

    let pin_line = format_proof_pin(proof_artifact_digest(&artifact), "r6-proof-replay-demo")?;
    let replay_ctx = ReplayContext::new()
        .with_required_pin(&pin_line)
        .with_expected_subject(goal_d)
        .with_cost_cert_inputs(&cost_inputs)
        .with_proof_kernel_input(
            goal_d,
            ProofKernelReplayInput {
                ctx: &law_ctx,
                goal: &goal,
            },
        );
    let direct_rep = verify_proof_artifact_replay_only(&artifact, &replay_ctx)?;
    assert_eq!(direct_rep.grade, Grade::Proved);
    let (cache, report) = ProofArtifactCache::from_verified(artifact, &replay_ctx)?;
    assert_eq!(report.grade, Grade::Proved);
    assert!(cache.lookup_key(&key_pam).is_some());

    // 3. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
    //    0 compiler symbols, `live_objects() == 0`) on BOTH annotated and plain forms.
    let rep_ann = verify_differential(
        "r6_proof_replay_erased_parity",
        src_runtime_erased,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep_ann.max_check_executions, 1);
    assert!(
        rep_ann.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
        rep_ann.aot_size_bytes
    );
    assert_eq!(rep_ann.kernel_canonical, rep_ann.jit_pre_pe_canonical);
    assert_eq!(rep_ann.kernel_canonical, rep_ann.jit_post_pe_canonical);
    assert_eq!(rep_ann.kernel_canonical, rep_ann.aot_canonical);
    assert_eq!(rep_ann.kernel_canonical, "tuple:(int:38,int:1189)");

    let rep_plain = verify_differential(
        "r6_proof_replay_plain_parity",
        src_plain,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep_plain.kernel_canonical, rep_ann.kernel_canonical);
    assert_eq!(rep_plain.aot_canonical, rep_ann.aot_canonical);
    Ok(())
}
