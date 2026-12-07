//! Multi-spelling alpha-invariant ZIR hashing, e-graph rewrite convergence,
//! `EGraphCert` + `TraceOrderCert` preservation, and `#chain`/`@decides`
//! sealing into `zed.proof --replay-only` with tamper rejection.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::facet::{CheckerStageProfile, ProofGrade};
use zed_check::theories::{
    ChainDerivation, ChainLinkKind, ChainRelation, ChainStep, TheoryEvidenceGrade, TheoryExpr,
    TheoryPath, TheoryPathStep, TheoryRegistry, TheoryRewriteDir, comm_ring_theory,
    non_comm_ring_theory, verify_chain_derivation,
};
use zed_driver::{CompileConfig, CompiledUnit, RunConfig, compile_source, run_zir_jit};
use zed_hash::{Domain, FastHashMap, Hasher};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::egraph::cert::{CertEmitConfig, TraceOrderContext, emit_egraph_cert_with_trace_order};
use zed_opt::egraph::zir_bridge::{ZirConvergeConfig, converge_zir_func, lower_zir_func_to_egraph};
use zed_opt::egraph::{
    BackoffScheduler, DefaultCostModel, EGraph, ExtractConfig, SchedulerConfig, extract_acyclic,
    standard_algebraic_rules,
};
use zed_span::{FileId, Span};
use zed_stage::decides::{
    DecidesNormalizerKind, DecidesRegistry, DecidesSpec, MixQuiescenceProof, ReflectRequest,
    SoundnessLawSpec, register_theory_laws_in_kernel, run_decides_reflection,
    verify_chain_in_proof_kernel,
};
use zed_stage::{StageLimits, compile_unit_interleaved};
use zed_types::TypeArena;
use zed_verify::egraph_verify::{
    CertLawFlags, VerifyPolicy, decode_egraph_cert, encode_egraph_cert, verify_egraph_cert,
    verify_egraph_cert_with_trace_order,
};
use zed_verify::{
    BinOp, Grade, LawContext, LawId, PROOF_KERNEL_VERSION, ProofArtifactCache, ProofExpr,
    ProofKernelReplayInput, ReflectProc, ReplayContext, WitnessBlock, WitnessKind,
    ZedProofArtifact, decode_proof_artifact, decode_proof_artifact_text, encode_proof_artifact,
    encode_proof_artifact_text, encode_proof_term, expr_digest, verify_proof_artifact_replay_only,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncDef, FuncId, IdSpan, Node, NodeKind, Region, RegionKind,
    ValueDef, ValueOrigin, ZirModule, ZirType, alpha_hash_module, plan_module_rc, validate_module,
};

use super::pillars_a::{TestRes, assert_four_way_and_elf_audit};

fn find_unit_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let module = &unit.elaborated().ok_or("missing elaborated ZIR")?.module;
    for (fid, fdef) in module.funcs.iter_enumerated() {
        if unit.interner.resolve(fdef.name) == Some(name) {
            return Ok(fid);
        }
    }
    Err(format!("function `{name}` not found").into())
}

fn assert_canonical_jit_parity(
    tag: &str,
    canonical: &ZirModule,
    args: &[(ConstVal, ZirType)],
    unit: &CompiledUnit,
    expected: &str,
) -> TestRes {
    validate_module(canonical)?;
    let mut wrapped = canonical.clone();
    let target_fid = wrapped.entry.ok_or("missing canonical entry")?;
    let target_body = wrapped
        .funcs
        .get(target_fid)
        .ok_or("missing entry fn")?
        .body;
    let target_res = wrapped
        .regions
        .get(target_body)
        .ok_or("missing body")?
        .results[0];
    let res_fact = wrapped.edge_facts[target_res.0 as usize].clone();
    let sp = Span::synthetic();

    let main_rid = wrapped.regions.try_push(Region {
        kind: RegionKind::Function,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    })?;
    let mut arg_vids = Vec::with_capacity(args.len());
    let mut main_nodes = Vec::with_capacity(args.len() + 1);
    for (cv, ty) in args {
        let cid = wrapped.consts.try_push(cv.clone())?;
        let next_nid = zed_zir::NodeId(u32::try_from(wrapped.nodes.len())?);
        let vid = wrapped.values.try_push(ValueDef {
            region: main_rid,
            origin: ValueOrigin::NodeOutput {
                node: next_nid,
                index: 0,
            },
            name: None,
        })?;
        wrapped.edge_facts.push(EdgeFact::typed(ty.clone()));
        let out_start = u32::try_from(wrapped.value_pool.len())?;
        wrapped.value_pool.push(vid);
        let nid = wrapped.nodes.try_push(Node {
            region: main_rid,
            kind: NodeKind::Const(cid),
            inputs: IdSpan::EMPTY,
            outputs: IdSpan::new(out_start, 1),
        })?;
        wrapped.node_spans.push(sp);
        arg_vids.push(vid);
        main_nodes.push(nid);
    }

    let in_start = u32::try_from(wrapped.value_pool.len())?;
    wrapped.value_pool.extend_from_slice(&arg_vids);
    let call_nid = zed_zir::NodeId(u32::try_from(wrapped.nodes.len())?);
    let call_out = wrapped.values.try_push(ValueDef {
        region: main_rid,
        origin: ValueOrigin::NodeOutput {
            node: call_nid,
            index: 0,
        },
        name: None,
    })?;
    wrapped.edge_facts.push(res_fact);
    let out_start = u32::try_from(wrapped.value_pool.len())?;
    wrapped.value_pool.push(call_out);
    let nid = wrapped.nodes.try_push(Node {
        region: main_rid,
        kind: NodeKind::Apply {
            target: ApplyTarget::Direct(target_fid),
        },
        inputs: IdSpan::new(in_start, u32::try_from(arg_vids.len())?),
        outputs: IdSpan::new(out_start, 1),
    })?;
    wrapped.node_spans.push(sp);
    main_nodes.push(nid);
    if let Some(reg) = wrapped.regions.get_mut(main_rid) {
        reg.nodes = main_nodes;
        reg.results = vec![call_out];
    }

    let orig_main_fid = find_unit_func(unit, "main")?;
    let main_name = unit
        .elaborated()
        .ok_or("elab")?
        .module
        .funcs
        .get(orig_main_fid)
        .ok_or("main")?
        .name;
    let main_fid = wrapped.funcs.try_push(FuncDef {
        name: main_name,
        body: main_rid,
        exported: true,
        span: sp,
    })?;
    wrapped.entry = Some(main_fid);

    let rc_plan = plan_module_rc(&wrapped)?;
    let out = run_zir_jit(
        &wrapped,
        &rc_plan,
        unit.atoms,
        &unit.interner,
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(
        (out.live_objects, out.canonical.as_str()),
        (0, expected),
        "[{tag}] canonical JIT mismatch"
    );
    Ok(())
}

fn verify_proof_replay_artifact() -> TestRes {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let sp = Span::synthetic();

    let src = "k = 13 * 13 - 5 * 5;\nmain() -> int = k;\n";
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    let post_mix = MixQuiescenceProof::from_staged_unit(&staged)?;

    let mut th_reg = TheoryRegistry::new();
    let ncr = th_reg
        .register_theory(
            non_comm_ring_theory(arena.int_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let cr = th_reg
        .register_theory(comm_ring_theory(ncr, &mut interner, sp), &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;
    let cr_exp = th_reg.expanded(cr).ok_or("missing CommRing")?;

    let mut law_ctx = LawContext::new();
    let cr_laws = register_theory_laws_in_kernel(&mut law_ctx, cr_exp, false)?;

    let reg_sound = |ctx: &mut LawContext,
                     int: &mut Interner,
                     dec: &str,
                     ev: &str,
                     proc_opt: Option<ReflectProc>|
     -> Result<SoundnessLawSpec, Box<dyn Error>> {
        let decide_sym = int.intern(dec);
        let eval_sym = int.intern(ev);
        let f_var = int.intern("f");
        let env_var = int.intern("env");
        let prop = ProofExpr::implies(
            ProofExpr::call(decide_sym, vec![ProofExpr::var(f_var)]),
            ProofExpr::call(
                eval_sym,
                vec![ProofExpr::var(f_var), ProofExpr::var(env_var)],
            ),
        );
        let law_id = ctx.register_axiom(vec![f_var, env_var], prop)?;
        if let Some(p) = proc_opt {
            ctx.bind_reflect_proc(law_id, p)?;
        }
        Ok(SoundnessLawSpec {
            law_id,
            decide_sym,
            eval_sym,
            formula_var: f_var,
            env_var,
        })
    };
    let poly_sound = reg_sound(
        &mut law_ctx,
        &mut interner,
        "polyDec",
        "polyEv",
        Some(ReflectProc::NormalizedPolyEq),
    )?;
    let taut_sound = reg_sound(
        &mut law_ctx,
        &mut interner,
        "tautDec",
        "tautEv",
        Some(ReflectProc::Tautology),
    )?;

    // Verify `#chain` equational proof in BOTH Layer-2 and Layer-3 ProofKernel.
    let (add, zero, a, b) = (
        interner.intern("add"),
        interner.intern("zero"),
        interner.intern("a"),
        interner.intern("b"),
    );
    let (va, vb) = (TheoryExpr::var(a), TheoryExpr::var(b));
    let zc = TheoryExpr::call(zero, Vec::new());
    let deriv = ChainDerivation {
        theory: Some(cr),
        hypotheses: Vec::new(),
        claims: vec![
            TheoryExpr::call(
                add,
                vec![TheoryExpr::call(add, vec![zc, va.clone()]), vb.clone()],
            ),
            TheoryExpr::call(add, vec![va.clone(), vb.clone()]),
            TheoryExpr::call(add, vec![vb.clone(), va.clone()]),
        ],
        steps: vec![
            ChainStep {
                relation: ChainRelation::Eq,
                justification: ChainLinkKind::LawRewrite {
                    law_name: interner.intern("add_zero"),
                    direction: TheoryRewriteDir::LeftToRight,
                    at: TheoryPath(vec![TheoryPathStep::CallArg(0)]),
                    rewrite_rhs: false,
                    bindings: vec![(a, va.clone())],
                },
                span: sp,
            },
            ChainStep {
                relation: ChainRelation::Eq,
                justification: ChainLinkKind::LawRewrite {
                    law_name: interner.intern("add_comm"),
                    direction: TheoryRewriteDir::LeftToRight,
                    at: TheoryPath::default(),
                    rewrite_rhs: false,
                    bindings: vec![(a, va), (b, vb)],
                },
                span: sp,
            },
        ],
        span: sp,
    };
    assert_eq!(
        verify_chain_derivation(&th_reg, &FastHashMap::default(), &deriv, false, &interner)?.grade,
        TheoryEvidenceGrade::Proved
    );
    let empty_refl: FastHashMap<SymId, LawId> = FastHashMap::default();
    let thm_chain = verify_chain_in_proof_kernel(
        &law_ctx,
        &deriv,
        &cr_laws,
        &empty_refl,
        Some(taut_sound.law_id),
    )?;
    assert_eq!(thm_chain.grade(), Grade::Proved);

    // Seal `@decides` reflection into canonical `zed.proof`, verify cold-cache `--replay-only`,
    // and confirm single-byte tamper rejection.
    let mut dec_reg = DecidesRegistry::new();
    let poly_id = dec_reg.register(
        DecidesSpec {
            name: interner.intern("ringPoly"),
            theory_interface_digest: cr_exp.interface_digest,
            soundness: poly_sound,
            stage_profile: CheckerStageProfile {
                name: "ringPoly".to_owned(),
                is_evidence: true,
                uses_fuel: false,
                has_unproved_cycle: false,
                reaches_ports: false,
                has_residual_dynamic_branch: false,
                claims_axiom: false,
                soundness_grade: ProofGrade::Proved,
                span: sp,
            },
            kind: DecidesNormalizerKind::KernelReflect(ReflectProc::NormalizedPolyEq),
            span: sp,
        },
        &law_ctx,
        &interner,
    )?;
    let (x, y) = (interner.intern("x"), interner.intern("y"));
    let poly_goal = ProofExpr::eq(
        ProofExpr::binary(
            BinOp::Mul,
            ProofExpr::binary(BinOp::Add, ProofExpr::var(x), ProofExpr::var(y)),
            ProofExpr::binary(BinOp::Sub, ProofExpr::var(x), ProofExpr::var(y)),
        ),
        ProofExpr::binary(
            BinOp::Sub,
            ProofExpr::binary(BinOp::Mul, ProofExpr::var(x), ProofExpr::var(x)),
            ProofExpr::binary(BinOp::Mul, ProofExpr::var(y), ProofExpr::var(y)),
        ),
    );
    let mut dh = Hasher::new(Domain::Cert);
    dh.write_str("corpus31.provider");
    let refl = run_decides_reflection(
        &dec_reg,
        &post_mix,
        &law_ctx,
        &ReflectRequest {
            normalizer: poly_id,
            expected_theory_digest: cr_exp.interface_digest,
            goal: &poly_goal,
            reified_formula: &poly_goal,
            declared_formula_digest: expr_digest(&poly_goal),
            provider_impl_digest: dh.finish(),
        },
        &interner,
        StageLimits::default(),
    )?;
    assert_eq!(refl.grade, Grade::Proved);
    let pterm = refl.proof_term.as_ref().ok_or("missing proof term")?;
    let art = ZedProofArtifact::build(
        PROOF_KERNEL_VERSION,
        vec![(
            expr_digest(&poly_goal),
            refl.cache_key.clone(),
            WitnessBlock::new(WitnessKind::ProofKernel, encode_proof_term(pterm)),
        )],
    )?;
    let mut bin_bytes = encode_proof_artifact(&art);
    let art_bin = decode_proof_artifact(&bin_bytes)?;
    let art_txt = decode_proof_artifact_text(&encode_proof_artifact_text(&art_bin))?;
    assert_eq!(art, art_txt);

    let rctx = ReplayContext::new().with_proof_kernel_input(
        expr_digest(&poly_goal),
        ProofKernelReplayInput {
            ctx: &law_ctx,
            goal: &poly_goal,
        },
    );
    let rep = verify_proof_artifact_replay_only(&art_txt, &rctx)?;
    assert_eq!(rep.verified_subjects.len(), 1);
    let (cache, _) = ProofArtifactCache::from_verified(art_txt, &rctx)?;
    assert!(
        cache
            .lookup_by_key_digest(refl.cache_key.key_digest())
            .is_some()
    );

    // Tamper check: flipping a byte in the encoded binary proof artifact must fail cleanly!
    let last_idx = bin_bytes.len().saturating_sub(1);
    bin_bytes[last_idx] ^= 0xFF;
    let tampered_ok = decode_proof_artifact(&bin_bytes)
        .ok()
        .and_then(|decoded| verify_proof_artifact_replay_only(&decoded, &rctx).ok())
        .is_some();
    assert!(
        !tampered_ok,
        "tampered zed.proof artifact must fail replay verification"
    );
    Ok(())
}

pub(super) fn verify_multi_spelling_convergence_and_proof_replay() -> TestRes {
    // 1. Alpha-invariant ZIR hashing on alpha-renamed corpus expressions.
    let alpha_a = "f(lhs: int, rhs: int) -> int = (lhs * 3) + rhs;\nmain() -> int = f(10, 12);\n";
    let alpha_b = "f(p: int, q: int) -> int = (p * 3) + q;\nmain() -> int = f(10, 12);\n";
    let ua = compile_source("corpus31_alpha_a.zed", alpha_a, CompileConfig::default())?;
    let ub = compile_source("corpus31_alpha_b.zed", alpha_b, CompileConfig::default())?;
    assert!(!ua.has_errors() && !ub.has_errors());
    let ha = alpha_hash_module(&ua.elaborated().ok_or("elab a")?.module, &ua.interner)?;
    let hb = alpha_hash_module(&ub.elaborated().ok_or("elab b")?.module, &ub.interner)?;
    assert_eq!(
        ha, hb,
        "alpha-renamed spellings must yield identical ZIR alpha hash"
    );

    // 2. E-graph multi-spelling algebraic convergence + EGraphCert binary round-trip + JIT + 4-way parity.
    let spellings = [
        (
            "conv_poly_a",
            "f(a: int, b: int, c: int) -> int = (a * b) + (a * c);\nmain() -> int = f(6, 3, 4);\n",
        ),
        (
            "conv_poly_b",
            "f(a: int, b: int, c: int) -> int = a * (c + b);\nmain() -> int = f(6, 3, 4);\n",
        ),
        (
            "conv_poly_c",
            "f(a: int, b: int, c: int) -> int = ((c * a) + 0) + ((1 * b) * a);\nmain() -> int = f(6, 3, 4);\n",
        ),
    ];
    let dist_cfg = ZirConvergeConfig {
        include_distributive: true,
        cert: CertEmitConfig {
            active_flags: CertLawFlags::EXACT_DEFAULT.with_bits(CertLawFlags::DISTRIBUTIVE_BIT),
            ..CertEmitConfig::default()
        },
        ..ZirConvergeConfig::default()
    };
    let dist_pol = VerifyPolicy::strict_default().allow_distributive();
    let args = [
        (ConstVal::Int(Int::from(6)), ZirType::Int),
        (ConstVal::Int(Int::from(3)), ZirType::Int),
        (ConstVal::Int(Int::from(4)), ZirType::Int),
    ];
    let mut digests = Vec::new();
    for (tag, src) in spellings {
        let unit = compile_source(&format!("{tag}.zed"), src, CompileConfig::default())?;
        assert!(!unit.has_errors());
        let zir = &unit.elaborated().ok_or("elab")?.module;
        let fid = find_unit_func(&unit, "f")?;
        let conv = converge_zir_func(zir, fid, &dist_cfg, &unit.interner)?;
        let decoded = decode_egraph_cert(&encode_egraph_cert(&conv.cert))?;
        assert_eq!(
            verify_egraph_cert(&decoded, &dist_pol)?.grade,
            Grade::Proved
        );
        assert_canonical_jit_parity(tag, &conv.canonical_module, &args, &unit, "int:42")?;
        let _ = assert_four_way_and_elf_audit(tag, src, "int:42")?;
        digests.push(conv.canonical_digest);
    }
    assert_eq!(digests[0], digests[1]);
    assert_eq!(digests[1], digests[2]);

    // 3. EGraphCert + TraceOrderCert preservation bridge in tiny TCB.
    let tr_src = "f(x: int) -> int = x + 0;\nmain() -> int = f(42);\n";
    let u_tr = compile_source("corpus31_trace_eg.zed", tr_src, CompileConfig::default())?;
    let before_mod = &u_tr.elaborated().ok_or("elab")?.module;
    let before_trace = u_tr
        .pre_spec_trace_order_cert
        .as_ref()
        .ok_or("missing pre_spec_trace_order_cert")?;
    let fid = find_unit_func(&u_tr, "f")?;
    let mut eg = EGraph::new();
    let root = lower_zir_func_to_egraph(before_mod, fid, &mut eg, &[])?;
    let _ = eg.rebuild()?;
    let rules = standard_algebraic_rules();
    let _ = BackoffScheduler::new(SchedulerConfig::default())?.saturate(&mut eg, &rules)?;
    let ext = extract_acyclic(
        &eg,
        root,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )?;
    let tr_after_src = "f(x: int) -> int = x;\nmain() -> int = f(42);\n";
    let u_after = compile_source(
        "corpus31_trace_eg_after.zed",
        tr_after_src,
        CompileConfig::default(),
    )?;
    let after_mod = &u_after.elaborated().ok_or("elab after")?.module;
    let after_trace = u_after
        .pre_spec_trace_order_cert
        .as_ref()
        .ok_or("missing after pre_spec_trace_order_cert")?;
    let prov: Vec<_> = after_mod
        .ddg_ranks
        .iter()
        .filter_map(|ar| {
            before_mod
                .ddg_ranks
                .iter()
                .find(|br| br.version_rank == ar.version_rank)
                .map(|br| (ar.value, br.value))
        })
        .collect();
    let tr_cert = emit_egraph_cert_with_trace_order(
        &eg,
        root,
        &ext,
        &rules,
        &CertEmitConfig::default(),
        &TraceOrderContext {
            before_module: before_mod,
            before_trace,
            after_module: after_mod,
            after_trace,
            value_provenance: &prov,
            interner: &u_tr.interner,
        },
    )?;
    let tr_rep = verify_egraph_cert_with_trace_order(
        &tr_cert,
        &VerifyPolicy::strict_default(),
        before_mod,
        before_trace,
        after_mod,
        after_trace,
        &u_tr.interner,
    )?;
    assert_eq!(tr_rep.grade, Grade::Proved);

    // 4. Algebraic `#chain` + `@decides` -> `zed.proof --replay-only` + tamper check.
    verify_proof_replay_artifact()?;
    Ok(())
}
