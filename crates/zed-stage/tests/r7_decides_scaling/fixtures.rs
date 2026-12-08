//! Shared proof-kernel, theory-registry, and batch fixtures for
//! `r7_decides_scaling`.

#![forbid(unsafe_code)]

use zed_check::facet::{CheckerStageProfile, ProofGrade};
use zed_check::theories::{
    ChainDerivation, ChainLinkKind, ChainRelation, ChainStep, TheoryExpr, TheoryPath,
    TheoryRegistry, TheoryRewriteDir, comm_ring_theory, monoid_theory, non_comm_ring_theory,
    semigroup_theory,
};
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{Interner, SymId};
use zed_span::{FileId, Span};
use zed_stage::decides::{
    DecidesId, DecidesNormalizerKind, DecidesRegistry, DecidesSpec, MixQuiescenceProof,
    ReflectRequest, SoundnessLawSpec, register_theory_laws_in_kernel, run_decides_reflection,
};
use zed_stage::{StageLimits, compile_unit_interleaved};
use zed_types::TypeArena;
use zed_verify::{
    BinOp, Grade, LawContext, LawId, PROOF_KERNEL_VERSION, ProofArtifactCache, ProofCacheKey,
    ProofExpr, ProofKernel, ProofKernelReplayInput, ProofTerm, ReflectProc, ReplayContext,
    WitnessBlock, WitnessKind, ZedProofArtifact, encode_proof_term, expr_digest,
};

fn mk_digest(tag: &str) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(tag);
    h.finish()
}

fn build_post_mix(interner: &mut Interner) -> Option<MixQuiescenceProof> {
    let s = compile_unit_interleaved(
        FileId(0),
        "c = 1 + 2;\nmain() = c;\n",
        interner,
        StageLimits::default(),
    )
    .ok()?;
    MixQuiescenceProof::from_staged_unit(&s).ok()
}

fn reg_soundness(
    ctx: &mut LawContext,
    interner: &mut Interner,
    dec: &str,
    ev: &str,
    proc: Option<ReflectProc>,
) -> Option<SoundnessLawSpec> {
    let (decide_sym, eval_sym, f_var, env_var) = (
        interner.intern(dec),
        interner.intern(ev),
        interner.intern("f"),
        interner.intern("env"),
    );
    let prop = ProofExpr::implies(
        ProofExpr::call(decide_sym, vec![ProofExpr::var(f_var)]),
        ProofExpr::call(
            eval_sym,
            vec![ProofExpr::var(f_var), ProofExpr::var(env_var)],
        ),
    );
    let ax_id = ctx
        .register_axiom(vec![f_var, env_var], prop.clone())
        .ok()?;
    let law_id = if let Some(p) = proc {
        ctx.bind_reflect_proc(ax_id, p).ok()?;
        ax_id
    } else {
        let args = vec![ProofExpr::var(f_var), ProofExpr::var(env_var)];
        let thm = ProofKernel::verify(ctx, &prop, &ProofTerm::Use { rule: ax_id, args }).ok()?;
        assert_eq!(thm.grade(), Grade::Proved);
        ctx.register_theorem(vec![f_var, env_var], &thm).ok()?
    };
    Some(SoundnessLawSpec {
        law_id,
        decide_sym,
        eval_sym,
        formula_var: f_var,
        env_var,
    })
}

fn reg_decides(
    reg: &mut DecidesRegistry,
    name: &str,
    theory_digest: Digest,
    soundness: SoundnessLawSpec,
    kind: DecidesNormalizerKind,
    law_ctx: &LawContext,
    interner: &mut Interner,
) -> Option<DecidesId> {
    let sp = Span::synthetic();
    let stage_profile = CheckerStageProfile {
        name: name.to_owned(),
        is_evidence: true,
        uses_fuel: false,
        has_unproved_cycle: false,
        reaches_ports: false,
        has_residual_dynamic_branch: false,
        claims_axiom: false,
        soundness_grade: ProofGrade::Proved,
        span: sp,
    };
    let spec = DecidesSpec {
        name: interner.intern(name),
        theory_interface_digest: theory_digest,
        soundness,
        stage_profile,
        kind,
        span: sp,
    };
    reg.register(spec, law_ctx, interner).ok()
}

pub(super) struct BatchFixture {
    interner: Interner,
    law_ctx: LawContext,
    reg: DecidesRegistry,
    post_mix: MixQuiescenceProof,
    normalizer: DecidesId,
    theory_digest: Digest,
    pub(super) goals: Vec<(ProofExpr, Digest)>,
    provider_digest: Digest,
}

pub(super) fn build_poly_fixture(n_vars: usize) -> Option<BatchFixture> {
    let mut interner = Interner::new();
    let post_mix = build_post_mix(&mut interner)?;
    let theory_digest = mk_digest("theory.CommRing");
    let mut law_ctx = LawContext::new();
    let sound = reg_soundness(
        &mut law_ctx,
        &mut interner,
        "polyDecide",
        "polyEval",
        Some(ReflectProc::NormalizedPolyEq),
    )?;
    let mut reg = DecidesRegistry::new();
    let normalizer = reg_decides(
        &mut reg,
        "polyNorm",
        theory_digest,
        sound,
        DecidesNormalizerKind::KernelReflect(ReflectProc::NormalizedPolyEq),
        &law_ctx,
        &mut interner,
    )?;
    let basis = ["x0", "x1", "x2", "x3"].map(|s| interner.intern(s));
    let mut lhs = ProofExpr::var(basis[0]);
    for i in 1..n_vars {
        lhs = ProofExpr::binary(BinOp::Add, lhs, ProofExpr::var(basis[i % basis.len()]));
    }
    let mut rhs = ProofExpr::var(basis[(n_vars - 1) % basis.len()]);
    for i in (0..n_vars - 1).rev() {
        rhs = ProofExpr::binary(BinOp::Add, rhs, ProofExpr::var(basis[i % basis.len()]));
    }
    let goal = ProofExpr::eq(lhs, rhs);
    let gd = expr_digest(&goal);
    Some(BatchFixture {
        interner,
        law_ctx,
        reg,
        post_mix,
        normalizer,
        theory_digest,
        goals: vec![(goal, gd)],
        provider_digest: mk_digest("provider.A"),
    })
}

pub(super) struct KernelChainFixture {
    pub(super) law_ctx: LawContext,
    pub(super) law_ids: FastHashMap<SymId, LawId>,
    pub(super) empty_refl: FastHashMap<SymId, LawId>,
    pub(super) deriv: ChainDerivation,
}

pub(super) fn build_kernel_chain_fixture(steps_n: usize) -> Option<KernelChainFixture> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let (f, x, y, flip) = (
        interner.intern("f"),
        interner.intern("x"),
        interner.intern("y"),
        interner.intern("flip"),
    );
    let mut law_ctx = LawContext::new();
    let eq_prop = ProofExpr::eq(
        ProofExpr::call(f, vec![ProofExpr::var(x), ProofExpr::var(y)]),
        ProofExpr::call(f, vec![ProofExpr::var(y), ProofExpr::var(x)]),
    );
    let flip_id = law_ctx.register_axiom(vec![x, y], eq_prop).ok()?;
    let mut law_ids = FastHashMap::default();
    law_ids.insert(flip, flip_id);
    let (a, b) = (
        TheoryExpr::var(interner.intern("a")),
        TheoryExpr::var(interner.intern("b")),
    );
    let ab = TheoryExpr::call(f, vec![a.clone(), b.clone()]);
    let ba = TheoryExpr::call(f, vec![b.clone(), a.clone()]);
    let mut claims = Vec::with_capacity(steps_n + 1);
    let mut steps = Vec::with_capacity(steps_n);
    claims.push(ab.clone());
    for i in 0..steps_n {
        let even = i % 2 == 0;
        claims.push(if even { ba.clone() } else { ab.clone() });
        let binds = if even {
            vec![(x, a.clone()), (y, b.clone())]
        } else {
            vec![(x, b.clone()), (y, a.clone())]
        };
        steps.push(ChainStep {
            relation: ChainRelation::Eq,
            justification: ChainLinkKind::LawRewrite {
                law_name: flip,
                direction: TheoryRewriteDir::LeftToRight,
                at: TheoryPath::default(),
                rewrite_rhs: false,
                bindings: binds,
            },
            span: sp,
        });
    }
    Some(KernelChainFixture {
        law_ctx,
        law_ids,
        empty_refl: FastHashMap::default(),
        deriv: ChainDerivation {
            theory: None,
            hypotheses: Vec::new(),
            claims,
            steps,
            span: sp,
        },
    })
}

pub(super) struct CacheSwapFixture {
    pub(super) cache: ProofArtifactCache,
    pub(super) swapped_key_digests: Vec<Digest>,
}

pub(super) fn build_cache_swap_fixture(n: usize) -> Option<CacheSwapFixture> {
    let mut interner = Interner::new();
    let mut law_ctx = LawContext::new();
    let sound = reg_soundness(
        &mut law_ctx,
        &mut interner,
        "d",
        "e",
        Some(ReflectProc::Tautology),
    )?
    .law_id;
    let (td, dd, pa, pb) = (
        mk_digest("theory.Monoid"),
        mk_digest("decides.Taut"),
        mk_digest("provider.Linear"),
        mk_digest("provider.Pam"),
    );
    let (mut goals, mut entries, mut swapped_key_digests) = (
        Vec::with_capacity(n),
        Vec::with_capacity(n),
        Vec::with_capacity(n),
    );
    for i in 0..n {
        let v = interner.intern(&format!("v_{i}"));
        let g = ProofExpr::eq(ProofExpr::var(v), ProofExpr::var(v));
        let gd = expr_digest(&g);
        let term = ProofTerm::Reflect {
            sound,
            formula: Box::new(g.clone()),
            formula_digest: gd,
        };
        let block = WitnessBlock::new(WitnessKind::ProofKernel, encode_proof_term(&term));
        let key_a = ProofCacheKey::from_interface_provider(gd, vec![dd], vec![td], pa);
        let key_b = ProofCacheKey::from_interface_provider(gd, vec![dd], vec![td], pb);
        swapped_key_digests.push(key_b.key_digest());
        entries.push((gd, key_a, block));
        goals.push((gd, g));
    }
    let artifact = ZedProofArtifact::build(PROOF_KERNEL_VERSION, entries).ok()?;
    let mut rctx = ReplayContext::new();
    for (gd, g) in &goals {
        rctx = rctx.with_proof_kernel_input(
            *gd,
            ProofKernelReplayInput {
                ctx: &law_ctx,
                goal: g,
            },
        );
    }
    let (cache, _) = ProofArtifactCache::from_verified(artifact, &rctx).ok()?;
    Some(CacheSwapFixture {
        cache,
        swapped_key_digests,
    })
}

pub(super) fn build_monoid_batch_fixture(n_goals: usize) -> Option<BatchFixture> {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let sp = Span::synthetic();
    let post_mix = build_post_mix(&mut interner)?;
    let mut th_reg = TheoryRegistry::new();
    let sg = th_reg
        .register_theory(
            semigroup_theory(arena.int_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .ok()?;
    let mon = th_reg
        .register_theory(
            monoid_theory(sg, arena.int_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .ok()?;
    let exp = th_reg.expanded(mon)?.clone();
    let mut law_ctx = LawContext::new();
    let laws = register_theory_laws_in_kernel(&mut law_ctx, &exp, false).ok()?;
    let sound = reg_soundness(&mut law_ctx, &mut interner, "monDec", "monEv", None)?;
    let (combine, empty) = (interner.intern("combine"), interner.intern("empty"));
    let kind = DecidesNormalizerKind::MonoidFlatten {
        op: combine,
        identity: Some(empty),
        assoc_law: *laws.get(&interner.intern("combine_assoc"))?,
        left_id_law: laws.get(&interner.intern("left_identity")).copied(),
        right_id_law: laws.get(&interner.intern("right_identity")).copied(),
        tautology_law: None,
    };
    let mut reg = DecidesRegistry::new();
    let normalizer = reg_decides(
        &mut reg,
        "monFlatBench",
        exp.interface_digest,
        sound,
        kind,
        &law_ctx,
        &mut interner,
    )?;
    let (a, b, c) = (
        ProofExpr::var(interner.intern("a")),
        ProofExpr::var(interner.intern("b")),
        ProofExpr::var(interner.intern("c")),
    );
    let e = ProofExpr::call(empty, Vec::new());
    let lhs = ProofExpr::call(
        combine,
        vec![
            ProofExpr::call(combine, vec![e.clone(), a.clone()]),
            ProofExpr::call(combine, vec![b.clone(), c.clone()]),
        ],
    );
    let rhs = ProofExpr::call(
        combine,
        vec![
            a,
            ProofExpr::call(combine, vec![b, ProofExpr::call(combine, vec![c, e])]),
        ],
    );
    let goal = ProofExpr::eq(lhs, rhs);
    let gd = expr_digest(&goal);
    Some(BatchFixture {
        interner,
        law_ctx,
        reg,
        post_mix,
        normalizer,
        theory_digest: exp.interface_digest,
        goals: vec![(goal, gd); n_goals],
        provider_digest: mk_digest("provider.Monoid"),
    })
}

pub(super) fn build_comm_batch_fixture(n_goals: usize) -> Option<BatchFixture> {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let sp = Span::synthetic();
    let post_mix = build_post_mix(&mut interner)?;
    let mut th_reg = TheoryRegistry::new();
    let ncr = th_reg
        .register_theory(
            non_comm_ring_theory(arena.int_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .ok()?;
    let cr = th_reg
        .register_theory(comm_ring_theory(ncr, &mut interner, sp), &arena, &interner)
        .ok()?;
    let exp = th_reg.expanded(cr)?.clone();
    let mut law_ctx = LawContext::new();
    let laws = register_theory_laws_in_kernel(&mut law_ctx, &exp, false).ok()?;
    let sound = reg_soundness(&mut law_ctx, &mut interner, "acDec", "acEv", None)?;
    let (add, zero) = (interner.intern("add"), interner.intern("zero"));
    let kind = DecidesNormalizerKind::CommMonoidSort {
        op: add,
        identity: Some(zero),
        assoc_law: *laws.get(&interner.intern("add_assoc"))?,
        comm_law: *laws.get(&interner.intern("add_comm"))?,
        left_id_law: laws.get(&interner.intern("add_zero")).copied(),
        right_id_law: laws.get(&interner.intern("add_zero_right")).copied(),
        tautology_law: None,
    };
    let mut reg = DecidesRegistry::new();
    let normalizer = reg_decides(
        &mut reg,
        "commSortBench",
        exp.interface_digest,
        sound,
        kind,
        &law_ctx,
        &mut interner,
    )?;
    let vars: Vec<ProofExpr> = (0..8)
        .map(|i| ProofExpr::var(interner.intern(&format!("v{i}"))))
        .collect();
    let mut lhs = vars[0].clone();
    for v in &vars[1..] {
        lhs = ProofExpr::call(add, vec![lhs, v.clone()]);
    }
    let mut rhs = vars[7].clone();
    for v in vars[..7].iter().rev() {
        rhs = ProofExpr::call(add, vec![v.clone(), rhs]);
    }
    let goal = ProofExpr::eq(lhs, rhs);
    let gd = expr_digest(&goal);
    Some(BatchFixture {
        interner,
        law_ctx,
        reg,
        post_mix,
        normalizer,
        theory_digest: exp.interface_digest,
        goals: vec![(goal, gd); n_goals],
        provider_digest: mk_digest("provider.Comm"),
    })
}

pub(super) fn run_one(fx: &BatchFixture, goal: &ProofExpr, gd: Digest) {
    let req = ReflectRequest {
        normalizer: fx.normalizer,
        expected_theory_digest: fx.theory_digest,
        goal,
        reified_formula: goal,
        declared_formula_digest: gd,
        provider_impl_digest: fx.provider_digest,
    };
    assert!(
        run_decides_reflection(
            &fx.reg,
            &fx.post_mix,
            &fx.law_ctx,
            &req,
            &fx.interner,
            StageLimits::default()
        )
        .is_ok()
    );
}

pub(super) fn run_batch(fx: &BatchFixture) -> usize {
    for (goal, gd) in &fx.goals {
        run_one(fx, goal, *gd);
    }
    fx.goals.len()
}
