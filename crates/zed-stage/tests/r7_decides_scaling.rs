//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `zed_stage::decides` (`R7-03b/theories`):
//! 1. `O(N)` post-`mix` metered `@decides` reflection (`NormalizedPolyEq`
//!    + `ProofKernel::verify`, `64 -> 512` terms over fixed 4-var basis, `MustAllocate`, `<= 9.0x`).
//! 2. `O(N)` `verify_chain_in_proof_kernel` end-to-end `#chain` lowering and
//!    independent `ProofKernel::verify` (`128 -> 1,024` steps, `MustAllocate`, `<= 9.0x`).
//! 3. `O(1)` steady-state zero-allocation interface-pinned `ProofArtifactCache`
//!    lookup across provider swap (`1,024 -> 8,192`, `ExpectZero`, `<= 1.5x`).
//! 4. Quadratic `O(n^2)`, allocating `ExpectZero`, and `Sublinear(1.5)` negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_check::facet::{CheckerStageProfile, ProofGrade};
use zed_check::theories::{
    ChainDerivation, ChainLinkKind, ChainRelation, ChainStep, TheoryExpr, TheoryPath,
    TheoryRegistry, TheoryRewriteDir, monoid_theory, semigroup_theory,
};
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{Interner, SymId};
use zed_span::{FileId, Span};
use zed_stage::decides::{
    DecidesId, DecidesNormalizerKind, DecidesRegistry, DecidesSpec, MixQuiescenceProof,
    ReflectRequest, SoundnessLawSpec, register_theory_laws_in_kernel, run_decides_reflection,
    verify_chain_in_proof_kernel,
};
use zed_stage::{StageLimits, compile_unit_interleaved};
use zed_types::TypeArena;
use zed_verify::{
    BinOp, LawContext, LawId, PROOF_KERNEL_VERSION, ProofArtifactCache, ProofCacheKey, ProofExpr,
    ProofKernelReplayInput, ProofTerm, ReflectProc, ReplayContext, WitnessBlock, WitnessKind,
    ZedProofArtifact, encode_proof_term, expr_digest,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn mk_digest(tag: &str) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(tag);
    h.finish()
}

fn assert_linear(rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[{}] work={:.2}x ({} -> {} {:?}), bytes={:?} ({} -> {} B)",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.metric,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x > {PREFERRED_RATIO:.1}x",
        rep.name,
        rep.work_ratio
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes_ratio {br:.2}x > {PREFERRED_RATIO:.1}x",
            rep.name
        );
    }
    Ok(())
}

struct PolyReflectFixture {
    interner: Interner,
    law_ctx: LawContext,
    reg: DecidesRegistry,
    post_mix: MixQuiescenceProof,
    normalizer: DecidesId,
    theory_digest: Digest,
    goal: ProofExpr,
    goal_digest: Digest,
    provider_digest: Digest,
}

fn build_poly_reflect_fixture(n_vars: usize) -> Option<PolyReflectFixture> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let staged = compile_unit_interleaved(
        FileId(0),
        "c = 1 + 2;\nmain() = c;\n",
        &mut interner,
        StageLimits::default(),
    )
    .ok()?;
    let post_mix = MixQuiescenceProof::from_staged_unit(&staged).ok()?;
    let theory_digest = mk_digest("theory.CommRing");

    let mut law_ctx = LawContext::new();
    let decide_sym = interner.intern("polyDecide");
    let eval_sym = interner.intern("polyEval");
    let f_var = interner.intern("f");
    let env_var = interner.intern("env");
    let prop = ProofExpr::implies(
        ProofExpr::call(decide_sym, vec![ProofExpr::var(f_var)]),
        ProofExpr::call(
            eval_sym,
            vec![ProofExpr::var(f_var), ProofExpr::var(env_var)],
        ),
    );
    let law_id = law_ctx.register_axiom(vec![f_var, env_var], prop).ok()?;
    law_ctx
        .bind_reflect_proc(law_id, ReflectProc::NormalizedPolyEq)
        .ok()?;

    let mut reg = DecidesRegistry::new();
    let normalizer = reg
        .register(
            DecidesSpec {
                name: interner.intern("polyNorm"),
                theory_interface_digest: theory_digest,
                soundness: SoundnessLawSpec {
                    law_id,
                    decide_sym,
                    eval_sym,
                    formula_var: f_var,
                    env_var,
                },
                stage_profile: CheckerStageProfile {
                    name: "polyNorm".to_owned(),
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
        )
        .ok()?;

    let basis: [SymId; 4] = [
        interner.intern("x0"),
        interner.intern("x1"),
        interner.intern("x2"),
        interner.intern("x3"),
    ];
    let mut lhs = ProofExpr::var(basis[0]);
    for i in 1..n_vars {
        lhs = ProofExpr::binary(BinOp::Add, lhs, ProofExpr::var(basis[i % basis.len()]));
    }
    let mut rhs = ProofExpr::var(basis[(n_vars - 1) % basis.len()]);
    for i in (0..n_vars - 1).rev() {
        rhs = ProofExpr::binary(BinOp::Add, rhs, ProofExpr::var(basis[i % basis.len()]));
    }
    let goal = ProofExpr::eq(lhs, rhs);
    let goal_digest = expr_digest(&goal);
    Some(PolyReflectFixture {
        interner,
        law_ctx,
        reg,
        post_mix,
        normalizer,
        theory_digest,
        goal,
        goal_digest,
        provider_digest: mk_digest("provider.A"),
    })
}

struct KernelChainFixture {
    law_ctx: LawContext,
    law_ids: FastHashMap<SymId, LawId>,
    empty_refl: FastHashMap<SymId, LawId>,
    deriv: ChainDerivation,
}

fn build_kernel_chain_fixture(steps_n: usize) -> Option<KernelChainFixture> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f = interner.intern("f");
    let x = interner.intern("x");
    let y = interner.intern("y");
    let flip = interner.intern("flip");
    let mut law_ctx = LawContext::new();
    let flip_id = law_ctx
        .register_axiom(
            vec![x, y],
            ProofExpr::eq(
                ProofExpr::call(f, vec![ProofExpr::var(x), ProofExpr::var(y)]),
                ProofExpr::call(f, vec![ProofExpr::var(y), ProofExpr::var(x)]),
            ),
        )
        .ok()?;
    let mut law_ids = FastHashMap::default();
    law_ids.insert(flip, flip_id);

    let a = TheoryExpr::var(interner.intern("a"));
    let b = TheoryExpr::var(interner.intern("b"));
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

struct CacheSwapFixture {
    cache: ProofArtifactCache,
    swapped_key_digests: Vec<Digest>,
}

fn build_cache_swap_fixture(n: usize) -> Option<CacheSwapFixture> {
    let mut interner = Interner::new();
    let mut law_ctx = LawContext::new();
    let f = interner.intern("f");
    let env = interner.intern("env");
    let dec = interner.intern("d");
    let ev = interner.intern("e");
    let sound = law_ctx
        .register_axiom(
            vec![f, env],
            ProofExpr::implies(
                ProofExpr::call(dec, vec![ProofExpr::var(f)]),
                ProofExpr::call(ev, vec![ProofExpr::var(f), ProofExpr::var(env)]),
            ),
        )
        .ok()?;
    law_ctx
        .bind_reflect_proc(sound, ReflectProc::Tautology)
        .ok()?;

    let theory_dig = mk_digest("theory.Monoid");
    let decides_dig = mk_digest("decides.Taut");
    let prov_a = mk_digest("provider.Linear");
    let prov_b = mk_digest("provider.Pam");

    let mut goals = Vec::with_capacity(n);
    let mut entries = Vec::with_capacity(n);
    let mut swapped_key_digests = Vec::with_capacity(n);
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
        let key_a =
            ProofCacheKey::from_interface_provider(gd, vec![decides_dig], vec![theory_dig], prov_a);
        let key_b =
            ProofCacheKey::from_interface_provider(gd, vec![decides_dig], vec![theory_dig], prov_b);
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

struct MonoidBatchFixture {
    interner: Interner,
    law_ctx: LawContext,
    reg: DecidesRegistry,
    post_mix: MixQuiescenceProof,
    normalizer: DecidesId,
    theory_digest: Digest,
    goals: Vec<(ProofExpr, Digest)>,
    provider_digest: Digest,
}

fn build_monoid_batch_fixture(n_goals: usize) -> Option<MonoidBatchFixture> {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let sp = Span::synthetic();
    let staged = compile_unit_interleaved(
        FileId(0),
        "c = 1 + 2;\nmain() = c;\n",
        &mut interner,
        StageLimits::default(),
    )
    .ok()?;
    let post_mix = MixQuiescenceProof::from_staged_unit(&staged).ok()?;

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
    let mon_exp = th_reg.expanded(mon)?.clone();

    let mut law_ctx = LawContext::new();
    let mon_laws = register_theory_laws_in_kernel(&mut law_ctx, &mon_exp, false).ok()?;
    let decide_sym = interner.intern("monDec");
    let eval_sym = interner.intern("monEv");
    let f_var = interner.intern("f");
    let env_var = interner.intern("env");
    let sound_id = law_ctx
        .register_axiom(
            vec![f_var, env_var],
            ProofExpr::implies(
                ProofExpr::call(decide_sym, vec![ProofExpr::var(f_var)]),
                ProofExpr::call(
                    eval_sym,
                    vec![ProofExpr::var(f_var), ProofExpr::var(env_var)],
                ),
            ),
        )
        .ok()?;

    let combine = interner.intern("combine");
    let empty = interner.intern("empty");
    let mut reg = DecidesRegistry::new();
    let normalizer = reg
        .register(
            DecidesSpec {
                name: interner.intern("monFlatBench"),
                theory_interface_digest: mon_exp.interface_digest,
                soundness: SoundnessLawSpec {
                    law_id: sound_id,
                    decide_sym,
                    eval_sym,
                    formula_var: f_var,
                    env_var,
                },
                stage_profile: CheckerStageProfile {
                    name: "monFlatBench".to_owned(),
                    is_evidence: true,
                    uses_fuel: false,
                    has_unproved_cycle: false,
                    reaches_ports: false,
                    has_residual_dynamic_branch: false,
                    claims_axiom: false,
                    soundness_grade: ProofGrade::Proved,
                    span: sp,
                },
                kind: DecidesNormalizerKind::MonoidFlatten {
                    op: combine,
                    identity: Some(empty),
                    assoc_law: *mon_laws.get(&interner.intern("combine_assoc"))?,
                    left_id_law: mon_laws.get(&interner.intern("left_identity")).copied(),
                    right_id_law: mon_laws.get(&interner.intern("right_identity")).copied(),
                    tautology_law: None,
                },
                span: sp,
            },
            &law_ctx,
            &interner,
        )
        .ok()?;

    let (a, b, c) = (
        ProofExpr::var(interner.intern("a")),
        ProofExpr::var(interner.intern("b")),
        ProofExpr::var(interner.intern("c")),
    );
    let e = ProofExpr::call(empty, Vec::new());
    let mut goals = Vec::with_capacity(n_goals);
    for _ in 0..n_goals {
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
                a.clone(),
                ProofExpr::call(
                    combine,
                    vec![
                        b.clone(),
                        ProofExpr::call(combine, vec![c.clone(), e.clone()]),
                    ],
                ),
            ],
        );
        let goal = ProofExpr::eq(lhs, rhs);
        let gd = expr_digest(&goal);
        goals.push((goal, gd));
    }
    Some(MonoidBatchFixture {
        interner,
        law_ctx,
        reg,
        post_mix,
        normalizer,
        theory_digest: mon_exp.interface_digest,
        goals,
        provider_digest: mk_digest("provider.MonoidBench"),
    })
}

#[test]
fn r7_decides_pmu_scaling_and_negative_controls() -> BenchRes {
    // 1. O(N log N) post-mix metered `@decides` reflection + `ProofKernel::verify` (64 -> 512 vars).
    let r_poly = check_scaling(
        "decides_poly_reflect_64_to_512",
        64,
        3,
        build_poly_reflect_fixture,
        |prep| {
            assert!(prep.is_some());
            if let Some(ref fx) = *prep {
                let res = run_decides_reflection(
                    &fx.reg,
                    &fx.post_mix,
                    &fx.law_ctx,
                    &ReflectRequest {
                        normalizer: fx.normalizer,
                        expected_theory_digest: fx.theory_digest,
                        goal: &fx.goal,
                        reified_formula: &fx.goal,
                        declared_formula_digest: fx.goal_digest,
                        provider_impl_digest: fx.provider_digest,
                    },
                    &fx.interner,
                    StageLimits::default(),
                );
                assert!(res.is_ok());
                return black_box(res.ok());
            }
            black_box(None)
        },
    )?;
    assert_linear(&r_poly)?;

    // 2. O(N) `#chain` lowering + independent `ProofKernel::verify` (128 -> 1,024 steps).
    let r_chain = check_scaling(
        "decides_kernel_chain_verify_128_to_1024",
        128,
        3,
        build_kernel_chain_fixture,
        |prep| {
            assert!(prep.is_some());
            if let Some(ref fx) = *prep {
                let thm = verify_chain_in_proof_kernel(
                    &fx.law_ctx,
                    &fx.deriv,
                    &fx.law_ids,
                    &fx.empty_refl,
                    None,
                );
                assert!(thm.is_ok());
                return black_box(thm.ok());
            }
            black_box(None)
        },
    )?;
    assert_linear(&r_chain)?;

    // 3. O(N) metered `MonoidFlatten` + `ProofKernel::verify` across `64 -> 512` monoid goals.
    let r_mon = check_scaling(
        "decides_monoid_flatten_64_to_512",
        64,
        3,
        build_monoid_batch_fixture,
        |prep| {
            assert!(prep.is_some());
            let mut out = Vec::new();
            if let Some(ref fx) = *prep {
                out.reserve(fx.goals.len());
                for (goal, gd) in &fx.goals {
                    let res = run_decides_reflection(
                        &fx.reg,
                        &fx.post_mix,
                        &fx.law_ctx,
                        &ReflectRequest {
                            normalizer: fx.normalizer,
                            expected_theory_digest: fx.theory_digest,
                            goal,
                            reified_formula: goal,
                            declared_formula_digest: *gd,
                            provider_impl_digest: fx.provider_digest,
                        },
                        &fx.interner,
                        StageLimits::default(),
                    );
                    assert!(res.is_ok());
                    if let Ok(v) = res {
                        out.push(v);
                    }
                }
            }
            black_box(out)
        },
    )?;
    assert_linear(&r_mon)?;

    // 4. O(1) ExpectZero interface-pinned `ProofArtifactCache` lookup across provider swap.
    let r_o1 = check_scaling(
        "decides_provider_swap_cache_o1_zero_alloc_512_to_4096",
        512,
        3,
        build_cache_swap_fixture,
        |prep| {
            assert!(prep.is_some());
            let mut hits = 0usize;
            if let Some(ref fx) = *prep {
                let n = fx.swapped_key_digests.len();
                for q in 0..2_048usize {
                    let kd = fx.swapped_key_digests[(q * 19) % n];
                    if fx.cache.lookup_by_key_digest(black_box(kd)).is_some() {
                        hits += 1;
                    }
                }
            }
            assert_eq!(hits, 2_048);
            black_box(hits)
        },
    )?;
    eprintln!(
        "[{}] work={:.2}x ({} -> {} {:?}), bytes=({} -> {} B)",
        r_o1.name,
        r_o1.work_ratio,
        r_o1.work_small,
        r_o1.work_large,
        r_o1.metric,
        r_o1.bytes_small,
        r_o1.bytes_large,
    );
    r_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    r_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    // 4. Negative controls proving quadratic, ExpectZero, and Sublinear checks can fail.
    let quad_err = check_scaling(
        "decides_neg_control_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i ^ j);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        quad_err,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    assert!(r_chain.assert_bytes(BytesExpectation::ExpectZero).is_err());
    assert!(
        r_chain
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    Ok(())
}
