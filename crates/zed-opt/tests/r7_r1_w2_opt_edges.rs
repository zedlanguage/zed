//! Dedicated edge & branch-coverage tests for `R7-R1-W2` `zed-opt` and `zed-zir` modules:
//! `strassen_rec`, `newton_fix/{semiring,solver,tropical_exact}`, `par_fork_plan/spec_admit`,
//! `placement/taint`, `proof_catalog/ddg_unlock`, `vectorize/slp_plan`, and `zed-zir/niche`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_num::{Int, Rat};
use zed_opt::bilinear_lower::{
    BilinearLowerError, BilinearLoweringPolicy, FloatStrassenSpec,
    verify_float_strassen_fptaylor_for_size,
};
use zed_opt::newton_fix::{
    BoolSemiring, IdempotentSemiring, NewtonConfig, NewtonError, PolySystem, PolyTerm, PolyVar,
    TropicalI64, TropicalU64, solve_kleene_naive, solve_newton, solve_selective_superior,
};
use zed_opt::par_fork_plan::{ForkPlanConfig, SpecAdmitReject, admit_speculative_select};
use zed_opt::placement::{
    DeviceAssignment, PlacementConfig, PlacementProfile, PlacementReason, PlacementTargetKind,
    plan_placement, verify_placement_plan,
};
use zed_opt::proof_catalog::{DdgUnlockError, analyze_ddg_proof_unlocks};
use zed_opt::vectorize::{SimdTargetSpec, plan_module_slp_packs};
use zed_span::Span;
use zed_verify::fptaylor::{ErrorBudget, FpFormat, FpTaylorError, RatInterval};
use zed_verify::{DisjointWriteWitness, HyperplaneWitness, TraceOrderCert};
use zed_zir::{
    CanonicalNicheContext, CanonicalNicheKind, Congruence, ConstVal, CostHint, DagChunkEdge,
    DagChunkMeta, DagInputSource, DagScheduleEmitSpec, DdgEdgeRank, DomainSummary, EdgeFact,
    ForkMode, FrameAccessKind, FrameAccessSite, FrameBoundsProof, FrameVarWindowSpec,
    FrameWindowPlan, IntInterval, ModuleBuilder, NodeId, NodeKind, ParamSpec, PortOp, PrimOp,
    RegionKind, ThetaRetentionSpec, ThetaStepCountSpec, ValueDdgRank, ValueId, VersionRank,
    WorkQuantum, ZirType, classify_canonical_niche,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn u10_strassen_rec_all_budget_and_domain_branches() -> TestRes {
    let policy = BilinearLoweringPolicy::standard(64, false);
    let pos_iv = RatInterval::new(Rat::from_int(Int::from(10)), Rat::from_int(Int::from(11)))
        .ok_or("bad pos")?;
    let neg_iv = RatInterval::new(Rat::from_int(Int::from(-3)), Rat::from_int(Int::from(-1)))
        .ok_or("bad neg")?;
    let zero_iv = RatInterval::new(Rat::from_int(Int::from(-1)), Rat::from_int(Int::from(1)))
        .ok_or("bad zero")?;

    // 1. problem_size <= crossover_n (single level) + Rel & Both budgets on positive domain.
    let spec_rel = FloatStrassenSpec {
        format: FpFormat::F64,
        budget: ErrorBudget::Rel(Rat::new(Int::from(1), Int::from(1_000_000i64))?),
        a_domain: pos_iv.clone(),
        b_domain: pos_iv.clone(),
    };
    let r32 = verify_float_strassen_fptaylor_for_size(&spec_rel, 32, &policy)?;
    assert!(r32.max_rel_error.is_some());

    let spec_both = FloatStrassenSpec {
        budget: ErrorBudget::Both {
            abs: Rat::new(Int::from(1), Int::from(1_000_000i64))?,
            rel: Rat::new(Int::from(1), Int::from(1_000_000i64))?,
        },
        ..spec_rel.clone()
    };
    let r128 = verify_float_strassen_fptaylor_for_size(&spec_both, 128, &policy)?;
    assert!(r128.max_rel_error.is_some());

    // 2. Rel/Both on zero-straddling domain fails closed with DerivativeSingularity.
    let spec_zero_rel = FloatStrassenSpec {
        a_domain: zero_iv.clone(),
        b_domain: zero_iv,
        ..spec_rel.clone()
    };
    assert!(matches!(
        verify_float_strassen_fptaylor_for_size(&spec_zero_rel, 128, &policy),
        Err(BilinearLowerError::FpTaylorVerification(
            FpTaylorError::DerivativeSingularity { .. }
        ))
    ));

    // 3. Large crossover_n where leaf_dim * u >= 1/2 fails closed with BudgetExceeded on Abs & Rel.
    let big_policy = BilinearLoweringPolicy::standard(1u64 << 25, false);
    let spec_neg_abs = FloatStrassenSpec {
        format: FpFormat::F32,
        budget: ErrorBudget::Abs(Rat::new(Int::from(1), Int::from(100))?),
        a_domain: neg_iv.clone(),
        b_domain: neg_iv,
    };
    assert!(matches!(
        verify_float_strassen_fptaylor_for_size(&spec_neg_abs, 1u64 << 26, &big_policy),
        Err(BilinearLowerError::FpTaylorVerification(
            FpTaylorError::BudgetExceeded { .. }
        ))
    ));
    let spec_f32_rel = FloatStrassenSpec {
        format: FpFormat::F32,
        budget: ErrorBudget::Rel(Rat::new(Int::from(1), Int::from(100))?),
        a_domain: pos_iv.clone(),
        b_domain: pos_iv,
    };
    assert!(matches!(
        verify_float_strassen_fptaylor_for_size(&spec_f32_rel, 1u64 << 26, &big_policy),
        Err(BilinearLowerError::FpTaylorVerification(
            FpTaylorError::BudgetExceeded { .. }
        ))
    ));
    Ok(())
}

#[test]
fn u08_newton_tropical_exact_semiring_and_solver_edges() -> TestRes {
    assert_eq!(BoolSemiring::one().tropical_signed_i128(), None);
    assert_eq!(TropicalI64::NegInf.tropical_signed_i128(), Some(None));
    assert_eq!(TropicalI64::Inf.tropical_signed_i128(), None);
    assert_eq!(
        TropicalI64::Finite(i64::MAX).mul(&TropicalI64::Finite(1)),
        TropicalI64::Overflow
    );
    assert_eq!(
        TropicalI64::Finite(i64::MIN).mul(&TropicalI64::Finite(-1)),
        TropicalI64::Overflow
    );
    assert_eq!(TropicalI64::Inf.mul(&TropicalI64::NegInf), TropicalI64::Inf);
    assert_eq!(
        TropicalI64::NegInf.mul(&TropicalI64::Finite(5)),
        TropicalI64::NegInf
    );

    // Empty system & SccDimExceeded on TropicalI64, BoolSemiring, and TropicalU64.
    let empty: PolySystem<TropicalI64> = PolySystem::new();
    let (ev, erep) = solve_newton(&empty, NewtonConfig::default())?;
    assert!(ev.is_empty() && erep.converged);
    assert!(
        solve_newton(&PolySystem::<BoolSemiring>::new(), NewtonConfig::default())?
            .0
            .is_empty()
    );
    assert!(
        solve_newton(&PolySystem::<TropicalU64>::new(), NewtonConfig::default())?
            .0
            .is_empty()
    );

    let mut b_scc2: PolySystem<BoolSemiring> = PolySystem::with_vars(2);
    b_scc2.push_term(
        PolyVar(0),
        PolyTerm::new(BoolSemiring(true), vec![PolyVar(1)]),
    )?;
    b_scc2.push_term(
        PolyVar(1),
        PolyTerm::new(BoolSemiring(true), vec![PolyVar(0)]),
    )?;
    assert!(matches!(
        solve_newton(
            &b_scc2,
            NewtonConfig {
                max_scc_dim: 1,
                ..NewtonConfig::default()
            }
        ),
        Err(NewtonError::SccDimExceeded { dim: 2, limit: 1 })
    ));
    let mut u_scc2: PolySystem<TropicalU64> = PolySystem::with_vars(2);
    u_scc2.push_term(
        PolyVar(0),
        PolyTerm::new(TropicalU64::Finite(1), vec![PolyVar(1)]),
    )?;
    u_scc2.push_term(
        PolyVar(1),
        PolyTerm::new(TropicalU64::Finite(1), vec![PolyVar(0)]),
    )?;
    assert!(matches!(
        solve_newton(
            &u_scc2,
            NewtonConfig {
                max_scc_dim: 1,
                ..NewtonConfig::default()
            }
        ),
        Err(NewtonError::SccDimExceeded { dim: 2, limit: 1 })
    ));

    let mut scc2: PolySystem<TropicalI64> = PolySystem::with_vars(2);
    scc2.push_term(PolyVar(0), PolyTerm::constant(TropicalI64::Finite(0)))?;
    scc2.push_term(
        PolyVar(0),
        PolyTerm::new(TropicalI64::Finite(1), vec![PolyVar(1)]),
    )?;
    scc2.push_term(
        PolyVar(1),
        PolyTerm::new(TropicalI64::Finite(1), vec![PolyVar(0)]),
    )?;
    assert!(matches!(
        solve_newton(
            &scc2,
            NewtonConfig {
                max_scc_dim: 1,
                ..NewtonConfig::default()
            }
        ),
        Err(NewtonError::SccDimExceeded { dim: 2, limit: 1 })
    ));

    // System containing NegInf constant, unreachable Inf var, and nonlinear negative cycle!
    let mut mixed: PolySystem<TropicalI64> = PolySystem::with_vars(4);
    mixed.push_term(PolyVar(0), PolyTerm::constant(TropicalI64::NegInf))?;
    mixed.push_term(PolyVar(0), PolyTerm::constant(TropicalI64::Inf))?;
    // Var 1 stays unreachable (Inf).
    // Vars 2 & 3 form a nonlinear negative cycle: x2 = min(0, x2 + x3 - 1), x3 = min(0, x2).
    mixed.push_term(PolyVar(2), PolyTerm::constant(TropicalI64::Finite(0)))?;
    mixed.push_term(
        PolyVar(2),
        PolyTerm::new(TropicalI64::Finite(-1), vec![PolyVar(2), PolyVar(3)]),
    )?;
    mixed.push_term(PolyVar(3), PolyTerm::constant(TropicalI64::Finite(0)))?;
    mixed.push_term(
        PolyVar(3),
        PolyTerm::new(TropicalI64::Finite(0), vec![PolyVar(2)]),
    )?;
    let (msol, mrep) = solve_newton(&mixed, NewtonConfig::default())?;
    assert!(mrep.converged);
    assert_eq!(msol[0], TropicalI64::NegInf);
    assert_eq!(msol[1], TropicalI64::Inf);
    assert_eq!(msol[2], TropicalI64::NegInf);
    assert_eq!(msol[3], TropicalI64::NegInf);

    // Degree-2 nonlinear negative cycle with max_rounds=1 exits Newton at [0, 0]. A larger budget exposes the cycle.
    let mut bf_neg: PolySystem<TropicalI64> = PolySystem::with_vars(2);
    bf_neg.push_term(PolyVar(0), PolyTerm::constant(TropicalI64::Finite(0)))?;
    bf_neg.push_term(
        PolyVar(0),
        PolyTerm::new(TropicalI64::Finite(-1), vec![PolyVar(0), PolyVar(1)]),
    )?;
    bf_neg.push_term(PolyVar(1), PolyTerm::constant(TropicalI64::Finite(0)))?;
    bf_neg.push_term(
        PolyVar(1),
        PolyTerm::new(TropicalI64::Finite(-1), vec![PolyVar(0), PolyVar(1)]),
    )?;
    let (bfsol, bfrep) = solve_newton(
        &bf_neg,
        NewtonConfig {
            max_rounds: 1,
            ..NewtonConfig::default()
        },
    )?;
    assert!(!bfrep.converged);
    assert_eq!(bfrep.rounds, 1);
    assert_eq!(bfsol, vec![TropicalI64::Finite(0); 2]);
    assert_eq!(
        solve_newton(&bf_neg, NewtonConfig::default())?.0,
        vec![TropicalI64::NegInf; 2]
    );

    // Nonlinear positive converging cycle: x0 = min(10, x0 + x1 + 2), x1 = min(3, x0 + 1).
    let mut nl_pos: PolySystem<TropicalI64> = PolySystem::with_vars(2);
    nl_pos.push_term(PolyVar(0), PolyTerm::constant(TropicalI64::Finite(10)))?;
    nl_pos.push_term(
        PolyVar(0),
        PolyTerm::new(TropicalI64::Finite(2), vec![PolyVar(0), PolyVar(1)]),
    )?;
    nl_pos.push_term(PolyVar(1), PolyTerm::constant(TropicalI64::Finite(3)))?;
    nl_pos.push_term(
        PolyVar(1),
        PolyTerm::new(TropicalI64::Finite(1), vec![PolyVar(0)]),
    )?;
    let (psol, prep) = solve_newton(&nl_pos, NewtonConfig::default())?;
    assert!(prep.converged);
    assert_eq!(psol[0], TropicalI64::Finite(10));
    assert_eq!(psol[1], TropicalI64::Finite(3));
    let (ksol, krep) = solve_kleene_naive(&nl_pos, 32)?;
    assert!(krep.converged);
    assert_eq!(ksol, psol);
    let (_, kshort) = solve_kleene_naive(&bf_neg, 1)?;
    assert!(!kshort.converged);

    // Unreachable TropicalI64 2-var cycle (all Inf) exercises Trop128::Inf from_semi/to_semi/add!
    let mut inf_cyc: PolySystem<TropicalI64> = PolySystem::with_vars(2);
    inf_cyc.push_term(
        PolyVar(0),
        PolyTerm::new(TropicalI64::Finite(1), vec![PolyVar(1)]),
    )?;
    inf_cyc.push_term(
        PolyVar(1),
        PolyTerm::new(TropicalI64::Finite(1), vec![PolyVar(0)]),
    )?;
    let (isol, irep) = solve_newton(&inf_cyc, NewtonConfig::default())?;
    assert!(irep.converged);
    assert_eq!(isol, vec![TropicalI64::Inf, TropicalI64::Inf]);

    // Selective Dijkstra with 1-var, 2-var dup [x0, x0], worse 2nd const, and 3-var term.
    let mut dup_sel: PolySystem<TropicalU64> = PolySystem::with_vars(3);
    dup_sel.push_term(PolyVar(0), PolyTerm::constant(TropicalU64::Finite(2)))?;
    dup_sel.push_term(PolyVar(0), PolyTerm::constant(TropicalU64::Finite(9)))?;
    dup_sel.push_term(
        PolyVar(1),
        PolyTerm::new(TropicalU64::Finite(10), vec![PolyVar(0)]),
    )?;
    dup_sel.push_term(
        PolyVar(1),
        PolyTerm::new(TropicalU64::Finite(1), vec![PolyVar(0), PolyVar(0)]),
    )?;
    dup_sel.push_term(
        PolyVar(2),
        PolyTerm::new(
            TropicalU64::Finite(1),
            vec![PolyVar(0), PolyVar(1), PolyVar(0)],
        ),
    )?;
    let dsol = solve_selective_superior(&dup_sel)?;
    assert_eq!(
        dsol,
        vec![
            TropicalU64::Finite(2),
            TropicalU64::Finite(5),
            TropicalU64::Finite(10)
        ]
    );
    assert!(solve_kleene_naive(&PolySystem::<TropicalI64>::new(), 0).is_err());
    // Non-converging 1-round BoolSemiring Kleene iteration hits solver.rs lines 468-477.
    let mut b_slow: PolySystem<BoolSemiring> = PolySystem::with_vars(2);
    b_slow.push_term(PolyVar(0), PolyTerm::constant(BoolSemiring(true)))?;
    b_slow.push_term(
        PolyVar(1),
        PolyTerm::new(BoolSemiring(true), vec![PolyVar(0)]),
    )?;
    let (bs_sol, bs_rep) = solve_kleene_naive(&b_slow, 1)?;
    assert!(!bs_rep.converged);
    assert_eq!(bs_sol, vec![BoolSemiring(true), BoolSemiring(false)]);
    assert!(
        solve_newton(
            &b_scc2,
            NewtonConfig {
                max_rounds: 0,
                ..NewtonConfig::default()
            }
        )
        .is_err()
    );
    assert_eq!(
        solve_newton(
            &b_scc2,
            NewtonConfig {
                max_rounds: 1,
                ..NewtonConfig::default()
            }
        )?
        .0,
        vec![BoolSemiring(false), BoolSemiring(false)]
    );
    // Cyclic TropicalU64 system that changes on round 1 so max_rounds=1 hits lines 224-227.
    let mut u_cyc = u_scc2.clone();
    u_cyc.push_term(PolyVar(0), PolyTerm::constant(TropicalU64::Finite(5)))?;
    u_cyc.push_term(
        PolyVar(0),
        PolyTerm::new(TropicalU64::Finite(1), vec![PolyVar(0), PolyVar(1)]),
    )?;
    let (_uc_sol, uc_rep) = solve_newton(
        &u_cyc,
        NewtonConfig {
            max_rounds: 1,
            ..NewtonConfig::default()
        },
    )?;
    assert_eq!(uc_rep.rounds, 1);
    assert_eq!(
        solve_newton(
            &u_scc2,
            NewtonConfig {
                max_rounds: 1,
                ..NewtonConfig::default()
            }
        )?
        .0,
        vec![TropicalU64::Inf, TropicalU64::Inf]
    );
    Ok(())
}

#[test]
fn u09_u11_u12_spec_admit_taint_ddg_slp_and_niche_edges() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let q = WorkQuantum::constant(60, 100, 0);

    // 1. spec_admit: NoEligibleArm, Theta arm, PortCall arm, Mod with positive vs non-positive interval.
    let mut b = ModuleBuilder::new();
    let pos_fact = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
        interval: Some(IntInterval::closed(1.into(), 10.into())),
        ..DomainSummary::default()
    });
    let zero_fact = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
        interval: Some(IntInterval::closed(0.into(), 10.into())),
        ..DomainSummary::default()
    });
    let (fid, body, p) = b.begin_function(
        interner.intern("spec_edges"),
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec {
                fact: pos_fact,
                name: None,
            },
            ParamSpec {
                fact: zero_fact,
                name: None,
            },
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);

    // Arm A: contains Theta (ImpureOrUnbounded)
    let (arm_th, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tbp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, cf) = b.emit_const(
        tb,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(tb, &[cf, tbp[0]])?;
    let (_, to) = b.emit_theta(arm_th, tb, &[p[0]], &[EdgeFact::typed(ZirType::Int)], sp)?;
    b.set_region_results(arm_th, &to)?;

    // Arm B: contains PortCall (ImpureOrUnbounded)
    let (arm_port, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let psym = interner.intern("io");
    let (_, po) = b.emit_node(
        arm_port,
        NodeKind::PortCall {
            port: psym,
            op: PortOp::Read,
        },
        &[p[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    b.set_region_results(arm_port, &po)?;

    // Arm C: Mod by positive-interval param (admitted!) vs Arm D: Mod by [0, 10] param (rejected!)
    let (arm_mod_pos, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, mpo) = b.emit_prim(
        arm_mod_pos,
        PrimOp::Mod,
        &[p[0], p[1]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(arm_mod_pos, &[mpo])?;
    let (arm_mod_zero, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, mzo) = b.emit_prim(
        arm_mod_zero,
        PrimOp::Mod,
        &[p[0], p[2]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(arm_mod_zero, &[mzo])?;
    b.set_region_results(body, &[p[0]])?;
    let m_spec = b.finish();

    assert!(matches!(
        admit_speculative_select(
            &m_spec,
            NodeId(0),
            q,
            &[arm_th, arm_port],
            &[q, q],
            &ForkPlanConfig::default(),
            false,
        ),
        Err(SpecAdmitReject::NoEligibleArm)
    ));
    let dec = admit_speculative_select(
        &m_spec,
        NodeId(0),
        q,
        &[arm_mod_pos, arm_mod_zero],
        &[q, q],
        &ForkPlanConfig::default(),
        false,
    )
    .map_err(|e| format!("{e:?}"))?;
    assert_eq!(dec.spec_arm_mask, 0b01);

    // 2. placement/taint: ElseHandle with default_arm + DagSchedule carrying secret.
    let mut bp = ModuleBuilder::new();
    let (pfid, pbody, pp) = bp.begin_function(
        interner.intern("taint_dag_eh"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    bp.set_entry(pfid);
    let (eb, ebp) = bp.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    bp.set_region_results(eb, &[ebp[0]])?;
    let (edef, edp) = bp.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Atom(None)),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    bp.set_region_results(edef, &[edp[1]])?;
    let (_, eh_o) = bp.emit_else_handle(
        pbody,
        eb,
        &[],
        Some(edef),
        &[pp[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    let (dc0, dc0p) = bp.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    bp.set_region_results(dc0, &[dc0p[0]])?;
    let (dc1, dc1p) = bp.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    bp.set_region_results(dc1, &[dc1p[0]])?;
    let (_, dag_o) = bp.emit_dag_schedule(
        pbody,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Always,
            guard: None,
            outer_inputs: &[eh_o[0]],
            chunks: vec![
                DagChunkMeta {
                    region: dc0,
                    quantum: q,
                    heft_rank: 20,
                    lpt_rank: 10,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: dc1,
                    quantum: q,
                    heft_rank: 10,
                    lpt_rank: 10,
                    heft_lane: 1,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
            ],
            edges: Vec::<DagChunkEdge>::new(),
            output_sources: vec![(0, 0)],
            out_facts: &[EdgeFact::typed(ZirType::Int).with_cost(CostHint::Bounded {
                work: 5_000,
                alloc_bytes: 0,
            })],
        },
        sp,
    )?;
    bp.set_region_results(pbody, &dag_o)?;
    let mut m_taint = bp.finish();
    let dr = |v, s, st| ValueDdgRank::new(v, s, DdgEdgeRank::Tier1Static, VersionRank::new(0, st));
    m_taint.ddg_ranks = vec![
        dr(pp[0], None, 1),
        dr(ebp[0], None, 2),
        dr(edp[0], None, 2),
        dr(edp[1], None, 2),
        dr(eh_o[0], None, 3),
        dr(dc0p[0], None, 4),
        dr(dc1p[0], None, 4),
        dr(dag_o[0], None, 5),
    ];
    let mut pcfg = PlacementConfig::new(PlacementProfile::hybrid_cpu_gpu(
        4,
        PlacementTargetKind::GpuCuda,
    ));
    pcfg.secret_values.insert(pp[0]);
    let pplan = plan_placement(&m_taint, None, &pcfg)?;
    verify_placement_plan(&m_taint, &pplan, &pcfg)?;
    let dag_p = pplan
        .placements
        .iter()
        .find(|x| x.value == dag_o[0])
        .ok_or("missing dag placement")?;
    assert_eq!(dag_p.device, DeviceAssignment::CpuSerial);
    assert_eq!(dag_p.reason, PlacementReason::CryptoSafePinnedCpu);

    // 3. ddg_unlock: OOB HyperplaneWitness, non-Theta HyperplaneWitness, OOB DisjointWriteWitness, Unknown step_count.
    let mut bd = ModuleBuilder::new();
    let (dfid, dreg, dp) = bd.begin_function(
        interner.intern("ddg_edges"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    bd.set_entry(dfid);
    let (_, dadd) = bd.emit_prim(
        dreg,
        PrimOp::Add,
        &[dp[0], dp[0]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    bd.set_region_results(dreg, &[dadd])?;
    let mut md = bd.finish();
    md.ddg_ranks = vec![
        ValueDdgRank::new(
            dp[0],
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
        ValueDdgRank::new(
            dadd,
            Some(dp[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ),
    ];
    let hp_oob = TraceOrderCert::new(
        Digest::ZERO,
        Vec::new(),
        vec![HyperplaneWitness {
            schedule_id: 1,
            target_value: ValueId(999),
            region: dreg,
            normal: vec![1],
            deps: vec![vec![1]],
        }],
        Vec::new(),
    );
    assert!(matches!(
        analyze_ddg_proof_unlocks(&md, Some(&hp_oob)),
        Err(DdgUnlockError::InvalidHyperplaneSchedule { schedule_id: 1, .. })
    ));
    let hp_non_theta = TraceOrderCert::new(
        Digest::ZERO,
        Vec::new(),
        vec![HyperplaneWitness {
            schedule_id: 2,
            target_value: dadd,
            region: dreg,
            normal: vec![1],
            deps: vec![vec![1]],
        }],
        Vec::new(),
    );
    assert!(matches!(
        analyze_ddg_proof_unlocks(&md, Some(&hp_non_theta)),
        Err(DdgUnlockError::InvalidHyperplaneSchedule { schedule_id: 2, .. })
    ));
    let dw_oob = TraceOrderCert::new(
        Digest::ZERO,
        vec![DisjointWriteWitness {
            witness_id: 3,
            target_value: ValueId(999),
            region: dreg,
            partition_keys: vec![0, 1],
        }],
        Vec::new(),
        Vec::new(),
    );
    assert!(matches!(
        analyze_ddg_proof_unlocks(&md, Some(&dw_oob)),
        Err(DdgUnlockError::InvalidDisjointWriteWitness { witness_id: 3, .. })
    ));
    let mut md_unk = md;
    md_unk.frame_plans.push(FrameWindowPlan {
        vars: vec![FrameVarWindowSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            max_lookback: 2,
            retention: ThetaRetentionSpec::FixedRing(2),
            sentinel_depth: 0,
            may_carry_skipped_sentinel: false,
            debug_name: None,
        }],
        step_count: ThetaStepCountSpec::RuntimeTested { min_steps: 0 },
        demanded_bound: Some(2),
        has_break_checkpoints: false,
        access_sites: vec![FrameAccessSite {
            var_slot: 0,
            kind: FrameAccessKind::RelativeLookback { dist: 2 },
            bounds: FrameBoundsProof::RuntimeGuarded,
            min_step_at_site: 0,
            span: sp,
        }],
        digest: Digest::ZERO,
        span: sp,
    });
    let rep_unk = analyze_ddg_proof_unlocks(&md_unk, None)?;
    assert_eq!(rep_unk.runtime_guarded_lookbacks, 1);

    // 4. slp_plan: Congruence, finite_set, is_bottom, Sub/Mul/BitAnd, and mixed input types.
    let cong_dom = DomainSummary {
        congruence: Congruence::new(Int::from(5), Int::zero()),
        ..DomainSummary::default()
    };
    let fin_dom = DomainSummary {
        finite_set: Some(vec![Int::from(1), Int::from(2), Int::from(3)]),
        ..DomainSummary::default()
    };
    let bot_dom = DomainSummary {
        is_bottom: true,
        ..DomainSummary::default()
    };
    for (op, dom_a, dom_b, expect_packs) in [
        (
            PrimOp::Sub,
            Some(cong_dom.clone()),
            Some(fin_dom.clone()),
            1usize,
        ),
        (PrimOp::Mul, Some(fin_dom.clone()), Some(fin_dom.clone()), 1),
        (PrimOp::BitAnd, Some(cong_dom), Some(fin_dom), 1),
        (PrimOp::Add, Some(bot_dom), None, 0),
        (PrimOp::Add, None, None, 0),
    ] {
        let mut bs = ModuleBuilder::new();
        let fa = match dom_a {
            Some(d) => EdgeFact::typed(ZirType::Int).with_domain(d),
            None => EdgeFact::typed(ZirType::Int),
        };
        let fb = match dom_b {
            Some(d) => EdgeFact::typed(ZirType::Int).with_domain(d),
            None => EdgeFact::typed(ZirType::Int),
        };
        let params: Vec<ParamSpec> = (0..4)
            .flat_map(|_| {
                [
                    ParamSpec {
                        fact: fa.clone(),
                        name: None,
                    },
                    ParamSpec {
                        fact: fb.clone(),
                        name: None,
                    },
                ]
            })
            .collect();
        let (sfid, sreg, spv) = bs.begin_function(interner.intern("slp_e"), &params, true, sp)?;
        bs.set_entry(sfid);
        let mut outs = Vec::new();
        for i in 0..4 {
            let (_, o) = bs.emit_prim(sreg, op, &[spv[i * 2], spv[i * 2 + 1]], fa.clone(), sp)?;
            outs.push(o);
        }
        bs.set_region_results(sreg, &outs)?;
        let pl = plan_module_slp_packs(&bs.finish(), SimdTargetSpec::avx2(), false)?;
        assert_eq!(pl.packs.len(), expect_packs);
    }

    // 5. zed-zir/niche.rs: spilled union deduping to <= 32 atoms (Inline), Atom(None), multi-payload.
    let dup_40: Vec<ZirType> = (0..40).map(|i| ZirType::Atom(Some(SymId(i % 4)))).collect();
    let p_dup = classify_canonical_niche(
        &ZirType::Union(dup_40),
        None,
        CanonicalNicheContext::default(),
    );
    assert_eq!(p_dup.kind, CanonicalNicheKind::UnboxedScalar);
    assert_eq!(p_dup.total_bare_atom_count, 4);

    let mut bad_atom = (0..35)
        .map(|i| ZirType::Atom(Some(SymId(i))))
        .collect::<Vec<_>>();
    bad_atom.push(ZirType::Atom(None));
    assert_eq!(
        classify_canonical_niche(
            &ZirType::Union(bad_atom),
            None,
            CanonicalNicheContext::default()
        )
        .kind,
        CanonicalNicheKind::StandardWord
    );

    let mut two_payload = (0..35)
        .map(|i| ZirType::Atom(Some(SymId(i))))
        .collect::<Vec<_>>();
    two_payload.push(ZirType::Int);
    two_payload.push(ZirType::Bool);
    assert_eq!(
        classify_canonical_niche(
            &ZirType::Union(two_payload),
            None,
            CanonicalNicheContext::default()
        )
        .kind,
        CanonicalNicheKind::StandardWord
    );
    Ok(())
}
