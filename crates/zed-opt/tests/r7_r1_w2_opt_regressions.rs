//! Dedicated `#1077` regressions for `R7-R1-W2` `zed-opt` & `zed-zir` fixes (`U-08`..`U-12`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_num::{Int, Rat};
use zed_opt::bilinear_lower::{
    AlgebraicCarrier, BilinearLowerError, BilinearLoweringPolicy, BilinearSchemeKind,
    FloatStrassenSpec, verify_and_lower_bilinear, verify_float_strassen_fptaylor_for_size,
};
use zed_opt::newton_fix::{
    IdempotentSemiring, NewtonConfig, PolySystem, PolyTerm, PolyVar, TropicalI64,
    solve_kleene_naive, solve_newton,
};
use zed_opt::par_fork_plan::{ForkPlanConfig, admit_speculative_select};
use zed_opt::placement::{
    DeviceAssignment, PlacementConfig, PlacementProfile, PlacementReason, PlacementTargetKind,
    plan_placement, verify_placement_plan,
};
use zed_opt::proof_catalog::{
    DdgUnlockError, NicheContext, NicheKind, analyze_ddg_proof_unlocks, classify_niche_unboxing,
};
use zed_opt::strategy::{
    ALL_OPT_STAGES, OptStageId, opt_stage_descriptor, pass_entry, zed_cryptosafe_opt_pipeline,
};
use zed_opt::vectorize::{SimdTargetSpec, plan_module_slp_packs};
use zed_span::Span;
use zed_verify::fptaylor::{ErrorBudget, FpFormat, RatInterval};
use zed_verify::{DisjointWriteWitness, TraceOrderCert};
use zed_zir::{
    CanonicalNicheContext, CanonicalNicheKind, ConstVal, CostHint, DdgEdgeRank, DomainSummary,
    EdgeFact, ElseArm, ForkMode, FrameAccessKind, FrameAccessSite, FrameBoundsProof,
    FrameVarWindowSpec, FrameWindowPlan, IntInterval, JoinMode, ModuleBuilder, NodeId,
    ParForkEmitSpec, ParamSpec, PrimOp, RegionKind, ThetaRetentionSpec, ThetaStepCountSpec,
    ValueDdgRank, VersionRank, WorkQuantum, ZirType, classify_canonical_niche, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn u08_tropical_i64_negative_cycle_and_overflow_exactness() -> TestRes {
    let neg_big = TropicalI64::Finite(-6_000_000_000_000_000_000);
    let pos_big = TropicalI64::Finite(6_000_000_000_000_000_000);
    assert_eq!(neg_big.mul(&neg_big), TropicalI64::Overflow);
    assert_eq!(pos_big.mul(&pos_big), TropicalI64::Overflow);

    let mut neg_cyc = PolySystem::with_vars(4);
    neg_cyc.push_term(PolyVar(0), PolyTerm::constant(TropicalI64::Finite(0)))?;
    neg_cyc.push_term(
        PolyVar(1),
        PolyTerm::new(
            TropicalI64::Finite(-6_000_000_000_000_000_000),
            vec![PolyVar(0)],
        ),
    )?;
    neg_cyc.push_term(
        PolyVar(2),
        PolyTerm::new(
            TropicalI64::Finite(-6_000_000_000_000_000_000),
            vec![PolyVar(1)],
        ),
    )?;
    neg_cyc.push_term(
        PolyVar(3),
        PolyTerm::new(
            TropicalI64::Finite(5_000_000_000_000_000_000),
            vec![PolyVar(2)],
        ),
    )?;
    neg_cyc.push_term(
        PolyVar(0),
        PolyTerm::new(
            TropicalI64::Finite(5_000_000_000_000_000_000),
            vec![PolyVar(3)],
        ),
    )?;

    let (sol, rep) = solve_newton(&neg_cyc, NewtonConfig::default())?;
    assert!(rep.converged);
    assert_eq!(sol, vec![TropicalI64::NegInf; 4]);
    let (_k_sol, k_rep) = solve_kleene_naive(&neg_cyc, 12)?;
    assert!(!k_rep.converged);

    let mut pos_cyc = PolySystem::with_vars(4);
    pos_cyc.push_term(PolyVar(0), PolyTerm::constant(TropicalI64::Finite(0)))?;
    pos_cyc.push_term(
        PolyVar(1),
        PolyTerm::new(
            TropicalI64::Finite(-6_000_000_000_000_000_000),
            vec![PolyVar(0)],
        ),
    )?;
    pos_cyc.push_term(
        PolyVar(2),
        PolyTerm::new(
            TropicalI64::Finite(-6_000_000_000_000_000_000),
            vec![PolyVar(1)],
        ),
    )?;
    pos_cyc.push_term(
        PolyVar(3),
        PolyTerm::new(
            TropicalI64::Finite(7_000_000_000_000_000_000),
            vec![PolyVar(2)],
        ),
    )?;
    pos_cyc.push_term(
        PolyVar(0),
        PolyTerm::new(
            TropicalI64::Finite(7_000_000_000_000_000_000),
            vec![PolyVar(3)],
        ),
    )?;
    let (psol, prep) = solve_newton(&pos_cyc, NewtonConfig::default())?;
    assert!(prep.converged);
    assert_eq!(psol[0], TropicalI64::Finite(0));
    assert_eq!(psol[1], TropicalI64::Finite(-6_000_000_000_000_000_000));
    assert_eq!(psol[3], TropicalI64::Finite(-5_000_000_000_000_000_000));

    // Acyclic singleton SCC chain: intermediate x2 = -12e18 < i64::MIN must stay exact
    // in Trop128 so downstream x3 = x2 + 5e18 == Finite(-7e18) without premature clamping!
    let mut acyc = PolySystem::with_vars(4);
    acyc.push_term(PolyVar(0), PolyTerm::constant(TropicalI64::Finite(0)))?;
    acyc.push_term(
        PolyVar(1),
        PolyTerm::new(
            TropicalI64::Finite(-6_000_000_000_000_000_000),
            vec![PolyVar(0)],
        ),
    )?;
    acyc.push_term(
        PolyVar(2),
        PolyTerm::new(
            TropicalI64::Finite(-6_000_000_000_000_000_000),
            vec![PolyVar(1)],
        ),
    )?;
    acyc.push_term(
        PolyVar(3),
        PolyTerm::new(
            TropicalI64::Finite(5_000_000_000_000_000_000),
            vec![PolyVar(2)],
        ),
    )?;
    let (asol, arep) = solve_newton(&acyc, NewtonConfig::default())?;
    assert!(arep.converged);
    assert_eq!(arep.scc_count, 4);
    assert_eq!(arep.max_scc_dim, 1);
    assert_eq!(asol[0], TropicalI64::Finite(0));
    assert_eq!(asol[1], TropicalI64::Finite(-6_000_000_000_000_000_000));
    assert_eq!(asol[2], TropicalI64::Overflow);
    assert_eq!(asol[3], TropicalI64::Finite(-7_000_000_000_000_000_000));
    Ok(())
}

#[test]
fn u09_spec_admit_allowlist_and_zir_par_fork_plan_completeness() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let map_ty = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
    let tup_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    let fld = interner.intern("k");
    let rec_ty = ZirType::Record(vec![(fld, ZirType::Int)]);

    let mut check_op = |label: &str| -> Result<bool, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let params = [
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, tup_ty.clone()),
            ParamSpec::typed(None, arr_ty.clone()),
            ParamSpec::typed(None, map_ty.clone()),
            ParamSpec::typed(None, rec_ty.clone()),
        ];
        let (fid, body, p) = b.begin_function(interner.intern(label), &params, true, sp)?;
        b.set_entry(fid);
        let out = match label {
            "mod_neg" => {
                let (_, d) = b.emit_const(
                    body,
                    ConstVal::Int((-2i64).into()),
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?;
                b.emit_prim(
                    body,
                    PrimOp::Mod,
                    &[p[0], d],
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?
                .1
            }
            "mod_pos" => {
                let (_, d) = b.emit_const(
                    body,
                    ConstVal::Int(5i64.into()),
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?;
                b.emit_prim(
                    body,
                    PrimOp::Mod,
                    &[p[0], d],
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?
                .1
            }
            "write_hole" => {
                let (_, s) = b.emit_const(
                    body,
                    ConstVal::Int(0i64.into()),
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?;
                let _ = b.emit_prim(
                    body,
                    PrimOp::WriteHoleSlot,
                    &[p[1], s, p[0]],
                    EdgeFact::typed(ZirType::Unit),
                    sp,
                )?;
                p[0]
            }
            "array_set" => {
                let (_, s) = b.emit_const(
                    body,
                    ConstVal::Int(0i64.into()),
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?;
                let _ = b.emit_prim(
                    body,
                    PrimOp::ArraySet,
                    &[p[2], s, p[0]],
                    EdgeFact::typed(arr_ty.clone()),
                    sp,
                )?;
                p[0]
            }
            "map_get" => {
                b.emit_prim(
                    body,
                    PrimOp::MapGet,
                    &[p[3], p[0]],
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?
                .1
            }
            "seq_sort" => {
                let _ = b.emit_prim(
                    body,
                    PrimOp::SeqSort,
                    &[p[2], p[0]],
                    EdgeFact::typed(ZirType::Unknown),
                    sp,
                )?;
                p[0]
            }
            "tup_ok" => {
                b.emit_prim(
                    body,
                    PrimOp::TupleGet(0),
                    &[p[1]],
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?
                .1
            }
            "rec_ok" => {
                b.emit_prim(
                    body,
                    PrimOp::RecordGet(fld),
                    &[p[4]],
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?
                .1
            }
            _ => p[0],
        };
        b.set_region_results(body, &[out])?;
        let (ok_arm, ok_p) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )?;
        b.set_region_results(ok_arm, &[ok_p[0]])?;
        let m = b.finish();
        let q = WorkQuantum::constant(60, 100, 0);
        let dec = admit_speculative_select(
            &m,
            NodeId(0),
            q,
            &[body, ok_arm],
            &[q, q],
            &ForkPlanConfig::default(),
            false,
        );
        Ok(dec.is_ok_and(|d| (d.spec_arm_mask & 1) != 0))
    };
    assert!(check_op("mod_pos")?);
    assert!(check_op("tup_ok")?);
    assert!(check_op("rec_ok")?);
    for bad in ["mod_neg", "write_hole", "array_set", "map_get", "seq_sort"] {
        assert!(!check_op(bad)?, "spec_admit must reject `{bad}`");
    }

    // ZIR validator enforces 1-to-1 ParForkPlan completeness & uniqueness directly.
    let mut b = ModuleBuilder::new();
    let (fid, body, p) = b.begin_function(
        interner.intern("pf_val"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (b0, p0) = b.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b.set_region_results(b0, &[p0[0]])?;
    let (b1, p1) = b.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b.set_region_results(b1, &[p1[0]])?;
    let (_, outs) = b.emit_par_fork(
        body,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[p[0]],
            branches: &[b0, b1],
            branch_quanta: vec![WorkQuantum::constant(40, 50, 0); 2],
            out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    b.set_region_results(body, &[outs[0]])?;
    let valid_m = b.finish();
    validate_module(&valid_m)?;

    let mut missing_plan = valid_m.clone();
    missing_plan.par_fork_plans.clear();
    assert!(validate_module(&missing_plan).is_err());

    let mut dup_plan = valid_m;
    let cp = dup_plan.par_fork_plans[0].clone();
    dup_plan.par_fork_plans.push(cp);
    assert!(validate_module(&dup_plan).is_err());
    Ok(())
}

#[test]
fn u10_strassen_recursive_fptaylor_and_slp_bounded_int_guard() -> TestRes {
    let unit_iv = RatInterval::new(Rat::from_int(Int::from(-1)), Rat::from_int(Int::from(1)))
        .ok_or("bad interval")?;
    let tight_budget = ErrorBudget::Abs(Rat::new(Int::from(1), Int::from(10_000_000_000_000i64))?);
    let spec_tight = FloatStrassenSpec {
        format: FpFormat::F64,
        budget: tight_budget,
        a_domain: unit_iv.clone(),
        b_domain: unit_iv,
    };
    let policy = BilinearLoweringPolicy::standard(64, false);
    // Recursive multi-level Winograd error at N=64 & N=1024 MUST exceed 1e-13 and fail closed!
    for n in [64u64, 1_024u64] {
        assert!(matches!(
            verify_float_strassen_fptaylor_for_size(&spec_tight, n, &policy),
            Err(BilinearLowerError::FpTaylorVerification(_))
        ));
        assert!(matches!(
            verify_and_lower_bilinear(
                BilinearSchemeKind::StrassenWinograd2x2,
                &AlgebraicCarrier::ApproxFloat(spec_tight.clone()),
                n,
                &policy,
            ),
            Err(BilinearLowerError::FpTaylorVerification(_))
        ));
    }
    // Realistic generous absolute budget at N=128 passes cleanly on [-1, 1].
    let spec_ok = FloatStrassenSpec {
        budget: ErrorBudget::Abs(Rat::new(Int::from(1), Int::from(1_000_000i64))?),
        ..spec_tight
    };
    let rep_ok = verify_float_strassen_fptaylor_for_size(&spec_ok, 128, &policy)?;
    assert_eq!(rep_ok.entry_certs.len(), 4);

    // SLP integer packing guard: unbounded Int and overflowing bounded Int MUST NOT pack!
    let build_4lane_add =
        |dom: Option<DomainSummary>| -> Result<zed_zir::ZirModule, Box<dyn Error>> {
            let mut interner = Interner::new();
            let mut b = ModuleBuilder::new();
            let sp = Span::synthetic();
            let make_fact = || {
                let mut f = EdgeFact::typed(ZirType::Int);
                if let Some(d) = dom.clone() {
                    f = f.with_domain(d);
                }
                f
            };
            let params: Vec<ParamSpec> = (0..8)
                .map(|_| ParamSpec {
                    fact: make_fact(),
                    name: None,
                })
                .collect();
            let (fid, body, pv) = b.begin_function(interner.intern("slp4"), &params, true, sp)?;
            b.set_entry(fid);
            let mut outs = Vec::new();
            for i in 0..4 {
                let (_, o) = b.emit_prim(
                    body,
                    PrimOp::Add,
                    &[pv[i * 2], pv[i * 2 + 1]],
                    make_fact(),
                    sp,
                )?;
                outs.push(o);
            }
            b.set_region_results(body, &outs)?;
            Ok(b.finish())
        };
    let avx2 = SimdTargetSpec::avx2();
    let unbounded_plan = plan_module_slp_packs(&build_4lane_add(None)?, avx2, false)?;
    assert!(unbounded_plan.packs.is_empty());

    let overflow_dom = DomainSummary::from_interval(IntInterval::closed(
        Int::from(i64::MAX - 10),
        Int::from(i64::MAX),
    ));
    let overflow_plan = plan_module_slp_packs(&build_4lane_add(Some(overflow_dom))?, avx2, false)?;
    assert!(overflow_plan.packs.is_empty());

    let safe_dom =
        DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(1_000)));
    let safe_plan = plan_module_slp_packs(&build_4lane_add(Some(safe_dom))?, avx2, false)?;
    assert_eq!(safe_plan.packs.len(), 1);
    Ok(())
}

#[test]
fn u11_placement_monotone_secret_join_pins_multi_input_add_to_cpu() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, reg, p) = b.begin_function(
        interner.intern("sec_join"),
        &[
            ParamSpec {
                fact: EdgeFact::typed(ZirType::Int).with_cost(CostHint::Constant(10)),
                name: None,
            },
            ParamSpec {
                fact: EdgeFact::typed(ZirType::Int).with_cost(CostHint::Constant(10)),
                name: None,
            },
            ParamSpec {
                fact: EdgeFact::typed(ZirType::Bool).with_cost(CostHint::Constant(10)),
                name: None,
            },
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (v_pub, v_sec, v_pred) = (p[0], p[1], p[2]);
    // Binary Add(v_pub, v_sec) whose single DDG `source` points ONLY to v_pub!
    let (_, v_add) = b.emit_prim(
        reg,
        PrimOp::Add,
        &[v_pub, v_sec],
        EdgeFact::typed(ZirType::Int).with_cost(CostHint::Bounded {
            work: 2_500,
            alloc_bytes: 256,
        }),
        sp,
    )?;
    // Structured Gamma + Theta + ElseHandle consumers also inherit #secret!
    let (g0, g0p) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b.set_region_results(g0, &[g0p[0]])?;
    let (g1, g1p) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b.set_region_results(g1, &[g1p[0]])?;
    let (_, g_outs) = b.emit_gamma(
        reg,
        v_pred,
        &[v_add],
        &[g0, g1],
        &[EdgeFact::typed(ZirType::Int).with_cost(CostHint::Bounded {
            work: 2_500,
            alloc_bytes: 256,
        })],
        sp,
    )?;
    let (tb, tbp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, tc) = b.emit_const(
        tb,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(tb, &[tc, tbp[0]])?;
    let (_, t_outs) = b.emit_theta(
        reg,
        tb,
        &[g_outs[0]],
        &[EdgeFact::typed(ZirType::Int).with_cost(CostHint::Bounded {
            work: 2_500,
            alloc_bytes: 256,
        })],
        sp,
    )?;
    let err_sym = interner.intern("e");
    let (eb, ebp) = b.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b.set_region_results(eb, &[ebp[0]])?;
    let (eh, ehp) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Atom(Some(err_sym))),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    b.set_region_results(eh, &[ehp[1]])?;
    let (_, e_outs) = b.emit_else_handle(
        reg,
        eb,
        &[ElseArm {
            atom: err_sym,
            handler: eh,
        }],
        None,
        &[t_outs[0]],
        &[EdgeFact::typed(ZirType::Int).with_cost(CostHint::Bounded {
            work: 2_500,
            alloc_bytes: 256,
        })],
        sp,
    )?;
    b.set_region_results(reg, &[e_outs[0]])?;
    let mut module = b.finish();
    let dr = |v, s, st| ValueDdgRank::new(v, s, DdgEdgeRank::Tier1Static, VersionRank::new(0, st));
    module.ddg_ranks = vec![
        dr(v_pub, None, 1),
        dr(v_sec, None, 1),
        dr(v_pred, None, 1),
        dr(v_add, Some(v_pub), 2), // Single DDG source is public!
        dr(g0p[0], None, 3),
        dr(g1p[0], None, 3),
        dr(g_outs[0], Some(v_pub), 4),
        dr(tbp[0], None, 5),
        dr(tc, None, 5),
        dr(t_outs[0], Some(v_pub), 6),
        dr(ebp[0], None, 7),
        dr(ehp[0], None, 7),
        dr(ehp[1], None, 7),
        dr(e_outs[0], Some(v_pub), 8),
    ];

    let mut cfg = PlacementConfig::new(PlacementProfile::hybrid_cpu_gpu(
        4,
        PlacementTargetKind::GpuCuda,
    ));
    cfg.secret_values.insert(v_sec);
    let plan = plan_placement(&module, None, &cfg)?;
    verify_placement_plan(&module, &plan, &cfg)?;
    for &v in &[v_sec, v_add, g_outs[0], t_outs[0], e_outs[0]] {
        let p = plan
            .placements
            .iter()
            .find(|x| x.value == v)
            .ok_or("missing secret placement")?;
        assert_eq!(p.device, DeviceAssignment::CpuSerial);
        assert_eq!(p.reason, PlacementReason::CryptoSafePinnedCpu);
    }
    Ok(())
}

#[test]
fn u12_ddg_unlock_guards_fastdiv_split_and_unified_niche_k_gt_32() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    // 1. Non-Theta DisjointWriteWitness rejected fail-closed.
    let mut b = ModuleBuilder::new();
    let (fid, reg, p) = b.begin_function(
        interner.intern("non_theta"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, c) = b.emit_const(
        reg,
        ConstVal::Int(1i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(reg, &[c])?;
    let mut m = b.finish();
    m.ddg_ranks = vec![
        ValueDdgRank::new(p[0], None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 1)),
        ValueDdgRank::new(
            c,
            Some(p[0]),
            DdgEdgeRank::Tier2DisjointWrite { witness_id: 1 },
            VersionRank::new(0, 2),
        ),
    ];
    let bad_dw_cert = TraceOrderCert::new(
        Digest::ZERO,
        vec![DisjointWriteWitness {
            witness_id: 1,
            target_value: c,
            region: reg,
            partition_keys: vec![0, 1],
        }],
        Vec::new(),
        Vec::new(),
    );
    assert!(matches!(
        analyze_ddg_proof_unlocks(&m, Some(&bad_dw_cert)),
        Err(DdgUnlockError::InvalidDisjointWriteWitness { witness_id: 1, .. })
    ));

    // 2. FrameWindowPlan with may_carry_skipped_sentinel: true rejected by validate_module!
    let mut m_skip = m.clone();
    m_skip.frame_plans.push(FrameWindowPlan {
        vars: vec![FrameVarWindowSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            max_lookback: 2,
            retention: ThetaRetentionSpec::FixedRing(2),
            sentinel_depth: 2,
            may_carry_skipped_sentinel: true,
            debug_name: None,
        }],
        step_count: ThetaStepCountSpec::ExactConst(8),
        demanded_bound: Some(2),
        has_break_checkpoints: true,
        access_sites: vec![FrameAccessSite {
            var_slot: 0,
            kind: FrameAccessKind::RelativeLookback { dist: 1 },
            bounds: FrameBoundsProof::StaticallyProved,
            min_step_at_site: 2,
            span: sp,
        }],
        digest: Digest::ZERO,
        span: sp,
    });
    assert!(matches!(
        analyze_ddg_proof_unlocks(&m_skip, None),
        Err(DdgUnlockError::InvalidZirModule(_))
    ));

    // 3. Valid FrameWindowPlan with has_break_checkpoints: true refuses zero_check_elided!
    let mut m_brk = m;
    m_brk.frame_plans.push(FrameWindowPlan {
        vars: vec![FrameVarWindowSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            max_lookback: 2,
            retention: ThetaRetentionSpec::FixedRing(2),
            sentinel_depth: 2,
            may_carry_skipped_sentinel: false,
            debug_name: None,
        }],
        step_count: ThetaStepCountSpec::ExactConst(8),
        demanded_bound: Some(2),
        has_break_checkpoints: true,
        access_sites: vec![FrameAccessSite {
            var_slot: 0,
            kind: FrameAccessKind::RelativeLookback { dist: 1 },
            bounds: FrameBoundsProof::StaticallyProved,
            min_step_at_site: 0,
            span: sp,
        }],
        digest: Digest::ZERO,
        span: sp,
    });
    let rep_brk = analyze_ddg_proof_unlocks(&m_brk, None)?;
    assert!(rep_brk.bounded_lookback_unlocks.is_empty());
    assert_eq!(rep_brk.runtime_guarded_lookbacks, 1);

    // 4. FastDivInvariantHoist (cryptosafe_safe=true) vs BoundaryUnswitchTiling (false) + global invariant.
    assert!(opt_stage_descriptor(OptStageId::FastDivInvariantHoist).cryptosafe_safe);
    assert!(!opt_stage_descriptor(OptStageId::BoundaryUnswitchTiling).cryptosafe_safe);
    assert!(zed_cryptosafe_opt_pipeline().contains(&OptStageId::FastDivInvariantHoist));
    assert!(!zed_cryptosafe_opt_pipeline().contains(&OptStageId::BoundaryUnswitchTiling));
    for stage in ALL_OPT_STAGES {
        let d = opt_stage_descriptor(stage);
        if d.cryptosafe_safe {
            assert!(
                d.linked_classical_passes
                    .iter()
                    .all(|&p| pass_entry(p).cryptosafe_safe),
                "cryptosafe_safe stage {stage:?} links unsafe pass"
            );
        }
    }

    // 5. Canonical niche parity across zed-zir & zed-opt for k = 32, 33, 35, 64, 500!
    for k in [32u32, 33, 35, 64, 500] {
        let u = ZirType::Union((0..k).map(|i| ZirType::Atom(Some(SymId(i)))).collect());
        let p_zir = classify_canonical_niche(&u, None, CanonicalNicheContext::default());
        let p_opt = classify_niche_unboxing(&u, None, NicheContext::default());
        assert_eq!(p_zir.kind, CanonicalNicheKind::UnboxedScalar);
        assert_eq!(p_zir.register_bytes, 8);
        assert_eq!(p_zir.total_bare_atom_count, k);
        assert_eq!(p_opt.kind, NicheKind::UnboxedScalar);
        assert_eq!(p_opt.register_bytes, 8);
    }
    Ok(())
}
