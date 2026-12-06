//! Edge-case coverage for `zed-opt::par_fork_plan`: existing `ParFork` audit &
//! `@hint` inline override, `ParBool::Or`, `Lambda` / `Apply::Indirect` /
//! `ElseHandle` quantum estimation, `Direct` & `Theta` scrutinee quanta, and
//! exhaustive `SpeculativeSelect` admission / arm-rejection paths (`R7-02b/par-fork-plan`).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_opt::rpc_cut::build_rpc_graph_from_zir;
use zed_opt::{
    ForkPlanConfig, SpecAdmitReject, SpecArmReject, admit_speculative_select,
    estimate_module_region_quanta, plan_module_par_forks,
};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, CostHint, DagChunkEdge, DagChunkMeta, DagInputSource,
    DagScheduleEmitSpec, DomainSummary, EdgeFact, ElseArm, ForkMode, IntInterval, JoinMode,
    ModuleBuilder, NodeKind, ParBoolOp, ParForkEmitSpec, ParamSpec, PrimOp, RegionKind,
    WorkQuantum, ZirType,
};

#[test]
fn planner_covers_par_fork_audit_or_else_lambda_indirect_and_spec_admit_edges() {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let err_atom = interner.intern("e1");
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));

    // Pure helper function for Direct Apply inside speculative arm & Gamma scrutinee.
    let (h_fid, h_body, hp) = b
        .begin_function(
            interner.intern("pure_helper"),
            &[ParamSpec::typed(None, ZirType::Int)],
            true,
            sp,
        )
        .expect("helper");
    let mut h_fact = EdgeFact::typed(ZirType::Bool);
    h_fact.cost = CostHint::WorkSpan {
        work_lb: 45,
        work_ub: 60,
        depth_ub: 60,
        alloc_bytes_ub: 0,
        super_constant: false,
    };
    let (_, hz) = b
        .emit_const(
            h_body,
            ConstVal::Int(0i64.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("hz");
    let (_, hcmp) = b
        .emit_prim(h_body, PrimOp::Gt, &[hp[0], hz], h_fact, sp)
        .expect("hcmp");
    b.set_region_results(h_body, &[hcmp]).expect("hres");

    let fn_ty = ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    };
    let (fid, body, pvals) = b
        .begin_function(
            interner.intern("rich"),
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, arr_ty.clone()),
                ParamSpec::typed(None, fn_ty.clone()),
            ],
            true,
            sp,
        )
        .expect("main");
    b.set_entry(fid);
    let (x, arr, fparam) = (pvals[0], pvals[1], pvals[2]);

    // 1. Existing ParFork (audited directly + hint_inline_nodes)
    let (pf0, pf0p) = b
        .create_region(
            RegionKind::ParForkBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("pf0");
    b.set_region_results(pf0, &[pf0p[0]]).expect("pf0r");
    let (pf1, pf1p) = b
        .create_region(
            RegionKind::ParForkBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("pf1");
    b.set_region_results(pf1, &[pf1p[0]]).expect("pf1r");
    let (pf_nid, _) = b
        .emit_par_fork(
            body,
            ParForkEmitSpec {
                join_mode: JoinMode::All,
                fork_mode: ForkMode::Always,
                spec_arm_mask: 0,
                guard: None,
                forwarded_inputs: &[x],
                branches: &[pf0, pf1],
                branch_quanta: vec![WorkQuantum::constant(40, 60, 0); 2],
                out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
                spec_mem_headroom_pct: 0,
                cryptosafe: false,
            },
            sp,
        )
        .expect("emit pf");

    // 2. ParBool::Or
    let (pb0, pb0p) = b
        .create_region(
            RegionKind::ParBoolBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("pb0");
    let (_, z0) = b
        .emit_const(
            pb0,
            ConstVal::Int(0i64.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("z0");
    let (_, c0) = b
        .emit_prim(
            pb0,
            PrimOp::Gt,
            &[pb0p[0], z0],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("c0");
    b.set_region_results(pb0, &[c0]).expect("pb0r");
    let (pb1, pb1p) = b
        .create_region(
            RegionKind::ParBoolBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("pb1");
    let (_, z1) = b
        .emit_const(
            pb1,
            ConstVal::Int(1i64.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("z1");
    let (_, c1) = b
        .emit_prim(
            pb1,
            PrimOp::Gt,
            &[pb1p[0], z1],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("c1");
    b.set_region_results(pb1, &[c1]).expect("pb1r");
    let _ = b
        .emit_par_bool(
            body,
            ParBoolOp::Or,
            false,
            &[x],
            &[pb0, pb1],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("pb or");

    // 3. Lambda, Indirect Apply, and ElseHandle (arm + default) in body for quantum estimation.
    let (lb, lbp) = b
        .create_region(RegionKind::Lambda, &[ParamSpec::typed(None, ZirType::Int)])
        .expect("lb");
    b.set_region_results(lb, &[lbp[0]]).expect("lbr");
    let _ = b
        .emit_lambda(body, lb, 1, 1, &[], EdgeFact::typed(fn_ty.clone()), sp)
        .expect("lam");
    let _ = b
        .emit_node(
            body,
            NodeKind::Apply {
                target: ApplyTarget::Indirect,
            },
            &[fparam, x],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )
        .expect("ind");

    let (eb, ebp) = b
        .create_region(
            RegionKind::ElseBody,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("eb");
    b.set_region_results(eb, &[ebp[0]]).expect("ebr");
    let (eh, ehp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::typed(None, ZirType::Atom(Some(err_atom))),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("eh");
    b.set_region_results(eh, &[ehp[1]]).expect("ehr");
    let (ed, edp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::typed(None, ZirType::Unknown),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("ed");
    b.set_region_results(ed, &[edp[1]]).expect("edr");
    let _ = b
        .emit_else_handle(
            body,
            eb,
            &[ElseArm {
                atom: err_atom,
                handler: eh,
            }],
            Some(ed),
            &[x],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )
        .expect("else");

    // 4. Direct-apply scrutinee Gamma + Theta-scrutinee Gamma for `estimate_scrutinee_quantum`.
    let (_, da_cond) = b
        .emit_node(
            body,
            NodeKind::Apply {
                target: ApplyTarget::Direct(h_fid),
            },
            &[x],
            &[EdgeFact::typed(ZirType::Bool)],
            sp,
        )
        .expect("da");
    let (tb, tbp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, ZirType::Bool)],
        )
        .expect("tb");
    let (_, tf) = b
        .emit_const(
            tb,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("tf");
    b.set_region_results(tb, &[tf, tbp[0]]).expect("tbr");
    let (_, th_out) = b
        .emit_theta(
            body,
            tb,
            &[da_cond[0]],
            &[EdgeFact::typed(ZirType::Bool)],
            sp,
        )
        .expect("theta");

    // Speculative arms covering:
    // - arm_rich: Direct Apply + nested Gamma + nested ElseHandle + nested Lambda + neg-interval Div + plain const Div!
    let (arm_rich, arp) = b
        .create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, arr_ty.clone()),
            ],
        )
        .expect("arm_rich");
    let _ = b
        .emit_node(
            arm_rich,
            NodeKind::Apply {
                target: ApplyTarget::Direct(h_fid),
            },
            &[arp[0]],
            &[EdgeFact::typed(ZirType::Bool)],
            sp,
        )
        .expect("da arm");
    let (_, cond_k) = b
        .emit_const(
            arm_rich,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("ck");
    let (ng0, ng0p) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("ng0");
    b.set_region_results(ng0, &[ng0p[0]]).expect("ng0r");
    let (ng1, ng1p) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("ng1");
    b.set_region_results(ng1, &[ng1p[0]]).expect("ng1r");
    let _ = b
        .emit_gamma(
            arm_rich,
            cond_k,
            &[arp[0]],
            &[ng0, ng1],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )
        .expect("ng");
    let (neb, nebp) = b
        .create_region(
            RegionKind::ElseBody,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("neb");
    b.set_region_results(neb, &[nebp[0]]).expect("nebr");
    let (neh, nehp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::typed(None, ZirType::Atom(Some(err_atom))),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("neh");
    b.set_region_results(neh, &[nehp[1]]).expect("nehr");
    let (ned, nedp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::typed(None, ZirType::Unknown),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("ned");
    b.set_region_results(ned, &[nedp[1]]).expect("nedr");
    let _ = b
        .emit_else_handle(
            arm_rich,
            neb,
            &[ElseArm {
                atom: err_atom,
                handler: neh,
            }],
            Some(ned),
            &[arp[0]],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )
        .expect("ne");
    let (nlb, nlbp) = b
        .create_region(RegionKind::Lambda, &[ParamSpec::typed(None, ZirType::Int)])
        .expect("nlb");
    b.set_region_results(nlb, &[nlbp[0]]).expect("nlbr");
    let _ = b
        .emit_lambda(arm_rich, nlb, 1, 1, &[], EdgeFact::typed(fn_ty), sp)
        .expect("nlam");
    let mut neg_f = EdgeFact::typed(ZirType::Int);
    neg_f.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed((-10i64).into(), (-1i64).into())),
        ..DomainSummary::default()
    });
    let (_, neg_d) = b
        .emit_const(arm_rich, ConstVal::Int((-3i64).into()), neg_f, sp)
        .expect("neg_d");
    let (_, q1) = b
        .emit_prim(
            arm_rich,
            PrimOp::Div,
            &[arp[0], neg_d],
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("q1");
    let (_, plain_d) = b
        .emit_const(
            arm_rich,
            ConstVal::Int(5i64.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("pd");
    let (_, q2) = b
        .emit_prim(
            arm_rich,
            PrimOp::Div,
            &[q1, plain_d],
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("q2");
    b.set_region_results(arm_rich, &[q2]).expect("arr");

    // - arm_arr: ArrayGet -> GuardDependentTrapHazard
    let (arm_arr, aap) = b
        .create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, arr_ty),
            ],
        )
        .expect("arm_arr");
    let (_, iz) = b
        .emit_const(
            arm_arr,
            ConstVal::Int(0i64.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("iz");
    let (_, aget) = b
        .emit_prim(
            arm_arr,
            PrimOp::ArrayGet,
            &[aap[1], iz],
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("aget");
    b.set_region_results(arm_arr, &[aget]).expect("aarr");

    let (g1_nid, g1o) = b
        .emit_gamma(
            body,
            da_cond[0],
            &[x, arr],
            &[arm_rich, arm_arr],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )
        .expect("g1");
    let (g2a, g2ap) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("g2a");
    b.set_region_results(g2a, &[g2ap[0]]).expect("g2ar");
    let (g2b, g2bp) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("g2b");
    b.set_region_results(g2b, &[g2bp[0]]).expect("g2br");
    let (_, g2o) = b
        .emit_gamma(
            body,
            th_out[0],
            &[g1o[0]],
            &[g2a, g2b],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )
        .expect("g2");
    b.set_region_results(body, &g2o).expect("body res");
    let m = b.finish();

    let mut cfg = ForkPlanConfig::default();
    let rep = plan_module_par_forks(&m, &cfg).expect("plan rich");
    assert!(rep.par_fork_audited >= 1);
    cfg.hint_inline_nodes.insert(pf_nid);
    let rep_hint = plan_module_par_forks(&m, &cfg).expect("plan hint");
    assert!(
        rep_hint
            .decisions
            .iter()
            .any(|d| d.node == pf_nid && d.fork_mode == ForkMode::Inline)
    );

    let slow = WorkQuantum::constant(45, 60, 0);
    let heavy = WorkQuantum::constant(45, 60, 16);
    let huge_alloc = WorkQuantum::constant(45, 60, 10_000_000);
    let super_q = WorkQuantum::new(45, 80, 80, 16, true);
    let cheap = WorkQuantum::constant(2, 4, 0);
    let cfg_def = ForkPlanConfig::default();
    assert_eq!(
        admit_speculative_select(&m, g1_nid, slow, &[arm_rich], &[heavy], &cfg_def, false),
        Err(SpecAdmitReject::ArmCountOutOfRange)
    );
    assert_eq!(
        admit_speculative_select(
            &m,
            g1_nid,
            slow,
            &[arm_rich, arm_arr],
            &[cheap, cheap],
            &cfg_def,
            false
        ),
        Err(SpecAdmitReject::NoEligibleArm)
    );
    let dec = admit_speculative_select(
        &m,
        g1_nid,
        slow,
        &[arm_rich, arm_arr],
        &[heavy, heavy],
        &cfg_def,
        false,
    )
    .expect("rich arm admitted, arr rejected");
    assert_eq!(dec.spec_arm_mask, 0b01);
    assert_eq!(
        dec.excluded_arms,
        vec![(1, SpecArmReject::GuardDependentTrapHazard)]
    );
    let cfg_budget = ForkPlanConfig {
        max_spec_alloc_bytes: 1024,
        ..ForkPlanConfig::default()
    };
    let dec_budget = admit_speculative_select(
        &m,
        g1_nid,
        slow,
        &[arm_rich, arm_rich],
        &[heavy, huge_alloc],
        &cfg_budget,
        false,
    )
    .expect("budget");
    assert_eq!(
        dec_budget.excluded_arms,
        vec![(1, SpecArmReject::ExceedsHeadroomBudget)]
    );
    let mut cfg_cs_arm = ForkPlanConfig::default();
    cfg_cs_arm.cryptosafe_regions.insert(arm_arr);
    let dec_super = admit_speculative_select(
        &m,
        g1_nid,
        slow,
        &[arm_rich, arm_arr],
        &[heavy, super_q],
        &cfg_cs_arm,
        false,
    )
    .expect("cs arm");
    assert_eq!(
        dec_super.excluded_arms,
        vec![(1, SpecArmReject::ImpureOrUnbounded)]
    );

    // Invalid TargetForkParams & invalid ZirModule error paths in plan_module_par_forks.
    let mut bad_cfg = ForkPlanConfig::default();
    bad_cfg.target.tau_fork_us = 1;
    assert!(plan_module_par_forks(&m, &bad_cfg).is_err());
    let mut bad_mod = m.clone();
    bad_mod.entry = Some(zed_zir::FuncId(999));
    assert!(plan_module_par_forks(&bad_mod, &ForkPlanConfig::default()).is_err());
}

#[test]
fn quantum_spec_admit_and_rpc_zir_bridge_par_fork_edges() {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();

    // Helper function called twice inside an arm (exercises visited_funcs dedup + Direct apply quantum).
    let (h_fid, h_body, h_p) = b
        .begin_function(
            interner.intern("helper_pure"),
            &[ParamSpec::typed(None, ZirType::Int)],
            false,
            sp,
        )
        .expect("helper");
    b.set_region_results(h_body, &[h_p[0]]).expect("h res");

    let (fid, body, pvals) = b
        .begin_function(
            interner.intern("main_edges"),
            &[
                ParamSpec::typed(None, ZirType::Bool),
                ParamSpec::typed(None, ZirType::Int),
            ],
            true,
            sp,
        )
        .expect("main");
    b.set_entry(fid);
    let cond_param = pvals[0];
    let x = pvals[1];

    // Arm 0: calls helper_pure twice + ElseHandler with default_arm: Some(def_arm).
    let (arm0, a0p) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("arm0");
    let (_, c1) = b
        .emit_node(
            arm0,
            NodeKind::Apply {
                target: ApplyTarget::Direct(h_fid),
            },
            &[a0p[0]],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )
        .expect("c1");
    let (_, c2) = b
        .emit_node(
            arm0,
            NodeKind::Apply {
                target: ApplyTarget::Direct(h_fid),
            },
            &[c1[0]],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )
        .expect("c2");
    let (eh_body, ebp) = b
        .create_region(
            RegionKind::ElseBody,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("eh_body");
    b.set_region_results(eh_body, &[ebp[0]]).expect("ehb res");
    let (eh_def, edp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::typed(None, ZirType::Unknown),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("eh_def");
    b.set_region_results(eh_def, &[edp[1]]).expect("ehd res");
    let (_, eho) = b
        .emit_else_handle(
            arm0,
            eh_body,
            &[],
            Some(eh_def),
            &[c2[0]],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )
        .expect("eh");
    b.set_region_results(arm0, &[eho[0]]).expect("arm0 res");

    // Arm 1: cryptosafe-tagged arm region (triggers spec_admit.rs:144).
    let (arm1, a1p) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("arm1");
    b.set_region_results(arm1, &[a1p[0]]).expect("arm1 res");

    // Gamma whose condition is a RegionParam (hits estimate_cond_quantum RegionParam branch).
    let (g_nid, go) = b
        .emit_gamma(
            body,
            cond_param,
            &[x],
            &[arm0, arm1],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )
        .expect("gamma");

    // ParFork (cryptosafe = true) + DagSchedule (Guarded) for rpc_cut::build_rpc_graph_from_zir.
    let (pf_b0, pfb0p) = b
        .create_region(
            RegionKind::ParForkBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("pfb0");
    b.set_region_results(pf_b0, &[pfb0p[0]]).expect("pfb0 res");
    let (pf_b1, pfb1p) = b
        .create_region(
            RegionKind::ParForkBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("pfb1");
    b.set_region_results(pf_b1, &[pfb1p[0]]).expect("pfb1 res");
    let (_, pfo) = b
        .emit_par_fork(
            body,
            ParForkEmitSpec {
                join_mode: JoinMode::All,
                fork_mode: ForkMode::Inline,
                spec_arm_mask: 0,
                guard: None,
                forwarded_inputs: &[go[0]],
                branches: &[pf_b0, pf_b1],
                out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
                branch_quanta: vec![
                    WorkQuantum::constant(40, 60, 0),
                    WorkQuantum::constant(40, 60, 0),
                ],
                spec_mem_headroom_pct: 25,
                cryptosafe: true,
            },
            sp,
        )
        .expect("pf");

    let (dc0, dc0p) = b
        .create_region(
            RegionKind::DagChunk,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("dc0");
    b.set_region_results(dc0, &[dc0p[0]]).expect("dc0 res");
    let (dc1, dc1p) = b
        .create_region(
            RegionKind::DagChunk,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("dc1");
    b.set_region_results(dc1, &[dc1p[0]]).expect("dc1 res");
    let (_, dago) = b
        .emit_dag_schedule(
            body,
            DagScheduleEmitSpec {
                fork_mode: ForkMode::Guarded,
                guard: Some(cond_param),
                outer_inputs: &[pfo[0]],
                chunks: vec![
                    DagChunkMeta {
                        region: dc0,
                        quantum: WorkQuantum::constant(40, 60, 0),
                        heft_rank: 100,
                        lpt_rank: 50,
                        heft_lane: 0,
                        input_sources: vec![DagInputSource::OuterInput(0)],
                        result_count: 1,
                    },
                    DagChunkMeta {
                        region: dc1,
                        quantum: WorkQuantum::constant(40, 60, 0),
                        heft_rank: 50,
                        lpt_rank: 50,
                        heft_lane: 0,
                        input_sources: vec![DagInputSource::ChunkOutput {
                            chunk: 0,
                            result_idx: 0,
                        }],
                        result_count: 1,
                    },
                ],
                edges: vec![DagChunkEdge {
                    from_chunk: 0,
                    to_chunk: 1,
                }],
                output_sources: vec![(1, 0)],
                out_facts: &[EdgeFact::typed(ZirType::Int)],
            },
            sp,
        )
        .expect("dag");
    b.set_region_results(body, &[dago[0]]).expect("body res");
    let m = b.finish();

    let mut cfg = ForkPlanConfig::default();
    cfg.cryptosafe_regions.insert(arm1);
    let rep = plan_module_par_forks(&m, &cfg).expect("plan");
    assert!(!rep.region_quanta.is_empty());

    // spec_admit: arm1 is cryptosafe, arm0 has Direct call x2 + ElseHandler default_arm.
    let slow = WorkQuantum::constant(45, 60, 0);
    let heavy = WorkQuantum::constant(45, 60, 0);
    let dec =
        admit_speculative_select(&m, g_nid, slow, &[arm0, arm1], &[heavy, heavy], &cfg, false)
            .expect("arm0 admitted, arm1 cryptosafe rejected");
    assert_eq!(dec.spec_arm_mask, 0b01);
    assert_eq!(
        dec.excluded_arms,
        vec![(1, SpecArmReject::ImpureOrUnbounded)]
    );

    // spec_admit: arm work_ub < tau_fork_us -> classify_fork_mode returns Inline -> NoEligibleArm.
    let tiny = WorkQuantum::constant(1, 5, 0);
    assert_eq!(
        admit_speculative_select(
            &m,
            g_nid,
            slow,
            &[arm0, arm1],
            &[tiny, tiny],
            &ForkPlanConfig::default(),
            false
        ),
        Err(SpecAdmitReject::NoEligibleArm)
    );

    // estimate_module_region_quanta with empty Gamma branches (hits combine_choice_quanta empty path).
    let mut m_empty_g = m.clone();
    if let Some(n) = m_empty_g.nodes.get_mut(g_nid)
        && let NodeKind::Gamma {
            ref mut branches, ..
        } = n.kind
    {
        branches.len = 0;
    }
    let q_empty = estimate_module_region_quanta(&m_empty_g, &Default::default());
    assert_eq!(q_empty.len(), m_empty_g.regions.len());

    // rpc_cut::build_rpc_graph_from_zir over ParFork (cryptosafe) + DagSchedule.
    let mut secrets = FastHashSet::default();
    secrets.insert(x);
    let rpc_g = build_rpc_graph_from_zir(
        &m,
        &interner,
        &FastHashSet::default(),
        &FastHashSet::default(),
        &secrets,
    )
    .expect("build rpc graph");
    assert!(!rpc_g.edges.is_empty());
}
