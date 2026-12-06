//! Unit tests for `zed-opt::par_fork_plan`: calibrated work-quantum estimation,
//! cheap-first `ParBool` filtering, four-condition `SpeculativeSelect` admission,
//! asymmetric `spec_arm_mask`, and bottom-up HEFT/LPT DAG coarsening
//! (`R7-02b/par-fork-plan`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_opt::{
    DagTaskGraph, DagTaskNode, ForkPlanConfig, ForkPlanError, ForkPlanTarget, MIN_TAU_FORK_US,
    SpecAdmitReject, SpecArmReject, admit_speculative_select, classify_fork_mode,
    coarsen_and_schedule_dag, estimate_module_region_quanta, filter_par_bool_cheap_first,
    plan_module_par_forks,
};
use zed_span::Span;
use zed_zir::{
    ConstVal, CostHint, DomainSummary, EdgeFact, ForkMode, IntInterval, JoinMode, ModuleBuilder,
    NodeKind, ParBoolOp, ParamSpec, PortOp, PrimOp, RegionKind, WorkQuantum, ZirType,
    validate_dag_acyclic_and_transitive_reduced,
};

#[test]
fn fork_plan_target_validation_and_classify_fork_mode() {
    assert!(ForkPlanTarget::multicore_default().validate().is_ok());
    assert!(ForkPlanTarget::serial_only().validate().is_ok());

    let mut bad_tau = ForkPlanTarget::multicore_default();
    bad_tau.tau_fork_us = MIN_TAU_FORK_US - 1;
    assert!(matches!(
        bad_tau.validate(),
        Err(ForkPlanError::InvalidTarget(_))
    ));

    let mut bad_workers = ForkPlanTarget::multicore_default();
    bad_workers.worker_count = 0;
    assert!(matches!(
        bad_workers.validate(),
        Err(ForkPlanError::InvalidTarget(_))
    ));

    let mut bad_chunks = ForkPlanTarget::multicore_default();
    bad_chunks.max_dag_chunks = 257;
    assert!(matches!(
        bad_chunks.validate(),
        Err(ForkPlanError::InvalidTarget(_))
    ));

    let mut bad_cond = ForkPlanTarget::multicore_default();
    bad_cond.tau_spec_cond_us = 10;
    assert!(matches!(
        bad_cond.validate(),
        Err(ForkPlanError::InvalidTarget(_))
    ));

    let mut bad_hr = ForkPlanTarget::multicore_default();
    bad_hr.spec_mem_headroom_pct = 51;
    assert!(matches!(
        bad_hr.validate(),
        Err(ForkPlanError::InvalidTarget(_))
    ));

    let mut bad_arms = ForkPlanTarget::multicore_default();
    bad_arms.max_spec_arms = 1;
    assert!(matches!(
        bad_arms.validate(),
        Err(ForkPlanError::InvalidTarget(_))
    ));

    let mut bad_serial = ForkPlanTarget::serial_only();
    bad_serial.max_spec_arms = 2;
    assert!(matches!(
        bad_serial.validate(),
        Err(ForkPlanError::InvalidTarget(_))
    ));

    let cheap = [
        WorkQuantum::constant(10, 15, 0),
        WorkQuantum::constant(40, 50, 0),
    ];
    assert_eq!(
        classify_fork_mode(&cheap, MIN_TAU_FORK_US, false),
        ForkMode::Inline
    );
    let heavy = [
        WorkQuantum::constant(30, 50, 0),
        WorkQuantum::constant(45, 60, 0),
    ];
    assert_eq!(
        classify_fork_mode(&heavy, MIN_TAU_FORK_US, false),
        ForkMode::Always
    );
    assert_eq!(
        classify_fork_mode(&heavy, MIN_TAU_FORK_US, true),
        ForkMode::Always
    );
    let dyn_work = [
        WorkQuantum::new(5, 100, 100, 0, true),
        WorkQuantum::new(5, 100, 100, 0, true),
    ];
    assert_eq!(
        classify_fork_mode(&dyn_work, MIN_TAU_FORK_US, false),
        ForkMode::Guarded
    );
    assert_eq!(
        classify_fork_mode(&dyn_work, MIN_TAU_FORK_US, true),
        ForkMode::Inline
    );
}

#[test]
fn cheap_first_par_bool_filter_hoists_cheap_operands_and_honors_cryptosafe() {
    let qs = [
        WorkQuantum::constant(5, 10, 0),
        WorkQuantum::constant(60, 80, 0),
        WorkQuantum::constant(12, 20, 0),
        WorkQuantum::constant(40, 50, 0),
    ];
    let p = filter_par_bool_cheap_first(&qs, MIN_TAU_FORK_US, false, false);
    assert_eq!(p.inline_prefix, vec![0, 2]);
    assert_eq!(p.parallel_tail, vec![1, 3]);
    assert_eq!(p.fork_mode, ForkMode::Always);

    let qs_one = [
        WorkQuantum::constant(5, 10, 0),
        WorkQuantum::constant(80, 90, 0),
    ];
    let p1 = filter_par_bool_cheap_first(&qs_one, MIN_TAU_FORK_US, false, false);
    assert_eq!(p1.inline_prefix, vec![0, 1]);
    assert!(p1.parallel_tail.is_empty());
    assert_eq!(p1.fork_mode, ForkMode::Inline);

    let pc = filter_par_bool_cheap_first(&qs, MIN_TAU_FORK_US, false, true);
    assert_eq!(pc.inline_prefix, vec![0, 1, 2, 3]);
    assert!(pc.parallel_tail.is_empty());
    assert_eq!(pc.fork_mode, ForkMode::Inline);
}

#[test]
fn work_quantum_estimation_and_speculative_select_four_conditions() {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let port_sym = interner.intern("sink");

    let (fid, body, pvals) = b
        .begin_function(
            interner.intern("spec_demo"),
            &[
                ParamSpec::typed(None, ZirType::Bool),
                ParamSpec::typed(None, ZirType::Int),
            ],
            true,
            sp,
        )
        .expect("fn");
    b.set_entry(fid);

    // Arm 0: heavy pure with WorkSpan CostHint -> admitted!
    let (arm0, a0p) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("arm0");
    let mut heavy_fact = EdgeFact::typed(ZirType::Int);
    heavy_fact.cost = CostHint::WorkSpan {
        work_lb: 50,
        work_ub: 80,
        depth_ub: 80,
        alloc_bytes_ub: 128,
        super_constant: false,
    };
    let (_, one) = b
        .emit_const(
            arm0,
            ConstVal::Int(1i64.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("1");
    let (_, s0) = b
        .emit_prim(arm0, PrimOp::Add, &[a0p[0], one], heavy_fact, sp)
        .expect("add");
    b.set_region_results(arm0, &[s0]).expect("arm0 res");

    // Arm 1: trivial cheap constant -> NOT speculated, asymmetric spec_arm_mask = 0b01!
    let (arm1, _a1p) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("arm1");
    let (_, z) = b
        .emit_const(
            arm1,
            ConstVal::Int(0i64.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("0");
    b.set_region_results(arm1, &[z]).expect("arm1 res");

    // Arm 2: effectful PortCall::Push -> rejected per-arm
    let (arm_push, app) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("arm_push");
    let _ = b
        .emit_node(
            arm_push,
            NodeKind::PortCall {
                port: port_sym,
                op: PortOp::Push,
            },
            &[app[0]],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )
        .expect("push");
    b.set_region_results(arm_push, &[app[0]]).expect("push res");

    // Arm 3: unproved Div -> rejected per-arm
    let (arm_div, adp) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("arm_div");
    let (_, q) = b
        .emit_prim(
            arm_div,
            PrimOp::Div,
            &[adp[0], adp[0]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("div");
    b.set_region_results(arm_div, &[q]).expect("div res");

    // Arm 4: proved nonzero Div via constant/DomainSummary -> admitted!
    let (arm_div_ok, adokp) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("arm_div_ok");
    let mut nz_fact = EdgeFact::typed(ZirType::Int);
    nz_fact.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(1i64.into(), 10i64.into())),
        ..DomainSummary::default()
    });
    let (_, c7) = b
        .emit_const(arm_div_ok, ConstVal::Int(7i64.into()), nz_fact, sp)
        .expect("7");
    let (_, qok) = b
        .emit_prim(
            arm_div_ok,
            PrimOp::Div,
            &[adokp[0], c7],
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("div ok");
    b.set_region_results(arm_div_ok, &[qok]).expect("ok res");

    let (gamma_nid, gout) = b
        .emit_gamma(
            body,
            pvals[0],
            &[pvals[1]],
            &[arm0, arm1],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )
        .expect("gamma");
    b.set_region_results(body, &gout).expect("body res");
    let m = b.finish();

    let mut cfg = ForkPlanConfig::default();
    let quanta = estimate_module_region_quanta(&m, &cfg.work_overrides);
    assert!(quanta[arm0.0 as usize].work_lb_us >= 50);
    assert!(quanta[arm1.0 as usize].work_ub_us < MIN_TAU_FORK_US);

    let arm_qs = [quanta[arm0.0 as usize], quanta[arm1.0 as usize]];
    let slow_cond = WorkQuantum::constant(45, 60, 0);
    let dec = admit_speculative_select(
        &m,
        gamma_nid,
        slow_cond,
        &[arm0, arm1],
        &arm_qs,
        &cfg,
        false,
    )
    .expect("admit asymmetric");
    assert_eq!(dec.spec_arm_mask, 0b01);
    assert_eq!(dec.excluded_arms, vec![(1, SpecArmReject::BelowArmQuantum)]);

    // 2. `--no-speculate`, `@cryptosafe`, `@hint`, cheap cond, serial target all reject cleanly.
    cfg.no_speculate = true;
    assert_eq!(
        admit_speculative_select(
            &m,
            gamma_nid,
            slow_cond,
            &[arm0, arm1],
            &arm_qs,
            &cfg,
            false
        ),
        Err(SpecAdmitReject::DisabledOrUnsupported)
    );
    cfg.no_speculate = false;

    assert_eq!(
        admit_speculative_select(&m, gamma_nid, slow_cond, &[arm0, arm1], &arm_qs, &cfg, true),
        Err(SpecAdmitReject::ForbiddenUnderCryptosafe)
    );

    cfg.hint_inline_nodes.insert(gamma_nid);
    assert_eq!(
        admit_speculative_select(
            &m,
            gamma_nid,
            slow_cond,
            &[arm0, arm1],
            &arm_qs,
            &cfg,
            false
        ),
        Err(SpecAdmitReject::DisabledOrUnsupported)
    );
    cfg.hint_inline_nodes.clear();

    let fast_cond = WorkQuantum::constant(2, 5, 0);
    assert_eq!(
        admit_speculative_select(
            &m,
            gamma_nid,
            fast_cond,
            &[arm0, arm1],
            &arm_qs,
            &cfg,
            false
        ),
        Err(SpecAdmitReject::ConditionBelowQuantum)
    );

    let cfg_serial = ForkPlanConfig {
        target: ForkPlanTarget::serial_only(),
        ..ForkPlanConfig::default()
    };
    assert_eq!(
        admit_speculative_select(
            &m,
            gamma_nid,
            slow_cond,
            &[arm0, arm1],
            &arm_qs,
            &cfg_serial,
            false
        ),
        Err(SpecAdmitReject::DisabledOrUnsupported)
    );

    // 3. Effectful push and unproved div arms rejected; proved nonzero div arm accepted.
    cfg.work_overrides
        .insert(arm_push, WorkQuantum::constant(50, 60, 0));
    cfg.work_overrides
        .insert(arm_div, WorkQuantum::constant(50, 60, 0));
    cfg.work_overrides
        .insert(arm_div_ok, WorkQuantum::constant(50, 60, 0));
    let quanta2 = estimate_module_region_quanta(&m, &cfg.work_overrides);
    let bad_qs = [quanta2[arm_push.0 as usize], quanta2[arm_div.0 as usize]];
    assert_eq!(
        admit_speculative_select(
            &m,
            gamma_nid,
            slow_cond,
            &[arm_push, arm_div],
            &bad_qs,
            &cfg,
            false
        ),
        Err(SpecAdmitReject::NoEligibleArm)
    );
    let ok_div_qs = [quanta2[arm_div_ok.0 as usize], quanta2[arm1.0 as usize]];
    let d_ok_div = admit_speculative_select(
        &m,
        gamma_nid,
        slow_cond,
        &[arm_div_ok, arm1],
        &ok_div_qs,
        &cfg,
        false,
    )
    .expect("admit proved nonzero div");
    assert_eq!(d_ok_div.spec_arm_mask, 0b01);

    // 4. End-to-end `plan_module_par_forks` admits a clean valid Gamma module.
    let mut b2 = ModuleBuilder::new();
    let (fid2, body2, p2) = b2
        .begin_function(
            interner.intern("clean_gamma"),
            &[
                ParamSpec::typed(None, ZirType::Bool),
                ParamSpec::typed(None, ZirType::Int),
            ],
            true,
            sp,
        )
        .expect("fn2");
    b2.set_entry(fid2);
    let (g0, g0p) = b2
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("g0");
    let mut hf = EdgeFact::typed(ZirType::Int);
    hf.cost = CostHint::WorkSpan {
        work_lb: 50,
        work_ub: 80,
        depth_ub: 80,
        alloc_bytes_ub: 128,
        super_constant: false,
    };
    let (_, k1) = b2
        .emit_const(
            g0,
            ConstVal::Int(1i64.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("1");
    let (_, r0) = b2
        .emit_prim(g0, PrimOp::Add, &[g0p[0], k1], hf, sp)
        .expect("add");
    b2.set_region_results(g0, &[r0]).expect("r0");
    let (g1, _) = b2
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("g1");
    let (_, k0) = b2
        .emit_const(
            g1,
            ConstVal::Int(0i64.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("0");
    b2.set_region_results(g1, &[k0]).expect("r1");
    let (gnid2, gout2) = b2
        .emit_gamma(
            body2,
            p2[0],
            &[p2[1]],
            &[g0, g1],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )
        .expect("gamma2");
    b2.set_region_results(body2, &gout2).expect("body2");
    let m2 = b2.finish();
    let mut cfg2 = ForkPlanConfig::default();
    cfg2.cond_work_overrides.insert(gnid2, slow_cond);
    let rep = plan_module_par_forks(&m2, &cfg2).expect("plan_module_par_forks");
    assert_eq!(rep.decisions.len(), 1);
    assert_eq!(rep.decisions[0].join_mode, JoinMode::SpeculativeSelect);
    assert_eq!(rep.decisions[0].spec_arm_mask, 0b01);
    assert_eq!(rep.spec_select_admitted, 1);
}

#[test]
fn plan_module_par_forks_handles_par_bool_and_cost_hints() {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();

    let (fid, body, pvals) = b
        .begin_function(
            interner.intern("pb_plan"),
            &[ParamSpec::typed(None, ZirType::Int)],
            true,
            sp,
        )
        .expect("fn");
    b.set_entry(fid);
    let mut brs = Vec::new();
    for (idx, hint) in [
        CostHint::Constant(4),
        CostHint::Linear,
        CostHint::LinearLog,
        CostHint::Bounded {
            work: 40,
            alloc_bytes: 0,
        },
    ]
    .into_iter()
    .enumerate()
    {
        let (br, bp) = b
            .create_region(
                RegionKind::ParBoolBranch,
                &[ParamSpec::typed(None, ZirType::Int)],
            )
            .expect("br");
        let (_, k) = b
            .emit_const(
                br,
                ConstVal::Int((idx as i64).into()),
                EdgeFact::typed(ZirType::Int),
                sp,
            )
            .expect("k");
        let mut f = EdgeFact::typed(ZirType::Bool);
        f.cost = hint;
        let (_, cmp) = b.emit_prim(br, PrimOp::Gt, &[bp[0], k], f, sp).expect("gt");
        b.set_region_results(br, &[cmp]).expect("res");
        brs.push(br);
    }
    let (_, pb_out) = b
        .emit_par_bool(
            body,
            ParBoolOp::And,
            false,
            &pvals,
            &brs,
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("par_bool");
    b.set_region_results(body, &[pb_out]).expect("body res");
    let m = b.finish();

    let rep = plan_module_par_forks(&m, &ForkPlanConfig::default()).expect("plan pb");
    assert_eq!(rep.decisions.len(), 1);
    assert_eq!(rep.decisions[0].join_mode, JoinMode::CancelOnFalse);
    let filt = rep.decisions[0].par_bool_filter.as_ref().expect("filter");
    assert!(filt.inline_prefix.contains(&0));
    assert!(!filt.parallel_tail.is_empty());
}

#[test]
fn dag_coarsening_transitive_reduction_cap_and_heft_lpt_determinism() {
    assert!(coarsen_and_schedule_dag(&DagTaskGraph::default(), 30, 4, 256).is_err());
    let cyc = DagTaskGraph {
        tasks: vec![
            DagTaskNode {
                id: 0,
                quantum: WorkQuantum::constant(40, 40, 0),
                comm_cost_us: 2,
            },
            DagTaskNode {
                id: 1,
                quantum: WorkQuantum::constant(40, 40, 0),
                comm_cost_us: 2,
            },
        ],
        edges: vec![(0, 1), (1, 0)],
    };
    assert!(matches!(
        coarsen_and_schedule_dag(&cyc, 30, 4, 256),
        Err(ForkPlanError::InvalidDagInput(_))
    ));

    let mut g = DagTaskGraph::default();
    for i in 0..8 {
        g.tasks.push(DagTaskNode {
            id: i as u32,
            quantum: WorkQuantum::constant(15, 20, 0),
            comm_cost_us: 2,
        });
    }
    g.edges = vec![
        (0, 1),
        (1, 2),
        (2, 7),
        (3, 4),
        (4, 5),
        (5, 7),
        (0, 7),
        (6, 7),
    ];
    let sched = coarsen_and_schedule_dag(&g, 30, 4, 256).expect("coarsen");
    assert!(sched.chunks.len() < g.tasks.len());
    assert_eq!(sched.task_to_chunk.len(), g.tasks.len());
    validate_dag_acyclic_and_transitive_reduced(0, sched.chunks.len(), &sched.edges)
        .expect("output DAG must be strictly acyclic and transitive-reduced");
    let sched2 = coarsen_and_schedule_dag(&g, 30, 4, 256).expect("coarsen 2");
    assert_eq!(sched, sched2);
    for e in &sched.edges {
        assert!(
            sched.chunks[e.from_chunk as usize].heft_rank
                >= sched.chunks[e.to_chunk as usize].heft_rank
        );
    }

    let mut big = DagTaskGraph::default();
    for i in 0..600 {
        big.tasks.push(DagTaskNode {
            id: i as u32,
            quantum: WorkQuantum::constant(40, 45, 0),
            comm_cost_us: 1,
        });
    }
    for i in 0..300 {
        big.edges.push((i, i + 300));
    }
    let big_sched = coarsen_and_schedule_dag(&big, 30, 4, 256).expect("big coarsen");
    assert!(big_sched.chunks.len() <= 256);
    assert_eq!(big_sched.fork_mode, ForkMode::Always);
    validate_dag_acyclic_and_transitive_reduced(0, big_sched.chunks.len(), &big_sched.edges)
        .expect("capped DAG must remain acyclic & transitive-reduced");
}
