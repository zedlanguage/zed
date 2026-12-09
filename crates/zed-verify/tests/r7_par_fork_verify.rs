//! Independent static verification tests (`zed-verify::par_fork_verify`) for
//! `NodeKind::ParFork` and `NodeKind::DagSchedule` (`R7-02b/par-fork-plan`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::Span;
use zed_verify::{ParForkVerifyError, verify_par_fork_module};
use zed_zir::{
    ConstVal, DagChunkEdge, DagChunkMeta, DagInputSource, DagScheduleEmitSpec, DdgEdgeRank,
    EdgeFact, ForkMode, JoinMode, ModuleBuilder, NodeKind, ParForkEmitSpec, ParamSpec, PortOp,
    PrimOp, RegionKind, ShareRoots, ValueDdgRank, ValueId, VersionRank, WorkQuantum, ZirError,
    ZirModule, ZirType,
};

fn build_spec_select_with_arm_op(
    op_kind: &str,
    nonzero_divisor_proved: bool,
    fork_mode: ForkMode,
    cryptosafe: bool,
) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let sp = Span::synthetic();
    let fname = interner.intern("spec_fn");
    let port_sym = interner.intern("out_port");

    let mut params = vec![
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, arr_ty.clone()),
    ];
    if matches!(fork_mode, ForkMode::Guarded) {
        params.push(ParamSpec::typed(None, ZirType::Bool));
    }
    let (fid, body, pvals) = b.begin_function(fname, &params, true, sp)?;
    b.set_entry(fid);
    let x = pvals[0];
    let arr = pvals[1];
    let guard = if matches!(fork_mode, ForkMode::Guarded) {
        Some(pvals[2])
    } else {
        None
    };

    let br_params = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, arr_ty),
    ];

    // Cond branch: x > 0
    let (cond_br, cp) = b.create_region(RegionKind::ParForkBranch, &br_params)?;
    let (_, z) = b.emit_const(
        cond_br,
        ConstVal::Int(0i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, cond) = b.emit_prim(
        cond_br,
        PrimOp::Gt,
        &[cp[0], z],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(cond_br, &[cond])?;

    // Arm 0 (speculative): configured by `op_kind`
    let (arm0, a0p) = b.create_region(RegionKind::ParForkBranch, &br_params)?;
    let a0_res: ValueId = match op_kind {
        "div" => {
            let (_, d) = b.emit_const(
                arm0,
                ConstVal::Int(7i64.into()),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?;
            let div_denom = if nonzero_divisor_proved { d } else { a0p[0] };
            b.emit_prim(
                arm0,
                PrimOp::Div,
                &[a0p[0], div_denom],
                EdgeFact::typed(ZirType::Int),
                sp,
            )?
            .1
        }
        "array_get" => {
            let (_, idx) = b.emit_const(
                arm0,
                ConstVal::Int(0i64.into()),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?;
            b.emit_prim(
                arm0,
                PrimOp::ArrayGet,
                &[a0p[1], idx],
                EdgeFact::typed(ZirType::Int),
                sp,
            )?
            .1
        }
        "port_push" => {
            let _ = b.emit_node(
                arm0,
                NodeKind::PortCall {
                    port: port_sym,
                    op: PortOp::Push,
                },
                &[a0p[0]],
                &[EdgeFact::typed(ZirType::Int)],
                sp,
            )?;
            a0p[0]
        }
        "theta" => {
            let (tb, tp) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::typed(None, ZirType::Int)],
            )?;
            let (_, f_val) = b.emit_const(
                tb,
                ConstVal::Bool(false),
                EdgeFact::typed(ZirType::Bool),
                sp,
            )?;
            b.set_region_results(tb, &[f_val, tp[0]])?;
            let (_, tout) =
                b.emit_theta(arm0, tb, &[a0p[0]], &[EdgeFact::typed(ZirType::Int)], sp)?;
            tout[0]
        }
        _ => {
            let (_, one) = b.emit_const(
                arm0,
                ConstVal::Int(1i64.into()),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?;
            b.emit_prim(
                arm0,
                PrimOp::Add,
                &[a0p[0], one],
                EdgeFact::typed(ZirType::Int),
                sp,
            )?
            .1
        }
    };
    b.set_region_results(arm0, &[a0_res])?;

    // Arm 1 (safe)
    let (arm1, a1p) = b.create_region(RegionKind::ParForkBranch, &br_params)?;
    let (_, two) = b.emit_const(
        arm1,
        ConstVal::Int(2i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, a1_res) = b.emit_prim(
        arm1,
        PrimOp::Add,
        &[a1p[0], two],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(arm1, &[a1_res])?;

    let spec = ParForkEmitSpec {
        join_mode: JoinMode::SpeculativeSelect,
        fork_mode,
        spec_arm_mask: 0b01,
        guard,
        forwarded_inputs: &[x, arr],
        branches: &[cond_br, arm0, arm1],
        branch_quanta: vec![
            WorkQuantum::constant(40, 60, 0),
            WorkQuantum::constant(40, 60, 0),
            WorkQuantum::constant(10, 15, 0),
        ],
        out_facts: &[EdgeFact::typed(ZirType::Int)],
        spec_mem_headroom_pct: 25,
        cryptosafe,
    };
    let (_, outs) = b.emit_par_fork(body, spec, sp)?;
    b.set_region_results(body, &outs)?;
    Ok(b.finish())
}

fn build_dag_for_verify(
    heft_c0: u64,
    heft_c1: u64,
    rank_c0: u32,
    rank_c1: u32,
) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, body, pvals) = b.begin_function(
        interner.intern("dag_v"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    b.set_entry(fid);

    let (c0, c0p) = b.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, k1) = b.emit_const(
        c0,
        ConstVal::Int(1i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, r0) = b.emit_prim(
        c0,
        PrimOp::Add,
        &[c0p[0], k1],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(c0, &[r0])?;

    let (c1, c1p) = b.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, k2) = b.emit_const(
        c1,
        ConstVal::Int(2i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, r1) = b.emit_prim(
        c1,
        PrimOp::Mul,
        &[c1p[0], k2],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(c1, &[r1])?;

    let spec = DagScheduleEmitSpec {
        fork_mode: ForkMode::Always,
        guard: None,
        outer_inputs: &[pvals[0]],
        chunks: vec![
            DagChunkMeta {
                region: c0,
                quantum: WorkQuantum::constant(40, 50, 0),
                heft_rank: heft_c0,
                lpt_rank: 50,
                heft_lane: 0,
                input_sources: vec![DagInputSource::OuterInput(0)],
                result_count: 1,
            },
            DagChunkMeta {
                region: c1,
                quantum: WorkQuantum::constant(40, 50, 0),
                heft_rank: heft_c1,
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
    };
    let (_, outs) = b.emit_dag_schedule(body, spec, sp)?;
    b.set_region_results(body, &outs)?;
    let mut m = b.finish();
    let c1p_step = if rank_c1 > rank_c0 {
        u64::from(rank_c0) + 1
    } else {
        u64::from(rank_c1)
    };
    let r1_step = if rank_c1 > rank_c0 {
        c1p_step + 1
    } else {
        u64::from(rank_c1)
    };
    for (val, step) in [
        (c0p[0], 0u64),
        (k1, 0),
        (r0, u64::from(rank_c0)),
        (c1p[0], c1p_step),
        (k2, 0),
        (r1, r1_step),
    ] {
        m.ddg_ranks.push(ValueDdgRank {
            value: val,
            source: None,
            edge_rank: DdgEdgeRank::Tier1Static,
            version_rank: VersionRank::new(0, step),
        });
    }
    Ok(m)
}

#[test]
fn verify_par_fork_accepts_sound_speculative_and_dag_modules() {
    for fm in [ForkMode::Always, ForkMode::Guarded, ForkMode::Inline] {
        let m = build_spec_select_with_arm_op("add", false, fm, false).expect("m");
        let rep = verify_par_fork_module(&m, &ShareRoots::default()).expect("valid spec");
        assert_eq!(rep.par_fork_count, 1);
        assert_eq!(rep.speculative_select_count, 1);
        if matches!(fm, ForkMode::Inline) {
            assert_eq!(rep.inline_fork_count, 1);
            assert_eq!(rep.parallel_fork_count, 0);
        } else {
            assert_eq!(rep.parallel_fork_count, 1);
        }
    }

    let m_div_ok = build_spec_select_with_arm_op("div", true, ForkMode::Always, false).expect("ok");
    verify_par_fork_module(&m_div_ok, &ShareRoots::default()).expect("proved nonzero div");

    let m_dag = build_dag_for_verify(100, 50, 1, 2).expect("dag");
    let rep_dag = verify_par_fork_module(&m_dag, &ShareRoots::default()).expect("valid dag");
    assert_eq!(rep_dag.dag_schedule_count, 1);
    assert_eq!(rep_dag.dag_chunks_verified, 2);
    assert_eq!(rep_dag.dag_edges_verified, 1);
}

#[test]
fn verify_par_fork_rejects_every_unsound_speculative_plan_and_dag_invariant() {
    let m_div = build_spec_select_with_arm_op("div", false, ForkMode::Always, false).expect("div");
    assert!(matches!(
        verify_par_fork_module(&m_div, &ShareRoots::default()),
        Err(ParForkVerifyError::SpeculativeArmViolation { .. })
    ));

    let m_arr =
        build_spec_select_with_arm_op("array_get", false, ForkMode::Always, false).expect("arr");
    assert!(matches!(
        verify_par_fork_module(&m_arr, &ShareRoots::default()),
        Err(ParForkVerifyError::SpeculativeArmViolation { .. })
    ));

    let m_push =
        build_spec_select_with_arm_op("port_push", false, ForkMode::Always, false).expect("push");
    assert!(verify_par_fork_module(&m_push, &ShareRoots::default()).is_err());

    let m_theta =
        build_spec_select_with_arm_op("theta", false, ForkMode::Always, false).expect("theta");
    assert!(matches!(
        verify_par_fork_module(&m_theta, &ShareRoots::default()),
        Err(ParForkVerifyError::SpeculativeArmViolation { .. })
    ));

    let mut m_no_plan =
        build_spec_select_with_arm_op("add", false, ForkMode::Always, false).expect("np");
    m_no_plan.par_fork_plans.clear();
    assert!(matches!(
        verify_par_fork_module(&m_no_plan, &ShareRoots::default()),
        Err(ParForkVerifyError::PlanLinkage { .. })
    ));

    let mut m_dup =
        build_spec_select_with_arm_op("add", false, ForkMode::Always, false).expect("dup");
    let clone_plan = m_dup.par_fork_plans[0].clone();
    m_dup.par_fork_plans.push(clone_plan);
    assert!(verify_par_fork_module(&m_dup, &ShareRoots::default()).is_err());

    let m_bad_heft = build_dag_for_verify(20, 90, 1, 2).expect("heft");
    assert!(matches!(
        verify_par_fork_module(&m_bad_heft, &ShareRoots::default()),
        Err(ParForkVerifyError::DagOrderViolation { .. })
    ));

    let m_bad_vr = build_dag_for_verify(100, 50, 5, 2).expect("vr");
    assert!(matches!(
        verify_par_fork_module(&m_bad_vr, &ShareRoots::default()),
        Err(ParForkVerifyError::DagOrderViolation { .. })
    ));

    // Unranked producer with ranked consumer input -> DagOrderViolation.
    let mut m_unranked = build_dag_for_verify(100, 50, 1, 2).expect("unr");
    let c0_res = m_unranked
        .regions
        .get(m_unranked.dag_schedules[0].chunks[0].region)
        .expect("c0")
        .results[0];
    m_unranked.ddg_ranks.retain(|r| r.value != c0_res);
    assert!(matches!(
        verify_par_fork_module(&m_unranked, &ShareRoots::default()),
        Err(ParForkVerifyError::DagOrderViolation { .. })
    ));

    // schedule_idx out of bounds -> DagOrderViolation.
    let mut m_oob_sched = build_dag_for_verify(100, 50, 1, 2).expect("oob");
    let dnid = m_oob_sched.dag_schedules[0].node;
    if let Some(n) = m_oob_sched.nodes.get_mut(dnid)
        && let NodeKind::DagSchedule { schedule_idx, .. } = &mut n.kind
    {
        *schedule_idx = 77;
    }
    assert!(matches!(
        verify_par_fork_module(&m_oob_sched, &ShareRoots::default()),
        Err(ParForkVerifyError::DagOrderViolation { .. })
    ));

    // @cryptosafe violations: SpeculativeSelect, Guarded, and parallel CancelOnFalse.
    let m_cs_spec =
        build_spec_select_with_arm_op("add", false, ForkMode::Always, true).expect("cs");
    assert!(matches!(
        verify_par_fork_module(&m_cs_spec, &ShareRoots::default()),
        Err(ParForkVerifyError::CryptosafeViolation { .. })
    ));

    let mut m_cs_guard =
        build_spec_select_with_arm_op("add", false, ForkMode::Guarded, true).expect("csg");
    let gnid = m_cs_guard.par_fork_plans[0].node;
    if let Some(n) = m_cs_guard.nodes.get_mut(gnid)
        && let NodeKind::ParFork { join_mode, .. } = &mut n.kind
    {
        *join_mode = JoinMode::All;
    }
    assert!(matches!(
        verify_par_fork_module(&m_cs_guard, &ShareRoots::default()),
        Err(ParForkVerifyError::CryptosafeViolation { .. })
    ));

    let mut m_cs_cancel =
        build_spec_select_with_arm_op("add", false, ForkMode::Always, true).expect("csc");
    let cnid = m_cs_cancel.par_fork_plans[0].node;
    if let Some(n) = m_cs_cancel.nodes.get_mut(cnid)
        && let NodeKind::ParFork { join_mode, .. } = &mut n.kind
    {
        *join_mode = JoinMode::CancelOnFalse;
    }
    assert!(matches!(
        verify_par_fork_module(&m_cs_cancel, &ShareRoots::default()),
        Err(ParForkVerifyError::CryptosafeViolation { .. })
    ));

    for with_default in [false, true] {
        let nested = build_spec_with_nested_regions(with_default).expect("nested");
        verify_par_fork_module(&nested, &ShareRoots::default()).expect("pure nested arms");
    }
}

fn build_spec_with_nested_regions(with_default: bool) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let fname = interner.intern("nested_spec");
    let err_atom = interner.intern("my_err");
    let (fid, body, pvals) = b.begin_function(
        fname,
        &[
            ParamSpec::typed(None, ZirType::Bool),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let br_params = [
        ParamSpec::typed(None, ZirType::Bool),
        ParamSpec::typed(None, ZirType::Int),
    ];

    let (cond_br, cp) = b.create_region(RegionKind::ParForkBranch, &br_params)?;
    b.set_region_results(cond_br, &[cp[0]])?;

    // Arm 0 contains nested Gamma, ElseHandle (with arm + default), and pure Lambda!
    let (arm0, a0p) = b.create_region(RegionKind::ParForkBranch, &br_params)?;
    let (gt, gtp) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b.set_region_results(gt, &[gtp[0]])?;
    let (gf, gfp) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b.set_region_results(gf, &[gfp[0]])?;
    let (_, g_out) = b.emit_gamma(
        arm0,
        a0p[0],
        &[a0p[1]],
        &[gt, gf],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;

    let (eb, ebp) = b.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b.set_region_results(eb, &[ebp[0]])?;
    let (eh, ehp) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Atom(Some(err_atom))),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    b.set_region_results(eh, &[ehp[1]])?;
    let default_arm = if with_default {
        let (ed, edp) = b.create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::typed(None, ZirType::Unknown),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )?;
        b.set_region_results(ed, &[edp[1]])?;
        Some(ed)
    } else {
        None
    };
    let (_, eh_out) = b.emit_else_handle(
        arm0,
        eb,
        &[zed_zir::ElseArm {
            atom: err_atom,
            handler: eh,
        }],
        default_arm,
        &[g_out[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;

    let (lb, lbp) = b.create_region(RegionKind::Lambda, &[ParamSpec::typed(None, ZirType::Int)])?;
    b.set_region_results(lb, &[lbp[0]])?;
    let (_, _lam) = b.emit_lambda(
        arm0,
        lb,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp,
    )?;
    b.set_region_results(arm0, &[eh_out[0]])?;

    let (arm1, a1p) = b.create_region(RegionKind::ParForkBranch, &br_params)?;
    b.set_region_results(arm1, &[a1p[1]])?;

    let (_, outs) = b.emit_par_fork(
        body,
        ParForkEmitSpec {
            join_mode: JoinMode::SpeculativeSelect,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0b01,
            guard: None,
            forwarded_inputs: &[pvals[0], pvals[1]],
            branches: &[cond_br, arm0, arm1],
            branch_quanta: vec![WorkQuantum::constant(40, 60, 0); 3],
            out_facts: &[EdgeFact::typed(ZirType::Int)],
            spec_mem_headroom_pct: 25,
            cryptosafe: false,
        },
        sp,
    )?;
    b.set_region_results(body, &outs)?;
    Ok(b.finish())
}

#[test]
fn speculative_region_back_edge_is_rejected() -> Result<(), Box<dyn std::error::Error>> {
    let mut module = build_spec_select_with_arm_op("add", false, ForkMode::Always, false)?;
    let fork = module.par_fork_plans[0].node;
    let NodeKind::ParFork { branches, .. } = module.nodes.get(fork).ok_or("fork")?.kind else {
        return Err("fork".into());
    };
    let arm = module.par_fork_branches(branches).ok_or("branches")?[1];
    let inner = *module
        .regions
        .get(arm)
        .ok_or("arm")?
        .nodes
        .last()
        .ok_or("inner")?;
    module.nodes.get_mut(inner).ok_or("inner")?.kind = NodeKind::Lambda {
        body: arm,
        param_count: 0,
        result_count: 0,
    };
    assert!(
        matches!(verify_par_fork_module(&module, &ShareRoots::default()),
        Err(ParForkVerifyError::SpeculativeArmViolation { node, branch, reason: "region cycle in speculative arm", .. }) if node == fork && branch == arm)
    );
    Ok(())
}

#[test]
fn plan_and_rank_keys_must_belong_to_their_arenas() -> Result<(), ZirError> {
    let mut module = build_spec_select_with_arm_op("add", false, ForkMode::Always, false)?;
    let node = zed_zir::NodeId(u32::MAX);
    module.par_fork_plans[0].node = node;
    assert!(
        matches!(verify_par_fork_module(&module, &ShareRoots::default()),
        Err(ParForkVerifyError::PlanLinkage { node: id, reason: "ParForkPlan node out of range" }) if id == node)
    );
    let mut module = build_dag_for_verify(100, 50, 1, 2)?;
    let value = ValueId(u32::MAX);
    module.ddg_ranks[0].value = value;
    assert!(
        matches!(verify_par_fork_module(&module, &ShareRoots::default()),
        Err(ParForkVerifyError::InvalidZir(ZirError::ValueOutOfBounds { value: id, .. })) if id == value)
    );
    Ok(())
}
