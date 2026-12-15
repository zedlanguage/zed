//! Regression and coverage tests for `ZIR-B-02`: contifying local tail-called
//! lambdas in modules containing `NodeKind::ParBool`, `NodeKind::ParFork`,
//! `NodeKind::DagSchedule`, and attached specialized module plans.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, ContifyDecision, ContifySkipReason, DagChunkEdge, DagChunkMeta,
    DagInputSource, DagScheduleEmitSpec, DdgEdgeRank, DynamicPatchSpec, EdgeFact, ForkMode,
    FrameWindowPlan, JoinMode, ModuleBuilder, NodeKind, ParBoolOp, ParForkEmitSpec, ParamSpec,
    PatchDomainPrune, PatchOpKind, PatchPlan, PatchTargetKind, PrimOp, RegionKind, SplicePlan,
    StreamPlan, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan, ThetaStepCountSpec, ValueDdgRank,
    VersionRank, WorkQuantum, ZirType, analyze_contification, contify_module, plan_module_rc,
    validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn contify_preserves_par_bool_par_fork_dag_schedule_and_attached_plans() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let q = WorkQuantum::constant(20, 40, 0);

    let mut b = ModuleBuilder::new();
    let (f_upd, r_upd, p_upd) = b.begin_function(
        interner.intern("upd"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        syn,
    )?;
    let (_, upd_sum) = b.emit_prim(
        r_upd,
        PrimOp::Add,
        &[p_upd[0], p_upd[1]],
        int_f.clone(),
        syn,
    )?;
    b.set_region_results(r_upd, &[upd_sum])?;

    let (fid, r0, ps) = b.begin_function(
        interner.intern("par_and_tail_lam"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);

    // 1. `ParBool` (`&&&`) with two branches forwarding `ps[1]`.
    let (pb0, _) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, pb0_lp) = b.emit_load_param(pb0, 0, int_f.clone(), syn)?;
    let (_, zero) = b.emit_const(pb0, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, pb0_gt) = b.emit_prim(pb0, PrimOp::Gt, &[pb0_lp, zero], bool_f.clone(), syn)?;
    b.set_region_results(pb0, &[pb0_gt])?;
    let (pb1, _) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, pb1_t) = b.emit_const(pb1, ConstVal::Bool(true), bool_f.clone(), syn)?;
    b.set_region_results(pb1, &[pb1_t])?;
    let (_, pb_out) = b.emit_par_bool(
        r0,
        ParBoolOp::And,
        false,
        &[ps[1]],
        &[pb0, pb1],
        bool_f.clone(),
        syn,
    )?;

    // 2. Guarded `ParFork` (`JoinMode::All`) + unguarded `ParFork` (`ForkMode::Always`).
    let (pf0, _) = b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, pf0_lp) = b.emit_load_param(pf0, 0, int_f.clone(), syn)?;
    b.set_region_results(pf0, &[pf0_lp])?;
    let (pf1, _) = b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, c2) = b.emit_const(pf1, ConstVal::Int(Int::from(2)), int_f.clone(), syn)?;
    b.set_region_results(pf1, &[c2])?;
    let (_, pf_outs) = b.emit_par_fork(
        r0,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Guarded,
            spec_arm_mask: 0,
            guard: Some(pb_out),
            forwarded_inputs: &[ps[1]],
            branches: &[pf0, pf1],
            branch_quanta: vec![q, q],
            out_facts: &[int_f.clone(), int_f.clone()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        syn,
    )?;
    let (pf2, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, c3) = b.emit_const(pf2, ConstVal::Int(Int::from(3)), int_f.clone(), syn)?;
    b.set_region_results(pf2, &[c3])?;
    let (pf3, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, c4) = b.emit_const(pf3, ConstVal::Int(Int::from(4)), int_f.clone(), syn)?;
    b.set_region_results(pf3, &[c4])?;
    let (_, pf_always_outs) = b.emit_par_fork(
        r0,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &[pf2, pf3],
            branch_quanta: vec![q, q],
            out_facts: &[int_f.clone(), int_f.clone()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        syn,
    )?;

    // 3. Guarded `DagSchedule` with two chunks (`0 -> 1`).
    let (dc0, _) = b.create_region(RegionKind::DagChunk, &[ParamSpec::new(int_f.clone())])?;
    let (_, dc0_lp) = b.emit_load_param(dc0, 0, int_f.clone(), syn)?;
    b.set_region_results(dc0, &[dc0_lp])?;
    let (dc1, _) = b.create_region(RegionKind::DagChunk, &[ParamSpec::new(int_f.clone())])?;
    let (_, dc1_lp) = b.emit_load_param(dc1, 0, int_f.clone(), syn)?;
    let (_, c5) = b.emit_const(dc1, ConstVal::Int(Int::from(5)), int_f.clone(), syn)?;
    let (_, dc1_add) = b.emit_prim(dc1, PrimOp::Add, &[dc1_lp, c5], int_f.clone(), syn)?;
    b.set_region_results(dc1, &[dc1_add])?;
    let (_, dag_outs) = b.emit_dag_schedule(
        r0,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Guarded,
            guard: Some(ps[0]),
            outer_inputs: &[pf_outs[0]],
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
            out_facts: std::slice::from_ref(&int_f),
        },
        syn,
    )?;

    // 4. Local tail-called lambda consuming `dag_outs[0] + pf_outs[1] + pf_always_outs[0]`.
    let (_, pre0) = b.emit_prim(
        r0,
        PrimOp::Add,
        &[dag_outs[0], pf_outs[1]],
        int_f.clone(),
        syn,
    )?;
    let (_, pre_sum) = b.emit_prim(
        r0,
        PrimOp::Add,
        &[pre0, pf_always_outs[0]],
        int_f.clone(),
        syn,
    )?;
    let (lr, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, l_lp) = b.emit_load_param(lr, 0, int_f.clone(), syn)?;
    let (_, c7) = b.emit_const(lr, ConstVal::Int(Int::from(7)), int_f.clone(), syn)?;
    let (_, l_out) = b.emit_prim(lr, PrimOp::Add, &[l_lp, c7], int_f.clone(), syn)?;
    b.set_region_results(lr, &[l_out])?;
    let (_, lam_v) = b.emit_lambda(r0, lr, 1, 1, &[], fn_f, syn)?;
    let (_, tail_out) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[lam_v, pre_sum],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(r0, &tail_out)?;

    // 5. Attach `theta_plans`, `frame_plans`, `stream_plans`, `patch_plans`, and `splice_plans`.
    b.attach_theta_plan(ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![],
        vec![],
        vec![],
        vec![],
        ThetaStepCountSpec::ExactConst(2),
        None,
        ThetaKeyOnlySplit {
            enabled: false,
            key_only_slots: vec![],
            cryptosafe_padded_bound: None,
        },
        false,
        None,
        syn,
        &interner,
    ));
    b.attach_frame_plan(FrameWindowPlan::new(
        vec![],
        ThetaStepCountSpec::ExactConst(2),
        None,
        false,
        vec![],
        syn,
        &interner,
    )?);
    b.attach_stream_plan(StreamPlan {
        stages: vec![],
        outputs: vec![],
    });
    let dyn_spec = DynamicPatchSpec {
        delta_src: ps[1],
        update_lambda: Some(f_upd),
        base_version_edge: Some(pf_outs[0]),
        post_version_edge: Some(pre_sum),
        max_dynamic_edits: Some(4),
        may_contain_insert: true,
        may_contain_delete: false,
        may_contain_update: true,
        keys_statically_in_domain: false,
    };
    let dyn_prune = PatchDomainPrune {
        may_emit_exists: true,
        may_emit_missing: true,
        may_emit_oob: false,
    };
    b.attach_patch_plan(
        PatchPlan::new(
            PatchOpKind::Patch,
            PatchTargetKind::Map,
            ZirType::Int,
            ZirType::Int,
            None,
            dyn_prune,
            vec![],
            None,
            syn,
            &interner,
        )
        .with_dynamic_delta(dyn_spec, &interner),
    );
    b.attach_splice_plan(
        SplicePlan::new(
            PatchTargetKind::RankArray,
            ZirType::Int,
            ZirType::Int,
            Some(4),
            PatchDomainPrune {
                may_emit_exists: false,
                may_emit_missing: false,
                may_emit_oob: true,
            },
            vec![],
            None,
            syn,
            &interner,
        )
        .with_dynamic_delta(dyn_spec, &interner),
    );

    let module = b.finish();
    validate_module(&module)?;

    let (after, stats) = contify_module(&module)?;
    validate_module(&after)?;
    let rc = plan_module_rc(&after)?;
    verify_rc_balance(&after, &rc)?;

    assert_eq!(stats.lambdas_contified, 1);
    assert_eq!(after.par_fork_plans.len(), 2);
    assert_eq!(after.dag_schedules.len(), 1);
    assert_eq!(after.theta_plans.len(), 1);
    assert_eq!(after.frame_plans.len(), 1);
    assert_eq!(after.stream_plans.len(), 1);
    assert_eq!(after.patch_plans.len(), 1);
    assert!(after.patch_plans[0].dynamic_delta.is_some());
    assert_eq!(after.splice_plans.len(), 1);
    assert!(after.splice_plans[0].inner.dynamic_delta.is_some());
    assert!(
        after
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::ParBool { .. }))
    );

    // DDG-ranked modules still contify eligible local lambdas and validate cleanly.
    let mut ranked = module;
    ranked.ddg_ranks.push(ValueDdgRank {
        value: ps[1],
        source: None,
        edge_rank: DdgEdgeRank::Tier1Static,
        version_rank: VersionRank { epoch: 0, step: 0 },
    });
    let plan = analyze_contification(&ranked)?;
    assert_eq!(plan.contifiable_count(), 1);
    let (ranked_after, ranked_stats) = contify_module(&ranked)?;
    assert_eq!(ranked_stats.lambdas_contified, 1);
    validate_module(&ranked_after)?;
    Ok(())
}

#[test]
fn par_bool_branch_param_indirect_call_marks_argument_lambda_escaped() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let lam_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let ho_f = EdgeFact::typed(ZirType::Function {
        params: vec![lam_f.ty.clone()],
        results: vec![ZirType::Bool],
    });

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("par_escape_neg"),
        &[ParamSpec::new(ho_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        syn,
    )?;
    b.set_entry(fid);
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(lr, &lp)?;
    let (lam_nid, lam_v) = b.emit_lambda(r0, lr, 1, 1, &[], lam_f, syn)?;

    // `ParBoolBranch` calls forwarded `ps[0]` indirectly with `lam_v` as argument!
    let (pb0, _) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(ho_f.clone())])?;
    let (_, cb) = b.emit_load_param(pb0, 0, ho_f, syn)?;
    let (_, ok0) = b.emit_apply(
        pb0,
        ApplyTarget::Indirect,
        &[cb, lam_v],
        std::slice::from_ref(&bool_f),
        syn,
    )?;
    b.set_region_results(pb0, &ok0)?;
    let (pb1, _) = b.create_region(
        RegionKind::ParBoolBranch,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, t_v) = b.emit_const(pb1, ConstVal::Bool(true), bool_f.clone(), syn)?;
    b.set_region_results(pb1, &[t_v])?;
    let _ = b.emit_par_bool(
        r0,
        ParBoolOp::And,
        false,
        &[ps[0]],
        &[pb0, pb1],
        bool_f,
        syn,
    )?;

    let (_, res) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[lam_v, ps[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(r0, &res)?;
    let m = b.finish();
    let plan = analyze_contification(&m)?;
    assert_eq!(
        plan.decision(lam_nid),
        Some(ContifyDecision::Kept(ContifySkipReason::Escapes))
    );
    Ok(())
}
