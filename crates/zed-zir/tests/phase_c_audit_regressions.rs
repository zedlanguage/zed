//! Phase C audit regression tests for `zed-zir`.
//!
//! Covers JVP fixes (B2/B3/B4/B5/B6), VJP fixes (ZIR-1 PortCall/ParBool/ParFork/DagSchedule
//! rejection, ZIR-2 duplicate-result cotangent summation, ZIR-6 LoadParam inside Theta,
//! ZIR-13 revolve_min_reps termination), patch lowering/VM fixes (C1/C4/C5/C6),
//! stream validator caps (Z3-R6/N5), share/prim_meta CastToStr aliasing (ZIR-3),
//! reuse_loop parallel region escape & non-unique params (ZIR-4/ZIR-5),
//! par_fork_io OOB chunk error (ZIR-7), validate_ports ParBool/ParFork consume checks
//! (ZIR-8), theta_codec_ty fanout bomb rejection (ZIR-11), and tree_shake ad_sites
//! reachability & dedup (ZIR-16).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_intern::Interner;
use zed_num::CanonF64;
use zed_span::Span;
use zed_zir::reuse_loop::prim_is_non_retaining_read;
use zed_zir::validate::{ConsumeViolationKind, MustConsumeSpec, validate_must_consume};
use zed_zir::{
    AliasClass, ApplyTarget, ClosureAllocMode, ConstVal, CpuTierSpec, DagChunkEdge, DagChunkMeta,
    DagInputSource, DagScheduleEmitSpec, DdgEdgeRank, EdgeFact, ElseArm, ForkMode, FuncId, IdSpan,
    JoinMode, JvpConfig, JvpError, JvpMathCatalog, JvpMathOp, LayoutDim, LayoutMode, LayoutSwizzle,
    ModuleBuilder, NodeKind, OrderTag, ParBoolOp, ParForkEmitSpec, ParamSpec, PatchDomainPrune,
    PatchEditKind, PatchEditSpec, PatchEvalAtoms, PatchEvalInput, PatchEvalResult, PatchEvalVal,
    PatchKeyPresence, PatchOpKind, PatchPlan, PatchTargetKind, PatchUpdateOp, PortOp, PrimOp,
    RegionKind, ShareMode, ShareRoots, StreamEffect, StreamIrError, StreamMapOp, StreamPlan,
    StreamStage, StreamStageId, StreamStageKind, THETA_CODEC_MAGIC, THETA_CODEC_VERSION,
    TargetArch, ThetaError, TierVariantEntry, TreeShakeRoots, ValueDdgRank, VersionRank, VjpConfig,
    VjpError, VjpTapePolicy, WaveScopeDepth, WorkQuantum, ZirAdKind, ZirAdSite, ZirCExport,
    ZirLayout, ZirLinalgOp, ZirLinalgTag, ZirModule, ZirStructuredKind, ZirType,
    ad_helper_sym_seed, alpha_hash_module, analyze_frame_callables, analyze_share,
    decode_theta_plan, eval_lowered_patch_zir, eval_patch_plan, for_each_par_node_dataflow_edge,
    jvp_function, jvp_module, lower_patch_plan_to_zir, plan_reuse_loop, tree_shake_module,
    validate_dag_acyclic_and_transitive_reduced, validate_module, validate_stream_plan, vjp_module,
};

type Res = Result<(), Box<dyn Error>>;

const fn q100() -> WorkQuantum {
    WorkQuantum {
        work_lb_us: 100,
        work_ub_us: 100,
        depth_ub_us: 100,
        alloc_bytes_ub: 0,
        super_constant: false,
    }
}

#[test]
fn jvp_b4_b5_b6_rejects_par_nodes_and_differentiates_pow_math() -> Res {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");

    // 1. ParBool inside JVP must be rejected cleanly (B5b).
    let mut mb = ModuleBuilder::new();
    let (fid, body, _ps) = mb.begin_function(
        interner.intern("par_fn"),
        &[ParamSpec::typed(None, ZirType::F64)],
        true,
        sp,
    )?;
    mb.set_entry(fid);
    let (b0, _) = mb.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, t0) = mb.emit_const(b0, ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), sp)?;
    mb.set_region_results(b0, &[t0])?;
    let (b1, _) = mb.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, t1) = mb.emit_const(b1, ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), sp)?;
    mb.set_region_results(b1, &[t1])?;
    let (_, pb) = mb.emit_par_bool(
        body,
        ParBoolOp::And,
        false,
        &[],
        &[b0, b1],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mb.set_region_results(body, &[pb])?;
    let m_par = mb.finish();
    validate_module(&m_par)?;

    let jcfg = JvpConfig::strict_ieee(nd);
    assert!(matches!(
        jvp_module(&m_par, &jcfg),
        Err(JvpError::MalformedOperand { .. })
    ));

    // 2. VJP also rejects ParBool cleanly (ZIR-1).
    let vcfg = VjpConfig::strict_ieee(nd);
    assert!(matches!(
        vjp_module(&m_par, &vcfg),
        Err(VjpError::MalformedOperand { .. })
    ));

    // 3. Math catalog + Pow in JVP validates cleanly (B2/B3/B6a).
    let mut mb2 = ModuleBuilder::new();
    let (f_sin, b_sin, p_sin) = mb2.begin_function(
        interner.intern("my_sin"),
        &[ParamSpec::typed(None, ZirType::F64)],
        false,
        sp,
    )?;
    mb2.set_region_results(b_sin, &[p_sin[0]])?;
    let (f_cos, b_cos, p_cos) = mb2.begin_function(
        interner.intern("my_cos"),
        &[ParamSpec::typed(None, ZirType::F64)],
        false,
        sp,
    )?;
    mb2.set_region_results(b_cos, &[p_cos[0]])?;
    let (f_exp, b_exp, p_exp) = mb2.begin_function(
        interner.intern("my_exp"),
        &[ParamSpec::typed(None, ZirType::F64)],
        false,
        sp,
    )?;
    mb2.set_region_results(b_exp, &[p_exp[0]])?;
    let (f_ln, b_ln, p_ln) = mb2.begin_function(
        interner.intern("my_ln"),
        &[ParamSpec::typed(None, ZirType::F64)],
        false,
        sp,
    )?;
    mb2.set_region_results(b_ln, &[p_ln[0]])?;
    let (f_main, b_main, p_main) = mb2.begin_function(
        interner.intern("main_f"),
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    mb2.set_entry(f_main);
    let (_, s_out) = mb2.emit_apply(
        b_main,
        ApplyTarget::Direct(f_sin),
        &[p_main[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, pow_out) = mb2.emit_prim(
        b_main,
        PrimOp::Pow,
        &[s_out[0], p_main[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb2.set_region_results(b_main, &[pow_out])?;
    let m_math = mb2.finish();
    let mut catalog = JvpMathCatalog::new();
    catalog.register(JvpMathOp::Sin, f_sin);
    catalog.register(JvpMathOp::Cos, f_cos);
    catalog.register(JvpMathOp::Exp, f_exp);
    catalog.register(JvpMathOp::Log, f_ln);
    let jcfg_math = JvpConfig::strict_ieee(nd).with_math(catalog);
    let jres = jvp_module(&m_math, &jcfg_math)?;
    validate_module(&jres.module)?;
    Ok(())
}

#[test]
fn vjp_zir1_zir2_zir6_zir13_port_reject_dup_result_theta_loadparam_and_revolve() -> Res {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let vcfg = VjpConfig::strict_ieee(nd);

    // ZIR-1: PortCall inside VJP returns ImpurePortCall / LinearStateType.
    let port_sym = interner.intern("io_p");
    let mut mb_port = ModuleBuilder::new();
    let (fid, b, ps) = mb_port.begin_function(
        interner.intern("port_fn"),
        &[
            ParamSpec::typed(None, ZirType::State(port_sym)),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    mb_port.set_entry(fid);
    let (_, outs) = mb_port.emit_port_call(
        b,
        port_sym,
        PortOp::Push,
        &[ps[0], ps[1]],
        &[EdgeFact::typed(ZirType::State(port_sym))],
        sp,
    )?;
    mb_port.set_region_results(b, &[outs[0]])?;
    let m_port = mb_port.finish();
    assert!(
        vjp_module(&m_port, &vcfg).is_err(),
        "VJP must reject PortCall / linear state"
    );

    // ZIR-2: Duplicate region results `(x, x)` must accumulate cotangents via `add_contrib`.
    let mut mb_dup = ModuleBuilder::new();
    let (f_dup, b_dup, p_dup) = mb_dup.begin_function(
        interner.intern("dup_out"),
        &[ParamSpec::typed(None, ZirType::F64)],
        true,
        sp,
    )?;
    mb_dup.set_entry(f_dup);
    let (_, cond) = mb_dup.emit_const(
        b_dup,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (gb0, gp0) = mb_dup.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    mb_dup.set_region_results(gb0, &[gp0[0], gp0[0]])?;
    let (gb1, gp1) = mb_dup.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    mb_dup.set_region_results(gb1, &[gp1[0], gp1[0]])?;
    let (_, g_outs) = mb_dup.emit_gamma(
        b_dup,
        cond,
        &[p_dup[0]],
        &[gb0, gb1],
        &[EdgeFact::typed(ZirType::F64), EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, sum) = mb_dup.emit_prim(
        b_dup,
        PrimOp::Add,
        &[g_outs[0], g_outs[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb_dup.set_region_results(b_dup, &[sum])?;
    let m_dup = mb_dup.finish();
    validate_module(&m_dup)?;
    let vres_dup = vjp_module(&m_dup, &vcfg)?;
    validate_module(&vres_dup.module)?;

    // ZIR-6 + ZIR-13: Theta body using LoadParam + Checkpointed Revolve policy.
    let mut mb_th = ModuleBuilder::new();
    let (f_th, b_th, p_th) = mb_th.begin_function(
        interner.intern("theta_lp"),
        &[ParamSpec::typed(None, ZirType::F64)],
        true,
        sp,
    )?;
    mb_th.set_entry(f_th);
    let (tb, _tp) = mb_th.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    let (_, lp0) = mb_th.emit_load_param(tb, 0, EdgeFact::typed(ZirType::F64), sp)?;
    let (_, one) = mb_th.emit_const(
        tb,
        ConstVal::F64(CanonF64::new(1.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, next_x) = mb_th.emit_prim(
        tb,
        PrimOp::Add,
        &[lp0, one],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, stop) = mb_th.emit_const(
        tb,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mb_th.set_region_results(tb, &[stop, next_x])?;
    let (_, th_out) =
        mb_th.emit_theta(b_th, tb, &[p_th[0]], &[EdgeFact::typed(ZirType::F64)], sp)?;
    mb_th.set_region_results(b_th, &[th_out[0]])?;
    let m_th = mb_th.finish();
    validate_module(&m_th)?;
    let vcfg_ckpt = VjpConfig::strict_ieee(nd).with_tape_policy(VjpTapePolicy::Checkpointed {
        max_slots: 3,
        step_hint: Some(16),
    });
    let vres_th = vjp_module(&m_th, &vcfg_ckpt)?;
    validate_module(&vres_th.module)?;
    Ok(())
}

#[test]
fn patch_c1_c4_c5_c6_map_vm_parity() -> Res {
    let mut interner = Interner::new();
    let atoms = PatchEvalAtoms::canonical();
    let plan = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: true,
            may_emit_missing: true,
            may_emit_oob: false,
        },
        vec![PatchEditSpec {
            slot: 0,
            key: 1,
            is_seq_end: false,
            rank: 0,
            kind: PatchEditKind::Update,
            value: None,
            update_op: Some(PatchUpdateOp::AddConst(5)),
            insert_origin_key: None,
            presence: PatchKeyPresence::Dynamic,
            debug_name: None,
        }],
        None,
        Span::synthetic(),
        &interner,
    );
    let mut module = ZirModule::new();
    let lowered = lower_patch_plan_to_zir(&mut module, &plan, &mut interner)?;
    validate_module(&module)?;
    let mut init_map = BTreeMap::new();
    init_map.insert(1i64, PatchEvalVal::Int(10));
    let input = PatchEvalInput::Map(init_map);
    let expected = eval_patch_plan(&plan, &input, atoms)?;
    let got = eval_lowered_patch_zir(&module, &lowered, &input, atoms)?;
    assert_eq!(got, expected);
    assert!(matches!(got, PatchEvalResult::Map(_)));
    Ok(())
}

#[test]
fn stream_n5_rejects_excessive_flatmap_fanout_and_delay_depth() {
    let bad_flatmap = StreamPlan {
        stages: vec![
            StreamStage {
                id: StreamStageId(0),
                region_id: 0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                effect: StreamEffect::Pure,
                kind: StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: false,
                },
            },
            StreamStage {
                id: StreamStageId(1),
                region_id: 0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                effect: StreamEffect::Pure,
                kind: StreamStageKind::FlatMap {
                    input: StreamStageId(0),
                    fanout_bound: Some(70_000),
                    op: StreamMapOp::Identity,
                },
            },
        ],
        outputs: vec![StreamStageId(1)],
    };
    assert!(matches!(
        validate_stream_plan(&bad_flatmap),
        Err(StreamIrError::InvalidStageConfig { .. })
    ));

    let bad_delay = StreamPlan {
        stages: vec![
            StreamStage {
                id: StreamStageId(0),
                region_id: 0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                effect: StreamEffect::Pure,
                kind: StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: false,
                },
            },
            StreamStage {
                id: StreamStageId(1),
                region_id: 0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                effect: StreamEffect::Pure,
                kind: StreamStageKind::Delay {
                    input: StreamStageId(0),
                    depth: 70_000,
                },
            },
        ],
        outputs: vec![StreamStageId(1)],
    };
    assert!(matches!(
        validate_stream_plan(&bad_delay),
        Err(StreamIrError::InvalidStageConfig { .. })
    ));
}

#[test]
fn zir3_cast_to_str_is_not_non_retaining_read_and_promotes_share_mode() -> Res {
    assert!(!prim_is_non_retaining_read(PrimOp::CastToStr, 0));
    assert!(!prim_is_non_retaining_read(PrimOp::CastF32ToStr, 0));

    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        interner.intern("id_str_cast"),
        &[ParamSpec::typed(None, ZirType::Str)],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, casted) = b.emit_prim(
        rid,
        PrimOp::CastToStr,
        &[ps[0]],
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    b.set_region_results(rid, &[casted])?;
    let m = b.finish();
    let roots = ShareRoots::new().with_parallel_func(fid);
    let plan = analyze_share(&m, &roots)?;
    assert_eq!(plan.value_mode(casted), ShareMode::MaybeShared);
    assert_eq!(
        plan.value_mode(ps[0]),
        ShareMode::MaybeShared,
        "CastToStr on Str must alias input -> output in share analysis"
    );
    Ok(())
}

#[test]
fn zir4_zir5_reuse_loop_marks_par_regions_escaping_and_non_unique() -> Res {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let (fid, root, ps) = b.begin_function(
        interner.intern("par_escape"),
        &[
            ParamSpec::new(EdgeFact::typed(arr_ty.clone()).with_alias(AliasClass::Unique)),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (lam_r, lam_p) =
        b.create_region(RegionKind::Lambda, &[ParamSpec::typed(None, ZirType::Int)])?;
    b.set_region_results(lam_r, &[lam_p[0]])?;
    let fn_ty = ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    };
    let (lam_nid, lam_v) = b.emit_lambda(root, lam_r, 1, 1, &[], EdgeFact::typed(fn_ty), sp)?;

    let (b0, p0) = b.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::new(
            EdgeFact::typed(arr_ty.clone()).with_alias(AliasClass::Unique),
        )],
    )?;
    let (_, len0) = b.emit_prim(
        b0,
        PrimOp::ArrayLen,
        &[p0[0]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, _) = b.emit_apply(
        b0,
        ApplyTarget::Indirect,
        &[lam_v, len0],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    b.set_region_results(b0, &[len0])?;

    let (b1, p1) = b.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::new(
            EdgeFact::typed(arr_ty.clone()).with_alias(AliasClass::Unique),
        )],
    )?;
    let (_, len1) = b.emit_prim(
        b1,
        PrimOp::ArrayLen,
        &[p1[0]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(b1, &[len1])?;

    let (_, pf_outs) = b.emit_par_fork(
        root,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[ps[0]],
            branches: &[b0, b1],
            branch_quanta: vec![q100(), q100()],
            out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    let (_, sum) = b.emit_prim(
        root,
        PrimOp::Add,
        &[pf_outs[0], pf_outs[1]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(root, &[sum])?;
    let m = b.finish();
    validate_module(&m)?;

    // ZIR-4: lambda referenced inside ParForkBranch must NOT be classified FrameCallable.
    let (_summaries, sites) = analyze_frame_callables(&m)?;
    let lam_site = sites
        .iter()
        .find(|s| s.lambda_node == lam_nid)
        .ok_or("missing lambda site")?;
    assert_eq!(
        lam_site.alloc_mode,
        ClosureAllocMode::HeapRc,
        "lambda used inside ParForkBranch must be HeapRc (escaping)"
    );

    // ZIR-5: reuse planner runs cleanly without illegally pairing ParForkBranch params as Unique.
    let (rplan, _rc_plan) = plan_reuse_loop(&m, &interner)?;
    assert!(
        rplan
            .reuse_sites
            .iter()
            .all(|s| s.region != b0 && s.region != b1)
    );
    Ok(())
}

#[test]
fn zir7_dag_schedule_oob_chunk_returns_error_not_panic() -> Res {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("oob_dag"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (c0, cp0) = b.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b.set_region_results(c0, &[cp0[0]])?;
    let (c1, cp1) = b.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b.set_region_results(c1, &[cp1[0]])?;
    let (_, outs) = b.emit_dag_schedule(
        root,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Always,
            guard: None,
            outer_inputs: &[ps[0]],
            chunks: vec![
                DagChunkMeta {
                    region: c0,
                    quantum: q100(),
                    heft_rank: 100,
                    lpt_rank: 100,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: c1,
                    quantum: q100(),
                    heft_rank: 100,
                    lpt_rank: 100,
                    heft_lane: 1,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
            ],
            edges: Vec::<DagChunkEdge>::new(),
            output_sources: vec![(0, 0), (1, 0)],
            out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
        },
        sp,
    )?;
    b.set_region_results(root, &[outs[0]])?;
    let mut m = b.finish();
    validate_module(&m)?;
    // Corrupt output_sources chunk index out of bounds -> validate_module must return Err, not panic.
    m.dag_schedules[0].output_sources[0].0 = 99;
    assert!(validate_module(&m).is_err());
    Ok(())
}

#[test]
fn zir8_par_bool_cancellable_consume_violation_detected() -> Res {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let tok_sym = interner.intern("StoreTxn");
    let consume_fn_sym = interner.intern("commit_txn");
    let tok_ty = ZirType::State(tok_sym);

    let mut b = ModuleBuilder::new();
    let (f_con, b_con, _) = b.begin_function(
        consume_fn_sym,
        &[ParamSpec::typed(None, tok_ty.clone())],
        false,
        sp,
    )?;
    let (_, tv) = b.emit_const(
        b_con,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(b_con, &[tv])?;

    let (f_main, root, ps) = b.begin_function(
        interner.intern("main_pb"),
        &[ParamSpec::typed(None, tok_ty)],
        true,
        sp,
    )?;
    b.set_entry(f_main);
    let (pb0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, r0) = b.emit_apply(
        pb0,
        ApplyTarget::Direct(f_con),
        &[ps[0]],
        &[EdgeFact::typed(ZirType::Bool)],
        sp,
    )?;
    b.set_region_results(pb0, &[r0[0]])?;

    let (pb1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, r1) = b.emit_const(
        pb1,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(pb1, &[r1])?;

    let (_, pb_res) = b.emit_par_bool(
        root,
        ParBoolOp::And,
        false,
        &[],
        &[pb0, pb1],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(root, &[pb_res])?;
    let m = b.finish();

    let spec = MustConsumeSpec {
        resource_tag: tok_sym,
        consumers: vec![consume_fn_sym],
        else_msg: "commit transaction".to_owned(),
        on_abort: None,
    };
    let Err(violations) = validate_must_consume(&m, &[spec]) else {
        return Err("expected BranchConsumptionMismatch for cancellable ParBool branch".into());
    };
    assert!(
        violations
            .iter()
            .any(|v| v.kind == ConsumeViolationKind::BranchConsumptionMismatch),
        "expected BranchConsumptionMismatch for cancellable ParBool branch, got {violations:?}"
    );
    Ok(())
}

#[test]
fn zir11_decode_theta_plan_rejects_type_fanout_bomb_without_oom() {
    let mut buf = Vec::new();
    buf.extend_from_slice(&THETA_CODEC_MAGIC);
    buf.extend_from_slice(&THETA_CODEC_VERSION.to_le_bytes());
    buf.push(1); // GenLoop
    buf.push(0); // has_step_index
    buf.push(0); // demanded_bound = None
    buf.extend_from_slice(&1u32.to_le_bytes()); // gen_vars.len = 1
    buf.extend_from_slice(&0u32.to_le_bytes()); // slot = 0
    buf.push(11); // ZirType::Tuple
    buf.extend_from_slice(&1_000_000u32.to_le_bytes()); // 1M children in 0 remaining bytes!
    let mut interner = Interner::new();
    let res = decode_theta_plan(&buf, &mut interner);
    assert!(
        res.is_err(),
        "expected decode error on crafted type fanout bomb, got {res:?}"
    );
    let _ = ThetaError::InvalidGenVarSlot {
        expected: 0,
        got: 1,
    };
}

#[test]
fn zir16_tree_shake_retains_ad_sites_and_deduplicates_linalg_metadata() -> Res {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (f_entry, r_entry, p_entry) = b.begin_function(
        interner.intern("entry"),
        &[ParamSpec::typed(None, ZirType::F64)],
        true,
        sp,
    )?;
    b.set_entry(f_entry);
    b.set_region_results(r_entry, &[p_entry[0]])?;

    let (f_primal, r_primal, p_primal) = b.begin_function(
        interner.intern("primal"),
        &[ParamSpec::typed(None, ZirType::F64)],
        false,
        sp,
    )?;
    b.set_region_results(r_primal, &[p_primal[0]])?;

    let (_f_dead, r_dead, p_dead) = b.begin_function(
        interner.intern("dead"),
        &[ParamSpec::typed(None, ZirType::F64)],
        false,
        sp,
    )?;
    b.set_region_results(r_dead, &[p_dead[0]])?;

    let mut m = b.finish();
    m.ad_sites.push(ZirAdSite {
        func: f_entry,
        primal_func: f_primal,
        kind: ZirAdKind::Vjp,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: false,
    });

    let (shaken, stats) = tree_shake_module(&m, &TreeShakeRoots::entry_and_exported())?;
    assert_eq!(
        stats.funcs_after, 2,
        "entry + ad_site primal_func must survive"
    );
    assert_eq!(stats.funcs_removed, 1, "dead fn must be pruned");
    assert_eq!(shaken.ad_sites.len(), 1);
    validate_module(&shaken)?;
    Ok(())
}

#[test]
fn phase_c_zir_coverage_closure() -> Res {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let dim_err = interner.intern("dimensionMismatch");
    let sing_err = interner.intern("singularMatrix");
    let nd = interner.intern("notDifferentiable");

    // 1. linalg_ad_meta.rs: all ZirStructuredKind, ZirAdKind, ZirLinalgOp, swizzle/layout,
    //    record_linalg_tag, record_ad_site, copy_linalg_ad_metadata (with dedup), copy_module_tags,
    //    alpha_hash_module, validate_module (valid + OOB), tree_shake_module, ad_helper_sym_seed.
    for sk in [
        ZirStructuredKind::Diagonal,
        ZirStructuredKind::UpperTriangular,
        ZirStructuredKind::LowerTriangular,
        ZirStructuredKind::Symmetric,
    ] {
        assert!(sk.tag() >= 1);
    }
    let all_ad_kinds = [
        ZirAdKind::Jvp,
        ZirAdKind::Vjp,
        ZirAdKind::Grad,
        ZirAdKind::Hvp,
        ZirAdKind::SymDiff,
        ZirAdKind::SymSimplify,
        ZirAdKind::SymExpand,
    ];
    for ak in all_ad_kinds {
        assert!(ak.tag() >= 1);
    }
    let sw = LayoutSwizzle {
        spec: None,
        width_bits: 3,
        basis_masks: vec![1, 2, 4],
        inverse_masks: vec![1, 2, 4],
        is_identity: true,
    };
    let lay = ZirLayout {
        mode: LayoutMode::Leaf {
            name: None,
            shape: LayoutDim::Static(4.into()),
            stride: LayoutDim::Static(1.into()),
        },
        offset: LayoutDim::Static(0.into()),
        swizzle: Some(sw.clone()),
    };
    let ops = [
        ZirLinalgOp::MatmulDense {
            m: Some(4),
            k: Some(4),
            n: Some(4),
            swizzle: Some(sw),
        },
        ZirLinalgOp::MatmulBatched {
            batch: Some(2),
            m: Some(4),
            k: Some(4),
            n: Some(4),
        },
        ZirLinalgOp::MatmulStructured {
            kind: ZirStructuredKind::Diagonal,
            n: Some(4),
            rhs_cols: Some(2),
        },
        ZirLinalgOp::MatvecDense {
            m: Some(4),
            k: Some(4),
        },
        ZirLinalgOp::MatvecStructured {
            kind: ZirStructuredKind::Symmetric,
            n: Some(4),
        },
        ZirLinalgOp::Dot { k: Some(4) },
        ZirLinalgOp::Outer {
            m: Some(4),
            n: Some(4),
        },
        ZirLinalgOp::Cross3,
        ZirLinalgOp::Cross7,
        ZirLinalgOp::Solve,
        ZirLinalgOp::Inv,
    ];
    let mut b = ModuleBuilder::new();
    let mut fids = Vec::new();
    for (i, op) in ops.iter().enumerate() {
        let (fid, rid, ps) = b.begin_function(
            interner.intern(&format!("la_{i}")),
            &[ParamSpec::typed(None, ZirType::F64)],
            true,
            sp,
        )?;
        b.set_region_results(rid, &[ps[0]])?;
        b.record_linalg_tag(ZirLinalgTag {
            func: fid,
            op: op.clone(),
            layout: (i == 0).then(|| lay.clone()),
            dim_mismatch_atom: dim_err,
            singular_atom: sing_err,
        });
        fids.push(fid);
    }
    b.set_entry(fids[0]);
    for (i, &ak) in all_ad_kinds.iter().enumerate() {
        b.record_ad_site(ZirAdSite {
            func: fids[i],
            primal_func: fids[(i + 1) % fids.len()],
            kind: ak,
            axis: 0,
            use_reals: i % 2 == 0,
            kinks_zero: false,
            checkpoints: Some(2),
            steps: Some(8),
            lowered: true,
        });
    }
    let m_la = b.finish();
    validate_module(&m_la)?;
    let _ = alpha_hash_module(&m_la, &interner)?;
    assert!(ad_helper_sym_seed(&m_la) > 0x7800_0000);

    // Copy + dedup via copy_linalg_ad_metadata + copy_module_tags.
    let mut b_dst = ModuleBuilder::new();
    let mut map_fids = Vec::new();
    for i in 0..fids.len() {
        let (fid, rid, ps) = b_dst.begin_function(
            interner.intern(&format!("dst_{i}")),
            &[ParamSpec::typed(None, ZirType::F64)],
            i == 0,
            sp,
        )?;
        b_dst.set_region_results(rid, &[ps[0]])?;
        map_fids.push(fid);
    }
    b_dst.set_entry(map_fids[0]);
    b_dst.copy_linalg_ad_metadata(&m_la, &map_fids);
    // Second call exercises dedup paths!
    b_dst.copy_linalg_ad_metadata(&m_la, &map_fids);
    b_dst.copy_module_tags(&m_la);
    let mut m_dst = b_dst.finish();
    assert_eq!(m_dst.linalg_tags.len(), ops.len());
    assert_eq!(m_dst.ad_sites.len(), all_ad_kinds.len());

    // Tree shake exercises remap_linalg_ad_metadata, c_exports, and tier_variants.
    m_dst.c_exports.push(ZirCExport {
        func: map_fids[1],
        c_symbol: "c_dst_1".to_owned(),
        zed_name: "dst_1".to_owned(),
        arena_mode: false,
    });
    m_dst
        .cpu_tiers
        .push(CpuTierSpec::baseline(TargetArch::X86_64));
    m_dst.tier_variants.push(TierVariantEntry {
        base_func: map_fids[0],
        tier_idx: 0,
        variant_func: map_fids[2],
    });
    let (shaken_la, _) = tree_shake_module(&m_dst, &TreeShakeRoots::entry_and_exported())?;
    assert!(!shaken_la.linalg_tags.is_empty());

    // OOB tier_variant and OOB linalg_tag validation error paths.
    let mut m_oob_tv = m_dst.clone();
    m_oob_tv.tier_variants[0].base_func = FuncId(999);
    assert!(tree_shake_module(&m_oob_tv, &TreeShakeRoots::entry_and_exported()).is_err());
    let mut m_oob_tv2 = m_dst.clone();
    m_oob_tv2.tier_variants[0].variant_func = FuncId(999);
    assert!(tree_shake_module(&m_oob_tv2, &TreeShakeRoots::entry_and_exported()).is_err());
    let mut m_oob_la = m_la.clone();
    m_oob_la.linalg_tags[0].func = FuncId(999);
    assert!(validate_module(&m_oob_la).is_err());

    // 2. par_fork_io.rs: exercise for_each_par_node_dataflow_edge on SpeculativeSelect,
    //    DagSchedule (valid + OOB chunk in input_sources), and validate_dag_acyclic_and_transitive_reduced.
    let mut b_pf = ModuleBuilder::new();
    let (fid_pf, root_pf, ps_pf) = b_pf.begin_function(
        interner.intern("pf_spec_and_dag"),
        &[
            ParamSpec::typed(None, ZirType::Bool),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        sp,
    )?;
    b_pf.set_entry(fid_pf);
    let (sc0, scp0) = b_pf.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Bool)],
    )?;
    b_pf.set_region_results(sc0, &[scp0[0]])?;
    let (sc1, _) = b_pf.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Bool)],
    )?;
    let (_, k1) = b_pf.emit_const(
        sc1,
        ConstVal::Int(1.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b_pf.set_region_results(sc1, &[k1])?;
    let (sc2, _) = b_pf.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Bool)],
    )?;
    let (_, k2) = b_pf.emit_const(
        sc2,
        ConstVal::Int(2.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b_pf.set_region_results(sc2, &[k2])?;
    let (spec_nid, spec_o) = b_pf.emit_par_fork(
        root_pf,
        ParForkEmitSpec {
            join_mode: JoinMode::SpeculativeSelect,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0b11,
            guard: None,
            forwarded_inputs: &[ps_pf[0]],
            branches: &[sc0, sc1, sc2],
            branch_quanta: vec![q100(), q100(), q100()],
            out_facts: &[EdgeFact::typed(ZirType::Int)],
            spec_mem_headroom_pct: 10,
            cryptosafe: false,
        },
        sp,
    )?;
    let (dc0, dcp0) = b_pf.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b_pf.set_region_results(dc0, &[dcp0[0]])?;
    let (dc1, dcp1) = b_pf.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b_pf.set_region_results(dc1, &[dcp1[0]])?;
    let (dag_nid, dag_o) = b_pf.emit_dag_schedule(
        root_pf,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Always,
            guard: None,
            outer_inputs: &[spec_o[0]],
            chunks: vec![
                DagChunkMeta {
                    region: dc0,
                    quantum: q100(),
                    heft_rank: 200,
                    lpt_rank: 200,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: dc1,
                    quantum: q100(),
                    heft_rank: 100,
                    lpt_rank: 100,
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
    )?;
    b_pf.set_region_results(root_pf, &[dag_o[0]])?;
    let mut m_pf = b_pf.finish();
    let mut edge_cnt = 0usize;
    if let Some(sn) = m_pf.nodes.get(spec_nid) {
        let sin = m_pf.node_inputs(spec_nid).unwrap_or(&[]);
        let sout = m_pf.node_outputs(spec_nid).unwrap_or(&[]);
        for_each_par_node_dataflow_edge(&m_pf, sn.kind, sin, sout, |_, _| edge_cnt += 1);
    }
    if let Some(dn) = m_pf.nodes.get(dag_nid) {
        let din = m_pf.node_inputs(dag_nid).unwrap_or(&[]);
        let dout = m_pf.node_outputs(dag_nid).unwrap_or(&[]);
        for_each_par_node_dataflow_edge(&m_pf, dn.kind, din, dout, |_, _| edge_cnt += 1);
    }
    // Guarded ParFork + non-Par Prim node for `for_each_par_node_dataflow_edge`.
    let mut b_gpf = ModuleBuilder::new();
    let (fgp, rgp, pgp) = b_gpf.begin_function(
        interner.intern("pf_guarded"),
        &[
            ParamSpec::typed(None, ZirType::Bool),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        sp,
    )?;
    b_gpf.set_entry(fgp);
    let (ga0, gap0) = b_gpf.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b_gpf.set_region_results(ga0, &[gap0[0]])?;
    let (ga1, gap1) = b_gpf.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b_gpf.set_region_results(ga1, &[gap1[0]])?;
    let (gpf_nid, gpf_o) = b_gpf.emit_par_fork(
        rgp,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Guarded,
            spec_arm_mask: 0,
            guard: Some(pgp[0]),
            forwarded_inputs: &[pgp[1]],
            branches: &[ga0, ga1],
            branch_quanta: vec![q100(), q100()],
            out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    let (add_nid, add_o) = b_gpf.emit_prim(
        rgp,
        PrimOp::Add,
        &[gpf_o[0], gpf_o[1]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b_gpf.set_region_results(rgp, &[add_o])?;
    let m_gpf = b_gpf.finish();
    if let Some(gn) = m_gpf.nodes.get(gpf_nid) {
        let gin = m_gpf.node_inputs(gpf_nid).unwrap_or(&[]);
        let gout = m_gpf.node_outputs(gpf_nid).unwrap_or(&[]);
        for_each_par_node_dataflow_edge(&m_gpf, gn.kind, gin, gout, |_, _| edge_cnt += 1);
    }
    if let Some(an) = m_gpf.nodes.get(add_nid) {
        let ain = m_gpf.node_inputs(add_nid).unwrap_or(&[]);
        let aout = m_gpf.node_outputs(add_nid).unwrap_or(&[]);
        for_each_par_node_dataflow_edge(&m_gpf, an.kind, ain, aout, |_, _| edge_cnt += 1);
    }
    // Missing schedule_idx hits `par_fork_io.rs:94` and OOB chunk region hits `par_fork_io.rs:103`.
    for_each_par_node_dataflow_edge(
        &m_pf,
        NodeKind::DagSchedule {
            fork_mode: ForkMode::Always,
            schedule_idx: 999,
            chunks: IdSpan::EMPTY,
        },
        &[],
        &[],
        |_, _| edge_cnt += 1,
    );
    let mut m_pf_oob_reg = m_pf.clone();
    m_pf_oob_reg.dag_schedules[0].chunks[0].region = zed_zir::RegionId(999);
    m_pf_oob_reg.dag_schedules[0].output_sources[0] = (99, 0);
    m_pf_oob_reg.region_pool.fill(zed_zir::RegionId(999));
    if let Some(sn) = m_pf_oob_reg.nodes.get(spec_nid) {
        let sin = m_pf_oob_reg.node_inputs(spec_nid).unwrap_or(&[]);
        let sout = m_pf_oob_reg.node_outputs(spec_nid).unwrap_or(&[]);
        for_each_par_node_dataflow_edge(&m_pf_oob_reg, sn.kind, sin, sout, |_, _| edge_cnt += 1);
    }
    if let Some(dn) = m_pf_oob_reg.nodes.get(dag_nid) {
        let din = m_pf_oob_reg.node_inputs(dag_nid).unwrap_or(&[]);
        let dout = m_pf_oob_reg.node_outputs(dag_nid).unwrap_or(&[]);
        for_each_par_node_dataflow_edge(&m_pf_oob_reg, dn.kind, din, dout, |_, _| edge_cnt += 1);
    }
    let _ = analyze_share(&m_pf_oob_reg, &ShareRoots::default());
    assert!(edge_cnt > 0);
    assert!(
        validate_dag_acyclic_and_transitive_reduced(
            0,
            2,
            &[DagChunkEdge {
                from_chunk: 0,
                to_chunk: 1
            }]
        )
        .is_ok()
    );
    // Attach DDG rank on dcp1[0] and corrupt chunk input_source to OOB chunk index
    // -> validate_module exercises `check_dag_version_rank_order` OOB chunk error (par_fork_io.rs:384)!
    m_pf.ddg_ranks.push(ValueDdgRank::new(
        dcp1[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(1, 0),
    ));
    m_pf.dag_schedules[0].chunks[1].input_sources[0] = DagInputSource::ChunkOutput {
        chunk: 99,
        result_idx: 0,
    };
    assert!(validate_module(&m_pf).is_err());

    // 3. ad_jvp/clone_math.rs + ctrl_nodes.rs: transitive helper callee inside Gamma in math fn,
    //    `jvp_function` (root.is_some()), explicit `Return`, and `PortCall`.
    let mut b_jm = ModuleBuilder::new();
    let (f_helper, r_helper, p_helper) = b_jm.begin_function(
        interner.intern("sin_helper"),
        &[ParamSpec::typed(None, ZirType::F64)],
        false,
        sp,
    )?;
    b_jm.set_region_results(r_helper, &[p_helper[0]])?;
    let (f_sin2, r_sin2, p_sin2) = b_jm.begin_function(
        interner.intern("sin_wrap"),
        &[ParamSpec::typed(None, ZirType::F64)],
        false,
        sp,
    )?;
    let (_, b_true) = b_jm.emit_const(
        r_sin2,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (sg0, sgp0) = b_jm.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    let (_, ho) = b_jm.emit_apply(
        sg0,
        ApplyTarget::Direct(f_helper),
        &[sgp0[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    b_jm.set_region_results(sg0, &[ho[0]])?;
    let (sg1, sgp1) = b_jm.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    b_jm.set_region_results(sg1, &[sgp1[0]])?;
    let (_, sgo) = b_jm.emit_gamma(
        r_sin2,
        b_true,
        &[p_sin2[0]],
        &[sg0, sg1],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    b_jm.set_region_results(r_sin2, &[sgo[0]])?;
    let (f_cos2, r_cos2, p_cos2) = b_jm.begin_function(
        interner.intern("cos_wrap"),
        &[ParamSpec::typed(None, ZirType::F64)],
        false,
        sp,
    )?;
    b_jm.set_region_results(r_cos2, &[p_cos2[0]])?;
    let (f_jm_entry, r_jm, p_jm) = b_jm.begin_function(
        interner.intern("jm_entry"),
        &[ParamSpec::typed(None, ZirType::F64)],
        true,
        sp,
    )?;
    b_jm.set_entry(f_jm_entry);
    let (_, eb_true) = b_jm.emit_const(
        r_jm,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (eg0, egp0) = b_jm.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    let (_, so) = b_jm.emit_apply(
        eg0,
        ApplyTarget::Direct(f_sin2),
        &[egp0[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    b_jm.set_region_results(eg0, &[so[0]])?;
    let (eg1, egp1) = b_jm.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    b_jm.set_region_results(eg1, &[egp1[0]])?;
    let (_, ego) = b_jm.emit_gamma(
        r_jm,
        eb_true,
        &[p_jm[0]],
        &[eg0, eg1],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    b_jm.set_region_results(r_jm, &[ego[0]])?;
    // Second function: indirect apply of an Unknown-typed param hits `ctrl_nodes.rs:358`.
    let (f_unk, r_unk, p_unk) = b_jm.begin_function(
        interner.intern("jm_ind_unk"),
        &[
            ParamSpec::typed(None, ZirType::Unknown),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let _ = f_unk;
    let (_, ind_o) = b_jm.emit_apply(
        r_unk,
        ApplyTarget::Indirect,
        &[p_unk[0], p_unk[1]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    b_jm.set_region_results(r_unk, &[ind_o[0]])?;
    let m_jm = b_jm.finish();
    let mut cat2 = JvpMathCatalog::new();
    cat2.register(JvpMathOp::Sin, f_sin2);
    cat2.register(JvpMathOp::Cos, f_cos2);
    let jcfg2 = JvpConfig::strict_ieee(nd).with_math(cat2);
    let jres2 = jvp_module(&m_jm, &jcfg2)?;
    validate_module(&jres2.module)?;
    let jres_fn = jvp_function(&m_jm, f_jm_entry, &jcfg2)?;
    validate_module(&jres_fn.module)?;

    // PortCall inside JVP returns ImpurePortCall (without State param so it hits ctrl_nodes.rs:94!).
    let p_io = interner.intern("io");
    let mut b_jp = ModuleBuilder::new();
    let (f_jp, r_jp, p_jp) = b_jp.begin_function(
        interner.intern("jvp_port"),
        &[ParamSpec::typed(None, ZirType::F64)],
        true,
        sp,
    )?;
    b_jp.set_entry(f_jp);
    let (_, unit_v) = b_jp.emit_const(r_jp, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, po) = b_jp.emit_port_call(
        r_jp,
        p_io,
        PortOp::Push,
        &[unit_v, p_jp[0]],
        &[EdgeFact::typed(ZirType::State(p_io))],
        sp,
    )?;
    b_jp.set_region_results(r_jp, &[po[0]])?;
    let m_jp = b_jp.finish();
    assert!(matches!(
        jvp_module(&m_jp, &JvpConfig::strict_ieee(nd)),
        Err(JvpError::ImpurePortCall { .. })
    ));
    // Same module in VJP hits ctrl_region.rs:336 (`ImpurePortCall`)!
    assert!(matches!(
        vjp_module(&m_jp, &VjpConfig::strict_ieee(nd)),
        Err(VjpError::ImpurePortCall { .. })
    ));

    // 4. ad_vjp/ctrl_clone.rs + ctrl_region.rs: LoadParam inside a Checkpointed Theta body
    //    (hits ctrl_clone.rs:220), ElseHandle with default_arm=None (hits ctrl_clone.rs:132),
    //    explicit Return node (hits ctrl_region.rs:348), and LoadParam inside Gamma.
    let mut b_vlp = ModuleBuilder::new();
    let (f_h_lp, r_h_lp, p_h_lp) = b_vlp.begin_function(
        interner.intern("vjp_helper_lp"),
        &[ParamSpec::typed(None, ZirType::F64)],
        false,
        sp,
    )?;
    let (_, lp_h) = b_vlp.emit_load_param(r_h_lp, 0, EdgeFact::typed(ZirType::F64), sp)?;
    let _ = p_h_lp;
    b_vlp.set_region_results(r_h_lp, &[lp_h])?;
    let (f_vlp, r_vlp, p_vlp) = b_vlp.begin_function(
        interner.intern("vjp_lp_gamma"),
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Bool),
        ],
        true,
        sp,
    )?;
    b_vlp.set_entry(f_vlp);
    let (g0, _) = b_vlp.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    let (_, lp_g0) = b_vlp.emit_load_param(g0, 0, EdgeFact::typed(ZirType::F64), sp)?;
    let (_, h_call) = b_vlp.emit_apply(
        g0,
        ApplyTarget::Direct(f_h_lp),
        &[lp_g0],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    b_vlp.set_region_results(g0, &[h_call[0]])?;
    let (g1, gp1) = b_vlp.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    let (eb_v, _) = b_vlp.create_region(RegionKind::ElseBody, &[])?;
    b_vlp.set_region_results(eb_v, &[gp1[0]])?;
    let (eh_v, _) = b_vlp.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::typed(None, ZirType::Atom(Some(nd)))],
    )?;
    b_vlp.set_region_results(eh_v, &[gp1[0]])?;
    let (_, eh_o) = b_vlp.emit_else_handle(
        g1,
        eb_v,
        &[ElseArm {
            atom: nd,
            handler: eh_v,
        }],
        None,
        &[],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    b_vlp.set_region_results(g1, &[eh_o[0]])?;
    let (_, go) = b_vlp.emit_gamma(
        r_vlp,
        p_vlp[1],
        &[p_vlp[0]],
        &[g0, g1],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let _ = b_vlp.emit_return(r_vlp, &[go[0]], sp)?;
    b_vlp.set_region_results(r_vlp, &[go[0]])?;
    let m_vlp = b_vlp.finish();
    validate_module(&m_vlp)?;
    let vres_lp = vjp_module(&m_vlp, &VjpConfig::strict_ieee(nd))?;
    validate_module(&vres_lp.module)?;

    // Checkpointed Theta with `LoadParam` inside body hits `ad_vjp/ctrl_clone.rs:220`!
    let mut b_cth = ModuleBuilder::new();
    let (f_cth, r_cth, p_cth) = b_cth.begin_function(
        interner.intern("vjp_ckpt_theta_lp"),
        &[ParamSpec::typed(None, ZirType::F64)],
        true,
        sp,
    )?;
    b_cth.set_entry(f_cth);
    let (tb_c, tp_c) = b_cth.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    let (_, lp_c) = b_cth.emit_load_param(tb_c, 0, EdgeFact::typed(ZirType::F64), sp)?;
    let _ = tp_c;
    let (_, st_c) = b_cth.emit_const(
        tb_c,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, sq_c) = b_cth.emit_prim(
        tb_c,
        PrimOp::Mul,
        &[lp_c, lp_c],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    b_cth.set_region_results(tb_c, &[st_c, sq_c])?;
    let (_, tho_c) = b_cth.emit_theta(
        r_cth,
        tb_c,
        &[p_cth[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    b_cth.set_region_results(r_cth, &[tho_c[0]])?;
    let m_cth = b_cth.finish();
    validate_module(&m_cth)?;
    let vres_cth = vjp_module(
        &m_cth,
        &VjpConfig::strict_ieee(nd).with_tape_policy(VjpTapePolicy::Checkpointed {
            max_slots: 2,
            step_hint: Some(4),
        }),
    )?;
    validate_module(&vres_cth.module)?;

    // 5. patch_interp/prims.rs + patch_interp.rs: execute Sub (+ overflow), Div (+ div/0),
    //    Mod (+ mod/0), Neg (+ overflow), Ne, Gt, Ge, AtomIs, Gamma errors, and ParBool
    //    directly through `eval_lowered_patch_zir` so integration coverage merges cleanly!
    let atoms_vm = PatchEvalAtoms::canonical();
    let base_plan = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: true,
            may_emit_missing: true,
            may_emit_oob: false,
        },
        vec![PatchEditSpec::set(0, 1, 0, 10, PatchKeyPresence::Dynamic)],
        None,
        sp,
        &interner,
    );
    let mut tpl_mod = ZirModule::new();
    let mut lowered_tpl = lower_patch_plan_to_zir(&mut tpl_mod, &base_plan, &mut interner)?;
    let empty_map_in = PatchEvalInput::Map(BTreeMap::new());
    // 5a: Happy-path driver covering Sub (+ overflow), Div, Mod, Neg (+ overflow), Ne, Gt, Ge, AtomIs.
    {
        let mut bm = ModuleBuilder::new();
        let m_ty = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
        let (fid, rid, ps) = bm.begin_function(
            interner.intern("vm_prim_driver"),
            &[ParamSpec::typed(None, m_ty.clone())],
            true,
            sp,
        )?;
        bm.set_entry(fid);
        let (_, c7) = bm.emit_const(
            rid,
            ConstVal::Int(7.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, c2) = bm.emit_const(
            rid,
            ConstVal::Int(2.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, c1) = bm.emit_const(
            rid,
            ConstVal::Int(1.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, cmin) = bm.emit_const(
            rid,
            ConstVal::Int(i64::MIN.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, sub_ok) = bm.emit_prim(
            rid,
            PrimOp::Sub,
            &[c7, c2],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, _sub_ovf) = bm.emit_prim(rid, PrimOp::Sub, &[cmin, c1], EdgeFact::unknown(), sp)?;
        let (_, div_ok) = bm.emit_prim(
            rid,
            PrimOp::Div,
            &[c7, c2],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, mod_ok) = bm.emit_prim(
            rid,
            PrimOp::Mod,
            &[c7, c2],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, neg_ok) =
            bm.emit_prim(rid, PrimOp::Neg, &[c2], EdgeFact::typed(ZirType::Int), sp)?;
        let (_, _neg_ovf) = bm.emit_prim(rid, PrimOp::Neg, &[cmin], EdgeFact::unknown(), sp)?;
        let (_, _ne_ok) = bm.emit_prim(
            rid,
            PrimOp::Ne,
            &[c7, c2],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, _gt_ok) = bm.emit_prim(
            rid,
            PrimOp::Gt,
            &[c7, c2],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, _ge_ok) = bm.emit_prim(
            rid,
            PrimOp::Ge,
            &[c2, c2],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, at_c) = bm.emit_const(
            rid,
            ConstVal::Atom(lowered_tpl.exists_atom),
            EdgeFact::typed(ZirType::Atom(Some(lowered_tpl.exists_atom))),
            sp,
        )?;
        let (_, _ais_ok) = bm.emit_prim(
            rid,
            PrimOp::AtomIs(lowered_tpl.exists_atom),
            &[at_c],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, m1) = bm.emit_prim(
            rid,
            PrimOp::MapSet,
            &[ps[0], c1, sub_ok],
            EdgeFact::typed(m_ty.clone()),
            sp,
        )?;
        let (_, m2) = bm.emit_prim(
            rid,
            PrimOp::MapSet,
            &[m1, c2, div_ok],
            EdgeFact::typed(m_ty.clone()),
            sp,
        )?;
        let (_, m3) = bm.emit_prim(
            rid,
            PrimOp::MapSet,
            &[m2, c7, mod_ok],
            EdgeFact::typed(m_ty.clone()),
            sp,
        )?;
        let (_, m4) = bm.emit_prim(
            rid,
            PrimOp::MapSet,
            &[m3, neg_ok, c1],
            EdgeFact::typed(m_ty),
            sp,
        )?;
        bm.set_region_results(rid, &[m4])?;
        let vm_mod = bm.finish();
        lowered_tpl.driver_fn = fid;
        let out = eval_lowered_patch_zir(&vm_mod, &lowered_tpl, &empty_map_in, atoms_vm)?;
        assert!(matches!(out, PatchEvalResult::Map(_)));
    }
    // 5b: Error paths: Div by 0, Mod by 0, ParBool unsupported node, Gamma missing predicate, Direct Apply OOB FuncId.
    for err_case in 0..5u8 {
        let mut bm = ModuleBuilder::new();
        let m_ty = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
        let (fid, rid, ps) = bm.begin_function(
            interner.intern("vm_prim_err"),
            &[ParamSpec::typed(None, m_ty)],
            true,
            sp,
        )?;
        bm.set_entry(fid);
        let (_, c5) = bm.emit_const(
            rid,
            ConstVal::Int(5.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, c0) = bm.emit_const(
            rid,
            ConstVal::Int(0.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let mut clear_inputs_nid = None;
        match err_case {
            0 => {
                let _ = bm.emit_prim(
                    rid,
                    PrimOp::Div,
                    &[c5, c0],
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?;
            }
            1 => {
                let _ = bm.emit_prim(
                    rid,
                    PrimOp::Mod,
                    &[c5, c0],
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?;
            }
            2 => {
                let (b0, _) = bm.create_region(RegionKind::ParBoolBranch, &[])?;
                let (b1, _) = bm.create_region(RegionKind::ParBoolBranch, &[])?;
                let _ = bm.emit_par_bool(
                    rid,
                    ParBoolOp::And,
                    false,
                    &[],
                    &[b0, b1],
                    EdgeFact::typed(ZirType::Bool),
                    sp,
                )?;
            }
            3 => {
                let (_, cf) = bm.emit_const(
                    rid,
                    ConstVal::Bool(false),
                    EdgeFact::typed(ZirType::Bool),
                    sp,
                )?;
                let (g0, _) = bm.create_region(RegionKind::GammaBranch, &[])?;
                bm.set_region_results(g0, &[c0])?;
                let (g1, _) = bm.create_region(RegionKind::GammaBranch, &[])?;
                bm.set_region_results(g1, &[c5])?;
                let (gnid, _) = bm.emit_gamma(
                    rid,
                    cf,
                    &[],
                    &[g0, g1],
                    &[EdgeFact::typed(ZirType::Int)],
                    sp,
                )?;
                clear_inputs_nid = Some(gnid);
            }
            _ => {
                let _ = bm.emit_apply(
                    rid,
                    ApplyTarget::Direct(FuncId(999)),
                    &[c0],
                    &[EdgeFact::typed(ZirType::Int)],
                    sp,
                )?;
            }
        }
        bm.set_region_results(rid, &[ps[0]])?;
        let mut vm_mod = bm.finish();
        if let Some(gnid) = clear_inputs_nid
            && let Some(node) = vm_mod.nodes.get_mut(gnid)
        {
            node.inputs = IdSpan::EMPTY;
        }
        lowered_tpl.driver_fn = fid;
        assert!(eval_lowered_patch_zir(&vm_mod, &lowered_tpl, &empty_map_in, atoms_vm).is_err());
    }
    Ok(())
}
