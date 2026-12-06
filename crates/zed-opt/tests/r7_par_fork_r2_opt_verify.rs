//! Round-2 `#1077` regressions for `zed-verify::par_fork_verify`,
//! `zed-opt::par_fork_plan::spec_admit`, `zed-opt::ad_opt::{rebuild,cleanup}`,
//! and `zed-opt::laws::compact` (`R7-02b/par-fork-plan`).
//!
//! Covers P0-4 (`verify_par_fork_module` rejecting `Apply::Indirect`, transitive
//! impure/looping/trapping/recursive `Apply::Direct`, missing callees, and
//! `PortOp::Read`; `spec_admit` rejecting direct and mutual recursion cycles while
//! admitting non-recursive diamond helper calls) and P0-6 (`ad_opt` and
//! `laws::compact` preserving `ParFork` and `DagSchedule` regions & plans).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_opt::ad_opt::{AdOptConfig, optimize_ad_module};
use zed_opt::laws::{LawConfig, optimize_laws};
use zed_opt::{
    ForkPlanConfig, SpecAdmitReject, SpecArmReject, admit_speculative_select, plan_module_par_forks,
};
use zed_span::Span;
use zed_verify::{ParForkVerifyError, verify_par_fork_module};
use zed_zir::{
    ApplyTarget, ConstVal, CostHint, DagChunkEdge, DagChunkMeta, DagInputSource,
    DagScheduleEmitSpec, EdgeFact, ElseArm, ForkMode, FuncId, JoinMode, ModuleBuilder, NodeId,
    ParBoolOp, ParForkEmitSpec, ParamSpec, PortOp, PrimOp, RegionId, RegionKind, ShareRoots,
    WorkQuantum, ZirError, ZirModule, ZirType, validate_module,
};

fn build_spec_select_with_arm_body(
    interner: &mut Interner,
    build_extra: impl FnOnce(&mut ModuleBuilder, &mut Interner, RegionId, zed_zir::ValueId),
) -> Result<(ZirModule, RegionId, RegionId), ZirError> {
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, body, p) = b.begin_function(
        interner.intern("spec_entry"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (cond_br, cp) = b.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, z) = b.emit_const(
        cond_br,
        ConstVal::Int(0.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, gt) = b.emit_prim(
        cond_br,
        PrimOp::Gt,
        &[cp[0], z],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(cond_br, &[gt])?;

    let (arm0, a0p) = b.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    build_extra(&mut b, interner, arm0, a0p[0]);

    let (arm1, a1p) = b.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b.set_region_results(arm1, &[a1p[0]])?;

    let (_, outs) = b.emit_par_fork(
        body,
        ParForkEmitSpec {
            join_mode: JoinMode::SpeculativeSelect,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0b01,
            guard: None,
            forwarded_inputs: &[p[0]],
            branches: &[cond_br, arm0, arm1],
            branch_quanta: vec![
                WorkQuantum::constant(40, 60, 0),
                WorkQuantum::constant(40, 60, 0),
                WorkQuantum::constant(10, 20, 0),
            ],
            out_facts: &[EdgeFact::typed(ZirType::Int)],
            spec_mem_headroom_pct: 25,
            cryptosafe: false,
        },
        sp,
    )?;
    b.set_region_results(body, &outs)?;
    Ok((b.finish(), arm0, arm1))
}

#[test]
fn p0_4_verify_rejects_indirect_port_read_and_transitive_impure_loop_trap_recursive_calls() {
    let sp = Span::synthetic();

    // 1. PortOp::Read directly in speculative arm.
    let mut interner = Interner::new();
    let (m_read, _, _) = build_spec_select_with_arm_body(&mut interner, |b, int, arm0, _p0| {
        let port = int.intern("io_r");
        let (_, u) = b
            .emit_const(arm0, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)
            .expect("u");
        let (_, outs) = b
            .emit_port_call(
                arm0,
                port,
                PortOp::Read,
                &[u],
                &[
                    EdgeFact::typed(ZirType::Int),
                    EdgeFact::typed(ZirType::State(port)),
                ],
                sp,
            )
            .expect("port read");
        b.set_region_results(arm0, &[outs[0]]).expect("res");
    })
    .expect("build");
    let err = verify_par_fork_module(&m_read, &ShareRoots::default())
        .expect_err("PortOp::Read must fail");
    assert!(matches!(
        err,
        ParForkVerifyError::SpeculativeArmViolation { .. }
    ));

    // 2. Apply::Indirect in speculative arm.
    let mut interner = Interner::new();
    let (m_ind, _, _) = build_spec_select_with_arm_body(&mut interner, |b, _int, arm0, p0| {
        let (lb, lp) = b
            .create_region(RegionKind::Lambda, &[ParamSpec::typed(None, ZirType::Int)])
            .expect("lam");
        b.set_region_results(lb, &[lp[0]]).expect("lres");
        let (_, clo) = b
            .emit_lambda(arm0, lb, 1, 1, &[], EdgeFact::unknown(), sp)
            .expect("clo");
        let (_, outs) = b
            .emit_apply(
                arm0,
                ApplyTarget::Indirect,
                &[clo, p0],
                &[EdgeFact::typed(ZirType::Int)],
                sp,
            )
            .expect("ind apply");
        b.set_region_results(arm0, &[outs[0]]).expect("res");
    })
    .expect("build");
    let err = verify_par_fork_module(&m_ind, &ShareRoots::default())
        .expect_err("Apply::Indirect must fail");
    assert!(matches!(
        err,
        ParForkVerifyError::SpeculativeArmViolation { .. }
    ));

    // 3. Direct Apply to impure helper (PortOp::Push), looping helper (Theta),
    //    trapping helper (unproven Div), self-recursive helper, and mutual-recursive cycle.
    for kind in ["impure", "theta", "div", "self_rec", "mutual_rec"] {
        let mut interner = Interner::new();
        let (m, _, _) = build_spec_select_with_arm_body(&mut interner, |b, int, arm0, p0| {
            let (hfid, hbody, hp) = b
                .begin_function(
                    int.intern("helper_a"),
                    &[ParamSpec::typed(None, ZirType::Int)],
                    false,
                    sp,
                )
                .expect("ha");
            match kind {
                "impure" => {
                    let port = int.intern("io_w");
                    let (_, u) = b
                        .emit_const(hbody, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)
                        .expect("u");
                    let _ = b
                        .emit_port_call(
                            hbody,
                            port,
                            PortOp::Push,
                            &[u, hp[0]],
                            &[EdgeFact::typed(ZirType::State(port))],
                            sp,
                        )
                        .expect("push");
                    b.set_region_results(hbody, &[hp[0]]).expect("hr");
                }
                "theta" => {
                    let (tb, tp) = b
                        .create_region(
                            RegionKind::ThetaBody,
                            &[ParamSpec::typed(None, ZirType::Int)],
                        )
                        .expect("tb");
                    let (_, fls) = b
                        .emit_const(
                            tb,
                            ConstVal::Bool(false),
                            EdgeFact::typed(ZirType::Bool),
                            sp,
                        )
                        .expect("f");
                    b.set_region_results(tb, &[fls, tp[0]]).expect("tr");
                    let (_, touts) = b
                        .emit_theta(hbody, tb, &[hp[0]], &[EdgeFact::typed(ZirType::Int)], sp)
                        .expect("theta");
                    b.set_region_results(hbody, &[touts[0]]).expect("hr");
                }
                "div" => {
                    let (_, d) = b
                        .emit_prim(
                            hbody,
                            PrimOp::Div,
                            &[hp[0], hp[0]],
                            EdgeFact::typed(ZirType::Int),
                            sp,
                        )
                        .expect("div");
                    b.set_region_results(hbody, &[d]).expect("hr");
                }
                "self_rec" => {
                    let (_, r) = b
                        .emit_apply(
                            hbody,
                            ApplyTarget::Direct(hfid),
                            &[hp[0]],
                            &[EdgeFact::typed(ZirType::Int)],
                            sp,
                        )
                        .expect("self");
                    b.set_region_results(hbody, &[r[0]]).expect("hr");
                }
                _ => {
                    let (h2fid, h2body, h2p) = b
                        .begin_function(
                            int.intern("helper_b"),
                            &[ParamSpec::typed(None, ZirType::Int)],
                            false,
                            sp,
                        )
                        .expect("hb");
                    let (_, r1) = b
                        .emit_apply(
                            hbody,
                            ApplyTarget::Direct(h2fid),
                            &[hp[0]],
                            &[EdgeFact::typed(ZirType::Int)],
                            sp,
                        )
                        .expect("call b");
                    b.set_region_results(hbody, &[r1[0]]).expect("hr");
                    let (_, r2) = b
                        .emit_apply(
                            h2body,
                            ApplyTarget::Direct(hfid),
                            &[h2p[0]],
                            &[EdgeFact::typed(ZirType::Int)],
                            sp,
                        )
                        .expect("call a");
                    b.set_region_results(h2body, &[r2[0]]).expect("h2r");
                }
            }
            let (_, outs) = b
                .emit_apply(
                    arm0,
                    ApplyTarget::Direct(hfid),
                    &[p0],
                    &[EdgeFact::typed(ZirType::Int)],
                    sp,
                )
                .expect("call ha");
            b.set_region_results(arm0, &[outs[0]]).expect("a0res");
        })
        .expect("build");
        let err = verify_par_fork_module(&m, &ShareRoots::default())
            .expect_err(&format!("case `{kind}` must be rejected"));
        assert!(
            matches!(err, ParForkVerifyError::SpeculativeArmViolation { .. }),
            "case `{kind}` wrong error: {err:?}"
        );
    }

    // 4. Non-recursive diamond (two sibling calls to same pure helper) MUST PASS both
    //    `verify_par_fork_module` and `admit_speculative_select`!
    let mut interner = Interner::new();
    let (m_diamond, arm0, arm1) =
        build_spec_select_with_arm_body(&mut interner, |b, int, arm0, p0| {
            let (hfid, hbody, hp) = b
                .begin_function(
                    int.intern("pure_inc"),
                    &[ParamSpec::typed(None, ZirType::Int)],
                    false,
                    sp,
                )
                .expect("pure_inc");
            let (_, one) = b
                .emit_const(
                    hbody,
                    ConstVal::Int(1.into()),
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )
                .expect("1");
            let mut f = EdgeFact::typed(ZirType::Int);
            f.cost = CostHint::Bounded {
                work: 5,
                alloc_bytes: 0,
            };
            let (_, add) = b
                .emit_prim(hbody, PrimOp::Add, &[hp[0], one], f, sp)
                .expect("add");
            b.set_region_results(hbody, &[add]).expect("hr");
            let (_, c1) = b
                .emit_apply(
                    arm0,
                    ApplyTarget::Direct(hfid),
                    &[p0],
                    &[EdgeFact::typed(ZirType::Int)],
                    sp,
                )
                .expect("c1");
            let (_, c2) = b
                .emit_apply(
                    arm0,
                    ApplyTarget::Direct(hfid),
                    &[c1[0]],
                    &[EdgeFact::typed(ZirType::Int)],
                    sp,
                )
                .expect("c2");
            b.set_region_results(arm0, &[c2[0]]).expect("a0r");
        })
        .expect("build");
    verify_par_fork_module(&m_diamond, &ShareRoots::default())
        .expect("non-recursive diamond helper calls must pass verifier");

    // Verify `admit_speculative_select` accepts diamond and rejects direct & mutual recursion.
    let cfg = ForkPlanConfig::default();
    let admit_ok = admit_speculative_select(
        &m_diamond,
        NodeId(0),
        WorkQuantum::constant(40, 60, 0),
        &[arm0, arm1],
        &[
            WorkQuantum::constant(30, 50, 0),
            WorkQuantum::constant(30, 50, 0),
        ],
        &cfg,
        false,
    )
    .expect("diamond arms must admit");
    assert_eq!(admit_ok.spec_arm_mask, 0b11);
    assert!(admit_ok.excluded_arms.is_empty());

    for rec_kind in ["self", "mutual"] {
        let mut int = Interner::new();
        let (m_rec, rec_arm, ok_arm) =
            build_spec_select_with_arm_body(&mut int, |b, int, arm0, p0| {
                let (fa, ba, pa) = b
                    .begin_function(
                        int.intern("rec_a"),
                        &[ParamSpec::typed(None, ZirType::Int)],
                        false,
                        sp,
                    )
                    .expect("ra");
                if rec_kind == "self" {
                    let (_, r) = b
                        .emit_apply(
                            ba,
                            ApplyTarget::Direct(fa),
                            &[pa[0]],
                            &[EdgeFact::typed(ZirType::Int)],
                            sp,
                        )
                        .expect("self");
                    b.set_region_results(ba, &[r[0]]).expect("rr");
                } else {
                    let (fb, bb, pb) = b
                        .begin_function(
                            int.intern("rec_b"),
                            &[ParamSpec::typed(None, ZirType::Int)],
                            false,
                            sp,
                        )
                        .expect("rb");
                    let (_, r1) = b
                        .emit_apply(
                            ba,
                            ApplyTarget::Direct(fb),
                            &[pa[0]],
                            &[EdgeFact::typed(ZirType::Int)],
                            sp,
                        )
                        .expect("ab");
                    b.set_region_results(ba, &[r1[0]]).expect("rr1");
                    let (_, r2) = b
                        .emit_apply(
                            bb,
                            ApplyTarget::Direct(fa),
                            &[pb[0]],
                            &[EdgeFact::typed(ZirType::Int)],
                            sp,
                        )
                        .expect("ba");
                    b.set_region_results(bb, &[r2[0]]).expect("rr2");
                }
                let (_, out) = b
                    .emit_apply(
                        arm0,
                        ApplyTarget::Direct(fa),
                        &[p0],
                        &[EdgeFact::typed(ZirType::Int)],
                        sp,
                    )
                    .expect("call");
                b.set_region_results(arm0, &[out[0]]).expect("res");
            })
            .expect("build");
        let admit_partial = admit_speculative_select(
            &m_rec,
            NodeId(0),
            WorkQuantum::constant(40, 60, 0),
            &[rec_arm, ok_arm],
            &[
                WorkQuantum::constant(30, 50, 0),
                WorkQuantum::constant(30, 50, 0),
            ],
            &cfg,
            false,
        )
        .expect("ok arm remains eligible while recursive arm is excluded");
        assert_eq!(admit_partial.spec_arm_mask, 0b10);
        assert_eq!(
            admit_partial.excluded_arms,
            vec![(0, SpecArmReject::ImpureOrUnbounded)],
            "spec_admit must exclude {rec_kind} recursive arm"
        );
        let admit_none = admit_speculative_select(
            &m_rec,
            NodeId(0),
            WorkQuantum::constant(40, 60, 0),
            &[rec_arm, rec_arm],
            &[
                WorkQuantum::constant(30, 50, 0),
                WorkQuantum::constant(30, 50, 0),
            ],
            &cfg,
            false,
        );
        assert_eq!(admit_none, Err(SpecAdmitReject::NoEligibleArm));
        let _ = plan_module_par_forks(&m_diamond, &cfg).expect("plan diamond");
    }

    // Missing callee FuncId(999) in speculative arm rejected by verifier.
    let mut int = Interner::new();
    let (m_miss, _, _) = build_spec_select_with_arm_body(&mut int, |b, _int, arm0, p0| {
        let (_, out) = b
            .emit_apply(
                arm0,
                ApplyTarget::Direct(FuncId(999)),
                &[p0],
                &[EdgeFact::typed(ZirType::Int)],
                sp,
            )
            .expect("miss");
        b.set_region_results(arm0, &[out[0]]).expect("res");
    })
    .expect("build");
    assert!(verify_par_fork_module(&m_miss, &ShareRoots::default()).is_err());
}

fn build_module_with_par_fork_and_dag(
    interner: &mut Interner,
    guarded: bool,
) -> Result<ZirModule, ZirError> {
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, body, p) = b.begin_function(
        interner.intern("par_and_dag"),
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Bool),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    // Dead pure expression (`x * 1` + unused const) so BOTH `ad_opt` and `laws::compact` rewrite!
    let (_, one) = b.emit_const(
        body,
        ConstVal::Int(1.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, dead_c) = b.emit_const(
        body,
        ConstVal::Int(999.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let _ = b.emit_prim(
        body,
        PrimOp::Add,
        &[dead_c, one],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, x_id) = b.emit_prim(
        body,
        PrimOp::Mul,
        &[p[0], one],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    // Outer pure constant captured directly inside ParFork branch (must NOT be DCE'd!).
    let (_, cap_k) = b.emit_const(
        body,
        ConstVal::Int(7.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;

    let fm = if guarded {
        ForkMode::Guarded
    } else {
        ForkMode::Always
    };
    let g_opt = guarded.then_some(p[1]);

    // 0. ParBool + ElseHandle(default_arm) so `rebuild_par` and `compact_plans` cover all structured arms.
    let (pb0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, pb_t) = b.emit_const(
        pb0,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(pb0, &[pb_t])?;
    let (pb1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, pb_t2) = b.emit_const(
        pb1,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(pb1, &[pb_t2])?;
    let (_, _pb_out) = b.emit_par_bool(
        body,
        ParBoolOp::And,
        false,
        &[],
        &[pb0, pb1],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;

    let (eb, ep) = b.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b.set_region_results(eb, &[ep[0]])?;
    let (eh, ehp) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Unknown),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    b.set_region_results(eh, &[ehp[1]])?;
    let def_arm = if guarded {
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
    let (_, eh_outs) = b.emit_else_handle(
        body,
        eb,
        &[ElseArm {
            atom: interner.intern("e"),
            handler: eh,
        }],
        def_arm,
        &[x_id],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    let x_id = eh_outs[0];

    // 1. ParFork(All)
    let (b0, b0p) = b.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, s0) = b.emit_prim(
        b0,
        PrimOp::Add,
        &[b0p[0], cap_k],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(b0, &[s0])?;

    let (b1, b1p) = b.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, s1) = b.emit_prim(
        b1,
        PrimOp::Mul,
        &[b1p[0], cap_k],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(b1, &[s1])?;

    let (_, pf_outs) = b.emit_par_fork(
        body,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: fm,
            spec_arm_mask: 0,
            guard: g_opt,
            forwarded_inputs: &[x_id],
            branches: &[b0, b1],
            branch_quanta: vec![
                WorkQuantum::constant(40, 60, 0),
                WorkQuantum::constant(40, 60, 0),
            ],
            out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;

    // 2. DagSchedule consuming pf_outs[0] and pf_outs[1].
    let (c0, c0p) = b.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, c0o) = b.emit_prim(
        c0,
        PrimOp::Add,
        &[c0p[0], cap_k],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(c0, &[c0o])?;

    let (c1, c1p) = b.create_region(
        RegionKind::DagChunk,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    let (_, c1o) = b.emit_prim(
        c1,
        PrimOp::Add,
        &[c1p[0], c1p[1]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(c1, &[c1o])?;

    let (_, dag_outs) = b.emit_dag_schedule(
        body,
        DagScheduleEmitSpec {
            fork_mode: fm,
            guard: g_opt,
            outer_inputs: &[pf_outs[0], pf_outs[1]],
            chunks: vec![
                DagChunkMeta {
                    region: c0,
                    quantum: WorkQuantum::constant(40, 60, 0),
                    heft_rank: 20,
                    lpt_rank: 20,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: c1,
                    quantum: WorkQuantum::constant(40, 60, 0),
                    heft_rank: 10,
                    lpt_rank: 10,
                    heft_lane: 1,
                    input_sources: vec![
                        DagInputSource::ChunkOutput {
                            chunk: 0,
                            result_idx: 0,
                        },
                        DagInputSource::OuterInput(1),
                    ],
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
    b.set_region_results(body, &dag_outs)?;
    Ok(b.finish())
}

#[test]
fn p0_6_ad_opt_and_laws_compact_preserve_par_fork_and_dag_schedule() {
    for guarded in [false, true] {
        let mut interner = Interner::new();
        let m = build_module_with_par_fork_and_dag(&mut interner, guarded).expect("build");
        validate_module(&m).expect("initial valid");

        // 1. `ad_opt::optimize_ad_module` eliminates dead pure nodes & folds `x * 1`
        //    while preserving ParFork, DagSchedule, child regions, outer captures, and plans!
        let ad_res = optimize_ad_module(&m, &AdOptConfig::strict_ieee()).expect("ad_opt");
        validate_module(&ad_res.module).expect("ad_opt valid");
        assert_eq!(ad_res.module.par_fork_plans.len(), 1);
        assert_eq!(ad_res.module.dag_schedules.len(), 1);
        assert_eq!(ad_res.module.par_fork_plans[0].guard.is_some(), guarded);
        assert!(ad_res.stats.dead_nodes_eliminated >= 1);

        // 2. `laws::optimize_laws` triggers `laws::compact` (DeadPruning + MulOne)
        //    and preserves ParFork, DagSchedule, remapped RegionIds, and remapped plans!
        let law_res = optimize_laws(&m, &interner, &LawConfig::default()).expect("laws");
        validate_module(&law_res.module).expect("laws valid");
        assert_eq!(law_res.module.par_fork_plans.len(), 1);
        assert_eq!(law_res.module.dag_schedules.len(), 1);
        assert_eq!(law_res.module.par_fork_plans[0].guard.is_some(), guarded);
        assert!(law_res.module.nodes.len() < m.nodes.len());
    }
}
