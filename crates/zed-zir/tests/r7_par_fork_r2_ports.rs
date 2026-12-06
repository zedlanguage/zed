//! Round-2 `#1077` regressions for `zed-zir::validate_ports` exact `ParFork`
//! and `DagSchedule` state-type, linear port-token, and `mustConsume` checking
//! (`R7-02b/par-fork-plan`, P0-5).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_zir::validate::{ConsumeViolationKind, MustConsumeSpec, validate_must_consume};
use zed_zir::{
    ApplyTarget, ConstVal, DagChunkEdge, DagChunkMeta, DagInputSource, DagScheduleEmitSpec,
    EdgeFact, ForkMode, FuncId, JoinMode, ModuleBuilder, ParForkEmitSpec, ParamSpec, PortOp,
    RegionId, RegionKind, ValueId, WorkQuantum, ZirError, ZirModule, ZirType, validate_module,
};

fn add_port_push(
    b: &mut ModuleBuilder,
    r: RegionId,
    port: SymId,
    st: ValueId,
    val: ValueId,
) -> Result<ValueId, ZirError> {
    let sp = Span::synthetic();
    Ok(b.emit_port_call(
        r,
        port,
        PortOp::Push,
        &[st, val],
        &[EdgeFact::typed(ZirType::State(port))],
        sp,
    )?
    .1[0])
}

fn c_int(b: &mut ModuleBuilder, r: RegionId, n: i64) -> Result<ValueId, ZirError> {
    Ok(b.emit_const(
        r,
        ConstVal::Int(n.into()),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?
    .1)
}

fn c_bool(b: &mut ModuleBuilder, r: RegionId, v: bool) -> Result<ValueId, ZirError> {
    Ok(b.emit_const(
        r,
        ConstVal::Bool(v),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?
    .1)
}

#[test]
fn p0_5_validate_ports_par_fork_guarded_state_and_linearity() {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let p_a = interner.intern("port_a");
    let p_b = interner.intern("port_b");

    // 1. Valid Guarded ParFork(All) where branch 0 threads State(p_a) -> out[0]
    //    and branch 1 threads State(p_b) -> out[1].
    {
        let mut b = ModuleBuilder::new();
        let (fid, body, ps) = b
            .begin_function(
                interner.intern("ok_pf_all"),
                &[
                    ParamSpec::typed(None, ZirType::Bool),
                    ParamSpec::typed(None, ZirType::State(p_a)),
                    ParamSpec::typed(None, ZirType::State(p_b)),
                ],
                true,
                sp,
            )
            .expect("fn");
        b.set_entry(fid);
        let (b0, p0) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[
                    ParamSpec::typed(None, ZirType::State(p_a)),
                    ParamSpec::typed(None, ZirType::State(p_b)),
                ],
            )
            .expect("b0");
        let k0 = c_int(&mut b, b0, 1).expect("helper");
        let s0 = add_port_push(&mut b, b0, p_a, p0[0], k0).expect("helper");
        b.set_region_results(b0, &[s0]).expect("b0r");

        let (b1, p1) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[
                    ParamSpec::typed(None, ZirType::State(p_a)),
                    ParamSpec::typed(None, ZirType::State(p_b)),
                ],
            )
            .expect("b1");
        let k1 = c_int(&mut b, b1, 2).expect("helper");
        let s1 = add_port_push(&mut b, b1, p_b, p1[1], k1).expect("helper");
        b.set_region_results(b1, &[s1]).expect("b1r");

        let (_, outs) = b
            .emit_par_fork(
                body,
                ParForkEmitSpec {
                    join_mode: JoinMode::All,
                    fork_mode: ForkMode::Guarded,
                    spec_arm_mask: 0,
                    guard: Some(ps[0]),
                    forwarded_inputs: &[ps[1], ps[2]],
                    branches: &[b0, b1],
                    branch_quanta: vec![
                        WorkQuantum::constant(40, 60, 0),
                        WorkQuantum::constant(40, 60, 0),
                    ],
                    out_facts: &[
                        EdgeFact::typed(ZirType::State(p_a)),
                        EdgeFact::typed(ZirType::State(p_b)),
                    ],
                    spec_mem_headroom_pct: 0,
                    cryptosafe: false,
                },
                sp,
            )
            .expect("pf");
        b.set_region_results(body, &outs).expect("br");
        validate_module(&b.finish())
            .expect("distinct State tokens across Guarded ParFork(All) must pass");
    }

    // 2. Reject ZirType::State (aliased through an Unknown LoadParam) passed as ForkMode::Guarded guard `ins[0]`.
    {
        let mut b = ModuleBuilder::new();
        let (fid, body, _ps) = b
            .begin_function(
                interner.intern("bad_guard_state"),
                &[ParamSpec::typed(None, ZirType::State(p_a))],
                true,
                sp,
            )
            .expect("fn");
        b.set_entry(fid);
        let (_, g_unk) = b
            .emit_load_param(body, 0, EdgeFact::unknown(), sp)
            .expect("lp");
        let (b0, _) = b.create_region(RegionKind::ParForkBranch, &[]).expect("b0");
        let k0 = c_int(&mut b, b0, 1).expect("helper");
        b.set_region_results(b0, &[k0]).expect("b0r");
        let (b1, _) = b.create_region(RegionKind::ParForkBranch, &[]).expect("b1");
        let k1 = c_int(&mut b, b1, 2).expect("helper");
        b.set_region_results(b1, &[k1]).expect("b1r");
        let (_, outs) = b
            .emit_par_fork(
                body,
                ParForkEmitSpec {
                    join_mode: JoinMode::All,
                    fork_mode: ForkMode::Guarded,
                    spec_arm_mask: 0,
                    guard: Some(g_unk),
                    forwarded_inputs: &[],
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
            )
            .expect("pf");
        b.set_region_results(body, &outs).expect("br");
        let err = validate_module(&b.finish()).expect_err("State guard must be rejected");
        assert!(matches!(err, ZirError::PortStateViolation { .. }));
    }

    // 3. Reject ParFork(All) where BOTH branches consume the SAME State(p_a) token.
    {
        let mut b = ModuleBuilder::new();
        let (fid, body, ps) = b
            .begin_function(
                interner.intern("dup_pf_all"),
                &[ParamSpec::typed(None, ZirType::State(p_a))],
                true,
                sp,
            )
            .expect("fn");
        b.set_entry(fid);
        let (b0, p0) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec::typed(None, ZirType::State(p_a))],
            )
            .expect("b0");
        let k0 = c_int(&mut b, b0, 1).expect("helper");
        let s0 = add_port_push(&mut b, b0, p_a, p0[0], k0).expect("helper");
        b.set_region_results(b0, &[s0]).expect("b0r");

        let (b1, p1) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec::typed(None, ZirType::State(p_a))],
            )
            .expect("b1");
        let k1 = c_int(&mut b, b1, 2).expect("helper");
        let s1 = add_port_push(&mut b, b1, p_a, p1[0], k1).expect("helper");
        b.set_region_results(b1, &[s1]).expect("b1r");

        let (_, outs) = b
            .emit_par_fork(
                body,
                ParForkEmitSpec {
                    join_mode: JoinMode::All,
                    fork_mode: ForkMode::Inline,
                    spec_arm_mask: 0,
                    guard: None,
                    forwarded_inputs: &[ps[0]],
                    branches: &[b0, b1],
                    branch_quanta: vec![
                        WorkQuantum::constant(1, 2, 0),
                        WorkQuantum::constant(1, 2, 0),
                    ],
                    out_facts: &[
                        EdgeFact::typed(ZirType::State(p_a)),
                        EdgeFact::typed(ZirType::State(p_a)),
                    ],
                    spec_mem_headroom_pct: 0,
                    cryptosafe: false,
                },
                sp,
            )
            .expect("pf");
        b.set_region_results(body, &outs).expect("br");
        assert!(matches!(
            validate_module(&b.finish()),
            Err(ZirError::PortStateViolation { .. })
        ));
    }

    // 4. ParFork(SpeculativeSelect):
    //    (a) mutually exclusive arms both consuming State(p_a) PASSES;
    //    (b) cond returning State(p_a) REJECTED;
    //    (c) BOTH cond and arm consuming State(p_a) REJECTED;
    //    (d) concrete non-state output receiving State(p_a) REJECTED.
    for case in [
        "ok_arms",
        "bad_cond_state",
        "bad_cond_and_arm",
        "bad_out_ty",
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, body, ps) = b
            .begin_function(
                interner.intern(case),
                &[ParamSpec::typed(None, ZirType::State(p_a))],
                true,
                sp,
            )
            .expect("fn");
        b.set_entry(fid);
        let (cb, cp) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec::typed(None, ZirType::State(p_a))],
            )
            .expect("cb");
        if case == "bad_cond_state" {
            b.set_region_results(cb, &[cp[0]]).expect("cr");
        } else if case == "bad_cond_and_arm" {
            let k = c_int(&mut b, cb, 1).expect("helper");
            let _ = add_port_push(&mut b, cb, p_a, cp[0], k).expect("helper");
            let t = c_bool(&mut b, cb, true).expect("helper");
            b.set_region_results(cb, &[t]).expect("cr");
        } else {
            let t = c_bool(&mut b, cb, true).expect("helper");
            b.set_region_results(cb, &[t]).expect("cr");
        }
        let (a0, a0p) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec::typed(None, ZirType::State(p_a))],
            )
            .expect("a0");
        let k0 = c_int(&mut b, a0, 1).expect("helper");
        let s0 = add_port_push(&mut b, a0, p_a, a0p[0], k0).expect("helper");
        b.set_region_results(a0, &[s0]).expect("a0r");

        let (a1, a1p) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec::typed(None, ZirType::State(p_a))],
            )
            .expect("a1");
        let k1 = c_int(&mut b, a1, 2).expect("helper");
        let s1 = add_port_push(&mut b, a1, p_a, a1p[0], k1).expect("helper");
        b.set_region_results(a1, &[s1]).expect("a1r");

        let out_ty = if case == "bad_out_ty" {
            ZirType::Int
        } else {
            ZirType::State(p_a)
        };
        let (_, outs) = b
            .emit_par_fork(
                body,
                ParForkEmitSpec {
                    join_mode: JoinMode::SpeculativeSelect,
                    fork_mode: ForkMode::Inline,
                    spec_arm_mask: 0,
                    guard: None,
                    forwarded_inputs: &[ps[0]],
                    branches: &[cb, a0, a1],
                    branch_quanta: vec![
                        WorkQuantum::constant(1, 2, 0),
                        WorkQuantum::constant(1, 2, 0),
                        WorkQuantum::constant(1, 2, 0),
                    ],
                    out_facts: &[EdgeFact::typed(out_ty)],
                    spec_mem_headroom_pct: 0,
                    cryptosafe: false,
                },
                sp,
            )
            .expect("pf");
        b.set_region_results(body, &outs).expect("br");
        let res = validate_module(&b.finish());
        if case == "ok_arms" {
            res.expect("SpeculativeSelect mutually exclusive arms must pass");
        } else {
            assert!(
                matches!(res, Err(ZirError::PortStateViolation { .. })),
                "case `{case}` must fail port validation, got {res:?}"
            );
        }
    }
}

#[test]
fn p0_5_validate_ports_dag_schedule_inter_chunk_state_and_poly() {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let p_a = interner.intern("dag_port");

    // 1. Valid Guarded DagSchedule: OuterInput(1) State -> chunk 0 -> ChunkOutput -> chunk 1 -> output_sources -> out[0].
    for case in [
        "ok_chain",
        "bad_dup_chunk_out",
        "bad_export_and_consume",
        "bad_dup_outer",
        "bad_guard_state",
        "bad_in_ty",
    ] {
        let mut b = ModuleBuilder::new();
        let g_ty = if case == "bad_guard_state" {
            ZirType::State(p_a)
        } else {
            ZirType::Bool
        };
        let (fid, body, ps) = b
            .begin_function(
                interner.intern(case),
                &[
                    ParamSpec::typed(None, g_ty),
                    ParamSpec::typed(None, ZirType::Int),
                    ParamSpec::typed(None, ZirType::State(p_a)),
                ],
                true,
                sp,
            )
            .expect("fn");
        b.set_entry(fid);

        let c0_ty = if case == "bad_in_ty" {
            ZirType::Int
        } else {
            ZirType::State(p_a)
        };
        let (c0, c0p) = b
            .create_region(RegionKind::DagChunk, &[ParamSpec::typed(None, c0_ty)])
            .expect("c0");
        let c0_res = if case == "bad_in_ty" {
            c0p[0]
        } else {
            let k = c_int(&mut b, c0, 1).expect("helper");
            add_port_push(&mut b, c0, p_a, c0p[0], k).expect("helper")
        };
        b.set_region_results(c0, &[c0_res]).expect("c0r");

        let (c1, c1p) = b
            .create_region(
                RegionKind::DagChunk,
                &[ParamSpec::typed(None, ZirType::State(p_a))],
            )
            .expect("c1");
        let k1 = c_int(&mut b, c1, 2).expect("helper");
        let c1_res = add_port_push(&mut b, c1, p_a, c1p[0], k1).expect("helper");
        b.set_region_results(c1, &[c1_res]).expect("c1r");

        let mut chunks = vec![
            DagChunkMeta {
                region: c0,
                quantum: WorkQuantum::constant(40, 60, 0),
                heft_rank: 20,
                lpt_rank: 20,
                heft_lane: 0,
                input_sources: vec![DagInputSource::OuterInput(1)],
                result_count: 1,
            },
            DagChunkMeta {
                region: c1,
                quantum: WorkQuantum::constant(40, 60, 0),
                heft_rank: 10,
                lpt_rank: 10,
                heft_lane: 1,
                input_sources: vec![if case == "bad_dup_outer" {
                    DagInputSource::OuterInput(1)
                } else {
                    DagInputSource::ChunkOutput {
                        chunk: 0,
                        result_idx: 0,
                    }
                }],
                result_count: 1,
            },
        ];
        let mut edges = vec![DagChunkEdge {
            from_chunk: 0,
            to_chunk: 1,
        }];
        let mut out_sources = vec![(1, 0)];
        let mut out_facts = vec![EdgeFact::typed(ZirType::State(p_a))];

        if case == "bad_dup_chunk_out" {
            let (c2, c2p) = b
                .create_region(
                    RegionKind::DagChunk,
                    &[ParamSpec::typed(None, ZirType::State(p_a))],
                )
                .expect("c2");
            let k2 = c_int(&mut b, c2, 3).expect("helper");
            let c2_res = add_port_push(&mut b, c2, p_a, c2p[0], k2).expect("helper");
            b.set_region_results(c2, &[c2_res]).expect("c2r");
            chunks.push(DagChunkMeta {
                region: c2,
                quantum: WorkQuantum::constant(40, 60, 0),
                heft_rank: 10,
                lpt_rank: 10,
                heft_lane: 2,
                input_sources: vec![DagInputSource::ChunkOutput {
                    chunk: 0,
                    result_idx: 0,
                }],
                result_count: 1,
            });
            edges.push(DagChunkEdge {
                from_chunk: 0,
                to_chunk: 2,
            });
            out_sources.push((2, 0));
            out_facts.push(EdgeFact::typed(ZirType::State(p_a)));
        } else if case == "bad_export_and_consume" {
            out_sources.push((0, 0));
            out_facts.push(EdgeFact::typed(ZirType::State(p_a)));
        }

        let guard_val = if case == "bad_guard_state" {
            b.emit_load_param(body, 0, EdgeFact::unknown(), sp)
                .expect("lp")
                .1
        } else {
            ps[0]
        };

        let (_, outs) = b
            .emit_dag_schedule(
                body,
                DagScheduleEmitSpec {
                    fork_mode: ForkMode::Guarded,
                    guard: Some(guard_val),
                    outer_inputs: &[ps[1], ps[2]],
                    chunks,
                    edges,
                    output_sources: out_sources,
                    out_facts: &out_facts,
                },
                sp,
            )
            .expect("dag");
        b.set_region_results(body, &outs).expect("br");
        let res = validate_module(&b.finish());
        if case == "ok_chain" {
            res.expect("valid Guarded DagSchedule state chain must pass");
        } else {
            assert!(
                matches!(res, Err(ZirError::PortStateViolation { .. })),
                "case `{case}` must fail port validation, got {res:?}"
            );
        }
    }

    // 2. Polymorphic helper (`Unknown` param -> Guarded DagSchedule + SpeculativeSelect)
    //    instantiated with State(p_a) exercises poly-violation paths cleanly.
    let mut b = ModuleBuilder::new();
    let (poly_fid, poly_body, pp) = b
        .begin_function(
            interner.intern("poly_id"),
            &[
                ParamSpec::typed(None, ZirType::Bool),
                ParamSpec::typed(None, ZirType::Unknown),
            ],
            false,
            sp,
        )
        .expect("poly");
    let (c0, c0p) = b
        .create_region(
            RegionKind::DagChunk,
            &[ParamSpec::typed(None, ZirType::Unknown)],
        )
        .expect("c0");
    b.set_region_results(c0, &[c0p[0]]).expect("c0r");
    let (c1, c1p) = b
        .create_region(
            RegionKind::DagChunk,
            &[ParamSpec::typed(None, ZirType::Unknown)],
        )
        .expect("c1");
    b.set_region_results(c1, &[c1p[0]]).expect("c1r");
    let (_, douts) = b
        .emit_dag_schedule(
            poly_body,
            DagScheduleEmitSpec {
                fork_mode: ForkMode::Guarded,
                guard: Some(pp[0]),
                outer_inputs: &[pp[1]],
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
                out_facts: &[EdgeFact::unknown()],
            },
            sp,
        )
        .expect("pdag");
    b.set_region_results(poly_body, &douts).expect("pr");

    let (main_fid, main_body, mp) = b
        .begin_function(
            interner.intern("caller"),
            &[
                ParamSpec::typed(None, ZirType::Bool),
                ParamSpec::typed(None, ZirType::State(p_a)),
            ],
            true,
            sp,
        )
        .expect("main");
    b.set_entry(main_fid);
    let (_, call_outs) = b
        .emit_apply(
            main_body,
            ApplyTarget::Direct(poly_fid),
            &[mp[0], mp[1]],
            &[EdgeFact::typed(ZirType::State(p_a))],
            sp,
        )
        .expect("apply");
    b.set_region_results(main_body, &call_outs).expect("mr");
    validate_module(&b.finish()).expect("polymorphic DagSchedule helper with State must pass");
}

fn make_commit_fn(b: &mut ModuleBuilder, name: SymId, tag: SymId) -> Result<FuncId, ZirError> {
    let sp = Span::synthetic();
    let (fid, body, _) = b.begin_function(
        name,
        &[ParamSpec::typed(None, ZirType::State(tag))],
        false,
        sp,
    )?;
    let u = b
        .emit_const(body, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?
        .1;
    b.set_region_results(body, &[u])?;
    Ok(fid)
}

fn call_commit(
    b: &mut ModuleBuilder,
    r: RegionId,
    commit: FuncId,
    tok: ValueId,
) -> Result<ValueId, ZirError> {
    Ok(b.emit_apply(
        r,
        ApplyTarget::Direct(commit),
        &[tok],
        &[EdgeFact::typed(ZirType::Unit)],
        Span::synthetic(),
    )?
    .1[0])
}

#[test]
fn p0_5_validate_must_consume_par_fork_and_dag_schedule_full_matrix() {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let tag = interner.intern("Txn");
    let commit_sym = interner.intern("commit");
    let spec = MustConsumeSpec {
        resource_tag: tag,
        consumers: vec![commit_sym],
        else_msg: "must commit Txn".to_owned(),
        on_abort: None,
    };

    // 1. ParFork(All) valid single-branch consume, double-consume, guard token, unexposed return.
    for case in ["ok_all", "double_all", "guard_tok", "unexposed_ret"] {
        let mut b = ModuleBuilder::new();
        let commit = make_commit_fn(&mut b, commit_sym, tag).expect("helper");
        let (fid, body, ps) = b
            .begin_function(
                interner.intern(case),
                &[
                    ParamSpec::typed(None, ZirType::Bool),
                    ParamSpec::typed(None, ZirType::State(tag)),
                ],
                true,
                sp,
            )
            .expect("fn");
        b.set_entry(fid);
        let (b0, p0) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec::typed(None, ZirType::State(tag))],
            )
            .expect("b0");
        let r0 = if case == "unexposed_ret" {
            p0[0]
        } else {
            call_commit(&mut b, b0, commit, p0[0]).expect("helper")
        };
        b.set_region_results(b0, &[r0]).expect("b0r");

        let (b1, p1) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec::typed(None, ZirType::State(tag))],
            )
            .expect("b1");
        let r1 = if case == "double_all" {
            call_commit(&mut b, b1, commit, p1[0]).expect("helper")
        } else {
            c_int(&mut b, b1, 1).expect("helper")
        };
        b.set_region_results(b1, &[r1]).expect("b1r");

        let guard_val = if case == "guard_tok" { ps[1] } else { ps[0] };
        let (_, outs) = b
            .emit_par_fork(
                body,
                ParForkEmitSpec {
                    join_mode: JoinMode::All,
                    fork_mode: ForkMode::Guarded,
                    spec_arm_mask: 0,
                    guard: Some(guard_val),
                    forwarded_inputs: &[ps[1]],
                    branches: &[b0, b1],
                    branch_quanta: vec![
                        WorkQuantum::constant(40, 60, 0),
                        WorkQuantum::constant(40, 60, 0),
                    ],
                    out_facts: &[
                        EdgeFact::typed(ZirType::Unit),
                        EdgeFact::typed(ZirType::Int),
                    ],
                    spec_mem_headroom_pct: 0,
                    cryptosafe: false,
                },
                sp,
            )
            .expect("pf");
        b.set_region_results(body, &[outs[1]]).expect("br");
        let m: ZirModule = b.finish();
        let res = validate_must_consume(&m, std::slice::from_ref(&spec));
        match case {
            "ok_all" => assert_eq!(res, Ok(())),
            "double_all" => {
                let errs = res.expect_err("double_all");
                assert!(
                    errs.iter()
                        .any(|e| e.kind == ConsumeViolationKind::DoubleConsumed)
                );
            }
            "guard_tok" => {
                let errs = res.expect_err("guard_tok");
                assert!(
                    errs.iter()
                        .any(|e| e.kind == ConsumeViolationKind::PackedIntoPrimitive)
                );
            }
            _ => {
                let errs = res.expect_err("unexposed_ret");
                assert!(
                    errs.iter()
                        .any(|e| e.kind == ConsumeViolationKind::UnconsumedAtExit)
                );
            }
        }
    }

    // 2. ParFork(SpeculativeSelect) valid arms, mismatch arm, cond returning mustConsume token.
    for case in ["ok_spec", "mismatch_spec", "cond_ret_tok"] {
        let mut b = ModuleBuilder::new();
        let commit = make_commit_fn(&mut b, commit_sym, tag).expect("helper");
        let (fid, body, ps) = b
            .begin_function(
                interner.intern(case),
                &[ParamSpec::typed(None, ZirType::State(tag))],
                true,
                sp,
            )
            .expect("fn");
        b.set_entry(fid);
        let (cb, cp) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec::typed(None, ZirType::State(tag))],
            )
            .expect("cb");
        let cr = if case == "cond_ret_tok" {
            cp[0]
        } else {
            c_bool(&mut b, cb, true).expect("helper")
        };
        b.set_region_results(cb, &[cr]).expect("cr");

        let (a0, a0p) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec::typed(None, ZirType::State(tag))],
            )
            .expect("a0");
        let r0 = call_commit(&mut b, a0, commit, a0p[0]).expect("helper");
        b.set_region_results(a0, &[r0]).expect("a0r");

        let (a1, a1p) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec::typed(None, ZirType::State(tag))],
            )
            .expect("a1");
        let r1 = if case == "mismatch_spec" {
            b.emit_const(a1, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)
                .expect("u")
                .1
        } else {
            call_commit(&mut b, a1, commit, a1p[0]).expect("helper")
        };
        b.set_region_results(a1, &[r1]).expect("a1r");

        let (_, outs) = b
            .emit_par_fork(
                body,
                ParForkEmitSpec {
                    join_mode: JoinMode::SpeculativeSelect,
                    fork_mode: ForkMode::Inline,
                    spec_arm_mask: 0,
                    guard: None,
                    forwarded_inputs: &[ps[0]],
                    branches: &[cb, a0, a1],
                    branch_quanta: vec![
                        WorkQuantum::constant(1, 2, 0),
                        WorkQuantum::constant(1, 2, 0),
                        WorkQuantum::constant(1, 2, 0),
                    ],
                    out_facts: &[EdgeFact::typed(ZirType::Unit)],
                    spec_mem_headroom_pct: 0,
                    cryptosafe: false,
                },
                sp,
            )
            .expect("pf");
        b.set_region_results(body, &outs).expect("br");
        let res = validate_must_consume(&b.finish(), std::slice::from_ref(&spec));
        match case {
            "ok_spec" => assert_eq!(res, Ok(())),
            "mismatch_spec" => {
                let errs = res.expect_err("mismatch_spec");
                assert!(
                    errs.iter()
                        .any(|e| e.kind == ConsumeViolationKind::BranchConsumptionMismatch)
                );
            }
            _ => {
                let errs = res.expect_err("cond_ret_tok");
                assert!(
                    errs.iter()
                        .any(|e| e.kind == ConsumeViolationKind::UnconsumedAtExit)
                );
            }
        }
    }

    // 3. DagSchedule mustConsume: valid inter-chunk chain, unconsumed chunk output,
    //    double-consumed chunk output, and consumed + exported chunk output.
    for case in [
        "ok_dag",
        "drop_chunk_out",
        "double_chunk_out",
        "consume_and_export",
    ] {
        let mut b = ModuleBuilder::new();
        let commit = make_commit_fn(&mut b, commit_sym, tag).expect("helper");
        let (fid, body, ps) = b
            .begin_function(
                interner.intern(case),
                &[ParamSpec::typed(None, ZirType::State(tag))],
                true,
                sp,
            )
            .expect("fn");
        b.set_entry(fid);
        let (c0, c0p) = b
            .create_region(
                RegionKind::DagChunk,
                &[ParamSpec::typed(None, ZirType::State(tag))],
            )
            .expect("c0");
        b.set_region_results(c0, &[c0p[0]]).expect("c0r");

        let (c1, c1p) = b
            .create_region(
                RegionKind::DagChunk,
                &[ParamSpec::typed(None, ZirType::State(tag))],
            )
            .expect("c1");
        let r1 = if case == "drop_chunk_out" {
            b.emit_const(c1, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)
                .expect("u")
                .1
        } else {
            call_commit(&mut b, c1, commit, c1p[0]).expect("helper")
        };
        b.set_region_results(c1, &[r1]).expect("c1r");

        let mut chunks = vec![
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
                input_sources: vec![DagInputSource::ChunkOutput {
                    chunk: 0,
                    result_idx: 0,
                }],
                result_count: 1,
            },
        ];
        let mut edges = vec![DagChunkEdge {
            from_chunk: 0,
            to_chunk: 1,
        }];
        let mut out_sources = vec![(1, 0)];
        let mut out_facts = vec![EdgeFact::typed(ZirType::Unit)];

        if case == "double_chunk_out" {
            let (c2, c2p) = b
                .create_region(
                    RegionKind::DagChunk,
                    &[ParamSpec::typed(None, ZirType::State(tag))],
                )
                .expect("c2");
            let r2 = call_commit(&mut b, c2, commit, c2p[0]).expect("helper");
            b.set_region_results(c2, &[r2]).expect("c2r");
            chunks.push(DagChunkMeta {
                region: c2,
                quantum: WorkQuantum::constant(40, 60, 0),
                heft_rank: 10,
                lpt_rank: 10,
                heft_lane: 2,
                input_sources: vec![DagInputSource::ChunkOutput {
                    chunk: 0,
                    result_idx: 0,
                }],
                result_count: 1,
            });
            edges.push(DagChunkEdge {
                from_chunk: 0,
                to_chunk: 2,
            });
        } else if case == "consume_and_export" {
            out_sources.push((0, 0));
            out_facts.push(EdgeFact::typed(ZirType::State(tag)));
        }

        let (_, outs) = b
            .emit_dag_schedule(
                body,
                DagScheduleEmitSpec {
                    fork_mode: ForkMode::Inline,
                    guard: None,
                    outer_inputs: &[ps[0]],
                    chunks,
                    edges,
                    output_sources: out_sources,
                    out_facts: &out_facts,
                },
                sp,
            )
            .expect("dag");
        if case == "consume_and_export" {
            let _ = call_commit(&mut b, body, commit, outs[1]).expect("helper");
        }
        b.set_region_results(body, &[outs[0]]).expect("br");
        let res = validate_must_consume(&b.finish(), std::slice::from_ref(&spec));
        match case {
            "ok_dag" => assert_eq!(res, Ok(())),
            "drop_chunk_out" => {
                let errs = res.expect_err("drop_chunk_out");
                assert!(
                    errs.iter()
                        .any(|e| e.kind == ConsumeViolationKind::UnconsumedAtExit)
                );
            }
            _ => {
                let errs = res.expect_err(case);
                assert!(
                    errs.iter()
                        .any(|e| e.kind == ConsumeViolationKind::DoubleConsumed),
                    "case `{case}` expected DoubleConsumed, got {errs:?}"
                );
            }
        }
    }
}
