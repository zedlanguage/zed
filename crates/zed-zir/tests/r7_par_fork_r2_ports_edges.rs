//! Additional Round-2 `#1077` edge regressions for `zed-zir::validate_ports`
//! (`validate_ports/{par_fork,par_fork_consume}.rs`, `R7-02b/par-fork-plan`, P0-5).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_zir::validate::{ConsumeViolationKind, MustConsumeSpec, validate_must_consume};
use zed_zir::{
    ApplyTarget, ConstVal, DagChunkEdge, DagChunkMeta, DagInputSource, DagScheduleEmitSpec,
    EdgeFact, ForkMode, JoinMode, ModuleBuilder, ParForkEmitSpec, ParamSpec, PortOp, RegionId,
    RegionKind, ValueId, WorkQuantum, ZirError, ZirType, validate_module,
};

fn add_push(
    b: &mut ModuleBuilder,
    r: RegionId,
    port: SymId,
    st: ValueId,
) -> Result<ValueId, ZirError> {
    let sp = Span::synthetic();
    let v = c_int(b, r, 1)?;
    Ok(b.emit_port_call(
        r,
        port,
        PortOp::Push,
        &[st, v],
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

fn make_spec(tag: SymId, commit_sym: SymId, msg: &str) -> MustConsumeSpec {
    MustConsumeSpec {
        resource_tag: tag,
        consumers: vec![commit_sym],
        else_msg: msg.to_owned(),
        on_abort: None,
    }
}

#[test]
fn p0_5_par_fork_state_mismatch_and_polymorphic_guard_and_cond_violations() {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let p_a = interner.intern("port_a");
    let p_b = interner.intern("port_b");

    // 1. ParFork(All) returning State(p_a) into State(p_b) output slot ->
    //    `is_out == true && !is_bad_concrete_val(dst)` reports `src` with MSG_BAD_OUT.
    {
        let mut b = ModuleBuilder::new();
        let (fid, body, ps) = b
            .begin_function(
                interner.intern("bad_out_state_tag"),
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
        b.set_region_results(b0, &[p0[0]]).expect("b0r");
        let (b1, _) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec::typed(None, ZirType::State(p_a))],
            )
            .expect("b1");
        let k1 = c_int(&mut b, b1, 1).expect("helper");
        b.set_region_results(b1, &[k1]).expect("b1r");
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
                        EdgeFact::typed(ZirType::State(p_b)),
                        EdgeFact::typed(ZirType::Int),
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

    // 2. Polymorphic Guarded ParFork(All) with Unknown guard param called with State(p_a) ->
    //    records polymorphic MSG_GAMMA_PRED violation and rejects the caller.
    {
        let mut b = ModuleBuilder::new();
        let (poly_fid, poly_body, pp) = b
            .begin_function(
                interner.intern("poly_guard"),
                &[
                    ParamSpec {
                        name: None,
                        fact: EdgeFact::unknown(),
                    },
                    ParamSpec::typed(None, ZirType::Int),
                ],
                false,
                sp,
            )
            .expect("poly");
        let (b0, p0) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec::typed(None, ZirType::Int)],
            )
            .expect("b0");
        b.set_region_results(b0, &[p0[0]]).expect("b0r");
        let (b1, p1) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec::typed(None, ZirType::Int)],
            )
            .expect("b1");
        b.set_region_results(b1, &[p1[0]]).expect("b1r");
        let (_, pouts) = b
            .emit_par_fork(
                poly_body,
                ParForkEmitSpec {
                    join_mode: JoinMode::All,
                    fork_mode: ForkMode::Guarded,
                    spec_arm_mask: 0,
                    guard: Some(pp[0]),
                    forwarded_inputs: &[pp[1]],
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
        b.set_region_results(poly_body, &[pouts[0]]).expect("pr");

        let (mfid, mbody, mp) = b
            .begin_function(
                interner.intern("call_poly_guard"),
                &[
                    ParamSpec::typed(None, ZirType::State(p_a)),
                    ParamSpec::typed(None, ZirType::Int),
                ],
                true,
                sp,
            )
            .expect("main");
        b.set_entry(mfid);
        let (_, couts) = b
            .emit_apply(
                mbody,
                ApplyTarget::Direct(poly_fid),
                &[mp[0], mp[1]],
                &[EdgeFact::typed(ZirType::Int)],
                sp,
            )
            .expect("apply");
        b.set_region_results(mbody, &couts).expect("mr");
        assert!(matches!(
            validate_module(&b.finish()),
            Err(ZirError::PortStateViolation { .. })
        ));
    }

    // 3. Polymorphic SpeculativeSelect whose condition branch returns Unknown param,
    //    called with State(p_a) -> records polymorphic MSG_BAD_OUT violation and rejects caller.
    {
        let mut b = ModuleBuilder::new();
        let (poly_fid, poly_body, pp) = b
            .begin_function(
                interner.intern("poly_spec_cond"),
                &[ParamSpec {
                    name: None,
                    fact: EdgeFact::unknown(),
                }],
                false,
                sp,
            )
            .expect("poly");
        let (cb, cp) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec {
                    name: None,
                    fact: EdgeFact::unknown(),
                }],
            )
            .expect("cb");
        b.set_region_results(cb, &[cp[0]]).expect("cbr");
        let (a0, _) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec {
                    name: None,
                    fact: EdgeFact::unknown(),
                }],
            )
            .expect("a0");
        let k1 = c_int(&mut b, a0, 1).expect("helper");
        b.set_region_results(a0, &[k1]).expect("a0r");
        let (a1, _) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec {
                    name: None,
                    fact: EdgeFact::unknown(),
                }],
            )
            .expect("a1");
        let k2 = c_int(&mut b, a1, 2).expect("helper");
        b.set_region_results(a1, &[k2]).expect("a1r");
        let (_, pouts) = b
            .emit_par_fork(
                poly_body,
                ParForkEmitSpec {
                    join_mode: JoinMode::SpeculativeSelect,
                    fork_mode: ForkMode::Inline,
                    spec_arm_mask: 0b01,
                    guard: None,
                    forwarded_inputs: &[pp[0]],
                    branches: &[cb, a0, a1],
                    branch_quanta: vec![
                        WorkQuantum::constant(1, 2, 0),
                        WorkQuantum::constant(1, 2, 0),
                        WorkQuantum::constant(1, 2, 0),
                    ],
                    out_facts: &[EdgeFact::typed(ZirType::Int)],
                    spec_mem_headroom_pct: 25,
                    cryptosafe: false,
                },
                sp,
            )
            .expect("pf");
        b.set_region_results(poly_body, &pouts).expect("pr");

        let (mfid, mbody, mp) = b
            .begin_function(
                interner.intern("call_poly_spec"),
                &[ParamSpec::typed(None, ZirType::State(p_a))],
                true,
                sp,
            )
            .expect("main");
        b.set_entry(mfid);
        let (_, couts) = b
            .emit_apply(
                mbody,
                ApplyTarget::Direct(poly_fid),
                &[mp[0]],
                &[EdgeFact::typed(ZirType::Int)],
                sp,
            )
            .expect("apply");
        b.set_region_results(mbody, &couts).expect("mr");
        assert!(matches!(
            validate_module(&b.finish()),
            Err(ZirError::PortStateViolation { .. })
        ));
    }

    // 4. CancelOnFalse with Unknown output returning State(p_a) (concrete) AND
    //    polymorphic CancelOnFalse returning Unknown param called with State(p_a).
    for is_poly in [false, true] {
        let mut b = ModuleBuilder::new();
        let p_fact = if is_poly {
            EdgeFact::unknown()
        } else {
            EdgeFact::typed(ZirType::State(p_a))
        };
        let (hfid, hbody, hp) = b
            .begin_function(
                interner.intern(if is_poly { "poly_cof" } else { "conc_cof" }),
                &[ParamSpec {
                    name: None,
                    fact: p_fact.clone(),
                }],
                !is_poly,
                sp,
            )
            .expect("h");
        if !is_poly {
            b.set_entry(hfid);
        }
        let (b0, p0) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec {
                    name: None,
                    fact: p_fact.clone(),
                }],
            )
            .expect("b0");
        b.set_region_results(b0, &[p0[0]]).expect("b0r");
        let (b1, p1) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec {
                    name: None,
                    fact: p_fact,
                }],
            )
            .expect("b1");
        let b1_res = if is_poly {
            p1[0]
        } else {
            c_bool(&mut b, b1, true).expect("helper")
        };
        b.set_region_results(b1, &[b1_res]).expect("b1r");
        let (_, houts) = b
            .emit_par_fork(
                hbody,
                ParForkEmitSpec {
                    join_mode: JoinMode::CancelOnFalse,
                    fork_mode: ForkMode::Inline,
                    spec_arm_mask: 0,
                    guard: None,
                    forwarded_inputs: &[hp[0]],
                    branches: &[b0, b1],
                    branch_quanta: vec![
                        WorkQuantum::constant(1, 2, 0),
                        WorkQuantum::constant(1, 2, 0),
                    ],
                    out_facts: &[EdgeFact::unknown()],
                    spec_mem_headroom_pct: 0,
                    cryptosafe: false,
                },
                sp,
            )
            .expect("pf");
        b.set_region_results(hbody, &houts).expect("hr");
        if is_poly {
            let (mfid, mbody, mp) = b
                .begin_function(
                    interner.intern("call_poly_cof"),
                    &[ParamSpec::typed(None, ZirType::State(p_a))],
                    true,
                    sp,
                )
                .expect("main");
            b.set_entry(mfid);
            let (_, couts) = b
                .emit_apply(
                    mbody,
                    ApplyTarget::Direct(hfid),
                    &[mp[0]],
                    &[EdgeFact::unknown()],
                    sp,
                )
                .expect("apply");
            b.set_region_results(mbody, &couts).expect("mr");
        }
        assert!(matches!(
            validate_module(&b.finish()),
            Err(ZirError::PortStateViolation { .. })
        ));
    }

    // 5. ParFork fn-with-State transfer mismatch (check_fn_state_transfer error path).
    {
        let mut b = ModuleBuilder::new();
        let fn_state_ty = ZirType::Function {
            params: vec![ZirType::State(p_a)],
            results: vec![ZirType::Int],
        };
        let (fid, body, ps) = b
            .begin_function(
                interner.intern("fn_state_mismatch"),
                &[ParamSpec::typed(None, fn_state_ty)],
                true,
                sp,
            )
            .expect("fn");
        b.set_entry(fid);
        let (b0, _) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec {
                    name: None,
                    fact: EdgeFact::unknown(),
                }],
            )
            .expect("b0");
        let k0 = c_int(&mut b, b0, 1).expect("helper");
        b.set_region_results(b0, &[k0]).expect("b0r");
        let (b1, _) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec {
                    name: None,
                    fact: EdgeFact::unknown(),
                }],
            )
            .expect("b1");
        let k1 = c_int(&mut b, b1, 2).expect("helper");
        b.set_region_results(b1, &[k1]).expect("b1r");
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
                    out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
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

    // 6. Linearity alias errors inside ParFork(All), SpeculativeSelect (cond, pre-used cond, arm),
    //    and DagSchedule (outer alias + duplicate OuterInput(0)).
    for case in [
        "pf_all_alias",
        "spec_cond_alias",
        "spec_cond_preused",
        "spec_arm_alias",
        "dag_outer_alias",
        "dag_dup_outer_in",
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
        match case {
            "pf_all_alias" => {
                let (b0, p0) = b
                    .create_region(
                        RegionKind::ParForkBranch,
                        &[ParamSpec::typed(None, ZirType::State(p_a))],
                    )
                    .expect("b0");
                let _ = add_push(&mut b, b0, p_a, p0[0]).expect("helper");
                b.set_region_results(b0, &[p0[0]]).expect("b0r");
                let (b1, _) = b
                    .create_region(
                        RegionKind::ParForkBranch,
                        &[ParamSpec::typed(None, ZirType::State(p_a))],
                    )
                    .expect("b1");
                let k1 = c_int(&mut b, b1, 1).expect("helper");
                b.set_region_results(b1, &[k1]).expect("b1r");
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
                                EdgeFact::typed(ZirType::Int),
                            ],
                            spec_mem_headroom_pct: 0,
                            cryptosafe: false,
                        },
                        sp,
                    )
                    .expect("pf");
                b.set_region_results(body, &outs).expect("br");
            }
            "spec_cond_alias" | "spec_cond_preused" | "spec_arm_alias" => {
                if case == "spec_cond_preused" {
                    let _ = add_push(&mut b, body, p_a, ps[0]).expect("helper");
                }
                let (cb, cp) = b
                    .create_region(
                        RegionKind::ParForkBranch,
                        &[ParamSpec::typed(None, ZirType::State(p_a))],
                    )
                    .expect("cb");
                if case == "spec_cond_alias" || case == "spec_cond_preused" {
                    let _ = add_push(&mut b, cb, p_a, cp[0]).expect("helper");
                }
                let ct = c_bool(&mut b, cb, true).expect("helper");
                if case == "spec_cond_alias" {
                    let _ = add_push(&mut b, cb, p_a, cp[0]).expect("helper");
                }
                b.set_region_results(cb, &[ct]).expect("cbr");
                let (a0, a0p) = b
                    .create_region(
                        RegionKind::ParForkBranch,
                        &[ParamSpec::typed(None, ZirType::State(p_a))],
                    )
                    .expect("a0");
                let a0_res = if case == "spec_arm_alias" {
                    let _ = add_push(&mut b, a0, p_a, a0p[0]).expect("helper");
                    a0p[0]
                } else {
                    c_int(&mut b, a0, 1).expect("helper")
                };
                b.set_region_results(a0, &[a0_res]).expect("a0r");
                let (a1, a1p) = b
                    .create_region(
                        RegionKind::ParForkBranch,
                        &[ParamSpec::typed(None, ZirType::State(p_a))],
                    )
                    .expect("a1");
                let a1_res = if case == "spec_arm_alias" {
                    a1p[0]
                } else {
                    c_int(&mut b, a1, 2).expect("helper")
                };
                b.set_region_results(a1, &[a1_res]).expect("a1r");
                let out_ty = if case == "spec_arm_alias" {
                    ZirType::State(p_a)
                } else {
                    ZirType::Int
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
            }
            _ => {
                let is_dup = case == "dag_dup_outer_in";
                let (c0, c0p) = if is_dup {
                    b.create_region(
                        RegionKind::DagChunk,
                        &[
                            ParamSpec::typed(None, ZirType::State(p_a)),
                            ParamSpec::typed(None, ZirType::State(p_a)),
                        ],
                    )
                    .expect("c0")
                } else {
                    b.create_region(RegionKind::DagChunk, &[]).expect("c0")
                };
                let c0_res = if is_dup {
                    let _ = add_push(&mut b, c0, p_a, c0p[0]).expect("helper");
                    add_push(&mut b, c0, p_a, c0p[1]).expect("helper")
                } else {
                    let _ = add_push(&mut b, c0, p_a, ps[0]).expect("helper");
                    ps[0]
                };
                b.set_region_results(c0, &[c0_res]).expect("c0r");
                let (c1, c1p) = b
                    .create_region(
                        RegionKind::DagChunk,
                        &[ParamSpec::typed(None, ZirType::State(p_a))],
                    )
                    .expect("c1");
                b.set_region_results(c1, &[c1p[0]]).expect("c1r");
                let (_, outs) = b
                    .emit_dag_schedule(
                        body,
                        DagScheduleEmitSpec {
                            fork_mode: ForkMode::Inline,
                            guard: None,
                            outer_inputs: &[ps[0]],
                            chunks: vec![
                                DagChunkMeta {
                                    region: c0,
                                    quantum: WorkQuantum::constant(1, 2, 0),
                                    heft_rank: 20,
                                    lpt_rank: 20,
                                    heft_lane: 0,
                                    input_sources: if is_dup {
                                        vec![
                                            DagInputSource::OuterInput(0),
                                            DagInputSource::OuterInput(0),
                                        ]
                                    } else {
                                        vec![]
                                    },
                                    result_count: 1,
                                },
                                DagChunkMeta {
                                    region: c1,
                                    quantum: WorkQuantum::constant(1, 2, 0),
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
                            out_facts: &[EdgeFact::typed(ZirType::State(p_a))],
                        },
                        sp,
                    )
                    .expect("dag");
                b.set_region_results(body, &outs).expect("br");
            }
        }
        assert!(
            matches!(
                validate_module(&b.finish()),
                Err(ZirError::PortStateViolation { .. })
            ),
            "case `{case}` must fail with PortStateViolation"
        );
    }
}

#[test]
fn p0_5_validate_must_consume_cancel_on_false_and_dag_mismatched_export() {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let tag_a = interner.intern("TxnA");
    let tag_b = interner.intern("TxnB");
    let commit_sym = interner.intern("commit");
    let specs = [
        make_spec(tag_a, commit_sym, "must commit TxnA"),
        make_spec(tag_b, commit_sym, "must commit TxnB"),
    ];

    // 1. ParFork(CancelOnFalse): branch 0 returns State(tag_a), but ParFork output is Bool ->
    //    `out_idx = 0`, `ctx.spec_of(outs[0]) != Some(0)` -> UnconsumedAtExit!
    {
        let mut b = ModuleBuilder::new();
        let (fid, body, ps) = b
            .begin_function(
                interner.intern("cancel_on_false_ret_tok"),
                &[ParamSpec::typed(None, ZirType::State(tag_a))],
                true,
                sp,
            )
            .expect("fn");
        b.set_entry(fid);
        let (b0, p0) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec::typed(None, ZirType::State(tag_a))],
            )
            .expect("b0");
        b.set_region_results(b0, &[p0[0]]).expect("b0r");
        let (b1, _) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec::typed(None, ZirType::State(tag_a))],
            )
            .expect("b1");
        let bt = c_bool(&mut b, b1, true).expect("helper");
        b.set_region_results(b1, &[bt]).expect("b1r");
        let (_, outs) = b
            .emit_par_fork(
                body,
                ParForkEmitSpec {
                    join_mode: JoinMode::CancelOnFalse,
                    fork_mode: ForkMode::Inline,
                    spec_arm_mask: 0,
                    guard: None,
                    forwarded_inputs: &[ps[0]],
                    branches: &[b0, b1],
                    branch_quanta: vec![
                        WorkQuantum::constant(1, 2, 0),
                        WorkQuantum::constant(1, 2, 0),
                    ],
                    out_facts: &[EdgeFact::typed(ZirType::Bool)],
                    spec_mem_headroom_pct: 0,
                    cryptosafe: false,
                },
                sp,
            )
            .expect("pf");
        b.set_region_results(body, &outs).expect("br");
        let errs = validate_must_consume(&b.finish(), &specs).expect_err("cancel_on_false");
        assert!(
            errs.iter()
                .any(|e| e.kind == ConsumeViolationKind::UnconsumedAtExit)
        );
    }

    // 2. DagSchedule exports chunk 0's State(tag_a) into an output typed State(tag_b) ->
    //    `ctx.spec_of(outs[0]) == Some(1) != Some(0)` -> UnconsumedAtExit!
    {
        let mut b = ModuleBuilder::new();
        let (fid, body, ps) = b
            .begin_function(
                interner.intern("dag_mismatched_export"),
                &[ParamSpec::typed(None, ZirType::State(tag_a))],
                true,
                sp,
            )
            .expect("fn");
        b.set_entry(fid);
        let (c0, c0p) = b
            .create_region(
                RegionKind::DagChunk,
                &[ParamSpec::typed(None, ZirType::State(tag_a))],
            )
            .expect("c0");
        b.set_region_results(c0, &[c0p[0]]).expect("c0r");
        let (_, outs) = b
            .emit_dag_schedule(
                body,
                DagScheduleEmitSpec {
                    fork_mode: ForkMode::Inline,
                    guard: None,
                    outer_inputs: &[ps[0]],
                    chunks: vec![DagChunkMeta {
                        region: c0,
                        quantum: WorkQuantum::constant(1, 2, 0),
                        heft_rank: 10,
                        lpt_rank: 10,
                        heft_lane: 0,
                        input_sources: vec![DagInputSource::OuterInput(0)],
                        result_count: 1,
                    }],
                    edges: vec![],
                    output_sources: vec![(0, 0)],
                    out_facts: &[EdgeFact::typed(ZirType::State(tag_b))],
                },
                sp,
            )
            .expect("dag");
        b.set_region_results(body, &outs).expect("br");
        let errs = validate_must_consume(&b.finish(), &specs).expect_err("dag_mismatched_export");
        assert!(
            errs.iter()
                .any(|e| e.kind == ConsumeViolationKind::UnconsumedAtExit)
        );
    }
}
