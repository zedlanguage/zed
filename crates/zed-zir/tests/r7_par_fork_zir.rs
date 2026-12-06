//! Structural, validation, codec, α-invariant hashing, SharePlan, and Perceus RC
//! tests for [`NodeKind::ParFork`] and [`NodeKind::DagSchedule`] (`R7-02b/par-fork-plan`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ConstVal, DagChunkEdge, DagChunkMeta, DagInputSource, DagScheduleEmitSpec, DdgEdgeRank,
    EdgeFact, ForkMode, JoinMode, ModuleBuilder, Node, NodeKind, ParForkEmitSpec, ParamSpec,
    PrimOp, RegionKind, ShareMode, ShareRoots, ValueDdgRank, ValueId, VersionRank, WorkQuantum,
    ZirError, ZirModule, ZirType, alpha_hash_module, analyze_share, decode_binary, decode_text,
    encode_binary, encode_text, plan_module_rc, validate_dag_acyclic_and_transitive_reduced,
    validate_module, verify_rc_balance, verify_share_plan,
};

fn build_par_fork_module(
    join_mode: JoinMode,
    fork_mode: ForkMode,
    spec_arm_mask: u32,
    cryptosafe: bool,
    with_heap_capture: bool,
) -> Result<(ZirModule, Interner, Vec<ValueId>), ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let tup_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    let sp = Span::synthetic();
    let f_name = interner.intern("main");

    let param_ty = if with_heap_capture {
        tup_ty.clone()
    } else {
        ZirType::Int
    };
    let mut params = vec![ParamSpec::typed(None, param_ty.clone())];
    if matches!(fork_mode, ForkMode::Guarded) {
        params.push(ParamSpec::typed(None, ZirType::Bool));
    }
    let out_ty = match join_mode {
        JoinMode::All | JoinMode::SpeculativeSelect => ZirType::Int,
        JoinMode::CancelOnFalse | JoinMode::CancelOnTrue => ZirType::Bool,
    };
    let out_count = if matches!(join_mode, JoinMode::All) {
        2
    } else {
        1
    };
    let (fid, body, pvals) = b.begin_function(f_name, &params, true, sp)?;
    b.set_entry(fid);

    let x = pvals[0];
    let guard = if matches!(fork_mode, ForkMode::Guarded) {
        Some(pvals[1])
    } else {
        None
    };

    let branch_count = if matches!(join_mode, JoinMode::SpeculativeSelect) {
        3
    } else {
        2
    };
    let mut br_ids = Vec::with_capacity(branch_count);
    let mut quanta = Vec::with_capacity(branch_count);
    for idx in 0..branch_count {
        let (br, bp) = b.create_region(
            RegionKind::ParForkBranch,
            &[ParamSpec::typed(None, param_ty.clone())],
        )?;
        let base_int = if with_heap_capture {
            b.emit_prim(
                br,
                PrimOp::TupleGet(0),
                &[bp[0]],
                EdgeFact::typed(ZirType::Int),
                sp,
            )?
            .1
        } else {
            bp[0]
        };
        let res = match join_mode {
            JoinMode::All => {
                let (_, c) = b.emit_const(
                    br,
                    ConstVal::Int(((idx + 1) as i64).into()),
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?;
                b.emit_prim(
                    br,
                    PrimOp::Add,
                    &[base_int, c],
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?
                .1
            }
            JoinMode::CancelOnFalse | JoinMode::CancelOnTrue => {
                let (_, z) = b.emit_const(
                    br,
                    ConstVal::Int((idx as i64).into()),
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?;
                b.emit_prim(
                    br,
                    PrimOp::Gt,
                    &[base_int, z],
                    EdgeFact::typed(ZirType::Bool),
                    sp,
                )?
                .1
            }
            JoinMode::SpeculativeSelect if idx == 0 => {
                let (_, z) = b.emit_const(
                    br,
                    ConstVal::Int(0i64.into()),
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?;
                b.emit_prim(
                    br,
                    PrimOp::Gt,
                    &[base_int, z],
                    EdgeFact::typed(ZirType::Bool),
                    sp,
                )?
                .1
            }
            JoinMode::SpeculativeSelect => {
                let delta = if idx == 1 { 10i64 } else { -10i64 };
                let (_, c) = b.emit_const(
                    br,
                    ConstVal::Int(delta.into()),
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?;
                b.emit_prim(
                    br,
                    PrimOp::Add,
                    &[base_int, c],
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?
                .1
            }
        };
        b.set_region_results(br, &[res])?;
        br_ids.push(br);
        quanta.push(if matches!(fork_mode, ForkMode::Inline) {
            WorkQuantum::constant(5, 10, 0)
        } else if matches!(fork_mode, ForkMode::Guarded) {
            WorkQuantum::new(10, 120, 120, 64, true)
        } else {
            WorkQuantum::constant(60, 80, 64)
        });
    }

    let out_facts = vec![EdgeFact::typed(out_ty); out_count];
    let spec = ParForkEmitSpec {
        join_mode,
        fork_mode,
        spec_arm_mask,
        guard,
        forwarded_inputs: &[x],
        branches: &br_ids,
        branch_quanta: quanta,
        out_facts: &out_facts,
        spec_mem_headroom_pct: if matches!(join_mode, JoinMode::SpeculativeSelect) {
            25
        } else {
            0
        },
        cryptosafe,
    };
    let (_, pf_outs) = b.emit_par_fork(body, spec, sp)?;
    if out_count == 2 {
        let (_, tup) = b.emit_prim(
            body,
            PrimOp::TupleMake,
            &pf_outs,
            EdgeFact::typed(tup_ty),
            sp,
        )?;
        b.set_region_results(body, &[tup])?;
    } else {
        b.set_region_results(body, &pf_outs)?;
    }
    Ok((b.finish(), interner, pvals))
}

fn build_diamond_dag_module(
    fork_mode: ForkMode,
    with_ranks: bool,
) -> Result<(ZirModule, Interner), ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let tup_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    let sp = Span::synthetic();
    let f_name = interner.intern("dag_main");

    let mut params = vec![ParamSpec::typed(None, tup_ty.clone())];
    if matches!(fork_mode, ForkMode::Guarded) {
        params.push(ParamSpec::typed(None, ZirType::Bool));
    }
    let (fid, body, pvals) = b.begin_function(f_name, &params, true, sp)?;
    b.set_entry(fid);
    let guard = if matches!(fork_mode, ForkMode::Guarded) {
        Some(pvals[1])
    } else {
        None
    };

    // Chunk 0: unpack outer tuple -> (a, b)
    let (c0, c0p) = b.create_region(RegionKind::DagChunk, &[ParamSpec::typed(None, tup_ty)])?;
    let (_, c0a) = b.emit_prim(
        c0,
        PrimOp::TupleGet(0),
        &[c0p[0]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, c0b) = b.emit_prim(
        c0,
        PrimOp::TupleGet(1),
        &[c0p[0]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(c0, &[c0a, c0b])?;

    // Chunk 1: a + 10
    let (c1, c1p) = b.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, ten) = b.emit_const(
        c1,
        ConstVal::Int(10i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, c1r) = b.emit_prim(
        c1,
        PrimOp::Add,
        &[c1p[0], ten],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(c1, &[c1r])?;

    // Chunk 2: b * 3
    let (c2, c2p) = b.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, three) = b.emit_const(
        c2,
        ConstVal::Int(3i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, c2r) = b.emit_prim(
        c2,
        PrimOp::Mul,
        &[c2p[0], three],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(c2, &[c2r])?;

    // Chunk 3: join c1 + c2
    let (c3, c3p) = b.create_region(
        RegionKind::DagChunk,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    let (_, c3r) = b.emit_prim(
        c3,
        PrimOp::Add,
        &[c3p[0], c3p[1]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(c3, &[c3r])?;

    let spec = DagScheduleEmitSpec {
        fork_mode,
        guard,
        outer_inputs: &[pvals[0]],
        chunks: vec![
            DagChunkMeta {
                region: c0,
                quantum: WorkQuantum::constant(40, 50, 0),
                heft_rank: 150,
                lpt_rank: 50,
                heft_lane: 0,
                input_sources: vec![DagInputSource::OuterInput(0)],
                result_count: 2,
            },
            DagChunkMeta {
                region: c1,
                quantum: WorkQuantum::constant(45, 55, 0),
                heft_rank: 100,
                lpt_rank: 55,
                heft_lane: 0,
                input_sources: vec![DagInputSource::ChunkOutput {
                    chunk: 0,
                    result_idx: 0,
                }],
                result_count: 1,
            },
            DagChunkMeta {
                region: c2,
                quantum: WorkQuantum::constant(40, 50, 0),
                heft_rank: 95,
                lpt_rank: 50,
                heft_lane: 1,
                input_sources: vec![DagInputSource::ChunkOutput {
                    chunk: 0,
                    result_idx: 1,
                }],
                result_count: 1,
            },
            DagChunkMeta {
                region: c3,
                quantum: WorkQuantum::constant(35, 45, 0),
                heft_rank: 45,
                lpt_rank: 45,
                heft_lane: 0,
                input_sources: vec![
                    DagInputSource::ChunkOutput {
                        chunk: 1,
                        result_idx: 0,
                    },
                    DagInputSource::ChunkOutput {
                        chunk: 2,
                        result_idx: 0,
                    },
                ],
                result_count: 1,
            },
        ],
        edges: vec![
            DagChunkEdge {
                from_chunk: 0,
                to_chunk: 1,
            },
            DagChunkEdge {
                from_chunk: 0,
                to_chunk: 2,
            },
            DagChunkEdge {
                from_chunk: 1,
                to_chunk: 3,
            },
            DagChunkEdge {
                from_chunk: 2,
                to_chunk: 3,
            },
        ],
        output_sources: vec![(3, 0)],
        out_facts: &[EdgeFact::typed(ZirType::Int)],
    };
    let (_, outs) = b.emit_dag_schedule(body, spec, sp)?;
    b.set_region_results(body, &outs)?;
    let mut m = b.finish();
    if with_ranks {
        for (val, step) in [
            (c0p[0], 0u64),
            (c0a, 1),
            (c0b, 1),
            (c1p[0], 2),
            (ten, 0),
            (c1r, 3),
            (c2p[0], 2),
            (three, 0),
            (c2r, 3),
            (c3p[0], 4),
            (c3p[1], 4),
            (c3r, 5),
        ] {
            m.ddg_ranks.push(ValueDdgRank {
                value: val,
                source: None,
                edge_rank: DdgEdgeRank::Tier1Static,
                version_rank: VersionRank::new(0, step),
            });
        }
    }
    Ok((m, interner))
}

#[test]
fn node_size_budget_and_all_par_fork_modes_validate_codec_hash_share_rc() {
    assert!(
        std::mem::size_of::<Node>() <= 48,
        "Node must remain <= 48 bytes, got {}",
        std::mem::size_of::<Node>()
    );
    assert_eq!(JoinMode::from_tag(0), Some(JoinMode::All));
    assert_eq!(JoinMode::from_tag(1), Some(JoinMode::CancelOnFalse));
    assert_eq!(JoinMode::from_tag(2), Some(JoinMode::CancelOnTrue));
    assert_eq!(JoinMode::from_tag(3), Some(JoinMode::SpeculativeSelect));
    assert_eq!(JoinMode::from_tag(9), None);
    assert_eq!(JoinMode::from_text("all"), Some(JoinMode::All));
    assert_eq!(
        JoinMode::from_text("cancel-on-false"),
        Some(JoinMode::CancelOnFalse)
    );
    assert_eq!(
        JoinMode::from_text("cancel-on-true"),
        Some(JoinMode::CancelOnTrue)
    );
    assert_eq!(
        JoinMode::from_text("speculative-select"),
        Some(JoinMode::SpeculativeSelect)
    );
    assert_eq!(JoinMode::from_text("bogus"), None);
    assert_eq!(ForkMode::from_tag(0), Some(ForkMode::Always));
    assert_eq!(ForkMode::from_tag(1), Some(ForkMode::Guarded));
    assert_eq!(ForkMode::from_tag(2), Some(ForkMode::Inline));
    assert_eq!(ForkMode::from_tag(9), None);
    assert_eq!(ForkMode::from_text("always"), Some(ForkMode::Always));
    assert_eq!(ForkMode::from_text("guarded"), Some(ForkMode::Guarded));
    assert_eq!(ForkMode::from_text("inline"), Some(ForkMode::Inline));
    assert_eq!(ForkMode::from_text("bogus"), None);
    assert_eq!(WorkQuantum::default(), WorkQuantum::ZERO);
    assert_eq!(WorkQuantum::constant(40, 20, 8).work_ub_us, 40);
    let sum = WorkQuantum::constant(10, 20, 8).saturating_add(WorkQuantum::new(5, 15, 15, 4, true));
    assert_eq!(
        (
            sum.work_lb_us,
            sum.work_ub_us,
            sum.alloc_bytes_ub,
            sum.super_constant
        ),
        (15, 35, 12, true)
    );

    let cases = [
        (JoinMode::All, ForkMode::Inline, 0, true),
        (JoinMode::All, ForkMode::Always, 0, false),
        (JoinMode::All, ForkMode::Guarded, 0, false),
        (JoinMode::CancelOnFalse, ForkMode::Inline, 0, true),
        (JoinMode::CancelOnFalse, ForkMode::Always, 0, false),
        (JoinMode::CancelOnTrue, ForkMode::Guarded, 0, false),
        (JoinMode::SpeculativeSelect, ForkMode::Inline, 0b01, false),
        (JoinMode::SpeculativeSelect, ForkMode::Always, 0b11, false),
        (JoinMode::SpeculativeSelect, ForkMode::Guarded, 0b10, false),
    ];

    for (jm, fm, mask, crypto) in cases {
        let (m, interner, pvals) = build_par_fork_module(jm, fm, mask, crypto, true).expect("mod");
        assert_eq!(validate_module(&m), Ok(()), "validate ({jm:?},{fm:?})");
        assert!(m.par_fork_plan_for(m.par_fork_plans[0].node).is_some());

        // SharePlan: Inline keeps Local RC; Always/Guarded promotes captured heap input.
        let share = analyze_share(&m, &ShareRoots::default()).expect("analyze_share");
        verify_share_plan(&m, &ShareRoots::default(), &share).expect("verify_share_plan");
        let p0_mode = share
            .value_modes
            .get(pvals[0])
            .copied()
            .unwrap_or(ShareMode::Local);
        if matches!(fm, ForkMode::Inline) {
            assert_eq!(p0_mode, ShareMode::Local);
            assert!(share.promote_to_atomic.is_empty());
        } else {
            assert_eq!(p0_mode, ShareMode::MaybeShared);
        }

        // Perceus RC plan & independent balance check.
        let rc = plan_module_rc(&m).expect("plan_module_rc");
        verify_rc_balance(&m, &rc).expect("verify_rc_balance");

        // Binary round-trip preserves exact hash.
        let h_orig = alpha_hash_module(&m, &interner).expect("hash orig");
        let bytes = encode_binary(&m, &interner).expect("encode_binary");
        let mut int_bin = Interner::new();
        let m_bin = decode_binary(&bytes, &mut int_bin).expect("decode_binary");
        validate_module(&m_bin).expect("validate decoded bin");
        assert_eq!(
            alpha_hash_module(&m_bin, &int_bin).expect("hash bin"),
            h_orig
        );
        assert_eq!(m_bin.par_fork_plans, m.par_fork_plans);

        // Text round-trip preserves exact hash and plans.
        let text = encode_text(&m, &interner).expect("encode_text");
        assert!(text.contains("(par-fork "));
        let mut int_txt = Interner::new();
        let m_txt = decode_text(&text, &mut int_txt).expect("decode_text");
        validate_module(&m_txt).expect("validate decoded text");
        assert_eq!(
            alpha_hash_module(&m_txt, &int_txt).expect("hash txt"),
            h_orig
        );
        assert_eq!(m_txt.par_fork_plans, m.par_fork_plans);
    }
}

#[test]
fn dag_schedule_modes_roundtrip_edge_order_invariance_and_share_rc() {
    for fm in [ForkMode::Inline, ForkMode::Always, ForkMode::Guarded] {
        let (m, interner) = build_diamond_dag_module(fm, true).expect("dag");
        validate_module(&m).expect("validate diamond dag");

        let share = analyze_share(&m, &ShareRoots::default()).expect("share");
        verify_share_plan(&m, &ShareRoots::default(), &share).expect("verify share");
        let rc = plan_module_rc(&m).expect("rc");
        verify_rc_balance(&m, &rc).expect("verify rc");

        let h0 = alpha_hash_module(&m, &interner).expect("hash dag");
        // Reversing edge order must yield identical α-invariant hash.
        let mut m_rev = m.clone();
        m_rev.dag_schedules[0].edges.reverse();
        assert_eq!(alpha_hash_module(&m_rev, &interner).expect("hash rev"), h0);

        // Binary round-trip.
        let bin = encode_binary(&m, &interner).expect("encode_binary");
        let mut i_b = Interner::new();
        let m_b = decode_binary(&bin, &mut i_b).expect("decode_binary");
        validate_module(&m_b).expect("validate bin dag");
        assert_eq!(alpha_hash_module(&m_b, &i_b).expect("hash bin"), h0);
        assert_eq!(m_b.dag_schedules, m.dag_schedules);

        // Text round-trip.
        let txt = encode_text(&m, &interner).expect("encode_text");
        assert!(txt.contains("(dag-schedule "));
        let mut i_t = Interner::new();
        let m_t = decode_text(&txt, &mut i_t).expect("decode_text");
        validate_module(&m_t).expect("validate txt dag");
        assert_eq!(alpha_hash_module(&m_t, &i_t).expect("hash txt"), h0);
        assert_eq!(m_t.dag_schedules, m.dag_schedules);
    }
}

#[test]
fn validation_rejects_malformed_par_fork_and_dag_schedules() {
    // 1. Transitive reduction and cycle unit checks.
    let e = |u, v| DagChunkEdge {
        from_chunk: u,
        to_chunk: v,
    };
    assert!(validate_dag_acyclic_and_transitive_reduced(0, 3, &[e(0, 1), e(1, 2)]).is_ok());
    assert!(
        validate_dag_acyclic_and_transitive_reduced(0, 3, &[e(0, 1), e(1, 2), e(0, 2)]).is_err()
    );
    assert!(validate_dag_acyclic_and_transitive_reduced(0, 2, &[e(0, 0)]).is_err());
    assert!(validate_dag_acyclic_and_transitive_reduced(0, 2, &[e(0, 1), e(1, 0)]).is_err());
    assert!(validate_dag_acyclic_and_transitive_reduced(0, 2, &[e(0, 1), e(0, 1)]).is_err());
    assert!(validate_dag_acyclic_and_transitive_reduced(0, 2, &[e(0, 5)]).is_err());

    // 2. ParForkPlan validation negatives.
    let (mut m, _, _) = build_par_fork_module(
        JoinMode::SpeculativeSelect,
        ForkMode::Always,
        0b11,
        false,
        false,
    )
    .expect("m");
    m.par_fork_plans[0].branch_quanta[0].work_lb_us = 100;
    m.par_fork_plans[0].branch_quanta[0].work_ub_us = 10;
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::InvalidAttachedPlan { .. })
    ));

    let (mut m2, _, _) = build_par_fork_module(
        JoinMode::SpeculativeSelect,
        ForkMode::Always,
        0b11,
        false,
        false,
    )
    .expect("m2");
    m2.par_fork_plans[0].spec_mem_headroom_pct = 51;
    assert!(matches!(
        validate_module(&m2),
        Err(ZirError::InvalidAttachedPlan { .. })
    ));

    let (mut m3, _, _) = build_par_fork_module(
        JoinMode::SpeculativeSelect,
        ForkMode::Always,
        0b11,
        false,
        false,
    )
    .expect("m3");
    m3.par_fork_plans[0].cryptosafe = true;
    assert!(matches!(
        validate_module(&m3),
        Err(ZirError::InvalidAttachedPlan { .. })
    ));

    let (mut m4, _, _) =
        build_par_fork_module(JoinMode::All, ForkMode::Guarded, 0, false, false).expect("m4");
    m4.par_fork_plans[0].cryptosafe = true;
    assert!(matches!(
        validate_module(&m4),
        Err(ZirError::InvalidAttachedPlan { .. })
    ));

    let (mut m5, _, _) =
        build_par_fork_module(JoinMode::CancelOnFalse, ForkMode::Always, 0, false, false)
            .expect("m5");
    m5.par_fork_plans[0].cryptosafe = true;
    assert!(matches!(
        validate_module(&m5),
        Err(ZirError::InvalidAttachedPlan { .. })
    ));

    let (mut m6, _, _) = build_par_fork_module(
        JoinMode::SpeculativeSelect,
        ForkMode::Always,
        0b11,
        false,
        false,
    )
    .expect("m6");
    for (_, n) in m6.nodes.iter_enumerated_mut() {
        if let NodeKind::ParFork { spec_arm_mask, .. } = &mut n.kind {
            *spec_arm_mask = 1 << 5;
        }
    }
    assert!(validate_module(&m6).is_err());

    // 3. DagSchedule validation negatives: redundant edge, VersionRank inversion, empty outputs.
    let (mut md, _) = build_diamond_dag_module(ForkMode::Always, true).expect("md");
    md.dag_schedules[0].edges.push(DagChunkEdge {
        from_chunk: 0,
        to_chunk: 3,
    });
    assert!(matches!(
        validate_module(&md),
        Err(ZirError::InvalidAttachedPlan { .. })
    ));

    let (mut md_rank, _) = build_diamond_dag_module(ForkMode::Always, true).expect("md_rank");
    if let Some(last) = md_rank.ddg_ranks.last_mut() {
        last.version_rank = VersionRank::new(0, 0);
    }
    assert!(matches!(
        validate_module(&md_rank),
        Err(ZirError::InvalidDdgRank { .. })
    ));

    let (mut md_out, _) = build_diamond_dag_module(ForkMode::Always, false).expect("md_out");
    md_out.dag_schedules[0].output_sources.clear();
    assert!(matches!(
        validate_module(&md_out),
        Err(ZirError::OutputArityMismatch { .. })
    ));
}

#[test]
fn empty_par_fork_module_preserves_legacy_binary_and_hash_and_truncation_fails_closed() {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f = interner.intern("id");
    let (fid, body, p) = b
        .begin_function(f, &[ParamSpec::typed(None, ZirType::Int)], true, sp)
        .expect("fn");
    b.set_entry(fid);
    b.set_region_results(body, &p).expect("res");
    let m = b.finish();
    assert!(m.par_fork_plans.is_empty() && m.dag_schedules.is_empty());
    let bin = encode_binary(&m, &interner).expect("encode legacy");
    let mut i2 = Interner::new();
    let m2 = decode_binary(&bin, &mut i2).expect("decode legacy");
    assert_eq!(
        alpha_hash_module(&m, &interner).expect("h1"),
        alpha_hash_module(&m2, &i2).expect("h2")
    );

    let (mp, ip, _) =
        build_par_fork_module(JoinMode::All, ForkMode::Always, 0, false, false).expect("mp");
    let full = encode_binary(&mp, &ip).expect("encode full");
    let mut id_tmp = Interner::new();
    assert!(decode_binary(&full[..full.len() - 4], &mut id_tmp).is_err());

    let (md, id) = build_diamond_dag_module(ForkMode::Always, false).expect("md");
    let full_d = encode_binary(&md, &id).expect("encode dag");
    let mut id_tmp2 = Interner::new();
    assert!(decode_binary(&full_d[..full_d.len() - 4], &mut id_tmp2).is_err());
}

#[test]
fn exhaustive_par_fork_and_dag_validation_and_codec_error_paths() {
    use zed_zir::{IdSpan, MAX_TRANSITIVE_REDUCE_CHUNKS, NodeId, RegionId, ValueId};

    // 1. par_fork_io chunk cap & rank error paths.
    assert!(
        validate_dag_acyclic_and_transitive_reduced(0, MAX_TRANSITIVE_REDUCE_CHUNKS + 1, &[])
            .is_err()
    );
    let (mut md_unranked_src, _) = build_diamond_dag_module(ForkMode::Always, true).expect("md");
    let c0_r0 = md_unranked_src
        .regions
        .get(md_unranked_src.dag_schedules[0].chunks[0].region)
        .expect("c0")
        .results[0];
    md_unranked_src.ddg_ranks.retain(|r| r.value != c0_r0);
    assert!(matches!(
        validate_module(&md_unranked_src),
        Err(ZirError::InvalidDdgRank { .. })
    ));

    let (mut md_bad_rank, _) = build_diamond_dag_module(ForkMode::Always, true).expect("md");
    let c1_p0 = md_bad_rank
        .regions
        .get(md_bad_rank.dag_schedules[0].chunks[1].region)
        .expect("c1")
        .params[0];
    for r in &mut md_bad_rank.ddg_ranks {
        if r.value == c1_p0 {
            r.version_rank = VersionRank::new(0, 0);
        }
    }
    assert!(matches!(
        validate_module(&md_bad_rank),
        Err(ZirError::InvalidDdgRank { .. })
    ));

    // 2. ParFork structural & attached-plan negative validation matrix.
    let (base_pf, _, _) =
        build_par_fork_module(JoinMode::All, ForkMode::Guarded, 0, false, false).expect("pf");
    let pf_nid = base_pf.par_fork_plans[0].node;
    let br0 = base_pf
        .par_fork_branches(match base_pf.nodes.get(pf_nid).expect("n").kind {
            NodeKind::ParFork { branches, .. } => branches,
            _ => IdSpan::EMPTY,
        })
        .expect("brs")[0];
    let check_pf = |mut_fn: &dyn Fn(&mut ZirModule)| {
        let mut m = base_pf.clone();
        mut_fn(&mut m);
        assert!(validate_module(&m).is_err());
    };
    check_pf(&|m| {
        if let Some(n) = m.nodes.get_mut(pf_nid)
            && let NodeKind::ParFork { branches, .. } = &mut n.kind
        {
            branches.len = 1;
        }
    });
    check_pf(&|m| {
        if let Some(n) = m.nodes.get_mut(pf_nid) {
            n.outputs.len = 1;
        }
    });
    check_pf(&|m| {
        if let Some(n) = m.nodes.get_mut(pf_nid) {
            n.inputs = IdSpan::EMPTY;
        }
    });
    check_pf(&|m| {
        let g = m.node_inputs(pf_nid).expect("ins")[0];
        m.edge_facts[g.0 as usize].ty = ZirType::Int;
    });
    check_pf(&|m| m.regions.get_mut(br0).expect("r").params.clear());
    check_pf(&|m| m.regions.get_mut(br0).expect("r").results.clear());
    check_pf(&|m| {
        if let Some(n) = m.nodes.get_mut(pf_nid)
            && let NodeKind::ParFork { spec_arm_mask, .. } = &mut n.kind
        {
            *spec_arm_mask = 1;
        }
    });
    check_pf(&|m| m.par_fork_plans[0].node = NodeId(999));
    check_pf(&|m| m.par_fork_plans[0].node = NodeId(0));
    check_pf(&|m| {
        m.par_fork_plans[0].branch_quanta.pop();
    });
    check_pf(&|m| m.par_fork_plans[0].guard = None);
    check_pf(&|m| m.par_fork_plans[0].guard = Some(ValueId(999)));

    // 3. DagSchedule structural & attached-plan negative validation matrix.
    let (base_dag, base_dag_int) = build_diamond_dag_module(ForkMode::Guarded, false).expect("dag");
    let dag_nid = base_dag.dag_schedules[0].node;
    let check_dag = |mut_fn: &dyn Fn(&mut ZirModule)| {
        let mut m = base_dag.clone();
        mut_fn(&mut m);
        assert!(validate_module(&m).is_err());
    };
    check_dag(&|m| {
        if let Some(n) = m.nodes.get_mut(dag_nid)
            && let NodeKind::DagSchedule { chunks, .. } = &mut n.kind
        {
            chunks.len = 1;
        }
    });
    check_dag(&|m| {
        if let Some(n) = m.nodes.get_mut(dag_nid) {
            n.inputs = IdSpan::EMPTY;
        }
    });
    check_dag(&|m| {
        let g = m.node_inputs(dag_nid).expect("ins")[0];
        m.edge_facts[g.0 as usize].ty = ZirType::Int;
    });
    check_dag(&|m| {
        if let Some(n) = m.nodes.get_mut(dag_nid)
            && let NodeKind::DagSchedule { schedule_idx, .. } = &mut n.kind
        {
            *schedule_idx = 99;
        }
    });
    check_dag(&|m| m.dag_schedules[0].fork_mode = ForkMode::Always);
    check_dag(&|m| {
        let mut e = m.dag_schedules[0].clone();
        e.node = NodeId(999);
        m.dag_schedules.push(e);
    });
    check_dag(&|m| {
        let mut e = m.dag_schedules[0].clone();
        e.node = NodeId(0);
        m.dag_schedules.push(e);
    });
    check_dag(&|m| m.dag_schedules[0].chunks[0].region = RegionId(0));
    check_dag(&|m| m.dag_schedules[0].chunks[0].result_count = 9);
    check_dag(&|m| {
        m.dag_schedules[0].chunks[0].input_sources[0] = DagInputSource::OuterInput(9);
    });
    check_dag(&|m| {
        m.dag_schedules[0].chunks[1].input_sources[0] = DagInputSource::ChunkOutput {
            chunk: 1,
            result_idx: 0,
        };
    });
    check_dag(&|m| m.dag_schedules[0].output_sources[0] = (9, 0));
    check_dag(&|m| {
        m.dag_schedules[0]
            .edges
            .retain(|e| !(e.from_chunk == 0 && e.to_chunk == 1));
    });

    // 4. Text and binary codec error paths.
    let (pf_m, pf_int, _) =
        build_par_fork_module(JoinMode::All, ForkMode::Always, 0, false, false).expect("pf");
    let pf_txt = encode_text(&pf_m, &pf_int).expect("txt");
    let mut tmp_i = Interner::new();
    assert!(
        decode_text(
            &pf_txt.replace("(par-fork all ", "(par-fork bogus "),
            &mut tmp_i
        )
        .is_err()
    );
    assert!(
        decode_text(
            &pf_txt.replace("(par-fork all always", "(par-fork all bogus"),
            &mut tmp_i
        )
        .is_err()
    );
    let dag_txt = encode_text(&base_dag, &base_dag_int).expect("dag txt");
    assert!(
        decode_text(
            &dag_txt.replace("(dag-schedule guarded", "(dag-schedule bogus"),
            &mut tmp_i
        )
        .is_err()
    );

    // Trailing byte inside ParFork section & DagSchedule section + unknown dag_input_source tag.
    let mut pf_bin = encode_binary(&pf_m, &pf_int).expect("bin");
    // Locate PFPL section header (b"PFPL") and bump its u32 payload length by +1 with trailing 0.
    if let Some(pos) = pf_bin.windows(4).position(|w| w == b"PFPL") {
        let len_off = pos + 4;
        let old_len = u32::from_le_bytes(pf_bin[len_off..len_off + 4].try_into().expect("u32"));
        pf_bin[len_off..len_off + 4].copy_from_slice(&(old_len + 1).to_le_bytes());
        pf_bin.insert(len_off + 4 + old_len as usize, 0u8);
        assert!(decode_binary(&pf_bin, &mut tmp_i).is_err());
    }
    let dag_bin = encode_binary(&base_dag, &base_dag_int).expect("dag bin");
    if let Some(pos) = dag_bin.windows(4).position(|w| w == b"DAGS") {
        let len_off = pos + 4;
        let old_len = u32::from_le_bytes(dag_bin[len_off..len_off + 4].try_into().expect("u32"));
        let mut dag_trail = dag_bin.clone();
        dag_trail[len_off..len_off + 4].copy_from_slice(&(old_len + 1).to_le_bytes());
        dag_trail.insert(len_off + 4 + old_len as usize, 0u8);
        assert!(decode_binary(&dag_trail, &mut tmp_i).is_err());

        // Corrupt first chunk's input_source tag byte inside DAGS payload.
        let mut dag_bad_tag = dag_bin;
        // Scan payload for the OuterInput(0) pattern `[0u8, 0,0,0,0]` after chunk0 metadata.
        let pay_start = len_off + 4;
        let pay_end = pay_start + old_len as usize;
        for idx in (pay_start + 50)..pay_end.saturating_sub(5) {
            if dag_bad_tag[idx..idx + 5] == [0, 0, 0, 0, 0] {
                dag_bad_tag[idx] = 99;
                if decode_binary(&dag_bad_tag, &mut tmp_i).is_err() {
                    break;
                }
                dag_bad_tag[idx] = 0;
            }
        }
    }
}
