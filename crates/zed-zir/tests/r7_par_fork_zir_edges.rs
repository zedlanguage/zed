//! Exhaustive edge-case coverage for `par_fork`, `par_fork_io`,
//! `par_fork_validate`, and `par_fork_codec` (`R7-02b/par-fork-plan`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ConstVal, DagChunkEdge, DagChunkMeta, DagInputSource, DagScheduleEmitSpec, EdgeFact, ForkMode,
    IdSpan, JoinMode, ModuleBuilder, NodeKind, ParForkEmitSpec, ParamSpec, PrimOp, RegionId,
    RegionKind, ShareMode, ShareRoots, WorkQuantum, ZirError, ZirModule, ZirType, analyze_share,
    decode_binary, decode_dag_schedule_plan, decode_par_fork_plan, decode_text, encode_binary,
    encode_dag_schedule_plan, encode_par_fork_plan, encode_text, validate_module,
    verify_share_plan,
};

fn build_combined_par_fork_and_dag_module() -> Result<(ZirModule, Interner), ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f_name = interner.intern("combined");
    let tup_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    let params = [
        ParamSpec::typed(None, tup_ty.clone()),
        ParamSpec::typed(None, ZirType::Bool),
    ];
    let (fid, body, pvals) = b.begin_function(f_name, &params, true, sp)?;
    b.set_entry(fid);
    let x = pvals[0];
    let g = pvals[1];

    // ParFork::All (Guarded) with 2 branches capturing heap tuple `x`.
    let out_tup = ZirType::Tuple(vec![tup_ty.clone(), ZirType::Int]);
    let mut brs = Vec::new();
    for k in 0..2i64 {
        let (br, bparams) = b.create_region(
            RegionKind::ParForkBranch,
            &[ParamSpec::typed(None, tup_ty.clone())],
        )?;
        let (_, k_val) = b.emit_const(
            br,
            ConstVal::Int((k + 1).into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, tout) = b.emit_prim(
            br,
            PrimOp::TupleMake,
            &[bparams[0], k_val],
            EdgeFact::typed(out_tup.clone()),
            sp,
        )?;
        b.set_region_results(br, &[tout])?;
        brs.push(br);
    }
    let (_, pf_outs) = b.emit_par_fork(
        body,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Guarded,
            spec_arm_mask: 0,
            guard: Some(g),
            forwarded_inputs: &[x],
            branches: &brs,
            out_facts: &[
                EdgeFact::typed(out_tup.clone()),
                EdgeFact::typed(out_tup.clone()),
            ],
            branch_quanta: vec![
                WorkQuantum::constant(40, 60, 16),
                WorkQuantum::constant(45, 70, 16),
            ],
            spec_mem_headroom_pct: 25,
            cryptosafe: false,
        },
        sp,
    )?;

    // DagSchedule (Guarded) with 2 chunks: chunk 0 uses OuterInput(0), chunk 1 uses ChunkOutput(0,0).
    let (c0, c0p) = b.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, out_tup.clone())],
    )?;
    b.set_region_results(c0, &[c0p[0]])?;
    let (c1, c1p) = b.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, out_tup.clone())],
    )?;
    b.set_region_results(c1, &[c1p[0]])?;
    let (_, dag_outs) = b.emit_dag_schedule(
        body,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Guarded,
            guard: Some(g),
            outer_inputs: &[pf_outs[0]],
            chunks: vec![
                DagChunkMeta {
                    region: c0,
                    quantum: WorkQuantum::constant(40, 60, 0),
                    heft_rank: 100,
                    lpt_rank: 50,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: c1,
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
            out_facts: &[EdgeFact::typed(out_tup)],
        },
        sp,
    )?;
    b.set_region_results(body, &[dag_outs[0]])?;
    Ok((b.finish(), interner))
}

#[test]
fn par_fork_builder_oob_and_share_io_edge_errors() {
    let (m, _interner) = build_combined_par_fork_and_dag_module().expect("build combined");
    validate_module(&m).expect("valid combined");

    // 1. OOB pool accessors in par_fork.rs.
    assert!(m.par_fork_branches(IdSpan::new(999, 1)).is_none());
    assert!(m.dag_schedule_chunks(IdSpan::new(999, 1)).is_none());

    // 2. emit_par_fork & emit_dag_schedule error propagation on invalid RegionId.
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    assert!(
        b.emit_par_fork(
            RegionId(999),
            ParForkEmitSpec {
                join_mode: JoinMode::All,
                fork_mode: ForkMode::Inline,
                spec_arm_mask: 0,
                guard: None,
                forwarded_inputs: &[],
                branches: &[],
                out_facts: &[],
                branch_quanta: Vec::new(),
                spec_mem_headroom_pct: 25,
                cryptosafe: false,
            },
            sp,
        )
        .is_err()
    );
    assert!(
        b.emit_dag_schedule(
            RegionId(999),
            DagScheduleEmitSpec {
                fork_mode: ForkMode::Inline,
                guard: None,
                outer_inputs: &[],
                chunks: Vec::new(),
                edges: Vec::new(),
                output_sources: Vec::new(),
                out_facts: &[],
            },
            sp,
        )
        .is_err()
    );

    // 3. par_fork_io.rs: SharePlan violation on ParFork input, ParFork output, and DagSchedule inter-chunk value.
    let roots = ShareRoots::default();
    let base_plan = analyze_share(&m, &roots).expect("analyze share");
    verify_share_plan(&m, &roots, &base_plan).expect("base share valid");

    let pf_nid = m.par_fork_plans[0].node;
    let pf_in = m.node_inputs(pf_nid).expect("pf ins")[1];
    let pf_out = m.node_outputs(pf_nid).expect("pf outs")[0];
    let dag_plan = &m.dag_schedules[0];
    let dag_c0_param = m.regions.get(dag_plan.chunks[0].region).expect("c0").params[0];
    let pf_br0_res = m
        .regions
        .get(
            m.par_fork_branches(match m.nodes.get(pf_nid).expect("pf").kind {
                NodeKind::ParFork { branches, .. } => branches,
                _ => IdSpan::new(0, 0),
            })
            .expect("brs")[0],
        )
        .expect("br0")
        .results[0];

    for bad_val in [pf_in, pf_out, dag_c0_param, pf_br0_res] {
        let mut bad_plan = base_plan.clone();
        bad_plan.value_modes.insert(bad_val, ShareMode::Local);
        assert!(verify_share_plan(&m, &roots, &bad_plan).is_err());
    }

    // Also violate DagSchedule output vs chunk result edge in verify_share_plan (hits L117, L128).
    let dag_nid = m.dag_schedules[0].node;
    let dag_out = m.node_outputs(dag_nid).expect("dag outs")[0];
    let dag_c1_res = m
        .regions
        .get(dag_plan.chunks[1].region)
        .expect("c1")
        .results[0];
    for bad_val in [dag_out, dag_c1_res] {
        let mut bad_plan = base_plan.clone();
        bad_plan.value_modes.insert(bad_val, ShareMode::Local);
        assert!(verify_share_plan(&m, &roots, &bad_plan).is_err());
    }

    // 4. par_fork_io.rs: Inline ParFork & DagSchedule IO-edge ShareMode mismatch (hits L67, L77, L117, L128).
    let mut m_inl = m.clone();
    if let Some(n) = m_inl.nodes.get_mut(pf_nid)
        && let NodeKind::ParFork {
            ref mut fork_mode, ..
        } = n.kind
    {
        *fork_mode = ForkMode::Inline;
        n.inputs.start += 1;
        n.inputs.len -= 1;
    }
    m_inl.par_fork_plans[0].guard = None;
    if let Some(n) = m_inl.nodes.get_mut(dag_nid)
        && let NodeKind::DagSchedule {
            ref mut fork_mode, ..
        } = n.kind
    {
        *fork_mode = ForkMode::Inline;
        n.inputs.start += 1;
        n.inputs.len -= 1;
    }
    m_inl.dag_schedules[0].fork_mode = ForkMode::Inline;
    let inl_plan = analyze_share(&m_inl, &roots).expect("analyze inline");
    verify_share_plan(&m_inl, &roots, &inl_plan).expect("inline valid");

    let pf_br0 = m_inl
        .par_fork_branches(match m_inl.nodes.get(pf_nid).expect("pf").kind {
            NodeKind::ParFork { branches, .. } => branches,
            _ => IdSpan::new(0, 0),
        })
        .expect("brs")[0];
    let pf_br0_param = m_inl.regions.get(pf_br0).expect("br0").params[0];
    let pf_br0_res_inl = m_inl.regions.get(pf_br0).expect("br0").results[0];
    let dag_c0_p = m_inl
        .regions
        .get(m_inl.dag_schedules[0].chunks[0].region)
        .expect("c0")
        .params[0];
    let dag_c1_r = m_inl
        .regions
        .get(m_inl.dag_schedules[0].chunks[1].region)
        .expect("c1")
        .results[0];
    for (shared_v, local_v) in [
        (pf_in, pf_br0_param),
        (pf_out, pf_br0_res_inl),
        (pf_out, dag_c0_p),
        (dag_out, dag_c1_r),
    ] {
        let mut p = inl_plan.clone();
        p.value_modes.insert(shared_v, ShareMode::MaybeShared);
        p.value_modes.insert(local_v, ShareMode::Local);
        assert!(verify_share_plan(&m_inl, &roots, &p).is_err());
    }

    // 5. par_fork_io.rs: DagSchedule with invalid schedule_idx hits `None -> return Ok(())` in IO edge visitor.
    let mut m_bad_sidx = m.clone();
    if let Some(n) = m_bad_sidx.nodes.get_mut(dag_nid)
        && let NodeKind::DagSchedule {
            ref mut schedule_idx,
            ..
        } = n.kind
    {
        *schedule_idx = 999;
    }
    m_bad_sidx.dag_schedules.clear();
    assert!(validate_module(&m_bad_sidx).is_err());
    let _ = analyze_share(&m_bad_sidx, &roots);
}

#[test]
fn par_fork_validate_exhaustive_arity_and_plan_rejections() {
    let (m, _interner) = build_combined_par_fork_and_dag_module().expect("build combined");
    let pf_nid = m.par_fork_plans[0].node;
    let dag_nid = m.dag_schedules[0].node;

    // 1. ParFork OOB branches pool span.
    let mut bad = m.clone();
    if let Some(n) = bad.nodes.get_mut(pf_nid)
        && let NodeKind::ParFork {
            ref mut branches, ..
        } = n.kind
    {
        *branches = IdSpan::new(999, 2);
    }
    assert!(validate_module(&bad).is_err());

    // 2. ParFork < min_branches (len == 1 for All).
    let mut bad = m.clone();
    if let Some(n) = bad.nodes.get_mut(pf_nid)
        && let NodeKind::ParFork {
            ref mut branches, ..
        } = n.kind
    {
        branches.len = 1;
    }
    assert!(validate_module(&bad).is_err());

    // 3. ParFork output arity mismatch.
    let mut bad = m.clone();
    if let Some(n) = bad.nodes.get_mut(pf_nid) {
        n.outputs.len = 1;
    }
    assert!(validate_module(&bad).is_err());

    // 4. ParFork branch param mismatch & OOB RegionId.
    let mut bad = m.clone();
    if let Some(n) = bad.nodes.get(pf_nid)
        && let NodeKind::ParFork { branches, .. } = n.kind
    {
        let br0 = bad.region_pool[branches.start as usize];
        if let Some(reg) = bad.regions.get_mut(br0) {
            reg.params.clear();
        }
    }
    assert!(validate_module(&bad).is_err());

    let mut bad = m.clone();
    if let Some(n) = bad.nodes.get(pf_nid)
        && let NodeKind::ParFork { branches, .. } = n.kind
    {
        bad.region_pool[branches.start as usize] = RegionId(999);
    }
    assert!(validate_module(&bad).is_err());

    // 5. DagSchedule OOB chunks pool span, < 2 chunks, invalid chunk quantum, OOB chunk region.
    let mut bad = m.clone();
    if let Some(n) = bad.nodes.get_mut(dag_nid)
        && let NodeKind::DagSchedule { ref mut chunks, .. } = n.kind
    {
        *chunks = IdSpan::new(999, 2);
    }
    assert!(validate_module(&bad).is_err());

    let mut bad = m.clone();
    if let Some(n) = bad.nodes.get_mut(dag_nid)
        && let NodeKind::DagSchedule { ref mut chunks, .. } = n.kind
    {
        chunks.len = 1;
    }
    assert!(validate_module(&bad).is_err());

    let mut bad = m.clone();
    bad.dag_schedules[0].chunks[0].quantum = WorkQuantum {
        work_lb_us: 100,
        work_ub_us: 10,
        depth_ub_us: 10,
        alloc_bytes_ub: 0,
        super_constant: false,
    };
    assert!(validate_module(&bad).is_err());

    let mut bad = m.clone();
    if let Some(n) = bad.nodes.get(dag_nid)
        && let NodeKind::DagSchedule { chunks, .. } = n.kind
    {
        bad.region_pool[chunks.start as usize] = RegionId(999);
        bad.dag_schedules[0].chunks[0].region = RegionId(999);
    }
    assert!(validate_module(&bad).is_err());

    // 6. Clean ModuleBuilder-constructed arity violations (zero orphan regions -> reaches check_par_fork_arity & check_dag_schedule_arity!).
    let sp = Span::synthetic();
    // (a) ParFork::All with 1 branch (hits par_fork_validate.rs:83-85).
    {
        let mut i = Interner::new();
        let mut b = ModuleBuilder::new();
        let (fid, body, p) = b
            .begin_function(
                i.intern("f1"),
                &[ParamSpec::typed(None, ZirType::Int)],
                true,
                sp,
            )
            .expect("f");
        b.set_entry(fid);
        let (br0, bp0) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec::typed(None, ZirType::Int)],
            )
            .expect("br0");
        b.set_region_results(br0, &[bp0[0]]).expect("res");
        let (_, outs) = b
            .emit_par_fork(
                body,
                ParForkEmitSpec {
                    join_mode: JoinMode::All,
                    fork_mode: ForkMode::Inline,
                    spec_arm_mask: 0,
                    guard: None,
                    forwarded_inputs: &[p[0]],
                    branches: &[br0],
                    out_facts: &[EdgeFact::typed(ZirType::Int)],
                    branch_quanta: vec![WorkQuantum::constant(1, 2, 0)],
                    spec_mem_headroom_pct: 25,
                    cryptosafe: false,
                },
                sp,
            )
            .expect("emit");
        b.set_region_results(body, &[outs[0]]).expect("body");
        assert!(validate_module(&b.finish()).is_err());
    }
    // (b) ParFork::All with 2 branches but 1 output (hits par_fork_validate.rs:95-97).
    {
        let mut i = Interner::new();
        let mut b = ModuleBuilder::new();
        let (fid, body, p) = b
            .begin_function(
                i.intern("f2"),
                &[ParamSpec::typed(None, ZirType::Int)],
                true,
                sp,
            )
            .expect("f");
        b.set_entry(fid);
        let (br0, bp0) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec::typed(None, ZirType::Int)],
            )
            .expect("br0");
        b.set_region_results(br0, &[bp0[0]]).expect("res");
        let (br1, bp1) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec::typed(None, ZirType::Int)],
            )
            .expect("br1");
        b.set_region_results(br1, &[bp1[0]]).expect("res");
        let (_, outs) = b
            .emit_par_fork(
                body,
                ParForkEmitSpec {
                    join_mode: JoinMode::All,
                    fork_mode: ForkMode::Inline,
                    spec_arm_mask: 0,
                    guard: None,
                    forwarded_inputs: &[p[0]],
                    branches: &[br0, br1],
                    out_facts: &[EdgeFact::typed(ZirType::Int)],
                    branch_quanta: vec![WorkQuantum::constant(1, 2, 0); 2],
                    spec_mem_headroom_pct: 25,
                    cryptosafe: false,
                },
                sp,
            )
            .expect("emit");
        b.set_region_results(body, &[outs[0]]).expect("body");
        assert!(validate_module(&b.finish()).is_err());
    }
    // (c) ParFork::All where br0 has 0 params while forwarded_inputs has 1 (hits par_fork_validate.rs:140-142).
    {
        let mut i = Interner::new();
        let mut b = ModuleBuilder::new();
        let (fid, body, p) = b
            .begin_function(
                i.intern("f3"),
                &[ParamSpec::typed(None, ZirType::Int)],
                true,
                sp,
            )
            .expect("f");
        b.set_entry(fid);
        let (br0, _) = b
            .create_region(RegionKind::ParForkBranch, &[])
            .expect("br0");
        let (_, k0) = b
            .emit_const(
                br0,
                ConstVal::Int(1i64.into()),
                EdgeFact::typed(ZirType::Int),
                sp,
            )
            .expect("k");
        b.set_region_results(br0, &[k0]).expect("res");
        let (br1, bp1) = b
            .create_region(
                RegionKind::ParForkBranch,
                &[ParamSpec::typed(None, ZirType::Int)],
            )
            .expect("br1");
        b.set_region_results(br1, &[bp1[0]]).expect("res");
        let (_, outs) = b
            .emit_par_fork(
                body,
                ParForkEmitSpec {
                    join_mode: JoinMode::All,
                    fork_mode: ForkMode::Inline,
                    spec_arm_mask: 0,
                    guard: None,
                    forwarded_inputs: &[p[0]],
                    branches: &[br0, br1],
                    out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
                    branch_quanta: vec![WorkQuantum::constant(1, 2, 0); 2],
                    spec_mem_headroom_pct: 25,
                    cryptosafe: false,
                },
                sp,
            )
            .expect("emit");
        b.set_region_results(body, &[outs[0]]).expect("body");
        assert!(validate_module(&b.finish()).is_err());
    }
    // (d) DagSchedule with 1 chunk (hits par_fork_validate.rs:212-214).
    {
        let mut i = Interner::new();
        let mut b = ModuleBuilder::new();
        let (fid, body, p) = b
            .begin_function(
                i.intern("f4"),
                &[ParamSpec::typed(None, ZirType::Int)],
                true,
                sp,
            )
            .expect("f");
        b.set_entry(fid);
        let (c0, c0p) = b
            .create_region(
                RegionKind::DagChunk,
                &[ParamSpec::typed(None, ZirType::Int)],
            )
            .expect("c0");
        b.set_region_results(c0, &[c0p[0]]).expect("res");
        let (_, outs) = b
            .emit_dag_schedule(
                body,
                DagScheduleEmitSpec {
                    fork_mode: ForkMode::Inline,
                    guard: None,
                    outer_inputs: &[p[0]],
                    chunks: vec![DagChunkMeta {
                        region: c0,
                        quantum: WorkQuantum::constant(1, 2, 0),
                        heft_rank: 1,
                        lpt_rank: 1,
                        heft_lane: 0,
                        input_sources: vec![DagInputSource::OuterInput(0)],
                        result_count: 1,
                    }],
                    edges: Vec::new(),
                    output_sources: vec![(0, 0)],
                    out_facts: &[EdgeFact::typed(ZirType::Int)],
                },
                sp,
            )
            .expect("emit");
        b.set_region_results(body, &[outs[0]]).expect("body");
        assert!(validate_module(&b.finish()).is_err());
    }
}

#[test]
fn par_fork_codec_exhaustive_truncation_tag_and_text_errors() {
    let (m, interner) = build_combined_par_fork_and_dag_module().expect("build combined");
    let bin = encode_binary(&m, &interner).expect("encode bin");
    let mut dec_i = Interner::new();
    let dec = decode_binary(&bin, &mut dec_i).expect("decode bin");
    validate_module(&dec).expect("valid decoded");

    // 1. Every binary prefix truncation of the full module must fail cleanly (hits all `?` readers).
    for cut in 0..bin.len() {
        let mut ti = Interner::new();
        assert!(
            decode_binary(&bin[..cut], &mut ti).is_err(),
            "truncated module at {cut} must fail"
        );
    }

    // 2. Every prefix truncation + trailing byte of ParForkPlan and DagSchedulePlan standalone codecs.
    let pf_raw = encode_par_fork_plan(&m.par_fork_plans[0]);
    for cut in 0..pf_raw.len() {
        assert!(decode_par_fork_plan(&pf_raw[..cut]).is_err());
    }
    let mut pf_extra = pf_raw.clone();
    pf_extra.push(0xAB);
    assert!(decode_par_fork_plan(&pf_extra).is_err());

    let ds_raw = encode_dag_schedule_plan(&m.dag_schedules[0]);
    for cut in 0..ds_raw.len() {
        assert!(decode_dag_schedule_plan(&ds_raw[..cut]).is_err());
    }
    let mut ds_extra = ds_raw.clone();
    ds_extra.push(0xCD);
    assert!(decode_dag_schedule_plan(&ds_extra).is_err());

    // Unknown fork_mode tag in DagSchedulePlan (byte 4 after node_id u32).
    let mut ds_bad_fm = ds_raw.clone();
    ds_bad_fm[4] = 99;
    assert!(decode_dag_schedule_plan(&ds_bad_fm).is_err());

    // Invalid super_constant bool in ParForkPlan (hits read_quantum_bin L151 & L177).
    let mut pf_bad_bool = pf_raw.clone();
    // 4 (node) + 4 (q_count) + 20 (work_lb/ub/depth/alloc) = offset 28 is first quantum super_constant bool.
    pf_bad_bool[28] = 2;
    assert!(decode_par_fork_plan(&pf_bad_bool).is_err());

    // Heavy 2-chunk DagSchedulePlan (chunk 0 has 10 OuterInputs => 10*5=50 extra bytes > 44 min per chunk)
    // so truncating inside chunk 1 / edges / output_sources passes `read_count(44)` and hits EVERY `?` reader!
    let mut rich_ds = m.dag_schedules[0].clone();
    rich_ds.chunks[0].input_sources = (0..12).map(DagInputSource::OuterInput).collect();
    rich_ds.edges.push(DagChunkEdge {
        from_chunk: 0,
        to_chunk: 1,
    });
    rich_ds.output_sources.push((0, 0));
    let rich_raw = encode_dag_schedule_plan(&rich_ds);
    for cut in 0..rich_raw.len() {
        assert!(decode_dag_schedule_plan(&rich_raw[..cut]).is_err());
    }
    // Corrupt chunk 0's first DagInputSource tag (offset: 4 node + 1 fm + 4 c_count + 4 region + 21 quantum + 8 heft + 8 lpt + 4 lane + 4 rcnt + 4 s_count = 62).
    let mut bad_src_tag = rich_raw.clone();
    bad_src_tag[62] = 99;
    assert!(decode_dag_schedule_plan(&bad_src_tag).is_err());

    // Binary module node-payload & plan-section tag/corruption checks (hits L60, L67, L121, L340, L347).
    // Locate tag 12 (ParFork: [12, jm=0, fm=2, 0,0,0,0, 2,0,0,0]) and tag 13 (DagSchedule: [13, fm=2, 0,0,0,0, 2,0,0,0]).
    let pf_pat: [u8; 11] = [12, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0];
    if let Some(pos) = bin.windows(pf_pat.len()).position(|w| w == pf_pat) {
        let mut b1 = bin.clone();
        b1[pos + 1] = 99; // bad join_mode
        assert!(decode_binary(&b1, &mut Interner::new()).is_err());
        let mut b2 = bin.clone();
        b2[pos + 2] = 99; // bad fork_mode
        assert!(decode_binary(&b2, &mut Interner::new()).is_err());
    }
    let ds_pat: [u8; 10] = [13, 2, 0, 0, 0, 0, 2, 0, 0, 0];
    if let Some(pos) = bin.windows(ds_pat.len()).position(|w| w == ds_pat) {
        let mut b3 = bin.clone();
        b3[pos + 1] = 99; // bad fork_mode
        assert!(decode_binary(&b3, &mut Interner::new()).is_err());
    }
    if let Some(pos) = bin
        .windows(pf_raw.len())
        .position(|w| w == pf_raw.as_slice())
    {
        let mut b4 = bin.clone();
        b4[pos + 28] = 2; // bad bool inside embedded ParForkPlan
        assert!(decode_binary(&b4, &mut Interner::new()).is_err());
    }
    if let Some(pos) = bin
        .windows(ds_raw.len())
        .position(|w| w == ds_raw.as_slice())
    {
        let mut b5 = bin.clone();
        b5[pos + 4] = 99; // bad fork_mode inside embedded DagSchedulePlan
        assert!(decode_binary(&b5, &mut Interner::new()).is_err());
    }

    // 3. OOB pool spans rejected by binary & text encoders.
    let mut bad_pf = m.clone();
    let pf_nid = bad_pf.par_fork_plans[0].node;
    if let Some(n) = bad_pf.nodes.get_mut(pf_nid)
        && let NodeKind::ParFork {
            ref mut branches, ..
        } = n.kind
    {
        *branches = IdSpan::new(999, 2);
    }
    assert!(encode_binary(&bad_pf, &interner).is_err());
    assert!(encode_text(&bad_pf, &interner).is_err());

    let mut bad_ds = m.clone();
    let dag_nid = bad_ds.dag_schedules[0].node;
    if let Some(n) = bad_ds.nodes.get_mut(dag_nid)
        && let NodeKind::DagSchedule { ref mut chunks, .. } = n.kind
    {
        *chunks = IdSpan::new(999, 2);
    }
    assert!(encode_binary(&bad_ds, &interner).is_err());
    assert!(encode_text(&bad_ds, &interner).is_err());

    // 4. Malformed S-expression text cases for (par-fork ...) and (dag-schedule ...).
    let text = encode_text(&m, &interner).expect("encode text");
    let mut ti = Interner::new();
    assert!(decode_text(&text, &mut ti).is_ok());
    let text_mutants = [
        text.replace("(par-fork all guarded", "(par-fork bogus guarded"),
        text.replace("(par-fork all guarded", "(par-fork all bogus"),
        text.replace("(par-fork all guarded 0", "(par-fork all guarded notnum"),
        text.replace("(par-fork all guarded 0 r", "(par-fork all guarded 0 x"),
        text.replace("(dag-schedule guarded", "(dag-schedule bogus"),
        text.replace("(dag-schedule guarded 0", "(dag-schedule guarded notnum"),
        text.replace("(dag-schedule guarded 0 r", "(dag-schedule guarded 0 x"),
        text.replace("(par-fork all guarded", "(par-fork"),
        text.replace("(dag-schedule guarded", "(dag-schedule"),
        text.split("(par-fork").next().unwrap_or("").to_owned() + "(par-fork",
        text.split("(par-fork").next().unwrap_or("").to_owned() + "(par-fork all",
        text.split("(dag-schedule").next().unwrap_or("").to_owned() + "(dag-schedule",
    ];
    for bad_txt in &text_mutants {
        let mut mi = Interner::new();
        assert!(decode_text(bad_txt, &mut mi).is_err());
    }
}
