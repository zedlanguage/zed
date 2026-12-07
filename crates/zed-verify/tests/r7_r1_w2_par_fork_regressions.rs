//! Dedicated `#1077` regressions for `U-09` (`zed-verify::par_fork_verify`):
//! - Fail-closed pure-total speculative-arm primitive allowlist (`Mod > 0`,
//!   `WriteHoleSlot`, `BoxAllocZeroed`, `ArraySet`, `MapGet`, `SeqSort`, `Pow`,
//!   `TupleGet`, `RecordGet`/`RecordWith`, `PortOp::Read`, `ApplyTarget::Indirect`,
//!   direct recursive calls & missing callees).
//! - Independent `@cryptosafe` & `#secret` derivation (`ParBool { full_scan: true }`,
//!   `ThetaLoopPlan::cryptosafe_padded_bound`, `ParForkVerifyPolicy`) on both
//!   `NodeKind::ParFork` and `NodeKind::DagSchedule`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_verify::{
    ParForkVerifyError, ParForkVerifyPolicy, verify_par_fork_module,
    verify_par_fork_module_with_policy,
};
use zed_zir::{
    ApplyTarget, ConstVal, DagChunkEdge, DagChunkMeta, DagInputSource, DagScheduleEmitSpec,
    DdgEdgeRank, EdgeFact, ForkMode, JoinMode, ModuleBuilder, NodeKind, ParBoolOp, ParForkEmitSpec,
    ParamSpec, PortOp, PrimOp, RegionId, RegionKind, ShareRoots, ThetaKeyOnlySplit, ThetaLoopKind,
    ThetaLoopPlan, ThetaStepCountSpec, ValueDdgRank, ValueId, VersionRank, WorkQuantum, ZirError,
    ZirModule, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_spec_prim_case(kind: &str) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let fname = interner.intern("spec_prim");
    let fld_ok = interner.intern("x");
    let fld_bad = interner.intern("missing");
    let tup_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    let rec_ty = ZirType::Record(vec![(fld_ok, ZirType::Int)]);
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let map_ty = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
    let params = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, tup_ty),
        ParamSpec::typed(None, rec_ty),
        ParamSpec::typed(None, arr_ty.clone()),
        ParamSpec::typed(None, map_ty),
    ];
    let (fid, body, pvals) = b.begin_function(fname, &params, true, sp)?;
    b.set_entry(fid);

    let (cond_br, cp) = b.create_region(RegionKind::ParForkBranch, &params)?;
    let (_, z) = b.emit_const(
        cond_br,
        ConstVal::Int(0i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, c) = b.emit_prim(
        cond_br,
        PrimOp::Gt,
        &[cp[0], z],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(cond_br, &[c])?;

    let (arm0, a0) = b.create_region(RegionKind::ParForkBranch, &params)?;
    let res0: ValueId = match kind {
        "mod_pos" => {
            let (_, d) = b.emit_const(
                arm0,
                ConstVal::Int(7i64.into()),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?;
            b.emit_prim(
                arm0,
                PrimOp::Mod,
                &[a0[0], d],
                EdgeFact::typed(ZirType::Int),
                sp,
            )?
            .1
        }
        "mod_neg" => {
            let (_, d) = b.emit_const(
                arm0,
                ConstVal::Int((-2i64).into()),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?;
            b.emit_prim(
                arm0,
                PrimOp::Mod,
                &[a0[0], d],
                EdgeFact::typed(ZirType::Int),
                sp,
            )?
            .1
        }
        "mod_zero" => {
            let (_, d) = b.emit_const(
                arm0,
                ConstVal::Int(0i64.into()),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?;
            b.emit_prim(
                arm0,
                PrimOp::Mod,
                &[a0[0], d],
                EdgeFact::typed(ZirType::Int),
                sp,
            )?
            .1
        }
        "write_hole" => {
            let (_, slot) = b.emit_const(
                arm0,
                ConstVal::Int(0i64.into()),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?;
            let _ = b.emit_prim(
                arm0,
                PrimOp::WriteHoleSlot,
                &[a0[1], slot, a0[0]],
                EdgeFact::typed(ZirType::Unit),
                sp,
            )?;
            a0[0]
        }
        "box_zero" => {
            let (_, sz) = b.emit_const(
                arm0,
                ConstVal::Int(1i64.into()),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?;
            let _ = b.emit_prim(
                arm0,
                PrimOp::BoxAllocZeroed,
                &[sz],
                EdgeFact::typed(ZirType::Unknown),
                sp,
            )?;
            a0[0]
        }
        "array_set" => {
            let (_, idx) = b.emit_const(
                arm0,
                ConstVal::Int(0i64.into()),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?;
            let _ = b.emit_prim(
                arm0,
                PrimOp::ArraySet,
                &[a0[3], idx, a0[0]],
                EdgeFact::typed(arr_ty),
                sp,
            )?;
            a0[0]
        }
        "map_get" => {
            b.emit_prim(
                arm0,
                PrimOp::MapGet,
                &[a0[4], a0[0]],
                EdgeFact::typed(ZirType::Int),
                sp,
            )?
            .1
        }
        "seq_sort" => {
            let _ = b.emit_prim(
                arm0,
                PrimOp::SeqSort,
                &[a0[3], a0[0]],
                EdgeFact::typed(ZirType::Unknown),
                sp,
            )?;
            a0[0]
        }
        "pow" => {
            b.emit_prim(
                arm0,
                PrimOp::Pow,
                &[a0[0], a0[0]],
                EdgeFact::typed(ZirType::Int),
                sp,
            )?
            .1
        }
        "shl" => {
            b.emit_prim(
                arm0,
                PrimOp::Shl,
                &[a0[0], a0[0]],
                EdgeFact::typed(ZirType::Int),
                sp,
            )?
            .1
        }
        "tup_ok" => {
            b.emit_prim(
                arm0,
                PrimOp::TupleGet(1),
                &[a0[1]],
                EdgeFact::typed(ZirType::Int),
                sp,
            )?
            .1
        }
        "tup_oob" => {
            b.emit_prim(
                arm0,
                PrimOp::TupleGet(3),
                &[a0[1]],
                EdgeFact::typed(ZirType::Int),
                sp,
            )?
            .1
        }
        "rec_ok" => {
            b.emit_prim(
                arm0,
                PrimOp::RecordGet(fld_ok),
                &[a0[2]],
                EdgeFact::typed(ZirType::Int),
                sp,
            )?
            .1
        }
        "rec_with_ok" => {
            let _ = b.emit_prim(
                arm0,
                PrimOp::RecordWith(fld_ok),
                &[a0[2], a0[0]],
                EdgeFact::typed(ZirType::Record(vec![(fld_ok, ZirType::Int)])),
                sp,
            )?;
            a0[0]
        }
        "rec_bad" => {
            b.emit_prim(
                arm0,
                PrimOp::RecordGet(fld_bad),
                &[a0[2]],
                EdgeFact::typed(ZirType::Int),
                sp,
            )?
            .1
        }
        "port_read" => {
            let psym = interner.intern("in_port");
            let _ = b.emit_node(
                arm0,
                NodeKind::PortCall {
                    port: psym,
                    op: PortOp::Read,
                },
                &[a0[0]],
                &[EdgeFact::typed(ZirType::Int)],
                sp,
            )?;
            a0[0]
        }
        "indirect" => {
            let _ = b.emit_node(
                arm0,
                NodeKind::Apply {
                    target: ApplyTarget::Indirect,
                },
                &[a0[0]],
                &[EdgeFact::typed(ZirType::Int)],
                sp,
            )?;
            a0[0]
        }
        _ => a0[0],
    };
    b.set_region_results(arm0, &[res0])?;

    let (arm1, a1) = b.create_region(RegionKind::ParForkBranch, &params)?;
    b.set_region_results(arm1, &[a1[0]])?;

    let (_, outs) = b.emit_par_fork(
        body,
        ParForkEmitSpec {
            join_mode: JoinMode::SpeculativeSelect,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0b01,
            guard: None,
            forwarded_inputs: &pvals,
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

fn build_guarded_dag_module() -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, body, pvals) = b.begin_function(
        interner.intern("dag_cs"),
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Bool),
        ],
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

    let (_, outs) = b.emit_dag_schedule(
        body,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Guarded,
            guard: Some(pvals[1]),
            outer_inputs: &[pvals[0]],
            chunks: vec![
                DagChunkMeta {
                    region: c0,
                    quantum: WorkQuantum::constant(40, 50, 0),
                    heft_rank: 100,
                    lpt_rank: 50,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: c1,
                    quantum: WorkQuantum::constant(40, 50, 0),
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
    )?;
    b.set_region_results(body, &outs)?;
    let mut m = b.finish();
    for (v, step) in [(c0p[0], 0), (k1, 0), (r0, 1), (c1p[0], 2), (k2, 0), (r1, 3)] {
        m.ddg_ranks.push(ValueDdgRank::new(
            v,
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, step),
        ));
    }
    Ok(m)
}

#[test]
fn u09_spec_allowlist_and_independent_cryptosafe_derivation() -> TestRes {
    for ok_case in ["mod_pos", "tup_ok", "rec_ok", "rec_with_ok"] {
        let m = build_spec_prim_case(ok_case)?;
        verify_par_fork_module(&m, &ShareRoots::default())?;
    }
    for bad_case in [
        "mod_neg",
        "mod_zero",
        "write_hole",
        "box_zero",
        "array_set",
        "map_get",
        "seq_sort",
        "pow",
        "shl",
        "tup_oob",
        "rec_bad",
        "port_read",
        "indirect",
    ] {
        let m = build_spec_prim_case(bad_case)?;
        assert!(
            matches!(
                verify_par_fork_module(&m, &ShareRoots::default()),
                Err(ParForkVerifyError::SpeculativeArmViolation { .. })
            ),
            "spec_prim case `{bad_case}` must fail closed with SpeculativeArmViolation"
        );
    }

    // 1. Derived @cryptosafe from ParBool { full_scan: true } overrides ParForkPlan::cryptosafe == false.
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, body, pvals) = b.begin_function(
        interner.intern("cs_pb"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (pb0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, t0) = b.emit_const(
        pb0,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(pb0, &[t0])?;
    let (pb1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, t1) = b.emit_const(
        pb1,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(pb1, &[t1])?;
    let (_, pb_out) = b.emit_par_bool(
        body,
        ParBoolOp::And,
        true,
        &[],
        &[pb0, pb1],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let bp = [
        ParamSpec::typed(None, ZirType::Bool),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (c_br, cp) = b.create_region(RegionKind::ParForkBranch, &bp)?;
    b.set_region_results(c_br, &[cp[0]])?;
    let (a0, a0p) = b.create_region(RegionKind::ParForkBranch, &bp)?;
    b.set_region_results(a0, &[a0p[1]])?;
    let (a1, a1p) = b.create_region(RegionKind::ParForkBranch, &bp)?;
    b.set_region_results(a1, &[a1p[1]])?;
    let (_, outs) = b.emit_par_fork(
        body,
        ParForkEmitSpec {
            join_mode: JoinMode::SpeculativeSelect,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0b01,
            guard: None,
            forwarded_inputs: &[pb_out, pvals[0]],
            branches: &[c_br, a0, a1],
            branch_quanta: vec![WorkQuantum::constant(40, 60, 0); 3],
            out_facts: &[EdgeFact::typed(ZirType::Int)],
            spec_mem_headroom_pct: 25,
            cryptosafe: false,
        },
        sp,
    )?;
    b.set_region_results(body, &outs)?;
    let cs_mod = b.finish();
    assert!(matches!(
        verify_par_fork_module(&cs_mod, &ShareRoots::default()),
        Err(ParForkVerifyError::CryptosafeViolation { .. })
    ));

    // 2. Derived @cryptosafe from ThetaLoopPlan::cryptosafe_padded_bound!
    let mut m_theta_cs = build_spec_prim_case("mod_pos")?;
    let theta_plan = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        ThetaStepCountSpec::ExactConst(8),
        None,
        ThetaKeyOnlySplit {
            enabled: false,
            key_only_slots: Vec::new(),
            cryptosafe_padded_bound: Some(8),
        },
        false,
        None,
        sp,
        &interner,
    );
    m_theta_cs.theta_plans.push(theta_plan);
    assert!(matches!(
        verify_par_fork_module(&m_theta_cs, &ShareRoots::default()),
        Err(ParForkVerifyError::CryptosafeViolation { .. })
    ));

    // 3. ParForkVerifyPolicy rejects Guarded DagSchedule in cryptosafe func & secret-tainted ParFork.
    let m_dag = build_guarded_dag_module()?;
    verify_par_fork_module(&m_dag, &ShareRoots::default())?;
    let mut pol_dag = ParForkVerifyPolicy::default();
    pol_dag
        .cryptosafe_funcs
        .insert(m_dag.entry.ok_or("missing entry")?);
    assert!(matches!(
        verify_par_fork_module_with_policy(&m_dag, &ShareRoots::default(), &pol_dag),
        Err(ParForkVerifyError::CryptosafeViolation { .. })
    ));

    let m_clean = build_spec_prim_case("mod_pos")?;
    let entry_body = m_clean
        .funcs
        .get(m_clean.entry.ok_or("missing entry")?)
        .ok_or("missing func")?
        .body;
    let first_param = m_clean
        .regions
        .get(entry_body)
        .ok_or("missing region")?
        .params[0];
    let mut pol_sec = ParForkVerifyPolicy::default();
    pol_sec.secret_values.insert(first_param);
    assert!(matches!(
        verify_par_fork_module_with_policy(&m_clean, &ShareRoots::default(), &pol_sec),
        Err(ParForkVerifyError::CryptosafeViolation { .. })
    ));

    // 4. Coverage for Theta-seeded cryptosafe, Inline ParFork count, ElseHandle default_arm,
    //    and secret taint detected strictly inside a nested ParFork branch region.
    let mut b_th = ModuleBuilder::new();
    let (fid_th, body_th, p_th) = b_th.begin_function(
        interner.intern("theta_and_inline_pf"),
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Bool),
        ],
        true,
        sp,
    )?;
    b_th.set_entry(fid_th);
    let (tb, tbp) = b_th.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, c_false) = b_th.emit_const(
        tb,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b_th.set_region_results(tb, &[c_false, tbp[0]])?;
    let (_, th_outs) = b_th.emit_theta(
        body_th,
        tb,
        &[p_th[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;

    let (eb, ebp) = b_th.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b_th.set_region_results(eb, &[ebp[0]])?;
    let (edef, edp) = b_th.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Atom(None)),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    b_th.set_region_results(edef, &[edp[1]])?;
    let (_, eh_outs) = b_th.emit_else_handle(
        body_th,
        eb,
        &[],
        Some(edef),
        &[th_outs[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;

    let (ib0, _) = b_th.create_region(RegionKind::ParForkBranch, &[])?;
    b_th.set_region_results(ib0, &[eh_outs[0]])?;
    let (ib1, _) = b_th.create_region(RegionKind::ParForkBranch, &[])?;
    b_th.set_region_results(ib1, &[eh_outs[0]])?;
    let (_, inl_outs) = b_th.emit_par_fork(
        body_th,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Inline,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &[ib0, ib1],
            branch_quanta: vec![WorkQuantum::constant(5, 10, 0); 2],
            out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;

    // SpeculativeSelect whose outer inputs are empty, but branch 1 captures `p_th[0]` directly!
    let (sc, _) = b_th.create_region(RegionKind::ParForkBranch, &[])?;
    b_th.set_region_results(sc, &[p_th[1]])?;
    let (sa0, _) = b_th.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, c1) = b_th.emit_const(
        sa0,
        ConstVal::Int(1i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b_th.set_region_results(sa0, &[c1])?;
    let (sa1, _) = b_th.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, c2) = b_th.emit_const(
        sa1,
        ConstVal::Int(2i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, sa1_res) = b_th.emit_prim(
        sa1,
        PrimOp::Add,
        &[inl_outs[0], c2],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b_th.set_region_results(sa1, &[sa1_res])?;
    let (_, sp_outs) = b_th.emit_par_fork(
        body_th,
        ParForkEmitSpec {
            join_mode: JoinMode::SpeculativeSelect,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0b11,
            guard: None,
            forwarded_inputs: &[],
            branches: &[sc, sa0, sa1],
            branch_quanta: vec![WorkQuantum::constant(40, 60, 0); 3],
            out_facts: &[EdgeFact::typed(ZirType::Int)],
            spec_mem_headroom_pct: 25,
            cryptosafe: false,
        },
        sp,
    )?;
    b_th.set_region_results(body_th, &sp_outs)?;
    let m_rich = b_th.finish();
    let rep_ok = verify_par_fork_module(&m_rich, &ShareRoots::default())?;
    assert_eq!(rep_ok.inline_fork_count, 1);

    // 4a. ThetaLoopPlan::cryptosafe_padded_bound with actual NodeKind::Theta seeds the func!
    let mut m_rich_th = m_rich.clone();
    m_rich_th.theta_plans.push(ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        ThetaStepCountSpec::ExactConst(8),
        None,
        ThetaKeyOnlySplit {
            enabled: false,
            key_only_slots: Vec::new(),
            cryptosafe_padded_bound: Some(8),
        },
        false,
        None,
        sp,
        &interner,
    ));
    assert!(matches!(
        verify_par_fork_module(&m_rich_th, &ShareRoots::default()),
        Err(ParForkVerifyError::CryptosafeViolation { .. })
    ));

    // 4b. Secret on `p_th[0]` propagates through Theta -> ElseHandle -> Inline ParFork -> sa1!
    let mut pol_nested = ParForkVerifyPolicy::default();
    pol_nested.secret_values.insert(p_th[0]);
    assert!(matches!(
        verify_par_fork_module_with_policy(&m_rich, &ShareRoots::default(), &pol_nested),
        Err(ParForkVerifyError::CryptosafeViolation { .. })
    ));

    // 4c. Dead secret use inside a nested ParFork branch (does NOT escape to ParFork outputs!)
    //     plus a clean sibling ParFork under non-empty `secret_values` — exercises BOTH true & false
    //     paths of `region_touches_secret` directly!
    let mut b_reg = ModuleBuilder::new();
    let (fid_r, body_r, pr) = b_reg.begin_function(
        interner.intern("nested_region_secret"),
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Bool),
        ],
        true,
        sp,
    )?;
    b_reg.set_entry(fid_r);
    // Clean ParFork(All) touching ONLY constants (non-secret under non-empty policy.secret_values).
    let (cb0, _) = b_reg.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, k10) = b_reg.emit_const(
        cb0,
        ConstVal::Int(10i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b_reg.set_region_results(cb0, &[k10])?;
    let (cb1, _) = b_reg.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, k20) = b_reg.emit_const(
        cb1,
        ConstVal::Int(20i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b_reg.set_region_results(cb1, &[k20])?;
    let (_, _clean_outs) = b_reg.emit_par_fork(
        body_r,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &[cb0, cb1],
            branch_quanta: vec![WorkQuantum::constant(40, 60, 0); 2],
            out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    // SpeculativeSelect whose outer inputs are empty and arm 1 touches `pr[0]` dead without returning it!
    let (rc, _) = b_reg.create_region(RegionKind::ParForkBranch, &[])?;
    b_reg.set_region_results(rc, &[pr[1]])?;
    let (ra0, _) = b_reg.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, k1) = b_reg.emit_const(
        ra0,
        ConstVal::Int(1i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b_reg.set_region_results(ra0, &[k1])?;
    let (ra1, _) = b_reg.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, k2) = b_reg.emit_const(
        ra1,
        ConstVal::Int(2i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (ng0, ng0p) = b_reg.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b_reg.set_region_results(ng0, &[ng0p[0]])?;
    let (ng1, ng1p) = b_reg.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b_reg.set_region_results(ng1, &[ng1p[0]])?;
    let _ = b_reg.emit_gamma(
        ra1,
        pr[1],
        &[pr[0]],
        &[ng0, ng1],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    b_reg.set_region_results(ra1, &[k2])?;
    let (_, spec_o) = b_reg.emit_par_fork(
        body_r,
        ParForkEmitSpec {
            join_mode: JoinMode::SpeculativeSelect,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0b11,
            guard: None,
            forwarded_inputs: &[],
            branches: &[rc, ra0, ra1],
            branch_quanta: vec![WorkQuantum::constant(40, 60, 0); 3],
            out_facts: &[EdgeFact::typed(ZirType::Int)],
            spec_mem_headroom_pct: 25,
            cryptosafe: false,
        },
        sp,
    )?;
    b_reg.set_region_results(body_r, &spec_o)?;
    let m_reg = b_reg.finish();
    let mut pol_r = ParForkVerifyPolicy::default();
    pol_r.secret_values.insert(ng0p[0]);
    assert!(matches!(
        verify_par_fork_module_with_policy(&m_reg, &ShareRoots::default(), &pol_r),
        Err(ParForkVerifyError::CryptosafeViolation { .. })
    ));

    // 4d. Ranked 2-chunk DagSchedule with valid ChunkOutput trace order exercises par_fork_verify.rs:333-358!
    let mut b_dag = ModuleBuilder::new();
    let (dfid, dbody, dp) = b_dag.begin_function(
        interner.intern("ranked_dag"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    b_dag.set_entry(dfid);
    let (dc0, dc0p) = b_dag.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, d0r) = b_dag.emit_prim(
        dc0,
        PrimOp::Add,
        &[dc0p[0], dc0p[0]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b_dag.set_region_results(dc0, &[d0r])?;
    let (dc1, dc1p) = b_dag.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, d1r) = b_dag.emit_prim(
        dc1,
        PrimOp::Add,
        &[dc1p[0], dc1p[0]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b_dag.set_region_results(dc1, &[d1r])?;
    let (_, douts) = b_dag.emit_dag_schedule(
        dbody,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Always,
            guard: None,
            outer_inputs: &[dp[0]],
            chunks: vec![
                DagChunkMeta {
                    region: dc0,
                    quantum: WorkQuantum::constant(40, 60, 0),
                    heft_rank: 20,
                    lpt_rank: 10,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: dc1,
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
            out_facts: &[EdgeFact::typed(ZirType::Int)],
        },
        sp,
    )?;
    b_dag.set_region_results(dbody, &douts)?;
    let mut m_rdag = b_dag.finish();
    let dr = |v, s, st| ValueDdgRank::new(v, s, DdgEdgeRank::Tier1Static, VersionRank::new(0, st));
    m_rdag.ddg_ranks = vec![
        dr(dp[0], None, 1),
        dr(dc0p[0], None, 2),
        dr(d0r, Some(dc0p[0]), 3),
        dr(dc1p[0], Some(d0r), 4),
        dr(d1r, Some(dc1p[0]), 5),
        dr(douts[0], Some(d1r), 6),
    ];
    verify_par_fork_module(&m_rdag, &ShareRoots::default())?;

    // 4e. Secret ParFork output & secret branch param hit crypto.rs:69 & 277-279; missing chunk region hits par_fork_verify.rs:356.
    let mut pol_out = ParForkVerifyPolicy::default();
    pol_out.secret_values.insert(spec_o[0]);
    assert!(matches!(
        verify_par_fork_module_with_policy(&m_reg, &ShareRoots::default(), &pol_out),
        Err(ParForkVerifyError::CryptosafeViolation { .. })
    ));
    let mut m_reg2 = m_reg.clone();
    if let Some(r_a0) = m_reg2.regions.get_mut(ra0) {
        r_a0.params.push(pr[0]);
    }
    let mut pol_bp = ParForkVerifyPolicy::default();
    pol_bp.secret_values.insert(pr[0]);
    assert!(matches!(
        verify_par_fork_module_with_policy(&m_reg2, &ShareRoots::default(), &pol_bp),
        Err(ParForkVerifyError::CryptosafeViolation { .. })
    ));
    // Reversed & missing VersionRank and missing chunk region in DagSchedule trace-order check!
    let mut m_bad_ord = m_rdag.clone();
    m_bad_ord.ddg_ranks[3] = dr(dc1p[0], Some(d0r), 2);
    assert!(matches!(
        verify_par_fork_module(&m_bad_ord, &ShareRoots::default()),
        Err(ParForkVerifyError::DagOrderViolation { .. })
    ));
    let mut m_miss_sr = m_rdag.clone();
    m_miss_sr.ddg_ranks.retain(|e| e.value != d0r);
    assert!(matches!(
        verify_par_fork_module(&m_miss_sr, &ShareRoots::default()),
        Err(ParForkVerifyError::DagOrderViolation { .. })
    ));
    let mut m_miss_reg = m_rdag.clone();
    m_miss_reg.dag_schedules[0].chunks[0].region = RegionId(999);
    assert!(verify_par_fork_module(&m_miss_reg, &ShareRoots::default()).is_err());
    Ok(())
}
