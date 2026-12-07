//! `#1077` regressions for `PB10 P0-2`: `validate_module` rejects `HeapRc <-> UnboxedScalar`
//! boundary representation mismatches across all structural node boundaries while permitting
//! `Mixed <-> UnboxedScalar` and `HeapRc <-> Mixed`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DagChunkMeta, DagInputSource, DagScheduleEmitSpec, EdgeFact, ElseArm,
    ForkMode, JoinMode, ModuleBuilder, ParBoolOp, ParForkEmitSpec, ParamSpec, RegionKind,
    ValueRepr, WorkQuantum, ZirError, ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn b10_p0_2_rejects_direct_and_indirect_apply_repr_mismatch() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // 1. Direct Apply argument mismatch: Str (HeapRc) -> Bool (UnboxedScalar).
    let mut b = ModuleBuilder::new();
    let (fid_callee, r_callee, p_callee) = b.begin_function(
        interner.intern("callee"),
        &[ParamSpec::new(bool_f.clone())],
        true,
        syn,
    )?;
    b.set_region_results(r_callee, &[p_callee[0]])?;
    let (_, r_main, p_main) = b.begin_function(
        interner.intern("main_direct"),
        &[ParamSpec::new(str_f.clone())],
        true,
        syn,
    )?;
    let (_, outs) = b.emit_apply(
        r_main,
        ApplyTarget::Direct(fid_callee),
        &[p_main[0]],
        std::slice::from_ref(&bool_f),
        syn,
    )?;
    b.set_region_results(r_main, &[outs[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::BoundaryReprMismatch {
            role: "apply-arg",
            outer: ValueRepr::HeapRc,
            inner: ValueRepr::UnboxedScalar,
            ..
        })
    ));

    // 2. Indirect Apply argument mismatch against ZirType::Function.
    let mut b2 = ModuleBuilder::new();
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Bool],
        results: vec![ZirType::Bool],
    });
    let (_, r2, p2) = b2.begin_function(
        interner.intern("main_indirect"),
        &[ParamSpec::new(fn_f), ParamSpec::new(str_f)],
        true,
        syn,
    )?;
    let (_, iouts) = b2.emit_apply(
        r2,
        ApplyTarget::Indirect,
        &[p2[0], p2[1]],
        std::slice::from_ref(&bool_f),
        syn,
    )?;
    b2.set_region_results(r2, &[iouts[0]])?;
    assert!(matches!(
        validate_module(&b2.finish()),
        Err(ZirError::BoundaryReprMismatch {
            role: "indirect-apply-arg",
            outer: ValueRepr::HeapRc,
            inner: ValueRepr::UnboxedScalar,
            ..
        })
    ));
    Ok(())
}

#[test]
fn b10_p0_2_rejects_lambda_and_gamma_repr_mismatch() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // 1. Lambda capture mismatch.
    let mut b3 = ModuleBuilder::new();
    let (_, r3, p3) = b3.begin_function(
        interner.intern("lam"),
        &[ParamSpec::new(str_f.clone())],
        true,
        syn,
    )?;
    let (rl, pl) = b3.create_region(RegionKind::Lambda, &[ParamSpec::new(bool_f.clone())])?;
    b3.set_region_results(rl, &[pl[0]])?;
    let fn_noarg = EdgeFact::typed(ZirType::Function {
        params: Vec::new(),
        results: vec![ZirType::Bool],
    });
    let (_, lv) = b3.emit_lambda(r3, rl, 0, 1, &[p3[0]], fn_noarg, syn)?;
    b3.set_region_results(r3, &[lv])?;
    assert!(matches!(
        validate_module(&b3.finish()),
        Err(ZirError::BoundaryReprMismatch {
            role: "lambda-capture",
            ..
        })
    ));

    // 2. Gamma result mismatch.
    let mut bg = ModuleBuilder::new();
    let (_, rg, pg) = bg.begin_function(
        interner.intern("gam"),
        &[ParamSpec::new(bool_f.clone())],
        true,
        syn,
    )?;
    let (rb0, _) = bg.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c0) = bg.emit_const(rb0, ConstVal::Bool(true), bool_f.clone(), syn)?;
    bg.set_region_results(rb0, &[c0])?;
    let (rb1, _) = bg.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = bg.emit_const(rb1, ConstVal::Bool(false), bool_f, syn)?;
    bg.set_region_results(rb1, &[c1])?;
    let (_, go) = bg.emit_gamma(
        rg,
        pg[0],
        &[],
        &[rb0, rb1],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    bg.set_region_results(rg, &[go[0]])?;
    assert!(matches!(
        validate_module(&bg.finish()),
        Err(ZirError::BoundaryReprMismatch {
            role: "gamma-result",
            ..
        })
    ));
    Ok(())
}

#[test]
fn b10_p0_2_rejects_theta_and_else_repr_mismatch() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // 1. Theta init mismatch.
    let mut bt = ModuleBuilder::new();
    let (_, rt, pt) = bt.begin_function(
        interner.intern("th"),
        &[ParamSpec::new(str_f.clone())],
        true,
        syn,
    )?;
    let (rth, pth) = bt.create_region(RegionKind::ThetaBody, &[ParamSpec::new(bool_f.clone())])?;
    let (_, done) = bt.emit_const(rth, ConstVal::Bool(false), bool_f.clone(), syn)?;
    bt.set_region_results(rth, &[done, pth[0]])?;
    let (_, tho) = bt.emit_theta(rt, rth, &[pt[0]], std::slice::from_ref(&str_f), syn)?;
    bt.set_region_results(rt, &[tho[0]])?;
    assert!(matches!(
        validate_module(&bt.finish()),
        Err(ZirError::BoundaryReprMismatch {
            role: "theta-init",
            ..
        })
    ));

    // 2. ElseHandle body param mismatch.
    let mut be = ModuleBuilder::new();
    let tag_e = interner.intern("err");
    let (_, re, pe) = be.begin_function(
        interner.intern("eh"),
        &[ParamSpec::new(str_f.clone())],
        true,
        syn,
    )?;
    let (reb, peb) = be.create_region(RegionKind::ElseBody, &[ParamSpec::new(bool_f.clone())])?;
    be.set_region_results(reb, &[peb[0]])?;
    let (rea, pea) = be.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(tag_e)))),
            ParamSpec::new(bool_f),
        ],
    )?;
    be.set_region_results(rea, &[pea[1]])?;
    let (_, eo) = be.emit_else_handle(
        re,
        reb,
        &[ElseArm {
            atom: tag_e,
            handler: rea,
        }],
        None,
        &[pe[0]],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    be.set_region_results(re, &[eo[0]])?;
    assert!(matches!(
        validate_module(&be.finish()),
        Err(ZirError::BoundaryReprMismatch {
            role: "else-body-param",
            ..
        })
    ));
    Ok(())
}

#[test]
fn b10_p0_2_rejects_parbool_and_parfork_repr_mismatch() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // 1. ParBool result mismatch.
    let mut bp = ModuleBuilder::new();
    let (_, rp, _) = bp.begin_function(interner.intern("pb"), &[], true, syn)?;
    let (rpb0, _) = bp.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, pb0) = bp.emit_const(rpb0, ConstVal::Bool(true), bool_f.clone(), syn)?;
    bp.set_region_results(rpb0, &[pb0])?;
    let (rpb1, _) = bp.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, pb1) = bp.emit_const(rpb1, ConstVal::Bool(false), bool_f.clone(), syn)?;
    bp.set_region_results(rpb1, &[pb1])?;
    let (_, pbo) = bp.emit_par_bool(
        rp,
        ParBoolOp::And,
        false,
        &[],
        &[rpb0, rpb1],
        str_f.clone(),
        syn,
    )?;
    bp.set_region_results(rp, &[pbo])?;
    assert!(matches!(
        validate_module(&bp.finish()),
        Err(ZirError::BoundaryReprMismatch {
            role: "par-bool-result",
            ..
        })
    ));

    // 2. ParFork SpeculativeSelect arm result mismatch.
    let mut bf = ModuleBuilder::new();
    let (_, rf, _) = bf.begin_function(interner.intern("pf"), &[], true, syn)?;
    let (rcond, _) = bf.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, cv) = bf.emit_const(rcond, ConstVal::Bool(true), bool_f.clone(), syn)?;
    bf.set_region_results(rcond, &[cv])?;
    let (rarm0, _) = bf.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, av0) = bf.emit_const(rarm0, ConstVal::Bool(true), bool_f.clone(), syn)?;
    bf.set_region_results(rarm0, &[av0])?;
    let (rarm1, _) = bf.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, av1) = bf.emit_const(rarm1, ConstVal::Bool(false), bool_f, syn)?;
    bf.set_region_results(rarm1, &[av1])?;
    let q = WorkQuantum::constant(20, 20, 0);
    let (_, pfo) = bf.emit_par_fork(
        rf,
        ParForkEmitSpec {
            join_mode: JoinMode::SpeculativeSelect,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0b11,
            guard: None,
            forwarded_inputs: &[],
            branches: &[rcond, rarm0, rarm1],
            branch_quanta: vec![q, q, q],
            out_facts: std::slice::from_ref(&str_f),
            spec_mem_headroom_pct: 10,
            cryptosafe: false,
        },
        syn,
    )?;
    bf.set_region_results(rf, &[pfo[0]])?;
    assert!(matches!(
        validate_module(&bf.finish()),
        Err(ZirError::BoundaryReprMismatch {
            role: "par-fork-result",
            ..
        })
    ));
    Ok(())
}

#[test]
fn b10_p0_2_rejects_dag_repr_mismatch() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // DagSchedule output mismatch (chunk returns Bool, schedule out claims Str).
    let mut bd = ModuleBuilder::new();
    let (_, rd, pd) = bd.begin_function(
        interner.intern("dag"),
        &[ParamSpec::new(bool_f.clone())],
        true,
        syn,
    )?;
    let (rc0, pc0) = bd.create_region(RegionKind::DagChunk, &[ParamSpec::new(bool_f.clone())])?;
    bd.set_region_results(rc0, &[pc0[0]])?;
    let (rc1, pc1) = bd.create_region(RegionKind::DagChunk, &[ParamSpec::new(bool_f)])?;
    bd.set_region_results(rc1, &[pc1[0]])?;
    let q = WorkQuantum::constant(20, 20, 0);
    let (_, dout) = bd.emit_dag_schedule(
        rd,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Always,
            guard: None,
            outer_inputs: &[pd[0]],
            chunks: vec![
                DagChunkMeta {
                    region: rc0,
                    quantum: q,
                    heft_rank: 1,
                    lpt_rank: 1,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: rc1,
                    quantum: q,
                    heft_rank: 1,
                    lpt_rank: 1,
                    heft_lane: 1,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
            ],
            edges: Vec::new(),
            output_sources: vec![(0, 0)],
            out_facts: std::slice::from_ref(&str_f),
        },
        syn,
    )?;
    bd.set_region_results(rd, &[dout[0]])?;
    assert!(matches!(
        validate_module(&bd.finish()),
        Err(ZirError::BoundaryReprMismatch {
            role: "dag-schedule-result",
            ..
        })
    ));
    Ok(())
}

#[test]
fn b10_p0_2_allows_mixed_across_gamma_boundary() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::unknown();

    let mut bok = ModuleBuilder::new();
    let (_, rok, pok) = bok.begin_function(
        interner.intern("ok_mixed"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(unk_f.clone()),
        ],
        true,
        syn,
    )?;
    let (rm0, pm0) =
        bok.create_region(RegionKind::GammaBranch, &[ParamSpec::new(bool_f.clone())])?;
    bok.set_region_results(rm0, &[pm0[0]])?;
    let (rm1, pm1) = bok.create_region(RegionKind::GammaBranch, &[ParamSpec::new(bool_f)])?;
    bok.set_region_results(rm1, &[pm1[0]])?;
    let (_, mgo) = bok.emit_gamma(
        rok,
        pok[0],
        &[pok[1]],
        &[rm0, rm1],
        std::slice::from_ref(&unk_f),
        syn,
    )?;
    bok.set_region_results(rok, &[mgo[0]])?;
    validate_module(&bok.finish())?;
    Ok(())
}

#[test]
fn b10_p0_2_rejects_theta_iter_result_and_else_handler_default_mismatches() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // 1. Theta iter-feedback mismatch: body param is Str, iter output is Bool.
    let mut bt = ModuleBuilder::new();
    let (_, rt, pt) = bt.begin_function(
        interner.intern("th_it"),
        &[ParamSpec::new(str_f.clone())],
        true,
        syn,
    )?;
    let (rth, _) = bt.create_region(RegionKind::ThetaBody, &[ParamSpec::new(str_f.clone())])?;
    let (_, done) = bt.emit_const(rth, ConstVal::Bool(false), bool_f.clone(), syn)?;
    bt.set_region_results(rth, &[done, done])?;
    let (_, tho) = bt.emit_theta(rt, rth, &[pt[0]], std::slice::from_ref(&str_f), syn)?;
    bt.set_region_results(rt, &[tho[0]])?;
    assert!(matches!(
        validate_module(&bt.finish()),
        Err(ZirError::BoundaryReprMismatch {
            role: "theta-backedge",
            ..
        })
    ));

    // 2. Theta output mismatch: body iter is Str, theta output claims Bool.
    let mut bto = ModuleBuilder::new();
    let (_, rto, pto) = bto.begin_function(
        interner.intern("th_out"),
        &[ParamSpec::new(str_f.clone())],
        true,
        syn,
    )?;
    let (rtho, ptho) =
        bto.create_region(RegionKind::ThetaBody, &[ParamSpec::new(str_f.clone())])?;
    let (_, doneo) = bto.emit_const(rtho, ConstVal::Bool(false), bool_f.clone(), syn)?;
    bto.set_region_results(rtho, &[doneo, ptho[0]])?;
    let (_, thoo) = bto.emit_theta(rto, rtho, &[pto[0]], std::slice::from_ref(&bool_f), syn)?;
    bto.set_region_results(rto, &[thoo[0]])?;
    assert!(matches!(
        validate_module(&bto.finish()),
        Err(ZirError::BoundaryReprMismatch {
            role: "theta-result",
            ..
        })
    ));
    Ok(())
}

#[test]
fn b10_p0_2_rejects_else_handler_and_default_mismatches() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // 1. ElseHandle handler param mismatch (outer Str -> handler param Bool).
    let tag_e = interner.intern("err");
    let mut beh = ModuleBuilder::new();
    let (_, reh, peh) = beh.begin_function(
        interner.intern("eh_hp"),
        &[ParamSpec::new(str_f.clone())],
        true,
        syn,
    )?;
    let (reb, peb) = beh.create_region(RegionKind::ElseBody, &[ParamSpec::new(str_f.clone())])?;
    beh.set_region_results(reb, &[peb[0]])?;
    let (rea, pea) = beh.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(tag_e)))),
            ParamSpec::new(bool_f.clone()),
        ],
    )?;
    beh.set_region_results(rea, &[pea[1]])?;
    let (_, eho) = beh.emit_else_handle(
        reh,
        reb,
        &[ElseArm {
            atom: tag_e,
            handler: rea,
        }],
        None,
        &[peh[0]],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    beh.set_region_results(reh, &[eho[0]])?;
    assert!(matches!(
        validate_module(&beh.finish()),
        Err(ZirError::BoundaryReprMismatch {
            role: "else-arm-param",
            ..
        })
    ));
    Ok(())
}

#[test]
fn b10_p0_2_rejects_else_default_result_mismatch() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // ElseHandle default result mismatch (default returns Bool, out claims Str).
    let mut bed = ModuleBuilder::new();
    let (_, red, ped) = bed.begin_function(
        interner.intern("eh_dr"),
        &[ParamSpec::new(str_f.clone())],
        true,
        syn,
    )?;
    let (rebd, pebd) = bed.create_region(RegionKind::ElseBody, &[ParamSpec::new(str_f.clone())])?;
    bed.set_region_results(rebd, &[pebd[0]])?;
    let (rdef, _) = bed.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(None))),
            ParamSpec::new(str_f.clone()),
        ],
    )?;
    let (_, cdef) = bed.emit_const(rdef, ConstVal::Bool(false), bool_f, syn)?;
    bed.set_region_results(rdef, &[cdef])?;
    let (_, ehdo) = bed.emit_else_handle(
        red,
        rebd,
        &[],
        Some(rdef),
        &[ped[0]],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    bed.set_region_results(red, &[ehdo[0]])?;
    assert!(matches!(
        validate_module(&bed.finish()),
        Err(ZirError::BoundaryReprMismatch {
            role: "else-arm-result",
            ..
        })
    ));
    Ok(())
}

#[test]
fn b10_p0_2_rejects_parfork_all_param_and_dag_chunk_edge_mismatches() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let q = WorkQuantum::constant(20, 20, 0);

    // 1. ParFork JoinMode::All branch result mismatch.
    let mut bf = ModuleBuilder::new();
    let (_, rf, pf) = bf.begin_function(
        interner.intern("pf_all"),
        &[ParamSpec::new(str_f.clone())],
        true,
        syn,
    )?;
    let (rb0, pb0) =
        bf.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(str_f.clone())])?;
    bf.set_region_results(rb0, &[pb0[0]])?;
    let (rb1, _) = bf.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(str_f.clone())])?;
    let (_, cb1) = bf.emit_const(rb1, ConstVal::Bool(true), bool_f.clone(), syn)?;
    bf.set_region_results(rb1, &[cb1])?;
    let (_, pfo) = bf.emit_par_fork(
        rf,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[pf[0]],
            branches: &[rb0, rb1],
            branch_quanta: vec![q, q],
            out_facts: &[str_f.clone(), str_f.clone()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        syn,
    )?;
    bf.set_region_results(rf, &[pfo[0]])?;
    assert!(matches!(
        validate_module(&bf.finish()),
        Err(ZirError::BoundaryReprMismatch {
            role: "par-fork-result",
            ..
        })
    ));
    Ok(())
}

#[test]
fn b10_p0_2_rejects_dag_chunk_edge_mismatch() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let q = WorkQuantum::constant(20, 20, 0);

    // DagSchedule inter-chunk edge mismatch (chunk 0 returns Bool, chunk 1 expects Str).
    let mut bd = ModuleBuilder::new();
    let (_, rd, pd) = bd.begin_function(
        interner.intern("dag_e"),
        &[ParamSpec::new(bool_f.clone())],
        true,
        syn,
    )?;
    let (rc0, pc0) = bd.create_region(RegionKind::DagChunk, &[ParamSpec::new(bool_f.clone())])?;
    bd.set_region_results(rc0, &[pc0[0]])?;
    let (rc1, pc1) = bd.create_region(RegionKind::DagChunk, &[ParamSpec::new(str_f.clone())])?;
    bd.set_region_results(rc1, &[pc1[0]])?;
    let (_, dout) = bd.emit_dag_schedule(
        rd,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Always,
            guard: None,
            outer_inputs: &[pd[0]],
            chunks: vec![
                DagChunkMeta {
                    region: rc0,
                    quantum: q,
                    heft_rank: 2,
                    lpt_rank: 2,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: rc1,
                    quantum: q,
                    heft_rank: 1,
                    lpt_rank: 1,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::ChunkOutput {
                        chunk: 0,
                        result_idx: 0,
                    }],
                    result_count: 1,
                },
            ],
            edges: vec![zed_zir::DagChunkEdge {
                from_chunk: 0,
                to_chunk: 1,
            }],
            output_sources: vec![(1, 0)],
            out_facts: std::slice::from_ref(&str_f),
        },
        syn,
    )?;
    bd.set_region_results(rd, &[dout[0]])?;
    assert!(matches!(
        validate_module(&bd.finish()),
        Err(ZirError::BoundaryReprMismatch {
            role: "dag-chunk-edge",
            ..
        })
    ));
    Ok(())
}

#[test]
fn b10_p0_2_rejects_indirect_lambda_body_and_parbool_param_mismatches() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::unknown();

    // 1. Indirect apply to Lambda whose EdgeFact is Unknown (hits Lambda-origin check).
    let mut b1 = ModuleBuilder::new();
    let (_, r1, p1) = b1.begin_function(
        interner.intern("ind_lam"),
        &[ParamSpec::new(str_f.clone())],
        true,
        syn,
    )?;
    let (rl, pl) = b1.create_region(RegionKind::Lambda, &[ParamSpec::new(bool_f.clone())])?;
    b1.set_region_results(rl, &[pl[0]])?;
    let fn_unk = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Unknown],
        results: vec![ZirType::Unknown],
    });
    let (_, lv) = b1.emit_lambda(r1, rl, 1, 1, &[], fn_unk, syn)?;
    let (_, ao) = b1.emit_apply(
        r1,
        ApplyTarget::Indirect,
        &[lv, p1[0]],
        std::slice::from_ref(&unk_f),
        syn,
    )?;
    b1.set_region_results(r1, &[ao[0]])?;
    assert!(matches!(
        validate_module(&b1.finish()),
        Err(ZirError::BoundaryReprMismatch {
            role: "indirect-apply-arg",
            ..
        })
    ));

    // 2. ParBool forwarded param mismatch (Str outer -> Bool branch param).
    let mut bp = ModuleBuilder::new();
    let (_, rp, pp) =
        bp.begin_function(interner.intern("pb_p"), &[ParamSpec::new(str_f)], true, syn)?;
    let (rb0, _) =
        bp.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(bool_f.clone())])?;
    let (_, cb0) = bp.emit_const(rb0, ConstVal::Bool(true), bool_f.clone(), syn)?;
    bp.set_region_results(rb0, &[cb0])?;
    let (rb1, _) =
        bp.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(bool_f.clone())])?;
    let (_, cb1) = bp.emit_const(rb1, ConstVal::Bool(false), bool_f.clone(), syn)?;
    bp.set_region_results(rb1, &[cb1])?;
    let (_, pbo) =
        bp.emit_par_bool(rp, ParBoolOp::Or, false, &[pp[0]], &[rb0, rb1], bool_f, syn)?;
    bp.set_region_results(rp, &[pbo])?;
    assert!(matches!(
        validate_module(&bp.finish()),
        Err(ZirError::BoundaryReprMismatch {
            role: "par-bool-param",
            ..
        })
    ));
    Ok(())
}

#[test]
fn b10_p0_2_rejects_parfork_cancel_and_dag_chunk_param_mismatches() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let q = WorkQuantum::constant(20, 20, 0);

    // 1. ParFork JoinMode::CancelOnFalse result mismatch (branch returns Bool, out claims Str).
    let mut bf = ModuleBuilder::new();
    let (_, rf, _) = bf.begin_function(interner.intern("pf_cf"), &[], true, syn)?;
    let (rb0, _) = bf.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, cb0) = bf.emit_const(rb0, ConstVal::Bool(true), bool_f.clone(), syn)?;
    bf.set_region_results(rb0, &[cb0])?;
    let (rb1, _) = bf.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, cb1) = bf.emit_const(rb1, ConstVal::Bool(false), bool_f.clone(), syn)?;
    bf.set_region_results(rb1, &[cb1])?;
    let (_, pfo) = bf.emit_par_fork(
        rf,
        ParForkEmitSpec {
            join_mode: JoinMode::CancelOnFalse,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &[rb0, rb1],
            branch_quanta: vec![q, q],
            out_facts: std::slice::from_ref(&str_f),
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        syn,
    )?;
    bf.set_region_results(rf, &[pfo[0]])?;
    assert!(matches!(
        validate_module(&bf.finish()),
        Err(ZirError::BoundaryReprMismatch {
            role: "par-fork-result",
            ..
        })
    ));
    Ok(())
}

#[test]
fn b10_p0_2_rejects_dag_chunk_param_mismatch() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let q = WorkQuantum::constant(20, 20, 0);

    // DagSchedule chunk-param mismatch (outer Str -> chunk param Bool).
    let mut bd = ModuleBuilder::new();
    let (_, rd, pd) = bd.begin_function(
        interner.intern("dag_p"),
        &[ParamSpec::new(str_f)],
        true,
        syn,
    )?;
    let (rc0, pc0) = bd.create_region(RegionKind::DagChunk, &[ParamSpec::new(bool_f.clone())])?;
    bd.set_region_results(rc0, &[pc0[0]])?;
    let (rc1, pc1) = bd.create_region(RegionKind::DagChunk, &[ParamSpec::new(bool_f.clone())])?;
    bd.set_region_results(rc1, &[pc1[0]])?;
    let (_, dout) = bd.emit_dag_schedule(
        rd,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Always,
            guard: None,
            outer_inputs: &[pd[0]],
            chunks: vec![
                DagChunkMeta {
                    region: rc0,
                    quantum: q,
                    heft_rank: 1,
                    lpt_rank: 1,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: rc1,
                    quantum: q,
                    heft_rank: 1,
                    lpt_rank: 1,
                    heft_lane: 1,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
            ],
            edges: Vec::new(),
            output_sources: vec![(0, 0)],
            out_facts: std::slice::from_ref(&bool_f),
        },
        syn,
    )?;
    bd.set_region_results(rd, &[dout[0]])?;
    assert!(matches!(
        validate_module(&bd.finish()),
        Err(ZirError::BoundaryReprMismatch {
            role: "dag-chunk-param",
            ..
        })
    ));
    Ok(())
}

#[test]
fn b10_p0_2_else_body_caught_atom_allowed_but_uncaught_rejected() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let oob = interner.intern("outOfBounds");
    let other = interner.intern("otherErr");

    // 1. Caught atom (`#outOfBounds` body result + matching `#outOfBounds` arm returning `Str`):
    // valid after PE folds a failing expression to a constant atom.
    let mut ok_b = ModuleBuilder::new();
    let (_, rf, pf) = ok_b.begin_function(
        interner.intern("else_caught_atom"),
        &[ParamSpec::new(str_f.clone())],
        true,
        syn,
    )?;
    let (rb, _) = ok_b.create_region(RegionKind::ElseBody, &[ParamSpec::new(str_f.clone())])?;
    let (_, ca) = ok_b.emit_const(
        rb,
        ConstVal::Atom(oob),
        EdgeFact::typed(ZirType::Atom(Some(oob))),
        syn,
    )?;
    ok_b.set_region_results(rb, &[ca])?;
    let (rh, ph) = ok_b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob)))),
            ParamSpec::new(str_f.clone()),
        ],
    )?;
    ok_b.set_region_results(rh, &[ph[1]])?;
    let (_, eo) = ok_b.emit_else_handle(
        rf,
        rb,
        &[ElseArm {
            atom: oob,
            handler: rh,
        }],
        None,
        &[pf[0]],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    ok_b.set_region_results(rf, &[eo[0]])?;
    assert!(validate_module(&ok_b.finish()).is_ok());

    // 2. Uncaught atom (`#otherErr` body result with only `#outOfBounds` arm and no default):
    // still rejected as `else-body-result` mismatch.
    let mut bad_b = ModuleBuilder::new();
    let (_, rf2, pf2) = bad_b.begin_function(
        interner.intern("else_uncaught_atom"),
        &[ParamSpec::new(str_f.clone())],
        true,
        syn,
    )?;
    let (rb2, _) = bad_b.create_region(RegionKind::ElseBody, &[ParamSpec::new(str_f.clone())])?;
    let (_, ca2) = bad_b.emit_const(
        rb2,
        ConstVal::Atom(other),
        EdgeFact::typed(ZirType::Atom(Some(other))),
        syn,
    )?;
    bad_b.set_region_results(rb2, &[ca2])?;
    let (rh2, ph2) = bad_b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob)))),
            ParamSpec::new(str_f.clone()),
        ],
    )?;
    bad_b.set_region_results(rh2, &[ph2[1]])?;
    let (_, eo2) = bad_b.emit_else_handle(
        rf2,
        rb2,
        &[ElseArm {
            atom: oob,
            handler: rh2,
        }],
        None,
        &[pf2[0]],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    bad_b.set_region_results(rf2, &[eo2[0]])?;
    assert!(matches!(
        validate_module(&bad_b.finish()),
        Err(ZirError::BoundaryReprMismatch {
            role: "else-body-result",
            ..
        })
    ));
    Ok(())
}
