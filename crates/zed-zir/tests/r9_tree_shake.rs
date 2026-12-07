#![forbid(unsafe_code)]
//! Exhaustive structural, reachability, compaction, metadata/plan preservation,
//! Perceus RC balance, α-hash stability, and fail-closed tests for
//! `zed_zir::tree_shake` (`R9-04b/tree-shake-zir-core`).

use std::error::Error;

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, ConstId, ConstVal, DagChunkEdge, DagChunkMeta, DagInputSource,
    DagScheduleEmitSpec, DagSchedulePlan, DdgEdgeRank, DynamicPatchSpec, EdgeFact, ElseArm,
    EmptyLevelPolicy, ForkMode, FuncId, IdSpan, JoinMode, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, NodeId, NodeKind, NodeRemapInfo, OriginDescriptor, ParBoolOp, ParForkEmitSpec,
    ParForkPlan, ParamSpec, PatchDomainPrune, PatchOpKind, PatchPlan, PatchTargetKind, PortOp,
    PrimOp, RegionId, RegionKind, ReindexEmitSpec, RemapMoveKind, SplicePlan, TreeShakeRoots,
    ValueDdgRank, ValueId, ValueKeyPath, ValueOrigin, VersionRank, WorkQuantum,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirError,
    ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_module,
    compute_reachable_funcs, tree_shake_module, tree_shake_with_rc, validate_module,
    verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn fn1_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}

fn call1(
    b: &mut ModuleBuilder,
    reg: RegionId,
    callee: FuncId,
    arg: ValueId,
) -> Result<ValueId, ZirError> {
    let sp = Span::synthetic();
    Ok(
        b.emit_apply(reg, ApplyTarget::Direct(callee), &[arg], &[int_f()], sp)?
            .1[0],
    )
}

fn reg1(b: &mut ModuleBuilder, kind: RegionKind) -> Result<(RegionId, ValueId), ZirError> {
    let (r, ps) = b.create_region(kind, &[ParamSpec::new(int_f())])?;
    Ok((r, ps[0]))
}

fn add_const_fn(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    delta: i64,
    exported: bool,
) -> Result<(FuncId, RegionId, ValueId, ValueId), ZirError> {
    let sp = Span::synthetic();
    let (fid, rid, ps) = b.begin_function(
        interner.intern(name),
        &[ParamSpec::new(int_f())],
        exported,
        sp,
    )?;
    let (_, c) = b.emit_const(rid, ConstVal::Int(Int::from(delta)), int_f(), sp)?;
    let (_, out) = b.emit_prim(rid, PrimOp::Add, &[ps[0], c], int_f(), sp)?;
    b.set_region_results(rid, &[out])?;
    Ok((fid, rid, ps[0], out))
}

fn add_caller(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    callee: FuncId,
    exported: bool,
) -> Result<(FuncId, RegionId, ValueId), ZirError> {
    let sp = Span::synthetic();
    let (fid, rid, ps) = b.begin_function(
        interner.intern(name),
        &[ParamSpec::new(int_f())],
        exported,
        sp,
    )?;
    let out = call1(b, rid, callee, ps[0])?;
    b.set_region_results(rid, &[out])?;
    Ok((fid, rid, out))
}

fn build_minimal_chain(interner: &mut Interner) -> Result<ZirModule, ZirError> {
    let mut b = ModuleBuilder::new();
    let (mc, _, _, _) = add_const_fn(&mut b, interner, "c", 7, false)?;
    let (mb, _, _) = add_caller(&mut b, interner, "b", mc, false)?;
    let (ma, _, _) = add_caller(&mut b, interner, "a", mb, false)?;
    let (mm, _, _) = add_caller(&mut b, interner, "main", ma, true)?;
    b.set_entry(mm);
    Ok(b.finish())
}

#[test]
fn dead_helpers_pruned_transitive_chains_kept_and_idempotent() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();

    let dead_atom = interner.intern("dead_only_atom");
    let (f_dead0, r_dead0, p_dead0) = b.begin_function(
        interner.intern("dead0"),
        &[ParamSpec::new(int_f())],
        false,
        sp,
    )?;
    let _ = b.emit_const(
        r_dead0,
        ConstVal::Atom(dead_atom),
        EdgeFact::typed(ZirType::Atom(Some(dead_atom))),
        sp,
    )?;
    let _ = b.emit_const(
        r_dead0,
        ConstVal::Str("dead_only_string".to_owned()),
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    b.set_region_results(r_dead0, &[p_dead0[0]])?;

    let (f_c, _, _, _) = add_const_fn(&mut b, &mut interner, "c", 7, false)?;
    let (f_b, _, _) = add_caller(&mut b, &mut interner, "b", f_c, false)?;
    let (f_a, _, _) = add_caller(&mut b, &mut interner, "a", f_b, false)?;
    let (f_main, _, _) = add_caller(&mut b, &mut interner, "main", f_a, true)?;
    let (f_dead1, _, _) = add_caller(&mut b, &mut interner, "dead1", f_dead0, false)?;
    b.set_entry(f_main);
    let orig = b.finish();
    validate_module(&orig)?;

    let reach = compute_reachable_funcs(&orig, &TreeShakeRoots::entry_and_exported())?;
    assert_eq!(reach, vec![false, true, true, true, true, false]);

    let (shaken, st) = tree_shake_module(&orig, &TreeShakeRoots::EntryAndExported)?;
    validate_module(&shaken)?;
    assert_eq!(
        (st.funcs_before, st.funcs_after, st.funcs_removed),
        (6, 4, 2)
    );
    assert!(st.regions_removed >= 2 && st.nodes_removed >= 3);
    assert!(!st.is_reachable(f_dead0) && !st.is_reachable(f_dead1) && st.is_reachable(f_main));
    assert_eq!(st.remapped_func(f_dead0), None);
    assert_eq!(st.remapped_func(f_c), Some(FuncId(0)));
    assert_eq!(st.remapped_func(f_main), Some(FuncId(3)));
    assert_eq!((shaken.entry, shaken.consts.len()), (Some(FuncId(3)), 1));

    let minimal = build_minimal_chain(&mut interner)?;
    let h_shaken = alpha_hash_module(&shaken, &interner)?;
    assert_eq!(h_shaken, alpha_hash_module(&minimal, &interner)?);

    let (shaken2, st2) = tree_shake_module(&shaken, &TreeShakeRoots::EntryAndExported)?;
    assert_eq!(
        (st2.funcs_removed, st2.regions_removed, st2.nodes_removed),
        (0, 0, 0)
    );
    assert_eq!(shaken2, shaken);
    assert_eq!(alpha_hash_module(&shaken2, &interner)?, h_shaken);
    Ok(())
}

fn wire_mutual_pair(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    na: &str,
    nb: &str,
) -> Result<(FuncId, FuncId), ZirError> {
    let sp = Span::synthetic();
    let (fa, ra, pa) =
        b.begin_function(interner.intern(na), &[ParamSpec::new(int_f())], false, sp)?;
    let (fb, rb, pb) =
        b.begin_function(interner.intern(nb), &[ParamSpec::new(int_f())], false, sp)?;
    let oa = call1(b, ra, fb, pa[0])?;
    b.set_region_results(ra, &[oa])?;
    let ob = call1(b, rb, fa, pb[0])?;
    b.set_region_results(rb, &[ob])?;
    Ok((fa, fb))
}

#[test]
fn mutual_recursion_scc_kept_when_live_and_pruned_when_dead() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (dead_a, dead_b) = wire_mutual_pair(&mut b, &mut interner, "dead_even", "dead_odd")?;
    let (live_a, live_b) = wire_mutual_pair(&mut b, &mut interner, "even", "odd")?;
    let (main_f, _, _) = add_caller(&mut b, &mut interner, "main", live_a, true)?;
    b.set_entry(main_f);
    let m = b.finish();
    validate_module(&m)?;

    let (shaken, rc_plan, st) = tree_shake_with_rc(&m, &TreeShakeRoots::EntryAndExported)?;
    validate_module(&shaken)?;
    verify_rc_balance(&shaken, &rc_plan)?;
    assert_eq!((st.funcs_after, st.funcs_removed), (3, 2));
    assert!(!st.is_reachable(dead_a) && !st.is_reachable(dead_b));
    assert!(st.is_reachable(live_a) && st.is_reachable(live_b));
    Ok(())
}

#[test]
fn post_specialization_prunes_original_and_dead_branch_with_dangling_control() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();

    let (f_live_leaf, _, _, _) = add_const_fn(&mut b, &mut interner, "live_leaf", 10, false)?;
    let (f_dead_br, _, _, _) =
        add_const_fn(&mut b, &mut interner, "dead_on_false_branch", 99, false)?;
    let (f_orig, r_orig, p_orig) = b.begin_function(
        interner.intern("f"),
        &[ParamSpec::new(bool_f()), ParamSpec::new(int_f())],
        false,
        sp,
    )?;
    let (r_t, pt) = reg1(&mut b, RegionKind::GammaBranch)?;
    let ot = call1(&mut b, r_t, f_live_leaf, pt)?;
    b.set_region_results(r_t, &[ot])?;
    let (r_f, pf) = reg1(&mut b, RegionKind::GammaBranch)?;
    let of = call1(&mut b, r_f, f_dead_br, pf)?;
    b.set_region_results(r_f, &[of])?;
    let (_, g_out) = b.emit_gamma(r_orig, p_orig[0], &[p_orig[1]], &[r_t, r_f], &[int_f()], sp)?;
    b.set_region_results(r_orig, &[g_out[0]])?;

    let (f_spec, _, _) = add_caller(&mut b, &mut interner, "__spec_f", f_live_leaf, false)?;
    let (f_main, _, _) = add_caller(&mut b, &mut interner, "main", f_spec, true)?;
    b.set_entry(f_main);
    let m = b.finish();
    validate_module(&m)?;

    let (shaken, rc_plan, st) = tree_shake_with_rc(&m, &TreeShakeRoots::EntryAndExported)?;
    validate_module(&shaken)?;
    verify_rc_balance(&shaken, &rc_plan)?;
    assert_eq!(
        (st.funcs_before, st.funcs_after, st.funcs_removed),
        (5, 3, 2)
    );
    assert!(!st.is_reachable(f_orig) && !st.is_reachable(f_dead_br));
    assert!(st.is_reachable(f_live_leaf) && st.is_reachable(f_spec) && st.is_reachable(f_main));

    let mut bad = shaken;
    for (_, node) in bad.nodes.iter_enumerated_mut() {
        if let NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } = &mut node.kind
        {
            *fid = FuncId(4);
            break;
        }
    }
    assert!(matches!(
        validate_module(&bad),
        Err(ZirError::FuncOutOfBounds {
            func: FuncId(4),
            count: 3
        })
    ));
    Ok(())
}

fn emit_lambda_gamma_theta(
    b: &mut ModuleBuilder,
    body: RegionId,
    x: ValueId,
    cond: ValueId,
    callees: &[FuncId],
) -> Result<ValueId, ZirError> {
    let sp = Span::synthetic();
    let (_, x_lp) = b.emit_load_param(body, 0, int_f(), sp)?;
    let (r_lam, p_lam) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
    )?;
    let o_lam = call1(b, r_lam, callees[0], p_lam[0])?;
    let (_, s_lam) = b.emit_prim(r_lam, PrimOp::Add, &[o_lam, p_lam[1]], int_f(), sp)?;
    b.set_region_results(r_lam, &[s_lam])?;
    let (_, lam_val) = b.emit_lambda(body, r_lam, 1, 1, &[x_lp], fn1_f(), sp)?;
    let (_, v1) = b.emit_apply(body, ApplyTarget::Indirect, &[lam_val, x], &[int_f()], sp)?;

    let (rg0, pg0) = reg1(b, RegionKind::GammaBranch)?;
    let og0 = call1(b, rg0, callees[1], pg0)?;
    b.set_region_results(rg0, &[og0])?;
    let (rg1, pg1) = reg1(b, RegionKind::GammaBranch)?;
    b.set_region_results(rg1, &[pg1])?;
    let (_, v2) = b.emit_gamma(body, cond, &[v1[0]], &[rg0, rg1], &[int_f()], sp)?;

    let (rt, pt) = reg1(b, RegionKind::ThetaBody)?;
    let ot = call1(b, rt, callees[2], pt)?;
    let (_, f_bool) = b.emit_const(rt, ConstVal::Bool(false), bool_f(), sp)?;
    b.set_region_results(rt, &[f_bool, ot])?;
    Ok(b.emit_theta(body, rt, &[v2[0]], &[int_f()], sp)?.1[0])
}

fn emit_else_and_par_bool(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    body: RegionId,
    v_in: ValueId,
    callees: &[FuncId],
) -> Result<ValueId, ZirError> {
    let sp = Span::synthetic();
    let err_atom = interner.intern("err_a");
    let atom_f = EdgeFact::typed(ZirType::Atom(Some(err_atom)));
    let (re_b, pe_b) = reg1(b, RegionKind::ElseBody)?;
    let oe_b = call1(b, re_b, callees[3], pe_b)?;
    b.set_region_results(re_b, &[oe_b])?;
    let (re_a, pe_a) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(atom_f.clone()), ParamSpec::new(int_f())],
    )?;
    let oe_a = call1(b, re_a, callees[4], pe_a[1])?;
    b.set_region_results(re_a, &[oe_a])?;
    let (re_d, pe_d) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(atom_f), ParamSpec::new(int_f())],
    )?;
    let oe_d = call1(b, re_d, callees[5], pe_d[1])?;
    b.set_region_results(re_d, &[oe_d])?;
    let arms = [ElseArm {
        atom: err_atom,
        handler: re_a,
    }];
    let (_, v4) = b.emit_else_handle(body, re_b, &arms, Some(re_d), &[v_in], &[int_f()], sp)?;

    let (re_b2, pe_b2) = reg1(b, RegionKind::ElseBody)?;
    b.set_region_results(re_b2, &[pe_b2])?;
    let (_, v5) = b.emit_else_handle(body, re_b2, &[], None, &[v4[0]], &[int_f()], sp)?;

    let (rpb0, ppb0) = reg1(b, RegionKind::ParBoolBranch)?;
    let opb0 = call1(b, rpb0, callees[6], ppb0)?;
    let (_, z0) = b.emit_const(rpb0, ConstVal::Int(Int::from(0)), int_f(), sp)?;
    let (_, b0) = b.emit_prim(rpb0, PrimOp::Gt, &[opb0, z0], bool_f(), sp)?;
    b.set_region_results(rpb0, &[b0])?;
    let (rpb1, _) = reg1(b, RegionKind::ParBoolBranch)?;
    let (_, b1) = b.emit_const(rpb1, ConstVal::Bool(true), bool_f(), sp)?;
    b.set_region_results(rpb1, &[b1])?;
    let _ = b.emit_par_bool(
        body,
        ParBoolOp::And,
        false,
        &[v5[0]],
        &[rpb0, rpb1],
        bool_f(),
        sp,
    )?;
    Ok(v5[0])
}

fn emit_two_arm_par_fork(
    b: &mut ModuleBuilder,
    body: RegionId,
    v_in: ValueId,
    guard: Option<ValueId>,
    callee: Option<FuncId>,
) -> Result<ValueId, ZirError> {
    let sp = Span::synthetic();
    let (r0, p0) = reg1(b, RegionKind::ParForkBranch)?;
    let o0 = match callee {
        Some(f) => call1(b, r0, f, p0)?,
        None => p0,
    };
    b.set_region_results(r0, &[o0])?;
    let (r1, p1) = reg1(b, RegionKind::ParForkBranch)?;
    b.set_region_results(r1, &[p1])?;
    let (fork_mode, q) = if guard.is_some() {
        (ForkMode::Guarded, WorkQuantum::new(10, 80, 80, 0, true))
    } else {
        (ForkMode::Inline, WorkQuantum::constant(5, 10, 0))
    };
    let spec = ParForkEmitSpec {
        join_mode: JoinMode::All,
        fork_mode,
        spec_arm_mask: 0,
        guard,
        forwarded_inputs: &[v_in],
        branches: &[r0, r1],
        branch_quanta: vec![q; 2],
        out_facts: &[int_f(), int_f()],
        spec_mem_headroom_pct: 0,
        cryptosafe: false,
    };
    Ok(b.emit_par_fork(body, spec, sp)?.1[0])
}

fn emit_par_fork_and_dag(
    b: &mut ModuleBuilder,
    body: RegionId,
    v_in: ValueId,
    cond: ValueId,
    callees: &[FuncId],
) -> Result<ValueId, ZirError> {
    let sp = Span::synthetic();
    let pf_out = emit_two_arm_par_fork(b, body, v_in, Some(cond), Some(callees[7]))?;
    let _ = emit_two_arm_par_fork(b, body, v_in, None, None)?;

    let (dc0, dcp0) = reg1(b, RegionKind::DagChunk)?;
    let odc0 = call1(b, dc0, callees[8], dcp0)?;
    b.set_region_results(dc0, &[odc0])?;
    let (dc1, dcp1) = reg1(b, RegionKind::DagChunk)?;
    b.set_region_results(dc1, &[dcp1])?;
    let q = WorkQuantum::constant(5, 10, 0);
    let dag_spec = DagScheduleEmitSpec {
        fork_mode: ForkMode::Inline,
        guard: None,
        outer_inputs: &[pf_out],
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
        out_facts: &[int_f()],
    };
    Ok(b.emit_dag_schedule(body, dag_spec, sp)?.1[0])
}

#[test]
fn all_nested_region_kinds_keep_live_and_prune_dead_callees() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();

    let (dead_c, _, _, _) = add_const_fn(&mut b, &mut interner, "dead_nested", 99, false)?;
    let (f_dead, r_dead, p_dead) = b.begin_function(
        interner.intern("dead_host"),
        &[ParamSpec::new(int_f()), ParamSpec::new(bool_f())],
        false,
        sp,
    )?;
    let dead_arr = [dead_c; 9];
    let d1 = emit_lambda_gamma_theta(&mut b, r_dead, p_dead[0], p_dead[1], &dead_arr)?;
    let d2 = emit_else_and_par_bool(&mut b, &mut interner, r_dead, d1, &dead_arr)?;
    let d3 = emit_par_fork_and_dag(&mut b, r_dead, d2, p_dead[1], &dead_arr)?;
    b.set_region_results(r_dead, &[d3])?;

    let mut live_callees = [FuncId(0); 9];
    for (idx, slot) in live_callees.iter_mut().enumerate() {
        *slot = add_const_fn(
            &mut b,
            &mut interner,
            &format!("live_k{idx}"),
            idx as i64 + 1,
            false,
        )?
        .0;
    }
    let port_sym = interner.intern("stdio");
    let st_f = EdgeFact::typed(ZirType::State(port_sym));
    let (f_main, r_main, p_main) = b.begin_function(
        interner.intern("main"),
        &[
            ParamSpec::new(int_f()),
            ParamSpec::new(bool_f()),
            ParamSpec::new(st_f.clone()),
        ],
        true,
        sp,
    )?;
    let v1 = emit_lambda_gamma_theta(&mut b, r_main, p_main[0], p_main[1], &live_callees)?;
    let v2 = emit_else_and_par_bool(&mut b, &mut interner, r_main, v1, &live_callees)?;
    let res = emit_par_fork_and_dag(&mut b, r_main, v2, p_main[1], &live_callees)?;
    let (_, po) = b.emit_port_call(
        r_main,
        port_sym,
        PortOp::Push,
        &[p_main[2], res],
        &[st_f],
        sp,
    )?;
    b.set_region_results(r_main, &[res, po[0]])?;
    let _ = b.emit_return(r_main, &[res, po[0]], sp)?;
    b.set_entry(f_main);

    let m = b.finish();
    validate_module(&m)?;
    let (shaken, rc_plan, st) = tree_shake_with_rc(&m, &TreeShakeRoots::EntryAndExported)?;
    validate_module(&shaken)?;
    verify_rc_balance(&shaken, &rc_plan)?;
    assert_eq!(
        (st.funcs_before, st.funcs_after, st.funcs_removed),
        (12, 10, 2)
    );
    assert!(!st.is_reachable(dead_c) && !st.is_reachable(f_dead));
    assert!(live_callees.iter().all(|&f| st.is_reachable(f)));
    assert_eq!(
        (shaken.par_fork_plans.len(), shaken.dag_schedules.len()),
        (2, 1)
    );
    Ok(())
}

fn identity_cert() -> ZirInjectivityCert {
    let mut h = Hasher::new(Domain::Cert);
    h.write_tag(1);
    let digest: Digest = h.finish();
    ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    }
}

fn build_reindex_fn(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    exported: bool,
) -> Result<(FuncId, ValueId, ValueId, ValueId, ValueId), ZirError> {
    let sp = Span::synthetic();
    let map_f = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
    let (fid, rid, ps) = b.begin_function(
        interner.intern(name),
        &[ParamSpec::new(map_f.clone()), ParamSpec::new(int_f())],
        exported,
        sp,
    )?;
    b.set_fact(ps[0], map_f.clone().with_alias(AliasClass::Region(rid)))?;
    let (r_key, pk) = reg1(b, RegionKind::Lambda)?;
    b.set_region_results(r_key, &[pk])?;
    let (_, kf) = b.emit_lambda(rid, r_key, 1, 1, &[], fn1_f(), sp)?;
    let spec = ReindexEmitSpec {
        move_kind: RemapMoveKind::Repack,
        cert: identity_cert(),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
        keypath: None,
    };
    let (_, out) = b.emit_reindex(rid, ps[0], kf, None, spec, map_f, sp)?;
    b.set_region_results(rid, &[out])?;
    Ok((fid, ps[0], ps[1], kf, out))
}

fn mk_patch(
    interner: &Interner,
    prune: PatchDomainPrune,
    spec: Option<DynamicPatchSpec>,
) -> PatchPlan {
    let p = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        prune,
        Vec::new(),
        None,
        Span::synthetic(),
        interner,
    );
    if let Some(s) = spec {
        p.with_dynamic_delta(s, interner)
    } else {
        p
    }
}

fn mk_splice(
    interner: &Interner,
    prune: PatchDomainPrune,
    spec: Option<DynamicPatchSpec>,
) -> SplicePlan {
    let p = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        None,
        prune,
        Vec::new(),
        None,
        Span::synthetic(),
        interner,
    );
    if let Some(s) = spec {
        p.with_dynamic_delta(s, interner)
    } else {
        p
    }
}

fn attach_meta_and_plans(
    m: &mut ZirModule,
    interner: &Interner,
    dead: (ValueId, ValueId, ValueId, FuncId, FuncId),
    live: (ValueId, ValueId, ValueId, ValueId, FuncId, FuncId),
) {
    let (d_src, d_key, d_out, f_du, f_ds) = dead;
    let (l_src, l_key, l_kf, l_out, f_lu, f_ls) = live;
    let t1 = |v| ValueDdgRank::new(v, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 0));
    m.ddg_ranks = vec![
        t1(d_src),
        t1(l_src),
        t1(l_key),
        t1(l_kf),
        ValueDdgRank::new(
            l_out,
            Some(l_src),
            DdgEdgeRank::Tier2VersionedRead { ver_epoch: 0 },
            VersionRank::new(1, 0),
        ),
    ];
    let p_miss = PatchDomainPrune {
        may_emit_missing: true,
        ..PatchDomainPrune::default()
    };
    let p_oob = PatchDomainPrune {
        may_emit_oob: true,
        ..PatchDomainPrune::default()
    };
    let d_spec = DynamicPatchSpec::new(d_key)
        .with_version_edges(d_src, d_out)
        .with_update_lambda(f_du);
    let l_spec = DynamicPatchSpec::new(l_key)
        .with_version_edges(l_src, l_out)
        .with_update_lambda(f_lu);
    m.patch_plans = vec![
        mk_patch(interner, PatchDomainPrune::default(), None),
        mk_patch(interner, p_miss, Some(d_spec)),
        mk_patch(interner, p_miss, Some(l_spec)),
    ];
    m.splice_plans = vec![
        mk_splice(interner, PatchDomainPrune::default(), None),
        mk_splice(
            interner,
            p_oob,
            Some(DynamicPatchSpec::new(d_key).with_update_lambda(f_ds)),
        ),
        mk_splice(
            interner,
            p_oob,
            Some(DynamicPatchSpec::new(l_key).with_update_lambda(f_ls)),
        ),
        mk_splice(interner, p_oob, Some(DynamicPatchSpec::new(l_key))),
    ];
}

#[test]
fn metadata_keypaths_remaps_ddg_ranks_alias_and_dynamic_patches_remapped() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();

    let (f_dead_upd, _, _, _) = add_const_fn(&mut b, &mut interner, "dead_p_upd", 1, false)?;
    let (f_dead_supd, _, _, _) = add_const_fn(&mut b, &mut interner, "dead_s_upd", 2, false)?;
    let (_, d_src, d_key, _, d_out) = build_reindex_fn(&mut b, &mut interner, "dead_reidx", false)?;
    let (f_live_upd, _, _, _) = add_const_fn(&mut b, &mut interner, "live_p_upd", 3, false)?;
    let (f_live_supd, _, _, _) = add_const_fn(&mut b, &mut interner, "live_s_upd", 4, false)?;
    let (f_main, l_src, l_key, l_kf, l_out) =
        build_reindex_fn(&mut b, &mut interner, "live_main", true)?;
    b.set_entry(f_main);
    b.attach_keypath(ValueKeyPath::root(
        d_src,
        KeyPath::root(),
        OriginDescriptor::synthetic(),
    ))?;
    b.attach_keypath(ValueKeyPath::root(
        l_src,
        KeyPath::root(),
        OriginDescriptor::synthetic(),
    ))?;
    b.attach_keypath(ValueKeyPath::derived(
        l_out,
        l_src,
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::Rank(0), KeyStep::DynamicKey(l_key)]),
        OriginDescriptor::with_span(sp),
    ))?;

    let mut m = b.finish();
    attach_meta_and_plans(
        &mut m,
        &interner,
        (d_src, d_key, d_out, f_dead_upd, f_dead_supd),
        (l_src, l_key, l_kf, l_out, f_live_upd, f_live_supd),
    );
    validate_module(&m)?;

    let (shaken, rc_plan, st) = tree_shake_with_rc(&m, &TreeShakeRoots::EntryAndExported)?;
    validate_module(&shaken)?;
    verify_rc_balance(&shaken, &rc_plan)?;
    assert_eq!((st.funcs_before, st.funcs_after), (6, 3));
    assert!(st.is_reachable(f_main) && st.is_reachable(f_live_upd) && st.is_reachable(f_live_supd));
    assert!(!st.is_reachable(f_dead_upd) && !st.is_reachable(f_dead_supd));
    assert_eq!(
        (
            shaken.keypaths.len(),
            shaken.remaps.len(),
            shaken.ddg_ranks.len()
        ),
        (2, 1, 4)
    );
    assert_eq!(
        (shaken.patch_plans.len(), shaken.splice_plans.len()),
        (2, 3)
    );
    let h1 = alpha_hash_module(&shaken, &interner)?;
    let (shaken2, _) = tree_shake_module(&shaken, &TreeShakeRoots::EntryAndExported)?;
    assert_eq!(alpha_hash_module(&shaken2, &interner)?, h1);
    Ok(())
}

#[test]
fn root_modes_library_exports_explicit_roots_and_reused_consts() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (f_helper, r_h, p_h) = b.begin_function(
        interner.intern("helper"),
        &[ParamSpec::new(int_f())],
        false,
        sp,
    )?;
    let cid = b.add_const(ConstVal::Int(Int::from(5)))?;
    let (_, c1) = b.emit_node(r_h, NodeKind::Const(cid), &[], &[int_f()], sp)?;
    let (_, c2) = b.emit_node(r_h, NodeKind::Const(cid), &[], &[int_f()], sp)?;
    let (_, s1) = b.emit_prim(r_h, PrimOp::Add, &[p_h[0], c1[0]], int_f(), sp)?;
    let (_, s2) = b.emit_prim(r_h, PrimOp::Add, &[s1, c2[0]], int_f(), sp)?;
    b.set_region_results(r_h, &[s2])?;
    let (f_pub, _, _) = add_caller(&mut b, &mut interner, "pub_api", f_helper, true)?;
    let (f_priv, _, _, _) = add_const_fn(&mut b, &mut interner, "priv_unused", 9, false)?;
    let lib_mod = b.finish();
    validate_module(&lib_mod)?;

    let (shaken_lib, st_lib) = tree_shake_module(&lib_mod, &TreeShakeRoots::EntryAndExported)?;
    validate_module(&shaken_lib)?;
    assert_eq!(
        (
            shaken_lib.entry,
            st_lib.funcs_after,
            shaken_lib.consts.len()
        ),
        (None, 2, 1)
    );
    assert!(
        st_lib.is_reachable(f_pub) && st_lib.is_reachable(f_helper) && !st_lib.is_reachable(f_priv)
    );

    let (shaken_exp, st_exp) =
        tree_shake_module(&lib_mod, &TreeShakeRoots::explicit(vec![f_priv, f_priv]))?;
    validate_module(&shaken_exp)?;
    assert_eq!(
        (st_exp.funcs_after, st_exp.remapped_func(f_priv)),
        (1, Some(FuncId(0)))
    );

    let (shaken_empty, st_empty) =
        tree_shake_module(&lib_mod, &TreeShakeRoots::explicit(Vec::new()))?;
    validate_module(&shaken_empty)?;
    assert_eq!((st_empty.funcs_after, st_empty.funcs_removed), (0, 3));
    assert!(matches!(
        tree_shake_module(&lib_mod, &TreeShakeRoots::Explicit(vec![FuncId(42)])),
        Err(ZirError::FuncOutOfBounds {
            func: FuncId(42),
            count: 3
        })
    ));

    let mut with_entry = lib_mod;
    with_entry.entry = Some(f_pub);
    let (no_entry, _) = tree_shake_module(&with_entry, &TreeShakeRoots::Explicit(vec![f_priv]))?;
    assert_eq!(no_entry.entry, None);
    Ok(())
}

struct TwoFnBase {
    m: ZirModule,
    f_live: FuncId,
    r_dead: RegionId,
    r_live: RegionId,
    p_dead: ValueId,
    p_live: ValueId,
    o_live: ValueId,
    live_n0: NodeId,
    dead_n0: NodeId,
}

fn two_fn_base(interner: &mut Interner) -> Result<TwoFnBase, ZirError> {
    let mut b = ModuleBuilder::new();
    let (_, r_dead, p_dead, _) = add_const_fn(&mut b, interner, "dead", 1, false)?;
    let (f_live, r_live, p_live, o_live) = add_const_fn(&mut b, interner, "live", 2, true)?;
    b.set_entry(f_live);
    let m = b.finish();
    validate_module(&m)?;
    let live_n0 = m.regions.get(r_live).map_or(NodeId(0), |r| r.nodes[0]);
    let dead_n0 = m.regions.get(r_dead).map_or(NodeId(0), |r| r.nodes[0]);
    Ok(TwoFnBase {
        m,
        f_live,
        r_dead,
        r_live,
        p_dead,
        p_live,
        o_live,
        live_n0,
        dead_n0,
    })
}

macro_rules! err_case {
    ($base:expr, |$m:ident| $body:stmt => $pat:pat) => {{
        let mut $m = ($base).clone();
        $body
        let err = tree_shake_module(&$m, &TreeShakeRoots::EntryAndExported).err();
        assert!(matches!(err, Some($pat)), "unexpected error: {err:?}");
    }};
}

#[test]
fn fail_closed_table_worklist_and_pool_errors() -> TestRes {
    let mut interner = Interner::new();
    let fx = two_fn_base(&mut interner)?;
    err_case! { &fx.m, |m| { m.edge_facts.pop(); } => ZirError::EdgeFactTableMismatch { .. } }
    err_case! { &fx.m, |m| { m.node_spans.pop(); } => ZirError::NodeSpanTableMismatch { .. } }
    err_case! { &fx.m, |m| m.entry = Some(FuncId(99)) => ZirError::FuncOutOfBounds { .. } }
    err_case! { &fx.m, |m| if let Some(f) = m.funcs.get_mut(fx.f_live) { f.body = RegionId(99); } => ZirError::RegionOutOfBounds { .. } }
    err_case! { &fx.m, |m| if let Some(r) = m.regions.get_mut(fx.r_live) { r.nodes.push(NodeId(99)); } => ZirError::NodeOutOfBounds { .. } }
    err_case! { &fx.m, |m| if let Some(n) = m.nodes.get_mut(fx.live_n0) { n.kind = NodeKind::Apply { target: ApplyTarget::Direct(FuncId(77)) }; } => ZirError::FuncOutOfBounds { .. } }
    err_case! { &fx.m, |m| if let Some(n) = m.nodes.get_mut(fx.live_n0) { n.kind = NodeKind::Gamma { branches: IdSpan::new(99, 2) }; } => ZirError::PoolRangeOutOfBounds { pool: "region_pool", .. } }
    err_case! { &fx.m, |m| if let Some(n) = m.nodes.get_mut(fx.live_n0) { n.kind = NodeKind::ElseHandle { body: fx.r_live, arms: IdSpan::new(99, 1), default_arm: None }; } => ZirError::PoolRangeOutOfBounds { pool: "else_arm_pool", .. } }
    err_case! { &fx.m, |m| if let Some(n) = m.nodes.get_mut(fx.live_n0) { n.inputs = IdSpan::new(99, 1); } => ZirError::PoolRangeOutOfBounds { pool: "value_pool", .. } }

    let mut cyc = fx.m;
    if let Some(n) = cyc.nodes.get_mut(fx.live_n0) {
        n.kind = NodeKind::Theta { body: fx.r_live };
    }
    assert_eq!(
        compute_reachable_funcs(&cyc, &TreeShakeRoots::EntryAndExported)?,
        vec![false, true]
    );
    Ok(())
}

#[test]
fn fail_closed_const_value_and_alias_errors() -> TestRes {
    let mut interner = Interner::new();
    let fx = two_fn_base(&mut interner)?;
    err_case! { &fx.m, |m| if let Some(n) = m.nodes.get_mut(fx.live_n0) { n.kind = NodeKind::Const(ConstId(99)); } => ZirError::ConstOutOfBounds { .. } }
    err_case! { &fx.m, |m| if let Some(n) = m.nodes.get_mut(fx.live_n0) { n.kind = NodeKind::DagSchedule { fork_mode: ForkMode::Inline, chunks: IdSpan::EMPTY, schedule_idx: 5 }; } => ZirError::InvalidAttachedPlan { kind: "dag_schedule", .. } }
    err_case! { &fx.m, |m| if let Some(v) = m.values.get_mut(fx.p_live) { v.region = RegionId(99); } => ZirError::RegionOutOfBounds { .. } }
    err_case! { &fx.m, |m| if let Some(v) = m.values.get_mut(fx.o_live) { v.origin = ValueOrigin::NodeOutput { node: NodeId(99), index: 0 }; } => ZirError::NodeOutOfBounds { .. } }
    err_case! { &fx.m, |m| if let Some(v) = m.values.get_mut(fx.o_live) { v.origin = ValueOrigin::NodeOutput { node: fx.dead_n0, index: 0 }; } => ZirError::ValueOutOfBounds { .. } }
    err_case! { &fx.m, |m| m.edge_facts[fx.p_live.0 as usize].alias = AliasClass::Region(RegionId(99)) => ZirError::RegionOutOfBounds { .. } }
    err_case! { &fx.m, |m| if let Some(n) = m.nodes.get_mut(fx.live_n0) { n.region = RegionId(99); } => ZirError::RegionOutOfBounds { .. } }
    err_case! { &fx.m, |m| if let Some(v) = m.values.get_mut(fx.p_live) { v.origin = ValueOrigin::RegionParam { region: fx.r_dead, index: 0 }; } => ZirError::RegionOutOfBounds { .. } }
    err_case! { &fx.m, |m| if let Some(r) = m.regions.get_mut(fx.r_live) { r.params[0] = ValueId(99); } => ZirError::ValueOutOfBounds { .. } }
    err_case! { &fx.m, |m| if let Some(r) = m.regions.get_mut(fx.r_live) { r.results[0] = ValueId(99); } => ZirError::ValueOutOfBounds { .. } }
    err_case! { &fx.m, |m| if let Some(n) = m.nodes.get_mut(fx.live_n0) { n.outputs = IdSpan::new(99, 1); } => ZirError::PoolRangeOutOfBounds { pool: "value_pool", .. } }
    err_case! { &fx.m, |m| m.edge_facts[fx.p_live.0 as usize].alias = AliasClass::Region(fx.r_dead) => ZirError::InvalidEdgeFact { .. } }
    Ok(())
}

#[test]
fn fail_closed_metadata_keypath_rank_and_plan_errors() -> TestRes {
    let mut interner = Interner::new();
    let fx = two_fn_base(&mut interner)?;
    let syn = OriginDescriptor::synthetic();
    err_case! { &fx.m, |m| m.keypaths.push(ValueKeyPath::root(ValueId(99), KeyPath::root(), syn)) => ZirError::ValueOutOfBounds { .. } }
    err_case! { &fx.m, |m| m.keypaths.push(ValueKeyPath::derived(fx.p_live, fx.p_dead, LineageTransform::Preserve, KeyPath::root(), syn)) => ZirError::InvalidKeyPath { .. } }
    err_case! { &fx.m, |m| m.keypaths.push(ValueKeyPath::derived(fx.p_live, ValueId(99), LineageTransform::Preserve, KeyPath::root(), syn)) => ZirError::ValueOutOfBounds { .. } }
    err_case! { &fx.m, |m| m.keypaths.push(ValueKeyPath::root(fx.p_live, KeyPath::from_steps(vec![KeyStep::DynamicKey(fx.p_dead)]), syn)) => ZirError::InvalidKeyPath { .. } }
    err_case! { &fx.m, |m| m.remaps.push(NodeRemapInfo { node: NodeId(99), op: ZirRemapOp::Group, cert: None, lineage: LineageTransform::Widen, empty_level_policy: EmptyLevelPolicy::PreserveEmpty, may_collide: false }) => ZirError::NodeOutOfBounds { .. } }
    err_case! { &fx.m, |m| m.ddg_ranks.push(ValueDdgRank::new(ValueId(99), None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 0))) => ZirError::ValueOutOfBounds { .. } }
    err_case! { &fx.m, |m| m.ddg_ranks.push(ValueDdgRank::new(fx.p_live, Some(fx.p_dead), DdgEdgeRank::Tier1Static, VersionRank::new(1, 0))) => ZirError::InvalidDdgRank { .. } }
    err_case! { &fx.m, |m| m.par_fork_plans.push(ParForkPlan { node: NodeId(99), branch_quanta: Vec::new(), guard: None, spec_mem_headroom_pct: 0, cryptosafe: false }) => ZirError::NodeOutOfBounds { .. } }
    err_case! { &fx.m, |m| m.par_fork_plans.push(ParForkPlan { node: fx.live_n0, branch_quanta: Vec::new(), guard: Some(fx.p_dead), spec_mem_headroom_pct: 0, cryptosafe: false }) => ZirError::InvalidAttachedPlan { kind: "par_fork_plan", .. } }
    err_case! { &fx.m, |m| m.dag_schedules.push(DagSchedulePlan { node: NodeId(99), fork_mode: ForkMode::Inline, chunks: Vec::new(), edges: Vec::new(), output_sources: Vec::new() }) => ZirError::NodeOutOfBounds { .. } }
    Ok(())
}

#[test]
fn fail_closed_dynamic_patch_errors() -> TestRes {
    let mut interner = Interner::new();
    let fx = two_fn_base(&mut interner)?;
    let dp = DynamicPatchSpec::new;
    let dflt = PatchDomainPrune::default();
    err_case! { &fx.m, |m| m.patch_plans.push(mk_patch(&interner, dflt, Some(dp(ValueId(99))))) => ZirError::ValueOutOfBounds { .. } }
    err_case! { &fx.m, |m| m.patch_plans.push(mk_patch(&interner, dflt, Some(dp(fx.p_live).with_version_edges(ValueId(99), fx.o_live)))) => ZirError::ValueOutOfBounds { .. } }
    err_case! { &fx.m, |m| m.patch_plans.push(mk_patch(&interner, dflt, Some(dp(fx.p_live).with_version_edges(fx.p_live, ValueId(99))))) => ZirError::ValueOutOfBounds { .. } }
    err_case! { &fx.m, |m| m.patch_plans.push(mk_patch(&interner, dflt, Some(dp(fx.p_live).with_update_lambda(FuncId(99))))) => ZirError::FuncOutOfBounds { .. } }
    err_case! { &fx.m, |m| m.patch_plans.push(mk_patch(&interner, dflt, Some(dp(fx.p_live).with_version_edges(fx.p_dead, fx.o_live)))) => ZirError::InvalidAttachedPlan { kind: "patch_plan", .. } }
    err_case! { &fx.m, |m| m.patch_plans.push(mk_patch(&interner, dflt, Some(dp(fx.p_live).with_version_edges(fx.p_live, fx.p_dead)))) => ZirError::InvalidAttachedPlan { kind: "patch_plan", .. } }
    err_case! { &fx.m, |m| m.patch_plans.push(mk_patch(&interner, dflt, Some(dp(fx.p_dead).with_version_edges(fx.p_live, fx.o_live)))) => ZirError::InvalidAttachedPlan { kind: "patch_plan", .. } }
    err_case! { &fx.m, |m| { if let Some(vd) = m.values.get_mut(fx.p_live) { vd.region = RegionId(99); } m.patch_plans.push(mk_patch(&interner, dflt, Some(dp(fx.p_live).with_update_lambda(FuncId(0))))); } => ZirError::RegionOutOfBounds { .. } }
    Ok(())
}

#[test]
fn fail_closed_rc_plan_error_mapping() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b_dup = ModuleBuilder::new();
    let (fd, rd, pd) = b_dup.begin_function(
        interner.intern("dup_ret"),
        &[ParamSpec::new(int_f())],
        true,
        sp,
    )?;
    b_dup.set_entry(fd);
    b_dup.set_region_results(rd, &[pd[0]])?;
    let _ = b_dup.emit_return(rd, &[pd[0]], sp)?;
    let _ = b_dup.emit_return(rd, &[pd[0]], sp)?;
    assert!(matches!(
        tree_shake_with_rc(&b_dup.finish(), &TreeShakeRoots::EntryAndExported),
        Err(ZirError::DuplicateReturn { .. })
    ));

    let mut b_uncap = ModuleBuilder::new();
    let (fu, ru, pu) = b_uncap.begin_function(
        interner.intern("uncap"),
        &[ParamSpec::new(int_f())],
        true,
        sp,
    )?;
    b_uncap.set_entry(fu);
    let (rl, pl) = reg1(&mut b_uncap, RegionKind::Lambda)?;
    let (_, su) = b_uncap.emit_prim(rl, PrimOp::Add, &[pl, pu[0]], int_f(), sp)?;
    b_uncap.set_region_results(rl, &[su])?;
    let (_, lv) = b_uncap.emit_lambda(ru, rl, 1, 1, &[], fn1_f(), sp)?;
    let (_, ao) = b_uncap.emit_apply(ru, ApplyTarget::Indirect, &[lv, pu[0]], &[int_f()], sp)?;
    b_uncap.set_region_results(ru, &[ao[0]])?;
    let m_uncap = b_uncap.finish();
    validate_module(&m_uncap)?;
    assert!(matches!(
        tree_shake_with_rc(&m_uncap, &TreeShakeRoots::EntryAndExported),
        Err(ZirError::InvalidAttachedPlan {
            kind: "rc_plan",
            ..
        })
    ));
    Ok(())
}
