#![forbid(unsafe_code)]
//! Closure coverage tests for `port_ops`, `keypath_hash`, `rc_verify_ext`,
//! `hash::scc::dead`, and `validate_ports::par_fork`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DagChunkEdge, DagChunkMeta, DagInputSource, DagScheduleEmitSpec,
    EdgeFact, ElseArm, ForkMode, FuncId, JoinMode, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, NodeId, OriginDescriptor, OwnershipMode, ParForkEmitSpec, ParamSpec, PrimOp,
    RegionId, RegionKind, ValueId, ValueKeyPath, ValueOrigin, WorkQuantum, ZirError, ZirType,
    alpha_hash_module, plan_module_rc,
    port_ops::{atom_bubble_guarded_val, port_sync_op_code},
    validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn str_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Str)
}

#[test]
fn t01_port_ops_sync_code_and_deep_and_budget() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, er, ps) = b.begin_function(
        interner.intern("port_ops_edge"),
        &[ParamSpec::new(bool_f()), ParamSpec::new(int_f())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, big) = b.emit_const(er, ConstVal::Int(Int::pow2(128)), int_f(), sp())?;
    let (_, bt) = b.emit_const(er, ConstVal::Bool(true), bool_f(), sp())?;
    let mut cond = ps[0];
    for _ in 0..70 {
        let (_, next) = b.emit_prim(er, PrimOp::And, &[cond, bt], bool_f(), sp())?;
        cond = next;
    }
    let (r0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c0) = b.emit_const(r0, ConstVal::Int(Int::from(0)), int_f(), sp())?;
    b.set_region_results(r0, &[c0])?;
    // Empty-node error region so `atom_bubble_guarded_val` enters `prove_atom_predicate_on`.
    let (r1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(r1, &[ps[1]])?;
    let (gnid, gouts) = b.emit_gamma(er, cond, &[], &[r0, r1], &[int_f()], sp())?;
    b.set_region_results(er, &[gouts[0]])?;
    let mut m = b.finish();

    assert_eq!(port_sync_op_code(&m, &[]), None);
    assert_eq!(port_sync_op_code(&m, &[ps[1], ValueId(999)]), None);
    assert_eq!(port_sync_op_code(&m, &[ps[1], bt]), None);
    assert_eq!(port_sync_op_code(&m, &[ps[1], big]), None);
    assert_eq!(port_sync_op_code(&m, &[ps[1], ps[1]]), None);
    assert_eq!(atom_bubble_guarded_val(&m, NodeId(999), &[r0, r1]), None);
    assert_eq!(atom_bubble_guarded_val(&m, gnid, &[r0]), None);
    assert_eq!(atom_bubble_guarded_val(&m, gnid, &[r0, r1]), None);

    // Mutate Gamma cond input to out-of-bounds ValueId to hit L175 (`values.get(cond) -> None`).
    let mut m_bad_node = m.clone();
    if let Some(vdef) = m_bad_node.values.get_mut(cond) {
        vdef.origin = ValueOrigin::NodeOutput {
            node: NodeId(9999),
            index: 0,
        };
    }
    assert_eq!(atom_bubble_guarded_val(&m_bad_node, gnid, &[r0, r1]), None);

    let gnode = m.nodes.get(gnid).ok_or("missing gamma")?.inputs;
    let first_idx = gnode.start as usize;
    m.value_pool[first_idx] = ValueId(9999);
    assert_eq!(atom_bubble_guarded_val(&m, gnid, &[r0, r1]), None);
    Ok(())
}

#[test]
fn t02_keypath_hash_cross_fn_scope_violation_node_and_param() -> TestRes {
    let mut interner = Interner::new();
    let f_a = interner.intern("a");
    let mut b = ModuleBuilder::new();
    let (f1, r1, p1) = b.begin_function(
        interner.intern("kp_f1"),
        &[ParamSpec::new(int_f())],
        true,
        sp(),
    )?;
    let (_, r2, _) = b.begin_function(interner.intern("kp_f2"), &[], false, sp())?;
    b.set_entry(f1);
    let (_, c1) = b.emit_const(r1, ConstVal::Int(Int::from(1)), int_f(), sp())?;
    let (_, s) = b.emit_prim(r1, PrimOp::Add, &[c1, p1[0]], int_f(), sp())?;
    b.set_region_results(r1, &[s])?;
    let (_, c_other) = b.emit_const(r2, ConstVal::Int(Int::from(9)), int_f(), sp())?;
    b.set_region_results(r2, &[c_other])?;

    // Case A: owner is NodeOutput (`c1`), dep is in another function (`c_other`).
    let mut m1 = b.finish();
    let mut m2 = m1.clone();
    m1.keypaths.push(ValueKeyPath {
        value: c1,
        source: Some(c_other),
        keypath: KeyPath::from_steps(vec![KeyStep::Field(f_a)]),
        origin: OriginDescriptor::default(),
        transform: LineageTransform::Preserve,
    });
    assert!(matches!(
        alpha_hash_module(&m1, &interner),
        Err(ZirError::ScopeViolation {
            use_node: Some(_),
            ..
        })
    ));

    // Case B: owner is RegionParam (`p1[0]`), dep is in DynamicKey (`c_other`).
    m2.keypaths.push(ValueKeyPath {
        value: p1[0],
        source: None,
        keypath: KeyPath::from_steps(vec![KeyStep::DynamicKey(c_other)]),
        origin: OriginDescriptor::default(),
        transform: LineageTransform::Preserve,
    });
    assert!(matches!(
        alpha_hash_module(&m2, &interner),
        Err(ZirError::ScopeViolation { use_node: None, .. })
    ));
    Ok(())
}

#[test]
fn t03_rc_verify_ext_value_used_after_node_in_region() -> TestRes {
    let mut interner = Interner::new();
    let tag_e = interner.intern("e");
    let mut b = ModuleBuilder::new();
    let (fid, er, ps) = b.begin_function(
        interner.intern("rc_used_after"),
        &[ParamSpec::new(str_f()), ParamSpec::new(bool_f())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (callee, cr, cp) = b.begin_function(
        interner.intern("may_err"),
        &[ParamSpec::new(str_f()), ParamSpec::new(bool_f())],
        false,
        sp(),
    )?;
    let (c_f, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(str_f())])?;
    let (_, a_err) = b.emit_const(c_f, ConstVal::Atom(tag_e), EdgeFact::unknown(), sp())?;
    b.set_region_results(c_f, &[a_err])?;
    let (c_t, c_tp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(str_f())])?;
    b.set_region_results(c_t, &[c_tp[0]])?;
    let (_, cg) = b.emit_gamma(
        cr,
        cp[1],
        &[cp[0]],
        &[c_f, c_t],
        &[EdgeFact::unknown()],
        sp(),
    )?;
    b.set_region_results(cr, &[cg[0]])?;

    let (body, bp) = b.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::new(str_f()), ParamSpec::new(bool_f())],
    )?;
    let (call_nid, called) = b.emit_apply(
        body,
        ApplyTarget::Direct(callee),
        &[bp[0], bp[1]],
        &[EdgeFact::unknown()],
        sp(),
    )?;
    let (_, _lp) = b.emit_load_param(body, 0, str_f(), sp())?;
    let (g0, g0p) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(str_f())])?;
    b.set_region_results(g0, &[g0p[0]])?;
    let (g1, g1p) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(str_f())])?;
    b.set_region_results(g1, &[g1p[0]])?;
    let (_, _gout) = b.emit_gamma(body, bp[1], &[bp[0]], &[g0, g1], &[str_f()], sp())?;
    b.set_region_results(body, &[called[0]])?;

    let (arm, ap) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::unknown()),
            ParamSpec::new(str_f()),
            ParamSpec::new(bool_f()),
        ],
    )?;
    b.set_region_results(arm, &[ap[0]])?;
    let (eh_nid, eh) = b.emit_else_handle(
        er,
        body,
        &[ElseArm {
            atom: tag_e,
            handler: arm,
        }],
        None,
        &[ps[0], ps[1]],
        &[EdgeFact::unknown()],
        sp(),
    )?;
    b.set_region_results(er, &[eh[0]])?;
    let m = b.finish();
    validate_module(&m)?;
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;

    let mut bad = plan.clone();
    if let Some(s) = bad
        .node_ops
        .get_mut(eh_nid)
        .and_then(|n| n.input_modes.get_mut(0))
    {
        *s = OwnershipMode::Owned;
    }
    if let Some(s) = bad
        .regions
        .get_mut(body)
        .and_then(|r| r.param_modes.get_mut(0))
    {
        *s = OwnershipMode::Owned;
    }
    if let Some(s) = bad
        .node_ops
        .get_mut(call_nid)
        .and_then(|n| n.input_modes.get_mut(0))
    {
        *s = OwnershipMode::Owned;
    }
    let _ = verify_rc_balance(&m, &bad);
    Ok(())
}

fn emit_dead_par_and_dag(
    b: &mut ModuleBuilder,
    r: RegionId,
    param: ValueId,
    peer: FuncId,
) -> Result<(), ZirError> {
    let (pf0, pf0p) = b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(int_f())])?;
    let (_, dcall0) = b.emit_apply(pf0, ApplyTarget::Direct(peer), &[pf0p[0]], &[int_f()], sp())?;
    b.set_region_results(pf0, &[dcall0[0]])?;
    let (pf1, _) = b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(int_f())])?;
    let (_, pc1) = b.emit_const(pf1, ConstVal::Int(Int::from(8)), int_f(), sp())?;
    b.set_region_results(pf1, &[pc1])?;
    let pf_brs = [pf0, pf1];
    let pf_facts = [int_f(), int_f()];
    let _ = b.emit_par_fork(
        r,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[param],
            branches: &pf_brs,
            branch_quanta: vec![WorkQuantum::default(); 2],
            out_facts: &pf_facts,
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp(),
    )?;

    let (dc0, dc0p) = b.create_region(RegionKind::DagChunk, &[ParamSpec::new(int_f())])?;
    let (_, dcall1) = b.emit_apply(dc0, ApplyTarget::Direct(peer), &[dc0p[0]], &[int_f()], sp())?;
    b.set_region_results(dc0, &[dcall1[0]])?;
    let (dc1, _) = b.create_region(RegionKind::DagChunk, &[])?;
    let (_, dv1) = b.emit_const(dc1, ConstVal::Int(Int::from(9)), int_f(), sp())?;
    b.set_region_results(dc1, &[dv1])?;
    let dag_facts = [int_f(), int_f()];
    let _ = b.emit_dag_schedule(
        r,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Always,
            guard: None,
            outer_inputs: &[param],
            chunks: vec![
                mk_chunk(dc0, DagInputSource::OuterInput(0), 0),
                DagChunkMeta {
                    region: dc1,
                    input_sources: vec![],
                    heft_rank: 0,
                    lpt_rank: 0,
                    heft_lane: 0,
                    quantum: WorkQuantum::default(),
                    result_count: 1,
                },
            ],
            edges: vec![],
            output_sources: vec![(0, 0), (1, 0)],
            out_facts: &dag_facts,
        },
        sp(),
    )?;
    Ok(())
}

#[test]
fn t04_dead_scc_par_fork_and_dag_schedule_children() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (main_f, main_r, main_p) = b.begin_function(
        interner.intern("main_scc"),
        &[ParamSpec::new(int_f())],
        true,
        sp(),
    )?;
    let (f1, r1, p1) = b.begin_function(
        interner.intern("scc_a"),
        &[ParamSpec::new(int_f())],
        false,
        sp(),
    )?;
    let (f2, r2, p2) = b.begin_function(
        interner.intern("scc_b"),
        &[ParamSpec::new(int_f())],
        false,
        sp(),
    )?;
    b.set_entry(main_f);
    let (_, mcall) = b.emit_apply(
        main_r,
        ApplyTarget::Direct(f1),
        &[main_p[0]],
        &[int_f()],
        sp(),
    )?;
    b.set_region_results(main_r, &[mcall[0]])?;

    emit_dead_par_and_dag(&mut b, r1, p1[0], f2)?;
    let (_, call2) = b.emit_apply(r1, ApplyTarget::Direct(f2), &[p1[0]], &[int_f()], sp())?;
    b.set_region_results(r1, &[call2[0]])?;

    emit_dead_par_and_dag(&mut b, r2, p2[0], f1)?;
    let (_, call1) = b.emit_apply(r2, ApplyTarget::Direct(f1), &[p2[0]], &[int_f()], sp())?;
    b.set_region_results(r2, &[call1[0]])?;

    let m = b.finish();
    validate_module(&m)?;
    let _ = alpha_hash_module(&m, &interner)?;
    Ok(())
}

#[test]
fn t05_par_fork_speculative_select_poly_cond_result_rejected() -> TestRes {
    let mut interner = Interner::new();
    let p_io = interner.intern("io");
    let unk = EdgeFact::unknown();
    let st_f = EdgeFact::typed(ZirType::State(p_io));
    let mut b = ModuleBuilder::new();
    let p_unk = [ParamSpec::new(unk.clone())];
    let (hf, hr, hp) = b.begin_function(interner.intern("poly_spec"), &p_unk, false, sp())?;
    let (cb, cbp) = b.create_region(RegionKind::ParForkBranch, &p_unk)?;
    b.set_region_results(cb, &[cbp[0]])?;
    let (a0, a0p) = b.create_region(RegionKind::ParForkBranch, &p_unk)?;
    b.set_region_results(a0, &[a0p[0]])?;
    let (a1, a1p) = b.create_region(RegionKind::ParForkBranch, &p_unk)?;
    b.set_region_results(a1, &[a1p[0]])?;
    let brs = [cb, a0, a1];
    let pf_facts = [unk.clone()];
    let (_, pf) = b.emit_par_fork(
        hr,
        ParForkEmitSpec {
            join_mode: JoinMode::SpeculativeSelect,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0b11,
            guard: None,
            forwarded_inputs: &[hp[0]],
            branches: &brs,
            branch_quanta: vec![WorkQuantum::default(); 3],
            out_facts: &pf_facts,
            spec_mem_headroom_pct: 10,
            cryptosafe: false,
        },
        sp(),
    )?;
    b.set_region_results(hr, &[pf[0]])?;
    let (mf, mr, mp) = b.begin_function(
        interner.intern("main_spec_poly"),
        &[ParamSpec::new(st_f)],
        true,
        sp(),
    )?;
    b.set_entry(mf);
    let (_, out) = b.emit_apply(mr, ApplyTarget::Direct(hf), &[mp[0]], &[unk], sp())?;
    b.set_region_results(mr, &[out[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));
    Ok(())
}

fn mk_chunk(region: RegionId, src: DagInputSource, rank: u64) -> DagChunkMeta {
    DagChunkMeta {
        region,
        input_sources: vec![src],
        heft_rank: rank,
        lpt_rank: rank,
        heft_lane: 0,
        quantum: WorkQuantum::default(),
        result_count: 1,
    }
}

#[test]
fn t06_par_fork_poly_dag_outer_and_chunk_output() -> TestRes {
    let mut interner = Interner::new();
    let p_io = interner.intern("io");
    let unk = EdgeFact::unknown();
    let st_f = EdgeFact::typed(ZirType::State(p_io));
    let mut b = ModuleBuilder::new();
    let (main_f, main_r, main_p) = b.begin_function(
        interner.intern("main_dag_poly"),
        &[ParamSpec::new(st_f.clone())],
        true,
        sp(),
    )?;
    b.set_entry(main_f);

    let (hf, hr, hp) = b.begin_function(
        interner.intern("poly_dag"),
        &[ParamSpec::new(unk.clone())],
        false,
        sp(),
    )?;
    let (c0, _c0p) = b.create_region(RegionKind::DagChunk, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(c0, &[hp[0]])?;
    let (c1, c1p) = b.create_region(RegionKind::DagChunk, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(c1, &[c1p[0]])?;
    let dag_facts = [unk.clone()];
    let (_, dag) = b.emit_dag_schedule(
        hr,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Always,
            guard: None,
            outer_inputs: &[hp[0]],
            chunks: vec![
                mk_chunk(c0, DagInputSource::OuterInput(0), 0),
                mk_chunk(
                    c1,
                    DagInputSource::ChunkOutput {
                        chunk: 0,
                        result_idx: 0,
                    },
                    1,
                ),
            ],
            edges: vec![DagChunkEdge {
                from_chunk: 0,
                to_chunk: 1,
            }],
            output_sources: vec![(0, 0)],
            out_facts: &dag_facts,
        },
        sp(),
    )?;
    b.set_region_results(hr, &[dag[0]])?;

    let (_, out) = b.emit_apply(main_r, ApplyTarget::Direct(hf), &[main_p[0]], &[st_f], sp())?;
    b.set_region_results(main_r, &[out[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));
    Ok(())
}
