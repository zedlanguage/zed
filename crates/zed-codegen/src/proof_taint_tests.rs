//! Targeted unit tests closing `>= 96%` region, function, and line coverage on
//! `crates/zed-codegen/src/proof_taint.rs`.

#![forbid(unsafe_code)]

use super::*;
use crate::proof_fold::region_preorder;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DagChunkEdge, DagChunkMeta, DagInputSource, DagScheduleEmitSpec, DomainSummary,
    EdgeFact, ElseArm, FuncDef, IntInterval, IntrinsicId, IntrinsicTag, JoinMode, ModuleBuilder,
    ParBoolOp, ParForkEmitSpec, ParamSpec, PortOp, RegionKind, WorkQuantum,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn i64_f(lo: i64, hi: i64) -> EdgeFact {
    let iv = IntInterval::closed(Int::from(lo), Int::from(hi));
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}

#[test]
fn seed_ctx_and_adj_bounds_guards() {
    let ctx = SeedCtx {
        region_calls: &[false],
        func_guarded: &[false, true],
        par_bool_inline: &[true, false],
        native_intrinsic_calls: &[true, false],
    };
    assert!(!ctx.is_guarded(FuncId(0)) && ctx.is_guarded(FuncId(1)) && ctx.is_guarded(FuncId(99)));
    assert!(
        ctx.is_native_intrinsic(NodeId(0))
            && !ctx.is_native_intrinsic(NodeId(1))
            && !ctx.is_native_intrinsic(NodeId(99))
    );
    assert!(
        ctx.is_inline_par_bool(NodeId(0))
            && !ctx.is_inline_par_bool(NodeId(1))
            && !ctx.is_inline_par_bool(NodeId(99))
    );
    let mut parents = vec![None; 1];
    set_parent(&mut parents, RegionId(0), RegionParent::Func(FuncId(0)));
    set_parent(&mut parents, RegionId(99), RegionParent::Func(FuncId(0)));
    assert!(parents[0].is_some());
    let mut adj: Vec<Vec<u32>> = vec![Vec::new(); 1];
    push_adj(&mut adj, 0, 7);
    push_adj(&mut adj, 99, 8);
    assert_eq!(adj[0], vec![7]);
    let m = ZirModule::new();
    let (mut masks, mut ftable, mut work) = (
        Vec::new(),
        record_taint::FieldTaintTable::new(0),
        Vec::new(),
    );
    propagate_node_consumer(
        &m,
        &ctx,
        (NodeId(999), 0, 1),
        (&mut masks, &mut ftable, &mut work),
    );
}

#[test]
fn unguarded_leaf_and_native_intrinsic_call_propagation() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = i64_f(0, 100);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let union_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Int,
        ZirType::Atom(Some(SymId(1))),
    ]));
    let (f_leaf, r_leaf, lp) = b.begin_function(
        intr.intern("leaf_u"),
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp(),
    )?;
    let (_, u_c) = b.emit_const(r_leaf, ConstVal::Atom(SymId(1)), union_f, sp())?;
    b.set_region_results(r_leaf, &[lp[0], u_c, lp[1]])?;
    let (f_bswap, r_bswap, bp) = b.begin_function(
        intr.intern("bswap"),
        std::slice::from_ref(&ParamSpec::new(int_f.clone())),
        false,
        sp(),
    )?;
    b.set_region_results(r_bswap, &[bp[0]])?;
    let (_, r_main, mp) = b.begin_function(
        intr.intern("main_t"),
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp(),
    )?;
    let out_i = std::slice::from_ref(&int_f);
    let (_, c_clean) = b.emit_apply(r_main, ApplyTarget::Direct(f_bswap), &[mp[1]], out_i, sp())?;
    let (_, c_taint) = b.emit_apply(r_main, ApplyTarget::Direct(f_bswap), &[mp[0]], out_i, sp())?;
    let (_, l_outs) = b.emit_apply(
        r_main,
        ApplyTarget::Direct(f_leaf),
        &[mp[0], mp[1]],
        &[unk_f, int_f.clone(), int_f],
        sp(),
    )?;
    b.set_region_results(r_main, &[c_clean[0], c_taint[0], l_outs[1]])?;
    let mut m = b.finish();
    m.intrinsics.push(IntrinsicTag {
        func: f_bswap,
        id: IntrinsicId::BitBswap,
    });
    m.funcs.push(FuncDef {
        name: intr.intern("oob_body"),
        body: RegionId(999),
        exported: false,
        span: sp(),
    });
    let ta = analyze_taint_and_calls(&m, &ModuleRcPlan::default(), &region_preorder(&m));
    assert!(!ta.forced_boxed[c_clean[0].index()] && ta.forced_boxed[c_taint[0].index()]);
    assert!(ta.forced_boxed[l_outs[0].index()] && ta.forced_boxed[l_outs[1].index()]);
    Ok(())
}

#[test]
fn par_bool_and_par_fork_taint_edges() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let p_bool = ParamSpec::new(bool_f.clone());
    let p_unk = ParamSpec::new(unk_f.clone());
    let (_, root, ps) = b.begin_function(
        intr.intern("par_bf"),
        &[p_unk.clone(), p_bool.clone()],
        true,
        sp(),
    )?;
    let (pb_a, pba) = b.create_region(RegionKind::ParBoolBranch, std::slice::from_ref(&p_bool))?;
    b.set_region_results(pb_a, &[pba[0]])?;
    let (pb_b, pbb) = b.create_region(RegionKind::ParBoolBranch, std::slice::from_ref(&p_bool))?;
    b.set_region_results(pb_b, &[pbb[0]])?;
    let (_, pb_inl) = b.emit_par_bool(
        root,
        ParBoolOp::And,
        false,
        &[ps[1]],
        &[pb_a, pb_b],
        bool_f.clone(),
        sp(),
    )?;
    let _ = b.emit_par_bool(
        root,
        ParBoolOp::Or,
        true,
        &[ps[1]],
        &[pb_a, pb_b],
        bool_f.clone(),
        sp(),
    )?;
    let (pb_imp, pbip) =
        b.create_region(RegionKind::ParBoolBranch, std::slice::from_ref(&p_unk))?;
    let (_, eq_u) = b.emit_prim(pb_imp, PrimOp::IsAnyAtom, &[pbip[0]], bool_f, sp())?;
    b.set_region_results(pb_imp, &[eq_u])?;
    let (_, pb_taint) = b.emit_par_bool(
        root,
        ParBoolOp::And,
        false,
        &[ps[0]],
        &[pb_imp, pb_imp],
        unk_f.clone(),
        sp(),
    )?;
    let (pf_r1, pfp1) = b.create_region(RegionKind::ParForkBranch, std::slice::from_ref(&p_unk))?;
    b.set_region_results(pf_r1, &[pfp1[0]])?;
    let (pf_r2, pfp2) = b.create_region(RegionKind::ParForkBranch, std::slice::from_ref(&p_unk))?;
    b.set_region_results(pf_r2, &[pfp2[0]])?;
    let q = WorkQuantum::constant(100, 100, 0);
    let outs_f = [unk_f.clone(), unk_f];
    let pf_brs = [pf_r1, pf_r2];
    let mk_spec = |fork_mode, guard| ParForkEmitSpec {
        join_mode: JoinMode::All,
        fork_mode,
        spec_arm_mask: 0,
        guard,
        forwarded_inputs: std::slice::from_ref(&ps[0]),
        branches: &pf_brs,
        branch_quanta: vec![q, q],
        out_facts: &outs_f,
        spec_mem_headroom_pct: 0,
        cryptosafe: false,
    };
    let (_, pf_g) = b.emit_par_fork(root, mk_spec(ForkMode::Guarded, Some(ps[0])), sp())?;
    let _ = b.emit_par_fork(root, mk_spec(ForkMode::Always, None), sp())?;
    b.set_region_results(root, &[pb_inl])?;
    let m = b.finish();
    let ta = analyze_taint_and_calls(&m, &ModuleRcPlan::default(), &region_preorder(&m));
    assert!(!ta.forced_boxed[pb_inl.index()] && ta.forced_boxed[pb_taint.index()]);
    assert!(ta.forced_boxed[pf_g[0].index()] && ta.forced_boxed[pfp1[0].index()]);
    Ok(())
}

#[test]
fn dag_schedule_taint_and_dataflow_closures() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = i64_f(0, 10);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let p_unk = ParamSpec::new(unk_f);
    let (_, root, ps) = b.begin_function(
        intr.intern("dag_fn"),
        std::slice::from_ref(&p_unk),
        true,
        sp(),
    )?;
    let (dc0, dcp0) = b.create_region(RegionKind::DagChunk, std::slice::from_ref(&p_unk))?;
    b.set_region_results(dc0, &[dcp0[0]])?;
    let (dc1, dcp1) = b.create_region(RegionKind::DagChunk, std::slice::from_ref(&p_unk))?;
    b.set_region_results(dc1, &[dcp1[0]])?;
    let q = WorkQuantum::constant(100, 100, 0);
    let (_, dag_o) = b.emit_dag_schedule(
        root,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Always,
            guard: None,
            outer_inputs: std::slice::from_ref(&ps[0]),
            chunks: vec![
                DagChunkMeta {
                    region: dc0,
                    quantum: q,
                    heft_rank: 2,
                    lpt_rank: 2,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: dc1,
                    quantum: q,
                    heft_rank: 1,
                    lpt_rank: 1,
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
            out_facts: std::slice::from_ref(&int_f),
        },
        sp(),
    )?;
    b.set_region_results(root, &dag_o)?;
    let m = b.finish();
    let ta = analyze_taint_and_calls(&m, &ModuleRcPlan::default(), &region_preorder(&m));
    assert!(ta.forced_boxed[dag_o[0].index()] && ta.forced_boxed[dcp1[0].index()]);
    Ok(())
}

#[test]
fn else_handle_slot0_escape_slot1_and_default_arm_propagation() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = i64_f(0, 10);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let a1 = SymId(10);
    let body_u = EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(a1))]));
    let (f_atom, r_atom, _) = b.begin_function(intr.intern("emit_a1"), &[], false, sp())?;
    let (_, ca) = b.emit_const(r_atom, ConstVal::Atom(a1), body_u.clone(), sp())?;
    b.set_region_results(r_atom, &[ca])?;
    let (_, root, ps) = b.begin_function(
        intr.intern("else_fn"),
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp(),
    )?;
    let (eb1, ebp1) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(unk_f.clone())])?;
    let (_, ap_a1) = b.emit_apply(
        eb1,
        ApplyTarget::Direct(f_atom),
        &[],
        std::slice::from_ref(&body_u),
        sp(),
    )?;
    b.set_region_results(eb1, &[ap_a1[0], ebp1[0]])?;
    let (eh1, ehp1) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(unk_f.clone())],
    )?;
    b.set_region_results(eh1, &[ps[1], ehp1[1]])?;
    let arms = [ElseArm {
        atom: a1,
        handler: eh1,
    }];
    let (_, eh_no_def) = b.emit_else_handle(
        root,
        eb1,
        &arms,
        None,
        &[ps[0]],
        &[int_f.clone(), int_f.clone()],
        sp(),
    )?;
    let (eb2, ebp2) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(unk_f.clone())])?;
    b.set_region_results(eb2, &[ebp2[0]])?;
    let (def_r, defp) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(unk_f)],
    )?;
    b.set_region_results(def_r, &[defp[0]])?;
    let (_, eh_def) = b.emit_else_handle(
        root,
        eb2,
        &[],
        Some(def_r),
        &[ps[0]],
        std::slice::from_ref(&int_f),
        sp(),
    )?;
    b.set_region_results(root, &[eh_no_def[0], eh_def[0]])?;
    let m = b.finish();
    let ta = analyze_taint_and_calls(&m, &ModuleRcPlan::default(), &region_preorder(&m));
    assert!(!ta.forced_boxed[eh_no_def[0].index()] && ta.forced_boxed[eh_no_def[1].index()]);
    assert!(ta.forced_boxed[eh_def[0].index()]);
    Ok(())
}

#[test]
fn gamma_and_theta_taint_propagation() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = i64_f(0, 10);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let st_f = EdgeFact::typed(ZirType::State(SymId(1)));
    let (_, root, ps) = b.begin_function(
        intr.intern("gt_fn"),
        &[
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(st_f.clone()),
        ],
        true,
        sp(),
    )?;
    let (_, add_t) = b.emit_prim(root, PrimOp::Add, &[ps[0], ps[1]], int_f.clone(), sp())?;
    let (gb, gbp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk_f)])?;
    b.set_region_results(gb, &[gbp[0]])?;
    let (_, g_t) = b.emit_gamma(
        root,
        ps[0],
        &[ps[0]],
        &[gb, gb],
        std::slice::from_ref(&int_f),
        sp(),
    )?;
    let (gsb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gsb, &[ps[2]])?;
    let (_, g_st1) = b.emit_gamma(
        root,
        ps[0],
        &[],
        &[gsb, gsb],
        std::slice::from_ref(&st_f),
        sp(),
    )?;
    let (tb, _) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(tb, &[ps[0], add_t])?;
    let (_, th_o) = b.emit_theta(root, tb, &[ps[0]], std::slice::from_ref(&int_f), sp())?;
    b.set_region_results(root, &th_o)?;
    let m = b.finish();
    let ta = analyze_taint_and_calls(&m, &ModuleRcPlan::default(), &region_preorder(&m));
    assert!(ta.forced_boxed[add_t.index()] && ta.forced_boxed[g_t[0].index()]);
    assert!(ta.forced_boxed[g_st1[0].index()] && ta.forced_boxed[th_o[0].index()]);
    Ok(())
}

#[test]
fn lambda_port_and_prim_taint_propagation() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = i64_f(0, 10);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let st_f = EdgeFact::typed(ZirType::State(SymId(1)));
    let (_, root, ps) = b.begin_function(
        intr.intern("lp_fn"),
        &[
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(st_f.clone()),
        ],
        true,
        sp(),
    )?;
    let (_, lp0) = b.emit_load_param(root, 0, unk_f.clone(), sp())?;
    let _ = b.emit_load_param(root, 99, int_f, sp())?;
    let (_, p_outs) = b.emit_port_call(
        root,
        SymId(2),
        PortOp::Read,
        &[ps[2]],
        &[unk_f.clone(), st_f],
        sp(),
    )?;
    let (_, eq_v) = b.emit_prim(root, PrimOp::Eq, &[lp0, ps[1]], bool_f.clone(), sp())?;
    let (_, ne_v) = b.emit_prim(root, PrimOp::Ne, &[lp0, ps[1]], bool_f.clone(), sp())?;
    let _ = b.emit_prim(root, PrimOp::AtomIs(SymId(3)), &[lp0], bool_f, sp())?;
    let (lb, lbp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(unk_f.clone())],
    )?;
    b.set_region_results(lb, &[lbp[1]])?;
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Unknown],
        results: vec![ZirType::Unknown],
    });
    let (_, lam_v) = b.emit_lambda(root, lb, 1, 1, &[ps[0]], fn_f, sp())?;
    let (_, ind_o) = b.emit_apply(root, ApplyTarget::Indirect, &[lam_v, ps[0]], &[unk_f], sp())?;
    let (orphan, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(orphan, &[ps[0]])?;
    b.set_region_results(root, &[eq_v])?;
    let m = b.finish();
    let ta = analyze_taint_and_calls(&m, &ModuleRcPlan::default(), &region_preorder(&m));
    assert!(ta.forced_boxed[p_outs[0].index()] && !ta.forced_boxed[p_outs[1].index()]);
    assert!(!ta.forced_boxed[ne_v.index()] && ta.forced_boxed[ind_o[0].index()]);
    Ok(())
}

#[path = "proof_taint_cov_tests.rs"]
mod cov_tests;

#[test]
fn jit_guarded_prefix_int_ops_cov() {
    use zed_zir::{DomainSummary as Ds, IntInterval as Ii};
    let (mut b, mut it, sp) = (ModuleBuilder::new(), Interner::new(), Span::synthetic());
    let fi = EdgeFact::typed(ZirType::Int).with_domain(Ds::from_interval(Ii::closed(
        i64::MIN.into(),
        i64::MAX.into(),
    )));
    let fa = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let ps = [ParamSpec::new(fa), ParamSpec::new(fi.clone())];
    let (_, rf, p) = b.begin_function(it.intern("g"), &ps, true, sp).unwrap();
    let (rb, bp) = b.create_region(RegionKind::ElseBody, &ps).unwrap();
    let (_, c2) = b
        .emit_const(rb, ConstVal::Int(2.into()), fi.clone(), sp)
        .unwrap();
    let mut x = bp[1];
    for (op, r) in [
        (PrimOp::Add, c2),
        (PrimOp::Shr, c2),
        (PrimOp::Shr, bp[1]),
        (PrimOp::Shl, c2),
        (PrimOp::Shl, bp[1]),
        (PrimOp::BitAnd, c2),
        (PrimOp::BitOr, c2),
        (PrimOp::BitXor, c2),
    ] {
        x = b.emit_prim(rb, op, &[x, r], fi.clone(), sp).unwrap().1;
    }
    let (_, g) = b
        .emit_prim(rb, PrimOp::ArrayGet, &[bp[0], x], fi.clone(), sp)
        .unwrap();
    b.set_region_results(rb, &[g]).unwrap();
    let hps = [ParamSpec::new(fi.clone()), ps[0].clone(), ps[1].clone()];
    let (rh, hp) = b.create_region(RegionKind::ElseHandler, &hps).unwrap();
    b.set_region_results(rh, &[hp[2]]).unwrap();
    let arms = [ElseArm {
        atom: it.intern("outOfBounds"),
        handler: rh,
    }];
    let (_, e) = b
        .emit_else_handle(rf, rb, &arms, None, &p, &[fi], sp)
        .unwrap();
    b.set_region_results(rf, &[p[0], e[0]]).unwrap();
    let m = b.finish();
    let rc = zed_zir::plan_module_rc(&m).unwrap();
    let cfg = crate::JitConfig {
        opt_level: crate::OptLevel::Speed,
        enable_proof_opts: true,
        atoms: crate::AtomTable::from_interner(&mut it),
    };
    assert!(crate::JitModule::compile(&m, &rc, cfg).is_ok());
}
