//! Targeted unit tests closing `ssa_lower.rs` region/function/line coverage.

#![forbid(unsafe_code)]

use std::error::Error;

use cranelift_module::{DataDescription, Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_zir::port_ops::OP_CLOCK_MONOTONIC_NS;
use zed_zir::{
    ApplyTarget, ConstVal, DagChunkMeta, DagScheduleEmitSpec, DomainSummary, EdgeFact, ForkMode,
    FuncId, IntInterval, JoinMode, ModuleBuilder, ModuleRcPlan, NodeId, NodeKind, ParBoolOp,
    ParForkEmitSpec, ParamSpec, PortOp, PrimOp, RegionId, RegionKind, ShareRoots, ValueId,
    WorkQuantum, ZirModule, ZirType, cpu_feat, plan_module_rc,
};

use crate::abi_map::{AtomTable, RtSymbols, declare_rt_symbols};
use crate::proof_opts::{ModuleOptPlan, analyze_module_opts};
use crate::ssa_lower::{
    LoweredModule, lower_module, lower_module_aot, lower_module_inner, lower_module_with_clif_dump,
};
use crate::ssa_lower_frame::LowerOpts;
use crate::ssa_vec_backends::{BackendKernelBundle, X86IsaTier};
use crate::{CodegenError, InspectConfig, OptLevel, inspect_module_codegen};

type Res<T> = Result<T, Box<dyn Error>>;
type RcP = ModuleRcPlan;
type OptP = ModuleOptPlan;
#[derive(Clone, Copy)]
struct Ctx<'a>(&'a ZirModule, &'a RcP, &'a OptP, AtomTable);

fn i64_f() -> EdgeFact {
    let iv = IntInterval::closed(Int::from(-1000), Int::from(1000));
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}

fn c_int(b: &mut ModuleBuilder, r: RegionId, v: i64, sp: Span) -> Res<ValueId> {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(v)), i64_f(), sp)?.1)
}

fn c_reg(b: &mut ModuleBuilder, k: RegionKind, v: i64, sp: Span) -> Res<RegionId> {
    let (rid, _) = b.create_region(k, &[])?;
    let cv = c_int(b, rid, v, sp)?;
    b.set_region_results(rid, &[cv])?;
    Ok(rid)
}

fn new_obj() -> Result<(ObjectModule, RtSymbols), CodegenError> {
    let isa = crate::host_isa_pic(OptLevel::Fast)?;
    let mut o = ObjectModule::new(ObjectBuilder::new(isa, "cov", default_libcall_names())?);
    let rt = declare_rt_symbols(&mut o)?;
    Ok((o, rt))
}

fn run_mod(c: Ctx<'_>) -> Result<LoweredModule, CodegenError> {
    let (mut o, rt) = new_obj()?;
    lower_module(c.0, c.1, c.2, &mut o, rt, c.3, 0)
}

fn run_aot(c: Ctx<'_>, names: Option<&Interner>, dbg: bool) -> Result<LoweredModule, CodegenError> {
    let (mut o, rt) = new_obj()?;
    let did = o.declare_data("zed_cov_atoms", Linkage::Local, false, false)?;
    let mut dd = DataDescription::new();
    dd.set_align(std::mem::align_of::<AtomTable>() as u64);
    dd.define(c.3.to_le_bytes().to_vec().into_boxed_slice());
    o.define_data(did, &dd)?;
    lower_module_aot(c.0, c.1, c.2, &mut o, rt, c.3, did, names, dbg)
}

fn build_core_module(int: &mut Interner) -> Res<(ZirModule, NodeId, NodeId)> {
    let sr = Span::new(FileId(0), BytePos(1), BytePos(12));
    let (ss, bf, f) = (Span::synthetic(), EdgeFact::typed(ZirType::Bool), [i64_f()]);
    let mut b = ModuleBuilder::new();
    let (p1, gb) = ([ParamSpec::new(i64_f())], RegionKind::GammaBranch);
    let (hf, rh, _) = b.begin_function(int.intern("h"), &p1, true, sr)?;
    let (_, lp) = b.emit_load_param(rh, 0, i64_f(), sr)?;
    let (c3, c4) = (c_int(&mut b, rh, 3, sr)?, c_int(&mut b, rh, 4, sr)?);
    let (cf_n, cf) = b.emit_prim(rh, PrimOp::Add, &[c3, c4], i64_f(), sr)?;
    let _dead = c_int(&mut b, rh, 99, sr)?;
    let (_, a1) = b.emit_prim(rh, PrimOp::Add, &[lp, cf], i64_f(), sr)?;
    let (_, a2) = b.emit_prim(rh, PrimOp::Add, &[lp, cf], i64_f(), sr)?;
    let (_, sum) = b.emit_prim(rh, PrimOp::Add, &[a1, a2], i64_f(), sr)?;
    b.set_region_results(rh, &[sum])?;
    let _ = b.emit_return(rh, &[sum], sr)?;
    let (cfid, rcd, pcd) = b.begin_function(int.intern("cd"), &p1, true, ss)?;
    let (c0, c1) = (c_int(&mut b, rcd, 0, ss)?, c_int(&mut b, rcd, 1, ss)?);
    let (_, eq0) = b.emit_prim(rcd, PrimOp::Eq, &[pcd[0], c0], bf.clone(), ss)?;
    let (ct, _) = b.create_region(gb, &[])?;
    b.set_region_results(ct, &[c0])?;
    let (ce, _) = b.create_region(gb, &[])?;
    let (_, n1) = b.emit_prim(ce, PrimOp::Sub, &[pcd[0], c1], i64_f(), ss)?;
    let (_, rec) = b.emit_apply(ce, ApplyTarget::Direct(cfid), &[n1], &f, ss)?;
    b.set_region_results(ce, &[rec[0]])?;
    let (_, cg) = b.emit_gamma(rcd, eq0, &[], &[ce, ct], &f, ss)?;
    b.set_region_results(rcd, &[cg[0]])?;
    let (ef, re, pe) = b.begin_function(int.intern("main"), &p1, true, sr)?;
    b.set_entry(ef);
    let (app_n, ho) = b.emit_apply(re, ApplyTarget::Direct(hf), &[pe[0]], &f, sr)?;
    let (_, co) = b.emit_apply(re, ApplyTarget::Direct(cfid), &[pe[0]], &f, ss)?;
    let k1 = c_int(&mut b, re, 1, ss)?;
    let (_, eq1) = b.emit_prim(re, PrimOp::Eq, &[pe[0], k1], bf.clone(), ss)?;
    let t1 = c_reg(&mut b, gb, 10, ss)?;
    let (e1, _) = b.create_region(gb, &[])?;
    let k2 = c_int(&mut b, e1, 2, ss)?;
    let (_, eq2) = b.emit_prim(e1, PrimOp::Eq, &[pe[0], k2], bf.clone(), ss)?;
    let t2 = c_reg(&mut b, gb, 20, ss)?;
    let e2 = c_reg(&mut b, gb, 30, ss)?;
    let (_, g2) = b.emit_gamma(e1, eq2, &[], &[e2, t2], &f, ss)?;
    b.set_region_results(e1, &[g2[0]])?;
    let (_, sw) = b.emit_gamma(re, eq1, &[], &[e1, t1], &f, ss)?;
    let k9 = c_int(&mut b, re, 9, ss)?;
    let (_, eq9) = b.emit_prim(re, PrimOp::Eq, &[pe[0], k9], bf, ss)?;
    let (eg0, _) = b.create_region(gb, &[])?;
    let (eg1, _) = b.create_region(gb, &[])?;
    let _ = b.emit_gamma(re, eq9, &[], &[eg0, eg1], &[], ss)?;
    let (_, s1) = b.emit_prim(re, PrimOp::Add, &[ho[0], co[0]], i64_f(), ss)?;
    let (_, s2) = b.emit_prim(re, PrimOp::Add, &[s1, sw[0]], i64_f(), ss)?;
    b.set_region_results(re, &[s2])?;
    Ok((b.finish(), cf_n, app_n))
}

#[test]
fn lower_entrypoints_debug_clif_inspect_and_errors() -> Res<()> {
    let mut int = Interner::new();
    let atoms = AtomTable::from_interner(&mut int);
    let (z, cf_n, app_n) = build_core_module(&mut int)?;
    let rc = plan_module_rc(&z)?;
    let opt = analyze_module_opts(&z, &rc, true);
    assert!(opt.node(cf_n).const_fold.is_some());
    let c = Ctx(&z, &rc, &opt, atoms);
    let lm = run_mod(c)?;
    assert!(lm.tail_calls_lowered >= 1 && !lm.has_lambdas && !lm.has_indirect_apply);
    assert!(format!("{lm:?}").contains("LoweredModule"));
    let (mut o2, rt2) = new_obj()?;
    let (_, clif) = lower_module_with_clif_dump(&z, &rc, &opt, &mut o2, rt2, atoms, None)?;
    assert!(clif.contains("zed_fn_"));
    assert!(!run_aot(c, Some(&int), true)?.debug_funcs.is_empty());
    let insp = inspect_module_codegen(&z, &rc, atoms, Some(&int), InspectConfig::default())?;
    assert_eq!(insp.len(), 3);
    let mut zb = z.clone();
    let tgt = ApplyTarget::Direct(FuncId(999));
    zb.nodes.get_mut(app_n).ok_or("app")?.kind = NodeKind::Apply { target: tgt };
    let cb = Ctx(&zb, &rc, &opt, atoms);
    assert!(matches!(run_mod(cb), Err(CodegenError::Backend(_))));
    let r2 = run_aot(cb, None, false);
    assert!(matches!(r2, Err(CodegenError::InvalidSharePlan(_))));
    let roots = ShareRoots::new().with_parallel_func(FuncId(999));
    let (mut o3, rt3) = new_obj()?;
    let r3 = lower_module_with_clif_dump(&z, &rc, &opt, &mut o3, rt3, atoms, Some(&roots));
    assert!(matches!(r3, Err(CodegenError::InvalidSharePlan(_))));
    let bad = BackendKernelBundle {
        requested_isa_tier: Some(X86IsaTier::V4Plus),
        feature_mask_override: Some(cpu_feat::SSE2),
        ..BackendKernelBundle::default()
    };
    let (mut o4, rt4) = new_obj()?;
    let o = LowerOpts {
        backends: Some(&bad),
        ..LowerOpts::default()
    };
    let r4 = lower_module_inner(&z, &rc, &opt, &mut o4, rt4, atoms, o);
    assert!(matches!(r4, Err(CodegenError::Backend(_))));
    Ok(())
}

fn emit_par_fork_and_dag(b: &mut ModuleBuilder, r: RegionId, sp: Span) -> Res<ValueId> {
    let q = WorkQuantum::constant(200, 200, 0);
    let p0 = c_reg(b, RegionKind::ParForkBranch, 1, sp)?;
    let p1 = c_reg(b, RegionKind::ParForkBranch, 2, sp)?;
    let pfs = ParForkEmitSpec {
        join_mode: JoinMode::All,
        fork_mode: ForkMode::Inline,
        spec_arm_mask: 0,
        guard: None,
        forwarded_inputs: &[],
        branches: &[p0, p1],
        branch_quanta: vec![q, q],
        out_facts: &[i64_f(), i64_f()],
        spec_mem_headroom_pct: 0,
        cryptosafe: false,
    };
    let (_, pfo) = b.emit_par_fork(r, pfs, sp)?;
    let d0 = c_reg(b, RegionKind::DagChunk, 3, sp)?;
    let d1 = c_reg(b, RegionKind::DagChunk, 4, sp)?;
    let mk = |region, rk, lane| DagChunkMeta {
        region,
        quantum: q,
        heft_rank: rk,
        lpt_rank: rk,
        heft_lane: lane,
        input_sources: vec![],
        result_count: 1,
    };
    let ds = DagScheduleEmitSpec {
        fork_mode: ForkMode::Inline,
        guard: None,
        outer_inputs: &[],
        chunks: vec![mk(d0, 20, 0), mk(d1, 10, 1)],
        edges: vec![],
        output_sources: vec![(1, 0)],
        out_facts: &[i64_f()],
    };
    let (_, dago) = b.emit_dag_schedule(r, ds, sp)?;
    let (_, sum) = b.emit_prim(r, PrimOp::Add, &[pfo[0], dago[0]], i64_f(), sp)?;
    Ok(sum)
}

#[test]
fn lower_all_node_kinds_par_lambda_port_theta_else() -> Res<()> {
    let mut int = Interner::new();
    let atoms = AtomTable::from_interner(&mut int);
    let (sp, bf, f) = (Span::synthetic(), EdgeFact::typed(ZirType::Bool), [i64_f()]);
    let st_f = EdgeFact::typed(ZirType::State(SymId(1)));
    let mut b = ModuleBuilder::new();
    let ps_s = [ParamSpec::new(st_f.clone()), ParamSpec::new(i64_f())];
    let (fid, r, ps) = b.begin_function(int.intern("kinds"), &ps_s, true, sp)?;
    b.set_entry(fid);
    let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(i64_f())])?;
    b.set_region_results(lb, &[lp[0]])?;
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, lv) = b.emit_lambda(r, lb, 1, 1, &[], fn_f, sp)?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(i64_f())])?;
    let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), bf.clone(), sp)?;
    b.set_region_results(tb, &[cf, tp[0]])?;
    let (_, to) = b.emit_theta(r, tb, &[ps[1]], &f, sp)?;
    let (_, io) = b.emit_apply(r, ApplyTarget::Indirect, &[lv, to[0]], &f, sp)?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(eb, &[io[0]])?;
    let ep = [ParamSpec::new(EdgeFact::unknown())];
    let (ed, _) = b.create_region(RegionKind::ElseHandler, &ep)?;
    b.set_region_results(ed, &[ps[1]])?;
    let (_, eo) = b.emit_else_handle(r, eb, &[], Some(ed), &[], &f, sp)?;
    let mut pbr = Vec::new();
    for val in [true, false] {
        let (rid, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
        let (_, cv) = b.emit_const(rid, ConstVal::Bool(val), bf.clone(), sp)?;
        b.set_region_results(rid, &[cv])?;
        pbr.push(rid);
    }
    let _ = b.emit_par_bool(r, ParBoolOp::And, false, &[], &pbr, bf, sp)?;
    let psum = emit_par_fork_and_dag(&mut b, r, sp)?;
    let opc = c_int(&mut b, r, i64::from(OP_CLOCK_MONOTONIC_NS), sp)?;
    let _ = b.emit_port_call(r, SymId(1), PortOp::Sync, &[ps[0], opc], &[st_f], sp)?;
    let (_, res) = b.emit_prim(r, PrimOp::Add, &[eo[0], psum], i64_f(), sp)?;
    b.set_region_results(r, &[res])?;
    let z = b.finish();
    let rc = plan_module_rc(&z)?;
    let opt = analyze_module_opts(&z, &rc, false);
    let lm = run_mod(Ctx(&z, &rc, &opt, atoms))?;
    assert!(lm.has_lambdas && lm.has_indirect_apply);
    Ok(())
}

#[test]
fn lower_node_edge_paths_dead_hole_oob_load_param_and_missing_ids() -> Res<()> {
    let (mut int, sp) = (Interner::new(), Span::synthetic());
    let (atoms, uf) = (
        AtomTable::from_interner(&mut int),
        EdgeFact::typed(ZirType::Unit),
    );
    let (bf, p) = (EdgeFact::typed(ZirType::Bool), ParamSpec::new);
    let mut b = ModuleBuilder::new();
    let p_s = [p(uf.clone()), p(i64_f()), p(bf)];
    let (fid, r, ps) = b.begin_function(int.intern("edges"), &p_s, true, sp)?;
    b.set_entry(fid);
    let (lp_n, lp_v) = b.emit_load_param(r, 0, uf.clone(), sp)?;
    let (whs_n, _) = b.emit_prim(r, PrimOp::WriteHoleSlot, &[ps[1], ps[1], lp_v], uf, sp)?;
    let _dead = c_int(&mut b, r, 5, sp)?;
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (gn, _) = b.emit_gamma(r, ps[2], &[], &[g0, g1], &[], sp)?;
    let (an, av) = b.emit_prim(r, PrimOp::Add, &[ps[1], ps[1]], i64_f(), sp)?;
    b.set_region_results(r, &[av])?;
    let mut z = b.finish();
    let mut rc = plan_module_rc(&z)?;
    let mut opt = analyze_module_opts(&z, &rc, true);
    z.nodes.get_mut(lp_n).ok_or("lp")?.kind = NodeKind::LoadParam { index: 99 };
    opt.node_opts.get_mut(lp_n).ok_or("lp opt")?.is_dead = false;
    opt.node_opts.get_mut(whs_n).ok_or("whs opt")?.is_dead = true;
    opt.node_opts.get_mut(an).ok_or("add opt")?.reuse_from = Some(ps[1]);
    let rp = rc.regions.get_mut(r).ok_or("r")?;
    rp.node_order.push(NodeId(999));
    if let Some(NodeKind::Gamma { branches }) = z.nodes.get(gn).map(|n| n.kind) {
        z.region_pool[branches.start as usize] = RegionId(999);
    }
    assert!(run_mod(Ctx(&z, &rc, &opt, atoms))?.funcs.get(fid).is_some());
    Ok(())
}
