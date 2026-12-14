//! Targeted unit tests closing `ssa_lower.rs` region/function/line coverage.

#![forbid(unsafe_code)]

use std::error::Error;
use std::slice::from_ref;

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
type Op3 = [PrimOp; 3];
type V4 = [ValueId; 4];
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
    let (ct, ce) = (b.create_region(gb, &[])?.0, b.create_region(gb, &[])?.0);
    b.set_region_results(ct, &[c0])?;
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
    let (t2, e2) = (c_reg(&mut b, gb, 20, ss)?, c_reg(&mut b, gb, 30, ss)?);
    let (_, g2) = b.emit_gamma(e1, eq2, &[], &[e2, t2], &f, ss)?;
    b.set_region_results(e1, &[g2[0]])?;
    let (_, sw) = b.emit_gamma(re, eq1, &[], &[e1, t1], &f, ss)?;
    let k9 = c_int(&mut b, re, 9, ss)?;
    let (_, eq9) = b.emit_prim(re, PrimOp::Eq, &[pe[0], k9], bf, ss)?;
    let (eg0, eg1) = (b.create_region(gb, &[])?.0, b.create_region(gb, &[])?.0);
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
    let (mut zb, tgt) = (z.clone(), ApplyTarget::Direct(FuncId(999)));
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
    assert!(matches!(r4, Err(CodegenError::Target(_))));
    Ok(())
}

fn emit_par_fork_and_dag(b: &mut ModuleBuilder, r: RegionId, sp: Span) -> Res<ValueId> {
    let q = WorkQuantum::constant(200, 200, 0);
    let (pk, dk) = (RegionKind::ParForkBranch, RegionKind::DagChunk);
    let (p0, p1) = (c_reg(b, pk, 1, sp)?, c_reg(b, pk, 2, sp)?);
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
    let (d0, d1) = (c_reg(b, dk, 3, sp)?, c_reg(b, dk, 4, sp)?);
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
    let (mut int, sp, mut b) = (Interner::new(), Span::synthetic(), ModuleBuilder::new());
    let atoms = AtomTable::from_interner(&mut int);
    let (bf, f) = (EdgeFact::typed(ZirType::Bool), [i64_f()]);
    let st_f = EdgeFact::typed(ZirType::State(SymId(1)));
    let ps_s = [ParamSpec::new(st_f.clone()), ParamSpec::new(i64_f())];
    let (fid, r, ps) = b.begin_function(int.intern("kinds"), &ps_s, true, sp)?;
    b.set_entry(fid);
    let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(i64_f())])?;
    b.set_region_results(lb, &[lp[0]])?;
    let ft = ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    };
    let (_, lv) = b.emit_lambda(r, lb, 1, 1, &[], EdgeFact::typed(ft), sp)?;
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
    let atoms = AtomTable::from_interner(&mut int);
    let uf = EdgeFact::typed(ZirType::Unit);
    let p_s = [uf.clone(), i64_f(), EdgeFact::typed(ZirType::Bool)].map(ParamSpec::new);
    let (k, mut b) = (RegionKind::GammaBranch, ModuleBuilder::new());
    let (fid, r, ps) = b.begin_function(int.intern("edges"), &p_s, true, sp)?;
    b.set_entry(fid);
    let (lp_n, lp_v) = b.emit_load_param(r, 0, uf.clone(), sp)?;
    let (whs_n, _) = b.emit_prim(r, PrimOp::WriteHoleSlot, &[ps[1], ps[1], lp_v], uf, sp)?;
    let _dead = c_int(&mut b, r, 5, sp)?;
    let (g0, g1) = (b.create_region(k, &[])?.0, b.create_region(k, &[])?.0);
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

fn prim_arm(b: &mut ModuleBuilder, op: PrimOp, a: [ValueId; 2], f: &EdgeFact) -> Res<RegionId> {
    let (r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, v) = b.emit_prim(r, op, &a, f.clone(), Span::synthetic())?;
    b.set_region_results(r, &[v])?;
    Ok(r)
}

fn nest_br(b: &mut ModuleBuilder, sel: ValueId, brs: [RegionId; 2], f: &EdgeFact) -> Res<RegionId> {
    let (r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, out) = b.emit_gamma(r, sel, &[], &brs, from_ref(f), Span::synthetic())?;
    b.set_region_results(r, &[out[0]])?;
    Ok(r)
}

fn c_val(b: &mut ModuleBuilder, cv: ConstVal, f: &EdgeFact) -> Res<RegionId> {
    let (rid, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, v) = b.emit_const(rid, cv, f.clone(), Span::synthetic())?;
    b.set_region_results(rid, &[v])?;
    Ok(rid)
}

fn nest_ops(b: &mut ModuleBuilder, r: RegionId, ops: Op3, vs: V4, f: &EdgeFact) -> Res<ValueId> {
    let a0 = prim_arm(b, ops[0], [vs[2], vs[3]], f)?;
    let a1 = prim_arm(b, ops[1], [vs[2], vs[3]], f)?;
    let inner = nest_br(b, vs[1], [a0, a1], f)?;
    let a2 = prim_arm(b, ops[2], [vs[2], vs[3]], f)?;
    let (_, out) = b.emit_gamma(r, vs[0], &[], &[inner, a2], from_ref(f), Span::synthetic())?;
    Ok(out[0])
}

fn mk_drop_arm(b: &mut ModuleBuilder, op: PrimOp, ins: &[ValueId], f: &EdgeFact) -> Res<RegionId> {
    let sp = Span::synthetic();
    let t = b.create_region(RegionKind::GammaBranch, &[])?.0;
    let _ = b.emit_prim(t, op, ins, f.clone(), sp)?;
    let v = c_int(b, t, 1, sp)?;
    b.set_region_results(t, &[v])?;
    Ok(t)
}

fn add_guard_func(b: &mut ModuleBuilder, name: SymId) -> Res<(FuncId, NodeId)> {
    let (sp, gb) = (Span::synthetic(), RegionKind::GammaBranch);
    let (bf, uf) = (ZirType::Bool, ZirType::Unit);
    let (bf, uf) = (EdgeFact::typed(bf), EdgeFact::typed(uf));
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let iv = IntInterval::closed(Int::from(0), Int::from(i64::MAX));
    let wide_i = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv));
    let p_s = [bf.clone(), bf.clone(), bf, i64_f(), wide_i, arr_f.clone()].map(ParamSpec::new);
    let (fid, r, ps) = b.begin_function(name, &p_s, true, sp)?;
    let (s0, s1, s2, x, w, arr) = (ps[0], ps[1], ps[2], ps[3], ps[4], ps[5]);
    let (c2, c64) = (c_int(b, r, 2, sp)?, c_int(b, r, 64, sp)?);
    let mut arms = vec![
        mk_drop_arm(b, PrimOp::BitXor, &[x, c2], &i64_f())?,
        mk_drop_arm(b, PrimOp::ArrayPush, &[arr, c2], &arr_f)?,
        mk_drop_arm(b, PrimOp::ArrayMake, &[c2], &arr_f)?,
        prim_arm(b, PrimOp::Add, [c2, c2], &i64_f())?,
        prim_arm(b, PrimOp::Add, [w, c2], &i64_f())?,
        prim_arm(b, PrimOp::Shr, [x, x], &i64_f())?,
        prim_arm(b, PrimOp::Shr, [x, c64], &i64_f())?,
        prim_arm(b, PrimOp::Shl, [w, c2], &i64_f())?,
    ];
    let (tc, tp) = (b.create_region(gb, &[])?.0, b.create_region(gb, &[])?.0);
    let (_, a1) = b.emit_prim(tc, PrimOp::BitXor, &[x, c2], i64_f(), sp)?;
    let (_, a2) = b.emit_prim(tc, PrimOp::BitXor, &[x, c2], i64_f(), sp)?;
    let (_, vc) = b.emit_prim(tc, PrimOp::Add, &[a1, a2], i64_f(), sp)?;
    b.set_region_results(tc, &[vc])?;
    let (n_pr, vp) = b.emit_prim(tp, PrimOp::ArrayLen, &[arr], i64_f(), sp)?;
    b.set_region_results(tp, &[vp])?;
    let (ts, sf) = (b.create_region(gb, &[])?.0, EdgeFact::typed(ZirType::Str));
    let (_, sv) = b.emit_const(ts, ConstVal::Str("s".into()), sf, sp)?;
    let (_, vs) = b.emit_prim(ts, PrimOp::StrLen, &[sv], i64_f(), sp)?;
    b.set_region_results(ts, &[vs])?;
    let tm = b.create_region(gb, &[])?.0;
    let (_, am) = b.emit_prim(tm, PrimOp::ArrayMake, &[c2], arr_f, sp)?;
    let (_, vm) = b.emit_prim(tm, PrimOp::ArrayLen, &[am], i64_f(), sp)?;
    b.set_region_results(tm, &[vm])?;
    let (r1, r2) = (c_reg(b, gb, 1, sp)?, c_reg(b, gb, 2, sp)?);
    let (d0, r3) = (nest_br(b, s2, [r1, r2], &i64_f())?, c_reg(b, gb, 3, sp)?);
    let d1 = nest_br(b, s1, [d0, r3], &i64_f())?;
    let u0 = c_val(b, ConstVal::Unit, &uf)?;
    let u1 = c_val(b, ConstVal::Unit, &uf)?;
    let (e0, e1) = (b.create_region(gb, &[])?.0, b.create_region(gb, &[])?.0);
    let (tu, te) = (b.create_region(gb, &[])?.0, b.create_region(gb, &[])?.0);
    let _ = b.emit_gamma(tu, s1, &[], &[u0, u1], &[uf], sp)?;
    let _ = b.emit_gamma(te, s1, &[], &[e0, e1], &[], sp)?;
    let (vu, ve) = (c_int(b, tu, 1, sp)?, c_int(b, te, 1, sp)?);
    b.set_region_results(tu, &[vu])?;
    b.set_region_results(te, &[ve])?;
    for sel in [s1, x] {
        let (b0, b1) = (c_reg(b, gb, 1, sp)?, c_reg(b, gb, 2, sp)?);
        let (b2, tg) = (c_reg(b, gb, 3, sp)?, b.create_region(gb, &[])?.0);
        let (_, vg) = b.emit_gamma(tg, sel, &[], &[b0, b1, b2], &[i64_f()], sp)?;
        b.set_region_results(tg, &[vg[0]])?;
        arms.push(tg);
    }
    let (t4, mut v4) = (b.create_region(gb, &[])?.0, x);
    for op in [PrimOp::Add, PrimOp::BitXor, PrimOp::Add, PrimOp::BitOr] {
        v4 = b.emit_prim(t4, op, &[v4, c2], i64_f(), sp)?.1;
    }
    b.set_region_results(t4, &[v4])?;
    arms.extend([tc, tp, ts, tm, d1, tu, te, t4]);
    let (_, mut acc) = b.emit_prim(r, PrimOp::ArrayLen, &[arr], i64_f(), sp)?;
    for rhs in arms {
        let lhs = prim_arm(b, PrimOp::Shr, [x, c2], &i64_f())?;
        let (_, g) = b.emit_gamma(r, s0, &[], &[lhs, rhs], &[i64_f()], sp)?;
        acc = b.emit_prim(r, PrimOp::Add, &[acc, g[0]], i64_f(), sp)?.1;
    }
    let pf = b.create_region(gb, &[ParamSpec::new(i64_f())])?.0;
    let (_, pfv) = b.emit_prim(pf, PrimOp::Shr, &[x, c2], i64_f(), sp)?;
    b.set_region_results(pf, &[pfv])?;
    let (pt, pp) = b.create_region(gb, &[ParamSpec::new(i64_f())])?;
    b.set_region_results(pt, &[pp[0]])?;
    let (_, gp) = b.emit_gamma(r, s0, &[x], &[pf, pt], &[i64_f()], sp)?;
    let (_, out) = b.emit_prim(r, PrimOp::Add, &[acc, gp[0]], i64_f(), sp)?;
    b.set_region_results(r, &[out])?;
    Ok((fid, n_pr))
}

#[test]
fn select_opt_covers_f64_f32_bool_atom_shr_shl_and_reject_guards() -> Res<()> {
    let (mut int, sp) = (Interner::new(), Span::synthetic());
    let (a_ok, g_sym, e_sym) = (int.intern("ok"), int.intern("sel_g"), int.intern("sel_e"));
    let atoms = AtomTable::from_interner(&mut int);
    let ty = EdgeFact::typed;
    let (bf, f64_f, f32_f) = (ty(ZirType::Bool), ty(ZirType::F64), ty(ZirType::F32));
    let atom_f = ty(ZirType::Atom(Some(a_ok)));
    let iv = IntInterval::closed(Int::from(0), Int::from(15));
    let small_i = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv));
    let mut b = ModuleBuilder::new();
    let p_s = [&bf, &f64_f, &f32_f, &small_i, &bf].map(|f| ParamSpec::new(f.clone()));
    let (fid, r, ps) = b.begin_function(e_sym, &p_s, true, sp)?;
    b.set_entry(fid);
    let c2 = c_int(&mut b, r, 2, sp)?;
    let (a, d, m) = (PrimOp::Add, PrimOp::Sub, PrimOp::Mul);
    let g_f64 = nest_ops(&mut b, r, [a, d, m], [ps[0], ps[4], ps[1], ps[1]], &f64_f)?;
    let g_f32 = nest_ops(&mut b, r, [a, m, d], [ps[0], ps[4], ps[2], ps[2]], &f32_f)?;
    let (ba, bo, bx) = (PrimOp::And, PrimOp::Or, PrimOp::Xor);
    let g_bool = nest_ops(&mut b, r, [ba, bo, bx], [ps[0], ps[4], ps[0], ps[4]], &bf)?;
    let (ia, io, ix) = (PrimOp::BitAnd, PrimOp::BitOr, PrimOp::BitXor);
    let n_out = nest_ops(&mut b, r, [ia, io, ix], [ps[0], ps[4], ps[3], c2], &small_i)?;
    let mk_at = |b: &mut ModuleBuilder| c_val(b, ConstVal::Atom(a_ok), &atom_f);
    let (at0, at1, at2) = (mk_at(&mut b)?, mk_at(&mut b)?, mk_at(&mut b)?);
    let at_in = nest_br(&mut b, ps[4], [at0, at1], &atom_f)?;
    let (_, g_atom) = b.emit_gamma(r, ps[0], &[], &[at_in, at2], &[atom_f], sp)?;
    let sh0 = prim_arm(&mut b, PrimOp::Shr, [ps[3], c2], &small_i)?;
    let sh1 = prim_arm(&mut b, PrimOp::Shl, [ps[3], c2], &i64_f())?;
    let (_, sh_out) = b.emit_gamma(r, ps[0], &[], &[sh0, sh1], &[i64_f()], sp)?;
    let dv0 = prim_arm(&mut b, PrimOp::Div, [ps[3], c2], &i64_f())?;
    let dv1 = prim_arm(&mut b, PrimOp::BitXor, [ps[3], c2], &i64_f())?;
    let (_, dv_out) = b.emit_gamma(r, ps[0], &[], &[dv0, dv1], &[i64_f()], sp)?;
    let (_, s0) = b.emit_prim(r, PrimOp::Add, &[sh_out[0], n_out], i64_f(), sp)?;
    let (_, sum) = b.emit_prim(r, PrimOp::Add, &[s0, dv_out[0]], i64_f(), sp)?;
    let (ti, tf, tf3, tb) = (ZirType::Int, ZirType::F64, ZirType::F32, ZirType::Bool);
    let at_t = ZirType::Atom(Some(a_ok));
    let tup_f = ty(ZirType::Tuple(vec![ti, tf, tf3, tb, at_t]));
    let ins = [sum, g_f64, g_f32, g_bool, g_atom[0]];
    let (_, packed) = b.emit_prim(r, PrimOp::TupleMake, &ins, tup_f, sp)?;
    b.set_region_results(r, &[packed])?;
    let (gfid, n_pr) = add_guard_func(&mut b, g_sym)?;
    let z = b.finish();
    let rc = plan_module_rc(&z)?;
    let opt = analyze_module_opts(&z, &rc, true);
    let lm = run_mod(Ctx(&z, &rc, &opt, atoms))?;
    assert!(lm.funcs.get(fid).is_some() && lm.funcs.get(gfid).is_some());
    let roots = ShareRoots::new().with_parallel_node(n_pr);
    let (mut o, rt) = new_obj()?;
    assert!(lower_module_with_clif_dump(&z, &rc, &opt, &mut o, rt, atoms, Some(&roots)).is_ok());
    Ok(())
}

#[test]
fn range_opt_covers_gamma_and_or_nonpure_and_non_bool_fallback_guards() -> Res<()> {
    let (mut int, sp, gb) = (Interner::new(), Span::synthetic(), RegionKind::GammaBranch);
    let atoms = AtomTable::from_interner(&mut int);
    let (bf, mut b) = (EdgeFact::typed(ZirType::Bool), ModuleBuilder::new());
    let p2 = [i64_f(), bf.clone()].map(ParamSpec::new);
    let (fid, r, ps) = b.begin_function(int.intern("rng_edges"), &p2, true, sp)?;
    b.set_entry(fid);
    let (c0, c10) = (c_int(&mut b, r, 0, sp)?, c_int(&mut b, r, 10, sp)?);
    let (_, ge0) = b.emit_prim(r, PrimOp::Ge, &[ps[0], c0], bf.clone(), sp)?;
    let (_, lt0) = b.emit_prim(r, PrimOp::Lt, &[ps[0], c0], bf.clone(), sp)?;
    let cb = |b: &mut ModuleBuilder, v| c_val(b, ConstVal::Bool(v), &bf);
    let (rf, ot) = (cb(&mut b, false)?, cb(&mut b, true)?);
    let rt = prim_arm(&mut b, PrimOp::Le, [ps[0], c10], &bf)?;
    let (_, g_and) = b.emit_gamma(r, ge0, &[], &[rf, rt], from_ref(&bf), sp)?;
    let of = prim_arm(&mut b, PrimOp::Gt, [ps[0], c10], &bf)?;
    let (_, g_or) = b.emit_gamma(r, lt0, &[], &[of, ot], from_ref(&bf), sp)?;
    let (nf, nt) = (cb(&mut b, true)?, cb(&mut b, false)?);
    let (_, g_not) = b.emit_gamma(r, ge0, &[], &[nf, nt], from_ref(&bf), sp)?;
    let (imp0, imp1) = (b.create_region(gb, &[])?.0, cb(&mut b, false)?);
    let (_, imp_add) = b.emit_prim(imp0, PrimOp::Add, &[ps[0], c10], i64_f(), sp)?;
    let (_, imp_cmp) = b.emit_prim(imp0, PrimOp::Gt, &[imp_add, c0], bf.clone(), sp)?;
    b.set_region_results(imp0, &[imp_cmp])?;
    let (_, g_imp) = b.emit_gamma(r, ge0, &[], &[imp1, imp0], from_ref(&bf), sp)?;
    let (sf0, st0) = (cb(&mut b, false)?, cb(&mut b, true)?);
    let (_, g_sel) = b.emit_gamma(r, ps[1], &[], &[sf0, st0], from_ref(&bf), sp)?;
    let (rf2, r_fl) = (cb(&mut b, false)?, b.create_region(gb, &[])?.0);
    b.set_region_results(r_fl, &[ps[1]])?;
    let (_, g_rhs) = b.emit_gamma(r, ge0, &[], &[rf2, r_fl], from_ref(&bf), sp)?;
    let mut res = g_and[0];
    for v in [g_or[0], g_not[0], g_imp[0], g_sel[0], g_rhs[0]] {
        res = b.emit_prim(r, PrimOp::Or, &[res, v], bf.clone(), sp)?.1;
    }
    b.set_region_results(r, &[res])?;
    let z = b.finish();
    let rc = plan_module_rc(&z)?;
    let opt = analyze_module_opts(&z, &rc, true);
    assert!(run_mod(Ctx(&z, &rc, &opt, atoms))?.funcs.get(fid).is_some());
    Ok(())
}
