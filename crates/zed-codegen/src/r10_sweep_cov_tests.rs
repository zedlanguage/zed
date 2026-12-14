//! Targeted coverage sweep unit tests for `match_gen.rs` and `ssa_ctrl.rs`.

#![forbid(unsafe_code)]

use crate::abi_map::{AtomTable, declare_rt_symbols, make_sig};
use crate::match_gen::{
    analyze_module_switch_plans, dump_module_clif, dump_module_clif_with_share_roots,
    emit_switch_dispatch,
};
use crate::{
    CodegenError, OptLevel, host_isa, proof_opts::analyze_module_opts, ssa_lower::lower_module,
};
use cranelift_codegen::ir::{InstBuilder, types::I64};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use std::{error::Error, slice::from_ref};
use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_zir::NodeKind::{Apply, Gamma, Theta};
use zed_zir::RegionKind::{ElseBody, ElseHandler, GammaBranch, ThetaBody};
use zed_zir::{
    ApplyTarget::Direct, ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IdSpan, IntInterval,
    ModuleBuilder, ModuleRcPlan, NodeId, ParamSpec, PrimOp, RcOp, RegionId, ShareRoots, ValueId,
    ZirError, ZirModule, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;
type ModRc = Result<(ZirModule, ModuleRcPlan), Box<dyn Error>>;
type GammaOut = Result<(ZirModule, ModuleRcPlan, NodeId, Option<NodeId>), Box<dyn Error>>;
const SP: Span = Span::synthetic();

fn dup<T: Clone>(v: &T) -> T {
    v.clone()
}
fn bint(lo: i64, hi: i64) -> EdgeFact {
    let iv = IntInterval::closed(Int::from(lo), Int::from(hi));
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}
fn af(s: SymId) -> EdgeFact {
    EdgeFact::typed(ZirType::Atom(Some(s)))
}
fn ci(b: &mut ModuleBuilder, r: RegionId, k: i64, f: &EdgeFact) -> Result<ValueId, ZirError> {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(k)), f.clone(), SP)?
        .1)
}
fn bad(b: &mut ModuleBuilder, r: RegionId, v: ValueId, f: &EdgeFact) -> Result<ValueId, ZirError> {
    let (_, o) = b.emit_prim(r, PrimOp::BoxAllocZeroed, &[v, v], f.clone(), SP)?;
    Ok(o)
}
fn lower_obj(zir: &ZirModule, rc: &ModuleRcPlan, opt_on: bool) -> Result<(), CodegenError> {
    let opt = analyze_module_opts(zir, rc, opt_on);
    let isa = host_isa(OptLevel::Fast)?;
    let mut obj = ObjectModule::new(ObjectBuilder::new(isa, "r10", default_libcall_names())?);
    let rt = declare_rt_symbols(&mut obj)?;
    lower_module(zir, rc, &opt, &mut obj, rt, AtomTable::default(), 0).map(|_| ())
}
fn chk(r: Result<(), CodegenError>, s: &str) {
    assert!(matches!(r, Err(CodegenError::Backend(ref m)) if m.contains(s)));
}

fn build_switch(keys: &[i64], mode: u8) -> ModRc {
    let (mut b, inf) = (ModuleBuilder::new(), bint(i64::MIN, i64::MAX));
    let bf = EdgeFact::typed(ZirType::Bool);
    let mut pf = inf.clone();
    if mode == 4 {
        pf = af(SymId(keys[0] as u32));
    }
    let (fid, root, ps) = b.begin_function(SymId(1), &[ParamSpec::new(pf)], true, SP)?;
    b.set_entry(fid);
    let (n, mut cur, mut pend) = (ps[0], root, Vec::with_capacity(keys.len()));
    for (idx, &k) in keys.iter().enumerate() {
        let pr = if mode == 4 {
            let op = PrimOp::AtomIs(SymId(k as u32));
            b.emit_prim(cur, op, &[n], bf.clone(), SP)?.1
        } else {
            let ck = ci(&mut b, cur, k, &bint(k, k))?;
            b.emit_prim(cur, PrimOp::Eq, &[n, ck], bf.clone(), SP)?.1
        };
        let (th, _) = b.create_region(GammaBranch, &[])?;
        let (el, _) = b.create_region(GammaBranch, &[])?;
        let rv = match (mode, idx) {
            (1, 0) => bad(&mut b, th, n, &inf)?,
            _ => ci(&mut b, th, idx as i64 + 1, &inf)?,
        };
        b.set_region_results(th, &[rv])?;
        pend.push((cur, pr, el, th));
        cur = el;
    }
    let dv = match mode {
        2 => bad(&mut b, cur, n, &inf)?,
        3 => b.emit_apply(cur, Direct(fid), &[n], from_ref(&inf), SP)?.1[0],
        _ => ci(&mut b, cur, 0, &inf)?,
    };
    let mut cv = dv;
    while let Some((ow, pr, el, th)) = pend.pop() {
        b.set_region_results(el, &[cv])?;
        cv = b.emit_gamma(ow, pr, &[], &[el, th], from_ref(&inf), SP)?.1[0];
    }
    b.set_region_results(root, &[cv])?;
    let m = b.finish();
    Ok((m.clone(), plan_module_rc(&m)?))
}

fn build_else(tags: &[SymId], mode: u8) -> ModRc {
    let (mut b, unk) = (ModuleBuilder::new(), EdgeFact::unknown());
    let (fid, root, ps) = b.begin_function(SymId(2), &[ParamSpec::new(unk.clone())], true, SP)?;
    b.set_entry(fid);
    let (eb, _) = b.create_region(ElseBody, &[])?;
    let mut bv = ps[0];
    if mode == 0 {
        bv = bad(&mut b, eb, ps[0], &unk)?;
    }
    b.set_region_results(eb, &[bv])?;
    let mut arms = Vec::with_capacity(tags.len());
    for (idx, &atom) in tags.iter().enumerate() {
        let mut pf = unk.clone();
        if idx == 0 {
            pf = af(atom);
        }
        let (hr, _) = b.create_region(ElseHandler, &[ParamSpec::new(pf)])?;
        let hv = match (mode, idx) {
            (1, 0) | (2, 2) => bad(&mut b, hr, ps[0], &unk)?,
            (4, 0) => {
                let c0 = ci(&mut b, hr, 0, &unk)?;
                b.emit_apply(hr, Direct(fid), &[c0], from_ref(&unk), SP)?.1[0]
            }
            _ => ci(&mut b, hr, idx as i64, &unk)?,
        };
        b.set_region_results(hr, &[hv])?;
        arms.push(ElseArm { atom, handler: hr });
    }
    let mut def = None;
    if mode == 3 {
        let (dr, _) = b.create_region(ElseHandler, &[ParamSpec::new(unk.clone())])?;
        let dv = bad(&mut b, dr, ps[0], &unk)?;
        b.set_region_results(dr, &[dv])?;
        def = Some(dr);
    }
    let (_, out) = b.emit_else_handle(root, eb, &arms, def, &[], from_ref(&unk), SP)?;
    b.set_region_results(root, &[out[0]])?;
    let m = b.finish();
    Ok((m.clone(), plan_module_rc(&m)?))
}

fn build_gamma(static_sel: bool, bad_b1: bool) -> GammaOut {
    let (mut b, inf) = (ModuleBuilder::new(), bint(0, 100));
    let bf = EdgeFact::typed(ZirType::Bool);
    let ps_in = [ParamSpec::new(bf.clone()), ParamSpec::new(inf.clone())];
    let (fid, r, ps) = b.begin_function(SymId(4), &ps_in, true, SP)?;
    b.set_entry(fid);
    let mut sel = ps[0];
    if static_sel {
        sel = b.emit_const(r, ConstVal::Bool(true), bf, SP)?.1;
    }
    let (b0, _) = b.create_region(GammaBranch, &[])?;
    let (b1, _) = b.create_region(GammaBranch, &[])?;
    let z0 = ci(&mut b, b0, 0, &inf)?;
    b.set_region_results(b0, &[z0])?;
    let (anid, v1) = if bad_b1 {
        (None, bad(&mut b, b1, ps[1], &inf)?)
    } else {
        let (nid, o) = b.emit_apply(b1, Direct(fid), &ps, from_ref(&inf), SP)?;
        (Some(nid), o[0])
    };
    b.set_region_results(b1, &[v1])?;
    let (gnid, g) = b.emit_gamma(r, sel, &[], &[b0, b1], from_ref(&inf), SP)?;
    b.set_region_results(r, &g)?;
    let m = b.finish();
    Ok((m.clone(), plan_module_rc(&m)?, gnid, anid))
}

#[test]
fn match_gen_dispatch_share_roots_and_error_edges() -> TestRes {
    let isa = host_isa(OptLevel::Fast)?;
    let cm = ObjectModule::new(ObjectBuilder::new(isa, "sw", default_libcall_names())?);
    let (mut fctx, mut fbc) = (cm.make_context(), FunctionBuilderContext::new());
    let sig = make_sig(&cm, &[I64], &[I64]);
    let s1: [&[i64]; 3] = [&[], &[1, 2], &[0, 7, 14]];
    let s2: [&[i64]; 3] = [&[5, 6, 7], &[10, 100, 200], &[0, 5000, 10_000]];
    for keys in s1.into_iter().chain(s2) {
        cm.clear_context(&mut fctx);
        fctx.func.signature = sig.clone();
        let mut b = FunctionBuilder::new(&mut fctx.func, &mut fbc);
        let en = b.create_block();
        b.append_block_params_for_function_params(en);
        b.switch_to_block(en);
        b.seal_block(en);
        let (k0, def) = (b.block_params(en)[0], b.create_block());
        let cases: Vec<_> = keys.iter().map(|&k| (k, b.create_block())).collect();
        emit_switch_dispatch(&mut b, k0, &cases, def);
        for blk in cases.into_iter().map(|(_, blk)| blk).chain([def]) {
            b.switch_to_block(blk);
            b.seal_block(blk);
            b.ins().return_(&[k0]);
        }
        b.finalize(cm.target_config());
    }
    let (mut m, rc) = build_switch(&[1, 1, 2], 0)?;
    let opt = analyze_module_opts(&m, &rc, true);
    assert!(analyze_module_switch_plans(&m, &ModuleRcPlan::default(), &opt).is_empty());
    let ps = analyze_module_switch_plans(&m, &rc, &opt);
    let p = ps[0];
    assert_eq!((ps.len(), p.arm_count, p.key_count, dup(&p)), (1, 3, 3, p));
    assert!(format!("{p:?}").contains("arm_count"));
    let (at, sr_in) = (AtomTable::default, ShareRoots::new());
    let sr = dump_module_clif_with_share_roots(&m, &rc, at(), OptLevel::Fast, true, &sr_in)?;
    assert!(sr.contains("function"));
    let c1: [(&[i64], u8, bool); 2] = [(&[0, 1], 3, true), (&[10, 11], 4, true)];
    let c2: [(&[i64], u8, bool); 2] = [(&[1, 2], 1, false), (&[1, 2], 2, false)];
    for (k, md, ok) in c1.into_iter().chain(c2) {
        let (z, r) = build_switch(k, md)?;
        let res = dump_module_clif(&z, &r, at(), OptLevel::Fast, true);
        assert_eq!(res.is_ok(), ok);
    }
    if let Some(f) = m.funcs.get_mut(FuncId(0)) {
        f.body = RegionId(99);
    }
    assert!(dump_module_clif(&m, &rc, at(), OptLevel::Fast, true).is_err());
    Ok(())
}

#[test]
fn ssa_ctrl_gamma_theta_apply_and_else_handle_edges() -> TestRes {
    let (mut m_sf, rc_sf, _, anid) = build_gamma(true, false)?;
    lower_obj(&m_sf, &rc_sf, true)?;
    if let Some(n) = anid.and_then(|id| m_sf.nodes.get_mut(id)) {
        n.kind = Apply {
            target: Direct(FuncId(999)),
        };
    }
    chk(lower_obj(&m_sf, &rc_sf, false), "missing func meta");
    let (m_sfb, rc_sfb, _, _) = build_gamma(true, true)?;
    chk(lower_obj(&m_sfb, &rc_sfb, true), "BoxAllocZeroed");
    let (mut mg, rcg, gnid, _) = build_gamma(false, true)?;
    mg.region_pool[0] = RegionId(999);
    chk(lower_obj(&mg, &rcg, false), "BoxAllocZeroed");
    if let Some(n) = mg.nodes.get_mut(gnid) {
        n.kind = Gamma {
            branches: IdSpan::EMPTY,
        };
    }
    chk(lower_obj(&mg, &rcg, false), "empty gamma branches");
    if let Some(n) = mg.nodes.get_mut(gnid) {
        n.inputs = IdSpan::EMPTY;
    }
    chk(lower_obj(&mg, &rcg, false), "gamma missing selector");
    let (mut bt, inf) = (ModuleBuilder::new(), bint(0, 100));
    let bf = EdgeFact::typed(ZirType::Bool);
    let (ft, rt, pt) = bt.begin_function(SymId(6), &[ParamSpec::new(inf.clone())], true, SP)?;
    bt.set_entry(ft);
    let (tb, tps) = bt.create_region(ThetaBody, &[ParamSpec::new(inf.clone())])?;
    let (_, cond) = bt.emit_const(tb, ConstVal::Bool(false), bf, SP)?;
    let bad_t = bad(&mut bt, tb, tps[0], &inf)?;
    bt.set_region_results(tb, &[cond, bad_t])?;
    let (tnid, to) = bt.emit_theta(rt, tb, &[pt[0]], &[inf], SP)?;
    bt.set_region_results(rt, &to)?;
    let mut mt = bt.finish();
    let rct = plan_module_rc(&mt)?;
    chk(lower_obj(&mt, &rct, false), "BoxAllocZeroed");
    if let Some(n) = mt.nodes.get_mut(tnid) {
        n.kind = Theta {
            body: RegionId(999),
        };
    }
    chk(lower_obj(&mt, &rct, false), "theta missing continue pred");
    let (t0, t1, t2) = (SymId(20), SymId(21), SymId(22));
    for (tags, mode) in [(&[t0][..], 0), (&[t0][..], 1), (&[][..], 3)] {
        let (m, rc) = build_else(tags, mode)?;
        chk(lower_obj(&m, &rc, false), "BoxAllocZeroed");
    }
    let (mut m_es, rc_es) = build_else(&[t0, t1, t2], 2)?;
    m_es.else_arm_pool[1].atom = t0;
    chk(lower_obj(&m_es, &rc_es, false), "BoxAllocZeroed");
    let (m_et, rc_et) = build_else(&[t0], 4)?;
    lower_obj(&m_et, &rc_et, true)?;
    Ok(())
}

fn build_record_mod(extra_fns: usize, cryptosafe: bool, with_range: bool) -> ModRc {
    let (mut b, unk) = (ModuleBuilder::new(), EdgeFact::unknown());
    let bf = EdgeFact::typed(ZirType::Bool);
    let inf = bint(0, 100);
    for i in 0..extra_fns {
        let (_, dr, _) = b.begin_function(SymId(200 + i as u32), &[], true, SP)?;
        let z = ci(&mut b, dr, i as i64, &inf)?;
        b.set_region_results(dr, &[z])?;
    }
    let (fid, r, ps) = b.begin_function(
        SymId(10),
        &[ParamSpec::new(unk.clone()), ParamSpec::new(inf.clone())],
        true,
        SP,
    )?;
    b.set_entry(fid);
    if with_range {
        let _ = b.emit_prim(r, PrimOp::RangeContains, &[ps[0], ps[1]], bf, SP)?;
    }
    let c1 = ci(&mut b, r, 1, &inf)?;
    let (_, got) = b.emit_prim(r, PrimOp::RecordGet(SymId(1)), &[ps[0]], unk.clone(), SP)?;
    let (_, upd) = b.emit_prim(
        r,
        PrimOp::RecordWith(SymId(1)),
        &[ps[0], c1],
        unk.clone(),
        SP,
    )?;
    let (_, tup) = b.emit_prim(r, PrimOp::TupleMake, &[got, upd], unk, SP)?;
    b.set_region_results(r, &[tup])?;
    let mut m = b.finish();
    if cryptosafe {
        m.cryptosafe_funcs.push(fid);
    }
    let rc = plan_module_rc(&m)?;
    Ok((m, rc))
}

#[test]
fn ssa_flat_mut_large_module_cryptosafe_and_range_ct_fallbacks() -> TestRes {
    for (extra, ct, rng) in [(65, false, false), (0, true, false), (0, false, true)] {
        let (m, rc) = build_record_mod(extra, ct, rng)?;
        lower_obj(&m, &rc, true)?;
    }
    Ok(())
}

#[test]
fn match_plan_lhs_const_dup_or_tuple_scrut_and_restitute_edges() -> TestRes {
    let (mut b, inf, unk) = (ModuleBuilder::new(), bint(0, 100), EdgeFact::unknown());
    let bf = EdgeFact::typed(ZirType::Bool);
    let (fid, root, ps) = b.begin_function(SymId(11), &[ParamSpec::new(unk.clone())], true, SP)?;
    b.set_entry(fid);
    let (_, t0) = b.emit_prim(root, PrimOp::TupleGet(0), &[ps[0]], inf.clone(), SP)?;
    let c1 = ci(&mut b, root, 1, &bint(1, 1))?;
    let (_, p1) = b.emit_prim(root, PrimOp::Eq, &[c1, t0], bf.clone(), SP)?;
    let (_, p1_dup) = b.emit_prim(root, PrimOp::Or, &[p1, p1], bf.clone(), SP)?;
    let (th1, _) = b.create_region(GammaBranch, &[])?;
    let r1 = ci(&mut b, th1, 10, &inf)?;
    b.set_region_results(th1, &[r1])?;
    let (el1, _) = b.create_region(GammaBranch, &[])?;
    let (_, t0b) = b.emit_prim(el1, PrimOp::TupleGet(0), &[ps[0]], inf.clone(), SP)?;
    let c2 = ci(&mut b, el1, 2, &bint(2, 2))?;
    let (_, p2) = b.emit_prim(el1, PrimOp::Eq, &[c2, t0b], bf.clone(), SP)?;
    let (th2, _) = b.create_region(GammaBranch, &[])?;
    let r2 = ci(&mut b, th2, 20, &inf)?;
    b.set_region_results(th2, &[r2])?;
    let (el2, _) = b.create_region(GammaBranch, &[])?;
    let (_, cb) = b.emit_const(el2, ConstVal::Bool(true), bf.clone(), SP)?;
    let (_, pb) = b.emit_prim(el2, PrimOp::Eq, &[ps[0], cb], bf, SP)?;
    let (th3, _) = b.create_region(GammaBranch, &[])?;
    let r3 = ci(&mut b, th3, 30, &inf)?;
    b.set_region_results(th3, &[r3])?;
    let (el3, _) = b.create_region(GammaBranch, &[])?;
    let r4 = ci(&mut b, el3, 40, &inf)?;
    b.set_region_results(el3, &[r4])?;
    let (_, g3) = b.emit_gamma(el2, pb, &[], &[el3, th3], from_ref(&inf), SP)?;
    b.set_region_results(el2, &g3)?;
    let (_, g2) = b.emit_gamma(el1, p2, &[], &[el2, th2], from_ref(&inf), SP)?;
    b.set_region_results(el1, &g2)?;
    let (_, g1) = b.emit_gamma(root, p1_dup, &[], &[el1, th1], from_ref(&inf), SP)?;
    b.set_region_results(root, &g1)?;
    let m = b.finish();
    let mut rc = plan_module_rc(&m)?;
    let opt = analyze_module_opts(&m, &rc, true);
    assert_eq!(analyze_module_switch_plans(&m, &rc, &opt).len(), 1);
    lower_obj(&m, &rc, true)?;
    if let Some(rp) = rc.regions.get_mut(el1) {
        rp.entry_ops.push(RcOp::Restitute {
            value: ps[0],
            source_node: NodeId(0),
            tag: SymId(1),
        });
    }
    assert!(analyze_module_switch_plans(&m, &rc, &opt).is_empty());
    Ok(())
}

#[test]
fn ssa_flat_mut_else_handle_handler_and_tuple_escape_disqualify() -> TestRes {
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let fa = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let ft = EdgeFact::typed(ZirType::Tuple(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Int,
    ]));
    let fa_err = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Atom(Some(SymId(7))),
    ]));
    let mut b = ModuleBuilder::new();
    let (_fid, root, ps) = b.begin_function(
        SymId(88),
        &[
            ParamSpec::named(SymId(1), fa.clone()),
            ParamSpec::named(SymId(2), fi.clone()),
        ],
        true,
        SP,
    )?;
    let c0 = ci(&mut b, root, 0, &fi)?;
    let (tb, tps) = b.create_region(
        ThetaBody,
        &[ParamSpec::new(fa.clone()), ParamSpec::new(fi.clone())],
    )?;
    let (eb, eps) = b.create_region(
        ElseBody,
        &[ParamSpec::new(fa.clone()), ParamSpec::new(fi.clone())],
    )?;
    let (_, aset) = b.emit_prim(
        eb,
        PrimOp::ArraySet,
        &[eps[0], eps[1], eps[1]],
        fa_err.clone(),
        SP,
    )?;
    b.set_region_results(eb, &[aset])?;
    let (eh, hps) = b.create_region(
        ElseHandler,
        &[
            ParamSpec::new(af(SymId(7))),
            ParamSpec::new(fa.clone()),
            ParamSpec::new(fi.clone()),
        ],
    )?;
    let (_, tup) = b.emit_prim(eh, PrimOp::TupleMake, &[hps[1], hps[2]], ft.clone(), SP)?;
    let (_, t0) = b.emit_prim(eh, PrimOp::TupleGet(0), &[tup], fa.clone(), SP)?;
    b.set_region_results(eh, &[t0])?;
    let (dh, dps) = b.create_region(
        ElseHandler,
        &[
            ParamSpec::new(af(SymId(8))),
            ParamSpec::new(fa.clone()),
            ParamSpec::new(fi.clone()),
        ],
    )?;
    b.set_region_results(dh, &[dps[1]])?;
    let (_, eh_outs) = b.emit_else_handle(
        tb,
        eb,
        &[ElseArm {
            atom: SymId(7),
            handler: eh,
        }],
        Some(dh),
        &[tps[0], tps[1]],
        from_ref(&fa),
        SP,
    )?;
    let tc1 = ci(&mut b, tb, 1, &fi)?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tps[1], tc1], fi.clone(), SP)?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, ps[1]], fb, SP)?;
    b.set_region_results(tb, &[cont, eh_outs[0], ni])?;
    let (_, th_outs) = b.emit_node(
        root,
        Theta { body: tb },
        &[ps[0], c0],
        &[fa.clone(), fi.clone()],
        SP,
    )?;
    b.set_region_results(root, &[th_outs[0]])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    lower_obj(&m, &rc, true)?;
    Ok(())
}
