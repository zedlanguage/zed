#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_num::{CanonF64, Int};
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, EmptyLevelPolicy, FuncId, IdSpan,
    IntInterval, KeyPath, LineageTransform, ModuleBuilder, ModuleRcPlan, NodeId, NodeKind,
    NodeRemapInfo, OriginDescriptor, ParBoolOp, ParamSpec, PrimOp, RegionId, RegionKind,
    ValueKeyPath, ZirModule, ZirRemapOp, ZirType, plan_module_rc,
};

use crate::leaf_inline::{has_eligible_leaf_calls, inline_small_leaf_calls};
use crate::ssa_flat_licm::collect_theta_invariant_flat_gets;
use crate::{JitConfig, JitModule, OptLevel, analyze_module_opts};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn ef(k: u8) -> EdgeFact {
    match k {
        0 => EdgeFact::typed(ZirType::Int),
        1 => EdgeFact::typed(ZirType::F64),
        2 => EdgeFact::typed(ZirType::Bool),
        4 => EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
        5 => EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64))),
        6 => EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bool))),
        7 => EdgeFact::typed(ZirType::Atom(None)),
        8 => EdgeFact {
            domain: Some(DomainSummary {
                interval: Some(IntInterval::closed(Int::from(0i64), Int::from(100i64))),
                ..DomainSummary::default()
            }),
            ..EdgeFact::typed(ZirType::Int)
        },
        _ => EdgeFact::default(),
    }
}

fn pspecs(ks: &[u8]) -> Vec<ParamSpec> {
    ks.iter().map(|&k| ParamSpec::new(ef(k))).collect()
}

fn compile_jit(
    zir: &ZirModule,
    opt_level: OptLevel,
    enable_proof_opts: bool,
) -> Result<JitModule, crate::CodegenError> {
    let rc = plan_module_rc(zir)?;
    let cfg = JitConfig {
        opt_level,
        enable_proof_opts,
        ..JitConfig::default()
    };
    JitModule::compile(zir, &rc, cfg)
}

fn build_gamma_else_leaf(mb: &mut ModuleBuilder) -> Result<FuncId, zed_zir::ZirError> {
    let sp = Span::synthetic();
    let (fid, lb, lps) = mb.begin_function(SymId(1), &pspecs(&[0]), false, sp)?;
    let (br0, bp0) = mb.create_region(RegionKind::GammaBranch, &pspecs(&[0]))?;
    let (br1, bp1) = mb.create_region(RegionKind::GammaBranch, &pspecs(&[0]))?;
    let (_, v1) = mb.emit_const(br0, ConstVal::Int(1.into()), ef(0), sp)?;
    let (_, s0) = mb.emit_prim(br0, PrimOp::Add, &[bp0[0], v1], ef(0), sp)?;
    mb.set_region_results(br0, &[s0])?;
    mb.set_region_results(br1, &bp1)?;
    let (_, gv) = mb.emit_gamma(lb, lps[0], &[lps[0]], &[br0, br1], &[ef(0)], sp)?;
    let (eb, ep) = mb.create_region(RegionKind::ElseBody, &pspecs(&[0]))?;
    mb.set_region_results(eb, &ep)?;
    let (ah, ap) = mb.create_region(RegionKind::ElseHandler, &pspecs(&[0, 7]))?;
    mb.set_region_results(ah, &[ap[0]])?;
    let arm = ElseArm {
        atom: SymId(3),
        handler: ah,
    };
    let (_, ev) = mb.emit_else_handle(lb, eb, &[arm], None, &gv, &[ef(0)], sp)?;
    mb.set_region_results(lb, &ev)?;
    Ok(fid)
}

fn populate_leaf_rejection_callees(
    mb: &mut ModuleBuilder,
) -> Result<(FuncId, FuncId, RegionId), zed_zir::ZirError> {
    let sp = Span::synthetic();
    let (f_two, r_two, p2) = mb.begin_function(SymId(2), &pspecs(&[0]), false, sp)?;
    mb.set_region_results(r_two, &[p2[0], p2[0]])?;
    let (f_inelig, r_th, _) = mb.begin_function(SymId(3), &[], false, sp)?;
    let _ = mb.emit_theta(r_th, r_two, &[], &[], sp)?;
    let oob = IdSpan::new(999, 1);
    let (_, r_bad_n, _) = mb.begin_function(SymId(9), &[], false, sp)?;
    for k in [
        NodeKind::Gamma { branches: oob },
        NodeKind::ElseHandle {
            body: r_two,
            arms: oob,
            default_arm: None,
        },
    ] {
        let (_, rb, _) = mb.begin_function(SymId(9), &[], false, sp)?;
        let _ = mb.emit_node(rb, k, &[], &[], sp)?;
    }
    Ok((f_two, f_inelig, r_bad_n))
}

#[test]
fn leaf_inline_clones_gamma_params_and_covers_rejection_guards() -> TestRes {
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let leaf = build_gamma_else_leaf(&mut mb)?;
    let (f_two, f_inelig, r_bad_n) = populate_leaf_rejection_callees(&mut mb)?;
    let (caller, cb, cps) = mb.begin_function(SymId(4), &pspecs(&[0]), false, sp)?;
    let pb = NodeKind::ParBool {
        op: ParBoolOp::And,
        full_scan: false,
        branches: IdSpan::EMPTY,
    };
    let _ = mb.emit_node(cb, pb, &[], &[], sp)?;
    let _ = mb.emit_apply(cb, ApplyTarget::Indirect, &cps, &[ef(0)], sp)?;
    for tgt in [caller, f_inelig, f_two] {
        let _ = mb.emit_apply(cb, ApplyTarget::Direct(tgt), &cps, &[ef(0)], sp)?;
    }
    let _ = mb.emit_apply(cb, ApplyTarget::Direct(leaf), &cps, &[], sp)?;
    let (_, inl) = mb.emit_apply(cb, ApplyTarget::Direct(leaf), &cps, &[ef(0)], sp)?;
    mb.set_region_results(cb, &inl)?;
    let mut z = mb.finish();
    if let Some(r) = z.regions.get_mut(r_bad_n) {
        r.nodes.push(NodeId(999));
    }

    let mut z_kp = z.clone();
    z_kp.keypaths.push(ValueKeyPath::root(
        cps[0],
        KeyPath::default(),
        OriginDescriptor::default(),
    ));
    assert_eq!(inline_small_leaf_calls(&mut z_kp), 0);
    let mut z_rm = z.clone();
    z_rm.remaps.push(NodeRemapInfo {
        node: NodeId(0),
        op: ZirRemapOp::Group,
        cert: None,
        lineage: LineageTransform::Widen,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    assert_eq!(inline_small_leaf_calls(&mut z_rm), 0);
    assert!(has_eligible_leaf_calls(&z));
    assert_eq!(inline_small_leaf_calls(&mut z), 1);
    Ok(())
}

#[test]
fn leaf_inline_covers_module_cap_and_subst_guards() -> TestRes {
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (leaf, lb, _) = mb.begin_function(SymId(1), &[], false, sp)?;
    let (_, lv) = mb.emit_const(lb, ConstVal::Int(7.into()), ef(0), sp)?;
    mb.set_region_results(lb, &[lv])?;
    for k in 0..5u32 {
        let (_, cb, _) = mb.begin_function(SymId(10 + k), &[], false, sp)?;
        let mut last = lv;
        for _ in 0..120 {
            last = mb
                .emit_apply(cb, ApplyTarget::Direct(leaf), &[], &[ef(0)], sp)?
                .1[0];
        }
        mb.set_region_results(cb, &[last])?;
    }
    let mut z = mb.finish();
    assert_eq!(inline_small_leaf_calls(&mut z), 512);

    let mut sb = ModuleBuilder::new();
    let (id_fn, ib, ips) = sb.begin_function(SymId(1), &pspecs(&[0]), false, sp)?;
    sb.set_region_results(ib, &ips)?;
    let (_, cb2, chain) = sb.begin_function(SymId(2), &pspecs(&[0; 68]), false, sp)?;
    let self_v = chain[67];
    let mut nids = Vec::new();
    for (inp, out) in (0..66)
        .map(|k| (chain[k + 1], chain[k]))
        .chain([(self_v, self_v)])
    {
        let (nid, _) = sb.emit_apply(cb2, ApplyTarget::Direct(id_fn), &[inp], &[ef(0)], sp)?;
        nids.push((nid, out));
    }
    sb.set_region_results(cb2, &[chain[0], self_v])?;
    let mut zs = sb.finish();
    for (nid, out) in nids {
        if let Some(s) = zs.nodes.get(nid).map(|n| n.outputs.start) {
            zs.value_pool[s as usize] = out;
        }
    }
    assert_eq!(inline_small_leaf_calls(&mut zs), 67);
    Ok(())
}

#[test]
fn flat_licm_union_arms_else_handle_and_nested_theta_jit() -> TestRes {
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (_, _, cols) = mb.begin_function(SymId(1), &pspecs(&[3; 7]), false, sp)?;
    let (tb, tps) = mb.create_region(RegionKind::ThetaBody, &pspecs(&[0]))?;
    let idx = tps[0];
    for &c in &cols[..6] {
        let _ = mb.emit_prim(tb, PrimOp::ArrayGet, &[c, idx], ef(3), sp)?;
    }
    let _ = mb.emit_prim(tb, PrimOp::ArrayGet, &[cols[0], idx], ef(3), sp)?;
    let (_, loc) = mb.emit_prim(tb, PrimOp::ArrayMake, &[], ef(4), sp)?;
    let _ = mb.emit_prim(tb, PrimOp::ArrayGet, &[loc, idx], ef(0), sp)?;
    let (eb_ok, _) = mb.create_region(RegionKind::ElseBody, &[])?;
    let _ = mb.emit_prim(eb_ok, PrimOp::ArrayGet, &[cols[6], idx], ef(3), sp)?;
    let (eb_con, _) = mb.create_region(RegionKind::ElseBody, &[])?;
    let _ = mb.emit_const(eb_con, ConstVal::Int(0.into()), ef(0), sp)?;
    let (eb_emp, _) = mb.create_region(RegionKind::ElseBody, &[])?;
    for eb in [eb_ok, eb_con, eb_emp] {
        let _ = mb.emit_else_handle(tb, eb, &[], None, &[], &[ef(3)], sp)?;
    }
    let _ = mb.emit_gamma(tb, idx, &[], &[RegionId(999)], &[], sp)?;
    let mut z = mb.finish();
    let tys = [
        ZirType::Array(Box::new(ZirType::F64)),
        ZirType::Union(vec![
            ZirType::Atom(None),
            ZirType::Int,
            ZirType::Array(Box::new(ZirType::Int)),
        ]),
        ZirType::Union(vec![ZirType::Int, ZirType::F64]),
        ZirType::Union(vec![ZirType::Atom(None), ZirType::Bool]),
        ZirType::Union(vec![ZirType::Atom(None)]),
        ZirType::Bool,
        ZirType::Array(Box::new(ZirType::Int)),
    ];
    for (c, ty) in cols.iter().copied().zip(tys) {
        z.edge_facts[c.0 as usize].ty = ty;
    }
    let opt = analyze_module_opts(&z, &ModuleRcPlan::default(), true);
    let want = vec![
        (cols[0], ObjTag::FlatF64),
        (cols[1], ObjTag::FlatI64),
        (cols[6], ObjTag::FlatI64),
    ];
    assert_eq!(collect_theta_invariant_flat_gets(&z, &opt, tb), want);
    run_nested_flat_licm_jit()
}

fn run_nested_flat_licm_jit() -> TestRes {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let mut mb = ModuleBuilder::new();
    let fn_sym = it.intern("nested_flat_licm");
    let (fid, r, ps) = mb.begin_function(fn_sym, &pspecs(&[4, 5, 3, 3]), true, sp)?;
    mb.set_entry(fid);
    let (_, z0) = mb.emit_const(r, ConstVal::Int(0.into()), ef(0), sp)?;
    let (_, f0) = mb.emit_const(r, ConstVal::F64(CanonF64::new(0.0)), ef(1), sp)?;
    let (_, stop) = mb.emit_const(r, ConstVal::Bool(false), ef(2), sp)?;
    let (otb, otps) = mb.create_region(RegionKind::ThetaBody, &pspecs(&[0]))?;
    let (_, g_unb) = mb.emit_prim(otb, PrimOp::ArrayGet, &[ps[0], otps[0]], ef(0), sp)?;
    let (_, g_box) = mb.emit_prim(otb, PrimOp::ArrayGet, &[ps[0], ps[3]], ef(0), sp)?;
    let _ = mb.emit_prim(otb, PrimOp::ArrayGet, &[ps[2], otps[0]], ef(0), sp)?;
    let (eb, _) = mb.create_region(RegionKind::ElseBody, &[])?;
    let (_, eg) = mb.emit_prim(eb, PrimOp::ArrayGet, &[ps[1], otps[0]], ef(1), sp)?;
    mb.set_region_results(eb, &[eg])?;
    let (ed, _) = mb.create_region(RegionKind::ElseHandler, &pspecs(&[7]))?;
    mb.set_region_results(ed, &[f0])?;
    let _ = mb.emit_else_handle(otb, eb, &[], Some(ed), &[], &[ef(1)], sp)?;

    let (itb, itps) = mb.create_region(RegionKind::ThetaBody, &pspecs(&[0]))?;
    let (_, ig1) = mb.emit_prim(itb, PrimOp::ArrayGet, &[ps[0], itps[0]], ef(0), sp)?;
    let _ = mb.emit_prim(itb, PrimOp::ArrayGet, &[ps[2], itps[0]], ef(1), sp)?;
    let (_, istd) = mb.emit_const(itb, ConstVal::Bool(false), ef(2), sp)?;
    mb.set_region_results(itb, &[istd, ig1])?;
    let (_, io) = mb.emit_theta(otb, itb, &[z0], &[ef(0)], sp)?;
    let (_, s1) = mb.emit_prim(otb, PrimOp::Add, &[g_unb, g_box], ef(0), sp)?;
    let (_, s2) = mb.emit_prim(otb, PrimOp::Add, &[s1, io[0]], ef(0), sp)?;
    mb.set_region_results(otb, &[stop, s2])?;
    let (_, tout) = mb.emit_theta(r, otb, &[z0], &[ef(0)], sp)?;
    mb.set_region_results(r, &[tout[0]])?;

    let jit = compile_jit(&mb.finish(), OptLevel::Speed, true)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let [v10, v20, idx0] = [10, 20, 0].map(OwnedWord::int);
    let vf = OwnedWord::f64(3.5);
    let ai = ctx.heap.alloc_array_owned(&[&v10, &v20])?;
    let af = ctx.heap.alloc_array_owned(&[&vf])?;
    let res = jit.call_by_name_owned(fn_sym, &mut ctx, &[&ai, &af, &ai, &idx0])?;
    assert_eq!(res.as_int(), Some(30));
    for w in [res, ai, af] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

fn build_o15b_push_variants_module(
    it: &mut Interner,
) -> Result<(ZirModule, SymId), zed_zir::ZirError> {
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let fn_sym = it.intern("push_variants");
    let (fid, r, ps) = mb.begin_function(fn_sym, &pspecs(&[2, 0, 0, 3, 3]), true, sp)?;
    mb.set_entry(fid);
    let (_, c0) = mb.emit_const(r, ConstVal::Int(0.into()), ef(0), sp)?;
    let (_, cf) = mb.emit_const(r, ConstVal::F64(CanonF64::new(1.5)), ef(1), sp)?;
    let (_, ct) = mb.emit_const(r, ConstVal::Bool(true), ef(2), sp)?;
    let (_, s_f64) = mb.emit_prim(r, PrimOp::ArrayMake, &[cf], ef(5), sp)?;
    let (_, s_bool) = mb.emit_prim(r, PrimOp::ArrayMake, &[ct], ef(6), sp)?;

    let (br_t, bps) = mb.create_region(RegionKind::GammaBranch, &pspecs(&[5, 6]))?;
    let (_, s_bi) = mb.emit_prim(br_t, PrimOp::ArrayMake, &[c0], ef(4), sp)?;
    let (_, s_bf) = mb.emit_prim(br_t, PrimOp::ArrayMake, &[cf], ef(5), sp)?;
    let (_, s_big) = mb.emit_prim(br_t, PrimOp::ArrayMake, &[c0, c0, c0, c0, c0], ef(4), sp)?;
    let (_, s_mul) = mb.emit_prim(br_t, PrimOp::ArrayMake, &[c0], ef(4), sp)?;
    let (_, s_swp) = mb.emit_prim(br_t, PrimOp::ArrayMake, &[c0], ef(4), sp)?;
    let (_, s_emp) = mb.emit_prim(br_t, PrimOp::ArrayMake, &[], ef(4), sp)?;
    let (_, s_nop) = mb.emit_prim(br_t, PrimOp::ArrayMake, &[c0], ef(4), sp)?;
    let (_, s_wrp) = mb.emit_prim(br_t, PrimOp::ArrayMake, &[c0], ef(4), sp)?;

    let kinds = [0, 0, 5, 6, 4, 5, 4, 4, 4, 4, 3, 4, 4];
    let (tb, tps) = mb.create_region(RegionKind::ThetaBody, &pspecs(&kinds))?;
    let (_, one) = mb.emit_const(tb, ConstVal::Int(1.into()), ef(0), sp)?;
    let (_, niv) = mb.emit_prim(tb, PrimOp::Add, &[one, tps[0]], ef(0), sp)?;
    let (_, cond) = mb.emit_prim(tb, PrimOp::Le, &[niv, tps[1]], ef(2), sp)?;
    let mut res = vec![cond, niv, tps[1]];
    for (idx, elem, k) in [
        (2, cf, 5),
        (3, ct, 6),
        (4, ps[3], 4),
        (5, ps[4], 5),
        (6, c0, 4),
    ] {
        res.push(
            mb.emit_prim(tb, PrimOp::ArrayPush, &[tps[idx], elem], ef(k), sp)?
                .1,
        );
    }
    let _ = mb.emit_prim(tb, PrimOp::ArrayLen, &[tps[7]], ef(0), sp)?;
    res.push(
        mb.emit_prim(tb, PrimOp::ArrayPush, &[tps[7], c0], ef(4), sp)?
            .1,
    );
    res.push(
        mb.emit_prim(tb, PrimOp::ArrayPush, &[tps[7], c0], ef(4), sp)?
            .1,
    );
    res.push(
        mb.emit_prim(tb, PrimOp::ArrayPush, &[tps[9], c0], ef(4), sp)?
            .1,
    );
    res.push(tps[10]);
    res.push(tps[11]);
    res.push(
        mb.emit_prim(tb, PrimOp::ArrayPush, &[s_emp, c0], ef(4), sp)?
            .1,
    );
    mb.set_region_results(tb, &res)?;
    let init = [
        ps[1], ps[2], bps[0], bps[1], s_bi, s_bf, s_big, s_mul, s_swp, s_emp, ps[3], s_nop, s_wrp,
    ];
    let (_, tout) = mb.emit_theta(br_t, tb, &init, &kinds.map(ef), sp)?;
    let (_, lf) = mb.emit_prim(br_t, PrimOp::ArrayLen, &[tout[2]], ef(0), sp)?;
    mb.set_region_results(br_t, &[lf])?;

    let (br_f, fbps) = mb.create_region(RegionKind::GammaBranch, &pspecs(&[5, 6]))?;
    let (_, l0) = mb.emit_prim(br_f, PrimOp::ArrayLen, &[fbps[0]], ef(0), sp)?;
    mb.set_region_results(br_f, &[l0])?;
    let (_, gout) = mb.emit_gamma(r, ps[0], &[s_f64, s_bool], &[br_f, br_t], &[ef(0)], sp)?;
    mb.set_region_results(r, &[gout[0]])?;
    Ok((mb.finish(), fn_sym))
}

#[test]
fn o15b_push_covers_f64_inclusive_gamma_seed_and_rejection_guards() -> TestRes {
    let mut it = Interner::new();
    let (zir, fn_sym) = build_o15b_push_variants_module(&mut it)?;
    for (opt_level, proof) in [(OptLevel::Speed, true), (OptLevel::Fast, false)] {
        let jit = compile_jit(&zir, opt_level, proof)?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let (bi, bf) = (OwnedWord::int(9), OwnedWord::f64(2.5));
        for (sel, iv0, bnd, expect_len) in [(true, 0, 2, 4), (true, 2, 2, 2), (false, 5, 2, 1)] {
            let (bs, i0, ib) = (
                OwnedWord::bool(sel),
                OwnedWord::int(iv0),
                OwnedWord::int(bnd),
            );
            let out = jit.call_by_name_owned(fn_sym, &mut ctx, &[&bs, &i0, &ib, &bi, &bf])?;
            assert_eq!(out.as_int(), Some(expect_len));
            ctx.heap.release(out)?;
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    compile_push_induction_rejections()
}

fn compile_push_induction_rejections() -> TestRes {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (fid, r, ps) = mb.begin_function(it.intern("push_rejects"), &pspecs(&[3, 3]), true, sp)?;
    mb.set_entry(fid);
    let (_, c0) = mb.emit_const(r, ConstVal::Int(0.into()), ef(8), sp)?;
    let (_, c1) = mb.emit_const(r, ConstVal::Int(1.into()), ef(8), sp)?;
    let (_, c2) = mb.emit_const(r, ConstVal::Int(2.into()), ef(8), sp)?;
    for (k, step, bnd, iv0) in [(3, c1, c2, ps[0]), (0, c1, ps[1], c0), (0, c2, c2, c0)] {
        let (tb, t) = mb.create_region(RegionKind::ThetaBody, &pspecs(&[k]))?;
        let (_, nxt) = mb.emit_prim(tb, PrimOp::Add, &[t[0], step], ef(k), sp)?;
        let (_, cd) = mb.emit_prim(tb, PrimOp::Lt, &[nxt, bnd], ef(2), sp)?;
        mb.set_region_results(tb, &[cd, nxt])?;
        let _ = mb.emit_theta(r, tb, &[iv0], &[ef(k)], sp)?;
    }
    let (tb2, t2) = mb.create_region(RegionKind::ThetaBody, &pspecs(&[8, 3]))?;
    let (_, n2) = mb.emit_prim(tb2, PrimOp::Add, &[t2[0], c1], ef(8), sp)?;
    let (_, cd2) = mb.emit_prim(tb2, PrimOp::Lt, &[n2, t2[1]], ef(2), sp)?;
    mb.set_region_results(tb2, &[cd2, n2, t2[1]])?;
    let _ = mb.emit_theta(r, tb2, &[c0, ps[1]], &[ef(8), ef(3)], sp)?;
    let (tb3, t3) = mb.create_region(RegionKind::ThetaBody, &pspecs(&[0]))?;
    let (_, n3) = mb.emit_prim(tb3, PrimOp::Sub, &[t3[0], c1], ef(0), sp)?;
    let (_, cd3) = mb.emit_prim(tb3, PrimOp::Gt, &[n3, c0], ef(2), sp)?;
    mb.set_region_results(tb3, &[cd3, n3])?;
    let _ = mb.emit_theta(r, tb3, &[c2], &[ef(0)], sp)?;
    let (tb4, t4) = mb.create_region(RegionKind::ThetaBody, &pspecs(&[0, 2]))?;
    let (_, n4) = mb.emit_prim(tb4, PrimOp::Add, &[t4[0], c1], ef(0), sp)?;
    mb.set_region_results(tb4, &[t4[1], n4, t4[1]])?;
    let (_, f_b) = mb.emit_const(r, ConstVal::Bool(false), ef(2), sp)?;
    let _ = mb.emit_theta(r, tb4, &[c0, f_b], &[ef(0), ef(2)], sp)?;
    let (tb5, t5) = mb.create_region(RegionKind::ThetaBody, &pspecs(&[0, 4, 4]))?;
    let (_, n5) = mb.emit_prim(tb5, PrimOp::Add, &[t5[0], c1], ef(0), sp)?;
    let (_, cd5) = mb.emit_prim(tb5, PrimOp::Lt, &[n5, c2], ef(2), sp)?;
    let (_, len5) = mb.emit_prim(tb5, PrimOp::ArrayLen, &[t5[2]], ef(0), sp)?;
    let (_, p5) = mb.emit_prim(tb5, PrimOp::ArrayMake, &[len5], ef(4), sp)?;
    mb.set_region_results(tb5, &[cd5, n5, t5[1], p5])?;
    let (_, seed5) = mb.emit_prim(r, PrimOp::ArrayMake, &[c0], ef(4), sp)?;
    let _ = mb.emit_theta(r, tb5, &[c0, ps[0], seed5], &[ef(0), ef(4), ef(4)], sp)?;
    let (tb6, t6) = mb.create_region(RegionKind::ThetaBody, &pspecs(&[0, 0]))?;
    let (_, cd6) = mb.emit_prim(tb6, PrimOp::Lt, &[t6[0], c2], ef(2), sp)?;
    let (_, n6b) = mb.emit_prim(tb6, PrimOp::Add, &[t6[1], t6[0]], ef(0), sp)?;
    mb.set_region_results(tb6, &[cd6, t6[0], n6b])?;
    let _ = mb.emit_theta(r, tb6, &[c0, c1], &[ef(0), ef(0)], sp)?;
    let (tb7, t7) = mb.create_region(RegionKind::ThetaBody, &pspecs(&[0, 0]))?;
    let (_, n7) = mb.emit_prim(tb7, PrimOp::Add, &[t7[0], t7[1]], ef(0), sp)?;
    let (_, cd7) = mb.emit_prim(tb7, PrimOp::Lt, &[n7, c2], ef(2), sp)?;
    mb.set_region_results(tb7, &[cd7, n7, t7[1]])?;
    let _ = mb.emit_theta(r, tb7, &[c0, c1], &[ef(0), ef(0)], sp)?;
    let (tb8, t8) = mb.create_region(RegionKind::ThetaBody, &pspecs(&[8, 8]))?;
    let (_, n8) = mb.emit_prim(tb8, PrimOp::Add, &[t8[0], c1], ef(8), sp)?;
    let (_, b8) = mb.emit_prim(tb8, PrimOp::Add, &[t8[1], c1], ef(8), sp)?;
    let (_, cd8) = mb.emit_prim(tb8, PrimOp::Lt, &[n8, t8[1]], ef(2), sp)?;
    mb.set_region_results(tb8, &[cd8, n8, b8])?;
    let _ = mb.emit_theta(r, tb8, &[c0, c2], &[ef(8), ef(8)], sp)?;
    let (tb9, t9) = mb.create_region(RegionKind::ThetaBody, &pspecs(&[8, 8]))?;
    let (_, n9) = mb.emit_prim(tb9, PrimOp::Add, &[t9[0], c1], ef(8), sp)?;
    let (_, cd9) = mb.emit_prim(tb9, PrimOp::Lt, &[n9, t9[1]], ef(2), sp)?;
    mb.set_region_results(tb9, &[cd9, n9, t9[1]])?;
    let _ = mb.emit_theta(r, tb9, &[c0, c2], &[ef(8), ef(8)], sp)?;
    let (tb10, t10) = mb.create_region(RegionKind::ThetaBody, &pspecs(&[8]))?;
    let (_, n10) = mb.emit_prim(tb10, PrimOp::Add, &[t10[0], c1], ef(8), sp)?;
    let (_, b10) = mb.emit_prim(tb10, PrimOp::Add, &[t10[0], c2], ef(8), sp)?;
    let (_, cd10) = mb.emit_prim(tb10, PrimOp::Lt, &[n10, b10], ef(2), sp)?;
    mb.set_region_results(tb10, &[cd10, n10])?;
    let _ = mb.emit_theta(r, tb10, &[c0], &[ef(8)], sp)?;
    mb.set_region_results(r, &[c0])?;
    let _ = compile_jit(&mb.finish(), OptLevel::Speed, true)?;
    Ok(())
}

#[test]
fn o15b_seeded_heap_element_push_retains_without_uaf_or_leak() -> TestRes {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let fn_sym = it.intern("heap_seed_push");
    let mut mb = ModuleBuilder::new();
    let (fid, r, ps) = mb.begin_function(fn_sym, &pspecs(&[0]), true, sp)?;
    mb.set_entry(fid);
    let (_, c0) = mb.emit_const(r, ConstVal::Int(0.into()), ef(0), sp)?;
    let (_, c1) = mb.emit_const(r, ConstVal::Int(1.into()), ef(0), sp)?;
    let (_, tup) = mb.emit_prim(r, PrimOp::TupleMake, &[c0, c1], ef(3), sp)?;
    let (_, seed) = mb.emit_prim(r, PrimOp::ArrayMake, &[tup], ef(3), sp)?;
    let (tb, tps) = mb.create_region(RegionKind::ThetaBody, &pspecs(&[0, 3]))?;
    let (_, niv) = mb.emit_prim(tb, PrimOp::Add, &[tps[0], c1], ef(0), sp)?;
    let (_, cond) = mb.emit_prim(tb, PrimOp::Lt, &[niv, ps[0]], ef(2), sp)?;
    let (_, pushed) = mb.emit_prim(tb, PrimOp::ArrayPush, &[tps[1], tup], ef(3), sp)?;
    mb.set_region_results(tb, &[cond, niv, pushed])?;
    let (_, tout) = mb.emit_theta(r, tb, &[c0, seed], &[ef(0), ef(3)], sp)?;
    let (_, len) = mb.emit_prim(r, PrimOp::ArrayLen, &[tout[1]], ef(0), sp)?;
    mb.set_region_results(r, &[len])?;
    let zir = mb.finish();
    for (opt_level, proof) in [(OptLevel::Speed, true), (OptLevel::Fast, false)] {
        let jit = compile_jit(&zir, opt_level, proof)?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let n = OwnedWord::int(8);
        let out = jit.call_by_name_owned(fn_sym, &mut ctx, &[&n])?;
        assert_eq!(out.as_int(), Some(9));
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}
