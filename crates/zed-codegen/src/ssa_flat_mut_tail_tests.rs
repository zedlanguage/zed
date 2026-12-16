//! Unit tests for self-tail mutable flat-vector LICM, symbolic BCE, and guard helpers.

use std::error::Error;

use cranelift_codegen::ir::{Function, InstBuilder, Signature, UserFuncName, types};
use cranelift_codegen::isa::CallConv;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::ObjTag;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IntInterval, ModuleBuilder,
    NodeId, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirType, plan_module_rc,
};

use super::super::ssa_flat_mut_tail_cond::{
    alias_reg_params, collect_lt_bound_from_cond, cond_proves_nonzero, find_invariant_i64_params,
};
use super::{
    HoistedMutFlatTable, emit_preheader_mut_flat_guard, hoist_self_tail_mut_flat_headers,
    known_flat_elem_tag, region_has_self_tail,
};
use crate::abi_map::SsaVal;
use crate::proof_opts::analyze_module_opts;
use crate::ssa_lower::FuncValMap;
use crate::tail_call::{FuncTailPlan, analyze_func_tail_calls};

type TestRes = Result<(), Box<dyn Error>>;
type BuildRes<T> = Result<T, Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn ps(f: &EdgeFact) -> ParamSpec {
    ParamSpec::new(f.clone())
}
fn int_f() -> EdgeFact {
    let iv = IntInterval::closed(Int::from(0), Int::from(1_000_000));
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}
fn f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn arr_i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn arr_f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}
fn konst(b: &mut ModuleBuilder, r: RegionId, v: i64) -> BuildRes<ValueId> {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(v)), int_f(), sp())?
        .1)
}
fn make_func() -> Function {
    Function::with_name_signature(UserFuncName::user(0, 0), Signature::new(CallConv::SystemV))
}
fn make_builder<'a>(
    func: &'a mut Function,
    fbc: &'a mut FunctionBuilderContext,
) -> FunctionBuilder<'a> {
    let mut b = FunctionBuilder::new(func, fbc);
    let blk = b.create_block();
    b.switch_to_block(blk);
    b.seal_block(blk);
    b
}

#[test]
fn known_flat_elem_tag_handles_arrays_unions_and_other() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let u_f64 = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Int,
        ZirType::Array(Box::new(ZirType::F64)),
    ]));
    let a_str = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Str)));
    let (_, r, p) = b.begin_function(
        it.intern("tags"),
        &[
            ps(&arr_i64_f()),
            ps(&arr_f64_f()),
            ps(&a_str),
            ps(&u_f64),
            ps(&int_f()),
        ],
        true,
        sp(),
    )?;
    b.set_region_results(r, &[p[4]])?;
    let zir = b.finish();
    assert_eq!(known_flat_elem_tag(&zir, p[0]), Some(ObjTag::FlatI64));
    assert_eq!(known_flat_elem_tag(&zir, p[1]), Some(ObjTag::FlatF64));
    assert_eq!(known_flat_elem_tag(&zir, p[2]), None);
    assert_eq!(known_flat_elem_tag(&zir, p[3]), Some(ObjTag::FlatF64));
    assert_eq!(known_flat_elem_tag(&zir, p[4]), None);
    Ok(())
}

#[test]
fn preheader_guard_emits_for_known_and_unknown_tags() {
    let mut func = make_func();
    let mut fbc = FunctionBuilderContext::new();
    let mut b = make_builder(&mut func, &mut fbc);
    let ct = b.ins().iconst(types::I64, 0);
    let cp = b.ins().iconst(types::I64, 16);
    let h_i = emit_preheader_mut_flat_guard(&mut b, ct, cp, Some(ObjTag::FlatI64));
    let h_f = emit_preheader_mut_flat_guard(&mut b, ct, cp, Some(ObjTag::FlatF64));
    let h_u = emit_preheader_mut_flat_guard(&mut b, ct, cp, None);
    assert_eq!(h_i.known_tag, Some(ObjTag::FlatI64));
    assert_eq!(h_f.known_tag, Some(ObjTag::FlatF64));
    assert_eq!(h_u.known_tag, None);
    assert!(h_u.invariant_ok.is_none());
    b.ins().return_(&[]);
}

#[test]
fn region_has_self_tail_walks_gamma_else_and_theta() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (_, r, p) = b.begin_function(
        it.intern("tail_walk"),
        &[ps(&bool_f()), ps(&int_f())],
        true,
        sp(),
    )?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ps(&int_f())])?;
    let (tail_nid, tv) = b.emit_prim(tb, PrimOp::Add, &[tp[0], tp[0]], int_f(), sp())?;
    let (_, f_val) = b.emit_const(tb, ConstVal::Bool(false), bool_f(), sp())?;
    b.set_region_results(tb, &[f_val, tv])?;
    let (eb, ep) = b.create_region(RegionKind::ElseBody, &[ps(&int_f())])?;
    b.set_region_results(eb, &[ep[0]])?;
    let (eh, ehp) = b.create_region(RegionKind::ElseHandler, &[ps(&int_f()), ps(&int_f())])?;
    b.set_region_results(eh, &[ehp[1]])?;
    let (ed, edp) = b.create_region(RegionKind::ElseHandler, &[ps(&int_f()), ps(&int_f())])?;
    let (_, th_out) = b.emit_theta(ed, tb, &[edp[1]], &[int_f()], sp())?;
    b.set_region_results(ed, &th_out)?;
    let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &[ps(&int_f())])?;
    b.set_region_results(g0, &[gp0[0]])?;
    let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &[ps(&int_f())])?;
    let (_, eh_out) = b.emit_else_handle(
        g1,
        eb,
        &[ElseArm {
            atom: it.intern("err"),
            handler: eh,
        }],
        Some(ed),
        &[gp1[0]],
        &[int_f()],
        sp(),
    )?;
    b.set_region_results(g1, &eh_out)?;
    let (_, g_out) = b.emit_gamma(r, p[0], &[p[1]], &[g0, g1], &[int_f()], sp())?;
    b.set_region_results(r, &g_out)?;
    let zir = b.finish();
    let tails: FastHashSet<NodeId> = [tail_nid].into_iter().collect();
    assert!(region_has_self_tail(&zir, r, &tails));
    assert!(!region_has_self_tail(&zir, g0, &tails));
    Ok(())
}

#[test]
fn cond_helpers_cover_all_comparisons_and_short_circuit_gamma() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (_, r, p) = b.begin_function(
        it.intern("conds"),
        &[ps(&int_f()), ps(&int_f()), ps(&int_f())],
        true,
        sp(),
    )?;
    let (x, hi, bound) = (p[0], p[1], p[2]);
    let zero = konst(&mut b, r, 0)?;
    let one = konst(&mut b, r, 1)?;
    let (_, c_lt) = b.emit_prim(r, PrimOp::Lt, &[x, bound], bool_f(), sp())?;
    let (_, c_le) = b.emit_prim(r, PrimOp::Le, &[x, hi], bool_f(), sp())?;
    let (_, c_gt) = b.emit_prim(r, PrimOp::Gt, &[bound, x], bool_f(), sp())?;
    let (_, c_ge) = b.emit_prim(r, PrimOp::Ge, &[x, bound], bool_f(), sp())?;
    let (_, c_and) = b.emit_prim(r, PrimOp::And, &[c_lt, c_le], bool_f(), sp())?;
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cf) = b.emit_const(g0, ConstVal::Bool(false), bool_f(), sp())?;
    b.set_region_results(g0, &[cf])?;
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ct) = b.emit_const(g1, ConstVal::Bool(true), bool_f(), sp())?;
    b.set_region_results(g1, &[ct])?;
    let (_, g_and) = b.emit_gamma(r, c_and, &[], &[g0, g1], &[bool_f()], sp())?;
    let (_, c_eq0) = b.emit_prim(r, PrimOp::Eq, &[zero, x], bool_f(), sp())?;
    let (_, c_ne0) = b.emit_prim(r, PrimOp::Ne, &[x, zero], bool_f(), sp())?;
    let (_, c_ne0_rev) = b.emit_prim(r, PrimOp::Ne, &[zero, x], bool_f(), sp())?;
    let (_, c_gt0) = b.emit_prim(r, PrimOp::Gt, &[x, zero], bool_f(), sp())?;
    let (_, c_ge1) = b.emit_prim(r, PrimOp::Ge, &[x, one], bool_f(), sp())?;
    let (_, c_le0) = b.emit_prim(r, PrimOp::Le, &[x, zero], bool_f(), sp())?;
    b.set_region_results(r, &[x])?;
    let zir = b.finish();

    let aliases = FastHashMap::default();
    let nn: FastHashSet<ValueId> = [x, hi].into_iter().collect();
    let ib: FastHashSet<ValueId> = [hi].into_iter().collect();
    for (sel, wt, expect) in [
        (c_lt, true, true),
        (c_lt, false, false),
        (c_le, true, true),
        (c_le, false, false),
        (c_gt, true, true),
        (c_gt, false, false),
        (c_ge, false, true),
        (c_ge, true, false),
        (g_and[0], true, true),
        (x, true, false),
    ] {
        let mut out = Vec::new();
        collect_lt_bound_from_cond(&zir, &aliases, &nn, &ib, sel, wt, bound, &mut out, 0);
        assert_eq!(
            out.iter().any(|&(v, _)| v == x),
            expect,
            "sel={sel:?} wt={wt}"
        );
    }
    let mut cap_out = Vec::new();
    collect_lt_bound_from_cond(&zir, &aliases, &nn, &ib, c_lt, true, bound, &mut cap_out, 6);
    assert!(cap_out.is_empty());

    assert!(cond_proves_nonzero(&zir, &aliases, c_eq0, false, x));
    assert!(!cond_proves_nonzero(&zir, &aliases, c_eq0, true, x));
    assert!(cond_proves_nonzero(&zir, &aliases, c_ne0, true, x));
    assert!(cond_proves_nonzero(&zir, &aliases, c_ne0_rev, true, x));
    assert!(cond_proves_nonzero(&zir, &aliases, c_gt0, true, x));
    assert!(cond_proves_nonzero(&zir, &aliases, c_ge1, true, x));
    assert!(cond_proves_nonzero(&zir, &aliases, c_le0, false, x));
    assert!(!cond_proves_nonzero(&zir, &aliases, x, true, x));
    Ok(())
}

fn build_tail_loop_fixture(
    is_decr: bool,
    use_f64: bool,
) -> BuildRes<(ZirModule, FuncId, RegionId, Vec<ValueId>)> {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_f = if use_f64 { arr_f64_f() } else { arr_i64_f() };
    let val_f = if use_f64 { f64_f() } else { int_f() };
    let (fid, r, p) = b.begin_function(
        it.intern("sift"),
        &[ps(&arr_f), ps(&int_f()), ps(&int_f()), ps(&val_f)],
        true,
        sp(),
    )?;
    let (bound, val) = (p[2], p[3]);
    let zero = konst(&mut b, r, 0)?;
    let one = konst(&mut b, r, 1)?;
    let two = konst(&mut b, r, 2)?;
    let (_, lp_arr) = b.emit_load_param(r, 0, arr_f.clone(), sp())?;
    let (_, lp_idx) = b.emit_load_param(r, 1, int_f(), sp())?;
    let (_, c_cond) = if is_decr {
        b.emit_prim(r, PrimOp::Ne, &[lp_idx, zero], bool_f(), sp())?
    } else {
        let (_, sh) = b.emit_prim(r, PrimOp::Shl, &[lp_idx, one], int_f(), sp())?;
        let (_, mul) = b.emit_prim(r, PrimOp::Mul, &[lp_idx, two], int_f(), sp())?;
        let (_, ch) = b.emit_prim(r, PrimOp::Add, &[mul, one], int_f(), sp())?;
        let _ = sh;
        b.emit_prim(r, PrimOp::Lt, &[ch, bound], bool_f(), sp())?
    };
    let g_ps = [ps(&arr_f), ps(&int_f()), ps(&int_f()), ps(&val_f)];
    let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &g_ps)?;
    let (_, _) = b.emit_prim(g0, PrimOp::ArrayGet, &[gp0[0], zero], val_f.clone(), sp())?;
    b.set_region_results(g0, &[gp0[0]])?;

    let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &g_ps)?;
    let next_idx = if is_decr {
        let (_, sub1) = b.emit_prim(g1, PrimOp::Sub, &[gp1[1], one], int_f(), sp())?;
        let (_, _) = b.emit_prim(g1, PrimOp::Shr, &[sub1, one], int_f(), sp())?;
        b.emit_prim(g1, PrimOp::Div, &[sub1, two], int_f(), sp())?.1
    } else {
        let (_, mul) = b.emit_prim(g1, PrimOp::Mul, &[gp1[1], two], int_f(), sp())?;
        let (_, ch) = b.emit_prim(g1, PrimOp::Add, &[mul, one], int_f(), sp())?;
        let (_, lt) = b.emit_prim(g1, PrimOp::Lt, &[ch, gp1[2]], bool_f(), sp())?;
        let (ib0, ibp0) =
            b.create_region(RegionKind::GammaBranch, &[ps(&int_f()), ps(&int_f())])?;
        b.set_region_results(ib0, &[ibp0[0]])?;
        let (ib1, ibp1) =
            b.create_region(RegionKind::GammaBranch, &[ps(&int_f()), ps(&int_f())])?;
        b.set_region_results(ib1, &[ibp1[1]])?;
        b.emit_gamma(g1, lt, &[gp1[1], ch], &[ib0, ib1], &[int_f()], sp())?
            .1[0]
    };
    let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[ps(&int_f())])?;
    b.set_region_results(eb, &[ebp[0]])?;
    let (eh, ehp) = b.create_region(RegionKind::ElseHandler, &[ps(&int_f()), ps(&int_f())])?;
    b.set_region_results(eh, &[ehp[1]])?;
    let (ed, edp) = b.create_region(RegionKind::ElseHandler, &[ps(&int_f()), ps(&int_f())])?;
    b.set_region_results(ed, &[edp[1]])?;
    let (_, _) = b.emit_else_handle(
        g1,
        eb,
        &[ElseArm {
            atom: it.intern("oob"),
            handler: eh,
        }],
        Some(ed),
        &[next_idx],
        &[int_f()],
        sp(),
    )?;
    let (_, a_set) = b.emit_prim(
        g1,
        PrimOp::ArraySet,
        &[gp1[0], next_idx, gp1[3]],
        arr_f.clone(),
        sp(),
    )?;
    let (_, call_res) = b.emit_apply(
        g1,
        ApplyTarget::Direct(fid),
        &[a_set, next_idx, gp1[2], gp1[3]],
        std::slice::from_ref(&arr_f),
        sp(),
    )?;
    b.set_region_results(g1, &call_res)?;
    let (_, out) = b.emit_gamma(
        r,
        c_cond,
        &[lp_arr, lp_idx, bound, val],
        &[g0, g1],
        &[arr_f],
        sp(),
    )?;
    b.set_region_results(r, &out)?;
    Ok((b.finish(), fid, r, p))
}

#[test]
fn hoist_self_tail_and_bce_certifies_bound_and_decr_and_f64() -> TestRes {
    for (is_decr, use_f64) in [(false, false), (true, false), (false, true)] {
        let (zir, fid, r, p) = build_tail_loop_fixture(is_decr, use_f64)?;
        let rc = plan_module_rc(&zir)?;
        let opt = analyze_module_opts(&zir, &rc, true);
        let tail_plan = analyze_func_tail_calls(&zir, &rc, &opt, fid, r);
        assert!(tail_plan.has_self_tail());
        let mut func = make_func();
        let mut fbc = FunctionBuilderContext::new();
        let mut fb = make_builder(&mut func, &mut fbc);
        let mut val_map = FuncValMap::with_len(zir.values.len());
        let t0 = fb.ins().iconst(types::I64, 0);
        let p0 = fb.ins().iconst(types::I64, 32);
        let i0 = fb.ins().iconst(types::I64, 1);
        let b0 = fb.ins().iconst(types::I64, 8);
        val_map.insert(p[0], SsaVal::Word(t0, p0));
        val_map.insert(p[1], SsaVal::I64(i0));
        val_map.insert(p[2], SsaVal::I64(b0));
        let mut table = HoistedMutFlatTable::default();
        hoist_self_tail_mut_flat_headers(
            &mut fb, &zir, &rc, &opt, r, &p, &val_map, &tail_plan, &mut table,
        );
        let hdr = table.get(p[0]).expect("hoisted self-tail flat vec");
        assert!(hdr.invariant_ok.is_some(), "decr={is_decr} f64={use_f64}");
        let _jit = crate::JitModule::compile(
            &zir,
            &rc,
            crate::JitConfig {
                opt_level: crate::OptLevel::Speed,
                enable_proof_opts: true,
                ..Default::default()
            },
        )?;
        let self_tails: FastHashSet<NodeId> = tail_plan.self_tail_apply_ids().into_iter().collect();
        let inv = find_invariant_i64_params(&zir, &opt, &p, &self_tails, r);
        assert!(inv.contains(&p[2]));
        let mut al = FastHashMap::default();
        alias_reg_params(&zir, r, 0, &p, &mut al);
        fb.ins().return_(&[]);
    }
    Ok(())
}

#[test]
fn hoist_self_tail_early_exits_and_disqualifications() -> TestRes {
    let (zir, fid, r, p) = build_tail_loop_fixture(true, false)?;
    let rc = plan_module_rc(&zir)?;
    let opt_off = analyze_module_opts(&zir, &rc, false);
    let opt = analyze_module_opts(&zir, &rc, true);
    let mut func = make_func();
    let mut fbc = FunctionBuilderContext::new();
    let mut fb = make_builder(&mut func, &mut fbc);
    let val_map = FuncValMap::with_len(zir.values.len());
    let mut table = HoistedMutFlatTable::default();
    let empty_tp = FuncTailPlan::default();
    // 1. Disabled opt -> no-op.
    hoist_self_tail_mut_flat_headers(
        &mut fb, &zir, &rc, &opt_off, r, &p, &val_map, &empty_tp, &mut table,
    );
    assert!(table.get(p[0]).is_none());
    // 2. Enabled opt, no array params -> no-op.
    let tp = analyze_func_tail_calls(&zir, &rc, &opt, fid, r);
    hoist_self_tail_mut_flat_headers(
        &mut fb,
        &zir,
        &rc,
        &opt,
        r,
        &[p[1], p[2]],
        &val_map,
        &tp,
        &mut table,
    );
    assert!(table.get(p[0]).is_none());
    // 3. Enabled opt, missing val_map entry -> hoisted_roots empty.
    hoist_self_tail_mut_flat_headers(&mut fb, &zir, &rc, &opt, r, &p, &val_map, &tp, &mut table);
    assert!(table.get(p[0]).is_none());
    fb.ins().return_(&[]);
    Ok(())
}

#[test]
fn scan_tail_covers_slot_swap_exit_escape_and_result_intersection() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let af = arr_i64_f();
    let (fid, r, p) = b.begin_function(
        it.intern("swap_esc"),
        &[ps(&af), ps(&af), ps(&bool_f()), ps(&int_f())],
        true,
        sp(),
    )?;
    let zero = konst(&mut b, r, 0)?;
    // Exit-only branch: escapes p[0] via TupleMake, then reads & sets it.
    let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &[ps(&af), ps(&af), ps(&int_f())])?;
    let (_, _) = b.emit_prim(
        g0,
        PrimOp::TupleMake,
        &[gp0[0], gp0[2]],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, _) = b.emit_prim(g0, PrimOp::ArrayGet, &[gp0[0], zero], int_f(), sp())?;
    let (_, s0) = b.emit_prim(
        g0,
        PrimOp::ArraySet,
        &[gp0[0], zero, gp0[2]],
        af.clone(),
        sp(),
    )?;
    b.set_region_results(g0, &[s0])?;
    // Self-tail branch: swaps p[0] and p[1] in self-tail call (disqualifies both).
    let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &[ps(&af), ps(&af), ps(&int_f())])?;
    let (_, s1) = b.emit_prim(
        g1,
        PrimOp::ArraySet,
        &[gp1[0], zero, gp1[2]],
        af.clone(),
        sp(),
    )?;
    let (_, call_res) = b.emit_apply(
        g1,
        ApplyTarget::Direct(fid),
        &[gp1[1], s1, p[2], gp1[2]],
        std::slice::from_ref(&af),
        sp(),
    )?;
    b.set_region_results(g1, &call_res)?;
    let (_, out) = b.emit_gamma(r, p[2], &[p[0], p[1], p[3]], &[g0, g1], &[af], sp())?;
    b.set_region_results(r, &out)?;
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    let opt = analyze_module_opts(&zir, &rc, true);
    let tp = analyze_func_tail_calls(&zir, &rc, &opt, fid, r);
    assert!(tp.has_self_tail());
    let mut func = make_func();
    let mut fbc = FunctionBuilderContext::new();
    let mut fb = make_builder(&mut func, &mut fbc);
    let mut val_map = FuncValMap::with_len(zir.values.len());
    let t0 = fb.ins().iconst(types::I64, 0);
    let p0 = fb.ins().iconst(types::I64, 32);
    val_map.insert(p[0], SsaVal::Word(t0, p0));
    val_map.insert(p[1], SsaVal::Word(t0, p0));
    let mut table = HoistedMutFlatTable::default();
    hoist_self_tail_mut_flat_headers(&mut fb, &zir, &rc, &opt, r, &p, &val_map, &tp, &mut table);
    assert!(table.get(p[0]).is_none());
    assert!(table.get(p[1]).is_none());
    fb.ins().return_(&[]);
    Ok(())
}
