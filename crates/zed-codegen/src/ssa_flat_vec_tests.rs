#![forbid(unsafe_code)]

use crate::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::CanonF64;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ValueId, ZirModule,
    ZirType, plan_module_rc,
};

fn i_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn b_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn box_f() -> EdgeFact {
    EdgeFact::default()
}
fn ai_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn af_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}

fn compile_speed_jit(zir: &ZirModule, atoms: AtomTable) -> JitModule {
    let rc = plan_module_rc(zir).expect("rc");
    JitModule::compile(
        zir,
        &rc,
        JitConfig {
            atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )
    .expect("jit")
}

fn build_get_len_module(it: &mut Interner) -> ZirModule {
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (_, r, ps) = mb
        .begin_function(
            it.intern("run_get_len"),
            &[
                ParamSpec::new(af_f()),
                ParamSpec::new(box_f()),
                ParamSpec::new(b_f()),
            ],
            false,
            sp,
        )
        .expect("fn");
    let (_, c0) = mb
        .emit_const(r, ConstVal::Int(0.into()), i_f(), sp)
        .expect("c0");
    let (_, c0f) = mb
        .emit_const(r, ConstVal::F64(CanonF64::new(0.0)), f_f(), sp)
        .expect("c0f");
    let (_, gf_top) = mb
        .emit_prim(r, PrimOp::ArrayGet, &[ps[0], c0], f_f(), sp)
        .expect("gf");
    let _ = mb
        .emit_prim(r, PrimOp::ArrayGet, &[ps[0], c0], b_f(), sp)
        .expect("gb");
    let _ = mb
        .emit_prim(r, PrimOp::ArrayGet, &[ps[0], ps[2]], i_f(), sp)
        .expect("g_bad");
    let _ = mb
        .emit_prim(r, PrimOp::ArrayLen, &[ps[0]], f_f(), sp)
        .expect("len_f64");

    let (tb, tps) = mb
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(i_f()), ParamSpec::new(f_f())],
        )
        .expect("tb");
    let (_, e1) = mb
        .emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tps[0]], f_f(), sp)
        .expect("e1");
    let _ = mb
        .emit_prim(tb, PrimOp::ArrayGet, &[ps[0], ps[1]], box_f(), sp)
        .expect("e2");
    let (_, len_i) = mb
        .emit_prim(tb, PrimOp::ArrayLen, &[ps[0]], i_f(), sp)
        .expect("len_i");
    let (_, one) = mb
        .emit_const(tb, ConstVal::Int(1.into()), i_f(), sp)
        .expect("one");
    let (_, ni) = mb
        .emit_prim(tb, PrimOp::Add, &[tps[0], one], i_f(), sp)
        .expect("ni");
    let (_, nacc) = mb
        .emit_prim(tb, PrimOp::Add, &[tps[1], e1], f_f(), sp)
        .expect("nacc");
    let (_, cond) = mb
        .emit_prim(tb, PrimOp::Lt, &[ni, len_i], b_f(), sp)
        .expect("cond");
    mb.set_region_results(tb, &[cond, ni, nacc]).expect("tb");

    let (_, tout) = mb
        .emit_theta(r, tb, &[c0, c0f], &[i_f(), f_f()], sp)
        .expect("theta");
    let (_, total) = mb
        .emit_prim(r, PrimOp::Add, &[tout[1], gf_top], f_f(), sp)
        .expect("total");
    let (_, out_i) = mb
        .emit_prim(r, PrimOp::CastToInt, &[total], i_f(), sp)
        .expect("out_i");
    mb.set_region_results(r, &[out_i]).expect("res");
    mb.finish()
}

#[test]
fn flat_vec_get_and_len_cover_hoisted_f64_licm_and_slow_fallbacks() {
    let mut it = Interner::new();
    let zir = build_get_len_module(&mut it);
    let jit = compile_speed_jit(&zir, AtomTable::default());
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (f1, f2) = (OwnedWord::f64(1.5), OwnedWord::f64(2.5));
    let arr = ctx.heap.alloc_array_owned(&[&f1, &f2]).expect("alloc");
    let (idx0, flag) = (OwnedWord::int(0), OwnedWord::bool(false));
    let res = jit
        .call_by_name_owned(it.intern("run_get_len"), &mut ctx, &[&arr, &idx0, &flag])
        .expect("call");
    assert_eq!(res.as_int(), Some(5));
    ctx.heap.release(res).expect("rel_res");
    ctx.heap.release(arr).expect("rel_arr");
    assert_eq!(ctx.heap.live_objects(), 0);
}

fn emit_flat_f64_set_push(
    mb: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    sp: Span,
) -> (ValueId, ValueId) {
    let (_, f1) = mb
        .emit_const(r, ConstVal::F64(CanonF64::new(1.0)), f_f(), sp)
        .expect("f1");
    let (_, f2) = mb
        .emit_const(r, ConstVal::F64(CanonF64::new(4.0)), f_f(), sp)
        .expect("f2");
    let (_, f3) = mb
        .emit_const(r, ConstVal::F64(CanonF64::new(5.0)), f_f(), sp)
        .expect("f3");
    let (_, c0) = mb
        .emit_const(r, ConstVal::Int(0.into()), i_f(), sp)
        .expect("c0");
    let (_, c1) = mb
        .emit_const(r, ConstVal::Int(1.into()), i_f(), sp)
        .expect("c1");
    let (_, af0) = mb
        .emit_prim(r, PrimOp::ArrayMake, &[f1], af_f(), sp)
        .expect("af0");
    let (_, af1) = mb
        .emit_prim(r, PrimOp::ArrayPush, &[af0, f2], af_f(), sp)
        .expect("af1");
    let (_, af2) = mb
        .emit_prim(r, PrimOp::ArraySet, &[af1, c0, f3], af_f(), sp)
        .expect("af2");
    let (_, g0) = mb
        .emit_prim(r, PrimOp::ArrayGet, &[af2, c0], f_f(), sp)
        .expect("g0");
    let (_, g1) = mb
        .emit_prim(r, PrimOp::ArrayGet, &[af2, c1], f_f(), sp)
        .expect("g1");
    (g0, g1)
}

#[test]
fn flat_vec_set_and_push_cover_f64_non_flat_slow_and_restitute() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (_, r, _) = mb
        .begin_function(it.intern("main"), &[], true, sp)
        .expect("main");
    let (g0, g1) = emit_flat_f64_set_push(&mut mb, r, sp);
    let (_, c0) = mb
        .emit_const(r, ConstVal::Int(0.into()), i_f(), sp)
        .expect("c0");
    let (_, b_true) = mb
        .emit_const(r, ConstVal::Bool(true), b_f(), sp)
        .expect("b_true");
    let (_, ab0) = mb
        .emit_prim(r, PrimOp::ArrayMake, &[b_true], box_f(), sp)
        .expect("ab0");
    let (_, ab1) = mb
        .emit_prim(r, PrimOp::ArrayPush, &[ab0, b_true], box_f(), sp)
        .expect("ab1");
    let _ = mb
        .emit_prim(r, PrimOp::ArraySet, &[ab1, c0, b_true], box_f(), sp)
        .expect("ab2");

    let (_, sum) = mb
        .emit_prim(r, PrimOp::Add, &[g0, g1], f_f(), sp)
        .expect("sum");
    let (_, out) = mb
        .emit_prim(r, PrimOp::CastToInt, &[sum], i_f(), sp)
        .expect("out");
    mb.set_region_results(r, &[out]).expect("res");

    let zir = mb.finish();
    let jit = compile_speed_jit(&zir, AtomTable::from_interner(&mut it));
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let res = jit
        .call_by_name_owned(it.intern("main"), &mut ctx, &[])
        .expect("call");
    assert_eq!(res.as_int(), Some(9));
    ctx.heap.release(res).expect("release");
    assert_eq!(ctx.heap.live_objects(), 0);
}

fn emit_restituted_array_set(
    mb: &mut ModuleBuilder,
    it: &mut Interner,
    r: zed_zir::RegionId,
    idx: ValueId,
    c1: ValueId,
    sp: Span,
) -> ValueId {
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Int,
    ]));
    let (_, i_arr) = mb
        .emit_prim(r, PrimOp::ArrayMake, &[c1], ai_f(), sp)
        .expect("i_arr");
    let (_, tup) = mb
        .emit_prim(r, PrimOp::TupleMake, &[i_arr, c1], tup_f, sp)
        .expect("tup");
    let oob = it.intern("outOfBounds");
    let set_out_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Atom(Some(oob)),
    ]));
    let (eb, _) = mb.create_region(RegionKind::ElseBody, &[]).expect("eb");
    let (_, taken) = mb
        .emit_prim(eb, PrimOp::TupleGet(0), &[tup], ai_f(), sp)
        .expect("taken");
    let (_, set_res) = mb
        .emit_prim(eb, PrimOp::ArraySet, &[taken, idx, c1], set_out_f, sp)
        .expect("set");
    mb.set_region_results(eb, &[set_res]).expect("eb_res");
    let (eh, _) = mb
        .create_region(RegionKind::ElseHandler, &[ParamSpec::new(box_f())])
        .expect("eh");
    let (_, rest_arr) = mb
        .emit_prim(eh, PrimOp::TupleGet(0), &[tup], ai_f(), sp)
        .expect("rest");
    mb.set_region_results(eh, &[rest_arr]).expect("eh_res");
    let (_, handled) = mb
        .emit_else_handle(
            r,
            eb,
            &[ElseArm {
                atom: oob,
                handler: eh,
            }],
            None,
            &[],
            &[box_f()],
            sp,
        )
        .expect("eh_node");
    mb.emit_prim(r, PrimOp::ArrayLen, &[handled[0]], i_f(), sp)
        .expect("h_len")
        .1
}

#[test]
fn flat_vec_hoisted_header_without_flat_licm_and_restitute_slow_set() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let arr_bool_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bool)));
    let (_, r, ps) = mb
        .begin_function(
            it.intern("hoist_untyped"),
            &[
                ParamSpec::new(arr_bool_f),
                ParamSpec::new(box_f()),
                ParamSpec::new(i_f()),
            ],
            false,
            sp,
        )
        .expect("fn");
    let (_, c0) = mb
        .emit_const(r, ConstVal::Int(0.into()), i_f(), sp)
        .expect("c0");
    let (_, c1) = mb
        .emit_const(r, ConstVal::Int(1.into()), i_f(), sp)
        .expect("c1");
    let (tb, tps) = mb
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(i_f()), ParamSpec::new(box_f())],
        )
        .expect("tb");
    let (_, elem) = mb
        .emit_prim(tb, PrimOp::ArrayGet, &[ps[0], ps[1]], box_f(), sp)
        .expect("elem");
    let _ = mb
        .emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tps[0]], box_f(), sp)
        .expect("elem_i");
    let (_, one) = mb
        .emit_const(tb, ConstVal::Int(1.into()), i_f(), sp)
        .expect("one");
    let (_, ni) = mb
        .emit_prim(tb, PrimOp::Add, &[tps[0], one], i_f(), sp)
        .expect("ni");
    let (_, lim) = mb
        .emit_const(tb, ConstVal::Int(2.into()), i_f(), sp)
        .expect("lim");
    let (_, cond) = mb
        .emit_prim(tb, PrimOp::Lt, &[ni, lim], b_f(), sp)
        .expect("cond");
    mb.set_region_results(tb, &[cond, ni, elem])
        .expect("tb_res");
    let (_, tout) = mb
        .emit_theta(r, tb, &[c0, c0], &[i_f(), box_f()], sp)
        .expect("theta");
    let h_len = emit_restituted_array_set(&mut mb, &mut it, r, ps[2], c1, sp);
    let (_, sum) = mb
        .emit_prim(r, PrimOp::Add, &[tout[1], h_len], i_f(), sp)
        .expect("sum");
    mb.set_region_results(r, &[sum]).expect("res");

    let zir = mb.finish();
    let jit = compile_speed_jit(&zir, AtomTable::from_interner(&mut it));
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (v10, v20) = (OwnedWord::int(10), OwnedWord::int(20));
    let arr = ctx.heap.alloc_array_owned(&[&v10, &v20]).expect("alloc");
    let (idx1, oob_idx) = (OwnedWord::int(1), OwnedWord::int(9));
    let res = jit
        .call_by_name_owned(
            it.intern("hoist_untyped"),
            &mut ctx,
            &[&arr, &idx1, &oob_idx],
        )
        .expect("call");
    assert_eq!(res.as_int(), Some(21));
    ctx.heap.release(res).expect("rel_res");
    ctx.heap.release(arr).expect("rel_arr");
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn large_module_non_loop_and_theta_loop_fast_path_gating_parity() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let oob = it.intern("outOfBounds");
    let tag_sym = it.intern("okTag");
    let mut mb = ModuleBuilder::new();
    for k in 0..65 {
        let (_, rp, _) = mb
            .begin_function(it.intern(&format!("pad_vec_{k}")), &[], true, sp)
            .expect("pad");
        let (_, z) = mb
            .emit_const(rp, ConstVal::Int(0.into()), i_f(), sp)
            .expect("z");
        mb.set_region_results(rp, &[z]).expect("pad_res");
    }

    let (mfid, r, ps) = mb
        .begin_function(
            it.intern("large_entry"),
            &[ParamSpec::new(box_f()), ParamSpec::new(box_f())],
            true,
            sp,
        )
        .expect("large_entry");
    mb.set_entry(mfid);
    let (_, c0) = mb
        .emit_const(r, ConstVal::Int(0.into()), i_f(), sp)
        .expect("c0");
    let (_, c1) = mb
        .emit_const(r, ConstVal::Int(1.into()), i_f(), sp)
        .expect("c1");
    let (_, c9) = mb
        .emit_const(r, ConstVal::Int(9.into()), i_f(), sp)
        .expect("c9");

    // Non-loop ArrayMake, ArrayPush, ArraySet, ArrayGet, ArrayLen, TupleGet, AtomIs, Eq, ElseHandle
    let (_, a0) = mb
        .emit_prim(r, PrimOp::ArrayMake, &[c1], ai_f(), sp)
        .expect("a0");
    let (_, a1) = mb
        .emit_prim(r, PrimOp::ArrayPush, &[a0, c9], ai_f(), sp)
        .expect("a1");
    let (_, a2) = mb
        .emit_prim(r, PrimOp::ArraySet, &[a1, c0, c9], ai_f(), sp)
        .expect("a2");
    let (_, alen) = mb
        .emit_prim(r, PrimOp::ArrayLen, &[a2], i_f(), sp)
        .expect("alen");
    let (_, tup) = mb
        .emit_prim(r, PrimOp::TupleMake, &[a2, alen, c1], box_f(), sp)
        .expect("tup");
    let (_, t_arr) = mb
        .emit_prim(r, PrimOp::TupleGet(0), &[tup], ai_f(), sp)
        .expect("t_arr");
    let (_, _is_ok) = mb
        .emit_prim(r, PrimOp::AtomIs(tag_sym), &[ps[0]], b_f(), sp)
        .expect("is_ok");
    let (_, _eq_w) = mb
        .emit_prim(r, PrimOp::Eq, &[ps[0], ps[1]], b_f(), sp)
        .expect("eq_w");

    let (eb, _) = mb.create_region(RegionKind::ElseBody, &[]).expect("eb");
    let (_, gv) = mb
        .emit_prim(eb, PrimOp::ArrayGet, &[t_arr, c0], box_f(), sp)
        .expect("gv");
    mb.set_region_results(eb, &[gv]).expect("eb_res");
    let (eh, _) = mb
        .create_region(RegionKind::ElseHandler, &[ParamSpec::new(box_f())])
        .expect("eh");
    mb.set_region_results(eh, &[c0]).expect("eh_res");
    let (_, eh_out) = mb
        .emit_else_handle(
            r,
            eb,
            &[ElseArm {
                atom: oob,
                handler: eh,
            }],
            None,
            &[],
            &[i_f()],
            sp,
        )
        .expect("eh_out");

    // Hot Theta loop inside the 66-function module (`in_hot_loop == true`)
    let (tb, tps) = mb
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(i_f()), ParamSpec::new(i_f())],
        )
        .expect("tb");
    let (_, lv) = mb
        .emit_prim(tb, PrimOp::ArrayGet, &[t_arr, tps[0]], i_f(), sp)
        .expect("lv");
    let (_, ni) = mb
        .emit_prim(tb, PrimOp::Add, &[tps[0], c1], i_f(), sp)
        .expect("ni");
    let (_, nacc) = mb
        .emit_prim(tb, PrimOp::Add, &[tps[1], lv], i_f(), sp)
        .expect("nacc");
    let (_, cond) = mb
        .emit_prim(tb, PrimOp::Lt, &[ni, alen], b_f(), sp)
        .expect("cond");
    mb.set_region_results(tb, &[cond, ni, nacc])
        .expect("tb_res");
    let (_, tout) = mb
        .emit_theta(r, tb, &[c0, eh_out[0]], &[i_f(), i_f()], sp)
        .expect("theta");
    mb.set_region_results(r, &[tout[1]]).expect("res");

    let zir = mb.finish();
    let jit = compile_speed_jit(&zir, AtomTable::from_interner(&mut it));
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let w_atom = OwnedWord::atom(tag_sym.0);
    let w_int = OwnedWord::int(9);
    let res = jit
        .call_by_name_owned(it.intern("large_entry"), &mut ctx, &[&w_atom, &w_int])
        .expect("call");
    assert_eq!(res.as_int(), Some(27));
    ctx.heap.release(res).expect("rel");
    assert_eq!(ctx.heap.live_objects(), 0);
}
