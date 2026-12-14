use super::*;
use crate::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirType, plan_module_rc};

#[test]
fn flat_field_load_predicates_cover_record_tuple_and_bytes() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (_, r, params) = mb
        .begin_function(
            interner.intern("f"),
            &[
                ParamSpec {
                    name: Some(interner.intern("b")),
                    fact: EdgeFact::typed(ZirType::Bytes),
                },
                ParamSpec {
                    name: Some(interner.intern("xs")),
                    fact: EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
                },
            ],
            false,
            sp,
        )
        .expect("begin_fn");
    let (_, lp_b) = mb
        .emit_load_param(r, 0, EdgeFact::typed(ZirType::Bytes), sp)
        .expect("lp_b");
    let (_, c0) = mb
        .emit_const(
            r,
            ConstVal::Int(0.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("c0");
    let (_, rg) = mb
        .emit_prim(
            r,
            PrimOp::RecordGet(interner.intern("qs")),
            &[params[1]],
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
            sp,
        )
        .expect("rg");
    let (_, tg) = mb
        .emit_prim(
            r,
            PrimOp::TupleGet(0),
            &[params[1]],
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64))),
            sp,
        )
        .expect("tg");
    let (_, gi) = mb
        .emit_prim(
            r,
            PrimOp::ArrayGet,
            &[rg, c0],
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("gi");
    mb.set_region_results(r, &[gi]).expect("res");
    let zir = mb.finish();
    assert!(is_flat_field_or_nested_source(&zir, rg));
    assert!(is_flat_field_or_nested_source(&zir, tg));
    assert!(is_flat_field_or_nested_source(&zir, gi));
    assert!(!is_flat_field_or_nested_source(&zir, params[1]));
    assert!(!is_flat_field_or_nested_source(&zir, lp_b));
    assert!(!is_flat_field_or_nested_source(&zir, c0));
    assert!(should_use_flat_field_load(&zir, lp_b, ValRepr::UnboxedI64));
    assert!(!should_use_flat_field_load(
        &zir,
        params[1],
        ValRepr::UnboxedI64
    ));
}

#[test]
fn flat_field_load_executes_unboxed_tuple_get_i64_and_f64() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (_, r, _) = mb
        .begin_function(interner.intern("main"), &[], true, sp)
        .expect("main");
    let i_f = EdgeFact::typed(ZirType::Int);
    let f_f = EdgeFact::typed(ZirType::F64);
    let ai_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let af_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let (_, v1) = mb
        .emit_const(r, ConstVal::Int(11.into()), i_f.clone(), sp)
        .expect("v1");
    let (_, f1) = mb
        .emit_const(
            r,
            ConstVal::F64(zed_num::CanonF64::new(2.5)),
            f_f.clone(),
            sp,
        )
        .expect("f1");
    let (_, ai) = mb
        .emit_prim(r, PrimOp::ArrayMake, &[v1], ai_f.clone(), sp)
        .expect("ai");
    let (_, af) = mb
        .emit_prim(r, PrimOp::ArrayMake, &[f1], af_f.clone(), sp)
        .expect("af");
    let (_, tup) = mb
        .emit_prim(r, PrimOp::TupleMake, &[ai, af], EdgeFact::default(), sp)
        .expect("tup");
    let (_, t0) = mb
        .emit_prim(r, PrimOp::TupleGet(0), &[tup], ai_f, sp)
        .expect("t0");
    let (_, t1) = mb
        .emit_prim(r, PrimOp::TupleGet(1), &[tup], af_f, sp)
        .expect("t1");
    let (_, idx0) = mb
        .emit_const(r, ConstVal::Int(0.into()), i_f.clone(), sp)
        .expect("idx0");
    let (_, ei) = mb
        .emit_prim(r, PrimOp::ArrayGet, &[t0, idx0], i_f.clone(), sp)
        .expect("ei");
    let (_, ef) = mb
        .emit_prim(r, PrimOp::ArrayGet, &[t1, idx0], f_f, sp)
        .expect("ef");
    let (_, fi) = mb
        .emit_prim(r, PrimOp::CastToInt, &[ef], i_f.clone(), sp)
        .expect("fi");
    let (_, out) = mb
        .emit_prim(r, PrimOp::Add, &[ei, fi], i_f, sp)
        .expect("out");
    mb.set_region_results(r, &[out]).expect("res");
    let zir = mb.finish();
    let rc = plan_module_rc(&zir).expect("rc");
    let jit = JitModule::compile(
        &zir,
        &rc,
        JitConfig {
            atoms: AtomTable::default(),
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )
    .expect("jit");
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let args: [&OwnedWord; 0] = [];
    let res = jit
        .call_by_name_owned(interner.intern("main"), &mut ctx, &args)
        .expect("call");
    assert_eq!(res.as_int(), Some(13));
    ctx.heap.release(res).expect("release");
    assert_eq!(ctx.heap.live_objects(), 0);
}
