//! Regression tests for UMP-1A static memory planning soundness:
//! - Borrowed inputs to retaining nodes (`Apply`, `Lambda`, etc.) must demote `Unique`
//!   so `RcOp::Drop` never emits `zed_rt_drop_unique` on an `rc >= 2` heap object.
//! - `LoadParam` linearly transfers `Unique` once while demoting the original param.
//! - Multi-hop `Theta` loop-carried state converges to a true fixed point.
//! - Interprocedural return-card changes converge for callers ordered before callees.

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeKind, ParamSpec, PrimOp,
    RegionKind, StaticCard, ZirType, plan_module_rc, plan_static_memory, validate_module,
};

fn sp() -> Span {
    Span::synthetic()
}

fn i64_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn arr_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn rec_fact(it: &mut Interner) -> (EdgeFact, zed_intern::SymId, zed_intern::SymId) {
    let ka = it.intern("a");
    let kb = it.intern("b");
    let fact = EdgeFact::typed(ZirType::Record(vec![
        (ka, ZirType::Int),
        (kb, ZirType::Array(Box::new(ZirType::Int))),
    ]));
    (fact, ka, kb)
}

#[test]
fn borrowed_apply_input_demotes_unique_and_prevents_unique_post_drop() {
    let mut it = Interner::new();
    let f_retain = it.intern("retain_borrowed");
    let f_main = it.intern("main");
    let (rf, ka, kb) = rec_fact(&mut it);

    let mut mb = ModuleBuilder::new();
    // Callee takes `r` (can be inferred Borrowed if it returns a copy/dup of `r`).
    let (callee_fid, cr, cps) = mb
        .begin_function(f_retain, &[ParamSpec::new(rf.clone())], false, sp())
        .expect("begin callee");
    let (_, dup_pair) = mb
        .emit_prim(
            cr,
            PrimOp::TupleMake,
            &[cps[0], cps[0]],
            EdgeFact::typed(ZirType::Tuple(vec![rf.ty.clone(), rf.ty.clone()])),
            sp(),
        )
        .expect("tuple make");
    mb.set_region_results(cr, &[dup_pair]).expect("callee res");

    // Caller creates a fresh RecordMake, passes it to `callee_fid`, and also queries a field
    // so `r` is dropped after the call.
    let (main_fid, mr, _) = mb
        .begin_function(f_main, &[], true, sp())
        .expect("begin main");
    mb.set_entry(main_fid);
    let (_, c1) = mb
        .emit_const(mr, ConstVal::Int(Int::from(7)), i64_fact(), sp())
        .expect("c1");
    let (_, arr) = mb
        .emit_prim(mr, PrimOp::ArrayMake, &[c1], arr_fact(), sp())
        .expect("arr");
    let (_, ka_c) = mb
        .emit_const(mr, ConstVal::Atom(ka), EdgeFact::unknown(), sp())
        .expect("ka");
    let (_, kb_c) = mb
        .emit_const(mr, ConstVal::Atom(kb), EdgeFact::unknown(), sp())
        .expect("kb");
    let (_, rec) = mb
        .emit_prim(
            mr,
            PrimOp::RecordMake,
            &[ka_c, c1, kb_c, arr],
            rf.clone(),
            sp(),
        )
        .expect("rec");
    let (call_nid, call_outs) = mb
        .emit_apply(
            mr,
            ApplyTarget::Direct(callee_fid),
            &[rec],
            &[EdgeFact::typed(ZirType::Tuple(vec![
                rf.ty.clone(),
                rf.ty.clone(),
            ]))],
            sp(),
        )
        .expect("apply");
    let (_, field_a) = mb
        .emit_prim(mr, PrimOp::RecordGet(ka), &[rec], i64_fact(), sp())
        .expect("get a");
    let (_, out_pair) = mb
        .emit_prim(
            mr,
            PrimOp::TupleMake,
            &[call_outs[0], field_a],
            EdgeFact::unknown(),
            sp(),
        )
        .expect("out");
    mb.set_region_results(mr, &[out_pair]).expect("main res");

    let module = mb.finish();
    validate_module(&module).expect("valid module");
    let rc = plan_module_rc(&module).expect("rc plan");
    let plan = plan_static_memory(&module, &rc).expect("memory plan");

    // Neither `call_nid` nor any subsequent node may emit a `Unique` drop on `rec`
    // because `callee_fid` retained a reference to `rec` (runtime `rc == 2`).
    let call_el = plan.node_elision(call_nid);
    assert_eq!(call_el.unique_post_drop_mask, 0);
    for (nid, _) in module.nodes.iter_enumerated() {
        let Some(nops) = rc.node(nid) else { continue };
        let el = plan.node_elision(nid);
        for (idx, op) in nops.post.iter().enumerate() {
            if *op == zed_zir::RcOp::Drop(rec) && idx < 64 {
                assert_eq!(
                    el.unique_post_drop_mask & (1u64 << idx),
                    0,
                    "rec must NOT be unique-dropped after borrowed retain in Apply"
                );
            }
        }
    }
}

#[test]
fn read_only_borrowed_prim_preserves_unique_drop() {
    let mut it = Interner::new();
    let f_main = it.intern("main");
    let mut mb = ModuleBuilder::new();
    let (main_fid, mr, _) = mb
        .begin_function(f_main, &[], true, sp())
        .expect("begin main");
    mb.set_entry(main_fid);
    let (_, c1) = mb
        .emit_const(mr, ConstVal::Int(Int::from(4)), i64_fact(), sp())
        .expect("c1");
    let (_, arr) = mb
        .emit_prim(mr, PrimOp::ArrayMake, &[c1], arr_fact(), sp())
        .expect("arr");
    let (len_nid, len_v) = mb
        .emit_prim(mr, PrimOp::ArrayLen, &[arr], i64_fact(), sp())
        .expect("len");
    mb.set_region_results(mr, &[len_v]).expect("res");

    let module = mb.finish();
    validate_module(&module).expect("valid");
    let rc = plan_module_rc(&module).expect("rc");
    let plan = plan_static_memory(&module, &rc).expect("plan");
    // Read-only `ArrayLen` cannot retain `arr`, so its post-drop remains statically `Unique`.
    let nops = rc.node(len_nid).expect("nops");
    let drop_idx = nops
        .post
        .iter()
        .position(|op| *op == zed_zir::RcOp::Drop(arr))
        .expect("post drop of arr");
    assert_ne!(
        plan.node_elision(len_nid).unique_post_drop_mask & (1u64 << drop_idx),
        0
    );
}

#[test]
fn theta_three_hop_loop_carried_demotion_converges_to_fixed_point() {
    let mut it = Interner::new();
    let f_main = it.intern("main");
    let mut mb = ModuleBuilder::new();
    let (main_fid, mr, mps) = mb
        .begin_function(f_main, &[ParamSpec::new(arr_fact())], true, sp())
        .expect("begin main");
    mb.set_entry(main_fid);
    let (_, c1) = mb
        .emit_const(mr, ConstVal::Int(Int::from(1)), i64_fact(), sp())
        .expect("c1");
    let (_, u1) = mb
        .emit_prim(mr, PrimOp::ArrayMake, &[c1], arr_fact(), sp())
        .expect("u1");
    let (_, u2) = mb
        .emit_prim(mr, PrimOp::ArrayMake, &[c1], arr_fact(), sp())
        .expect("u2");

    // Loop shifts (s0, s1, s2) -> (s0, s0, s1) where s0 starts Dynamic and s1, s2 start Unique.
    // Pass 1 demotes s1; Pass 2 demotes s2; Pass 3 verifies convergence.
    let (tb, tps) = mb
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(arr_fact()),
                ParamSpec::new(arr_fact()),
                ParamSpec::new(arr_fact()),
            ],
        )
        .expect("theta body");
    let (_, cond) = mb
        .emit_const(
            tb,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp(),
        )
        .expect("cond");
    mb.set_region_results(tb, &[cond, tps[0], tps[0], tps[1]])
        .expect("theta res");
    let (_, th_outs) = mb
        .emit_theta(
            mr,
            tb,
            &[mps[0], u1, u2],
            &[arr_fact(), arr_fact(), arr_fact()],
            sp(),
        )
        .expect("theta");
    mb.set_region_results(mr, &[th_outs[2]]).expect("main res");

    let module = mb.finish();
    validate_module(&module).expect("valid");
    let rc = plan_module_rc(&module).expect("rc");
    let plan = plan_static_memory(&module, &rc).expect("plan");
    // After full fixed-point convergence, `th_outs[2]` MUST be Dynamic (never stale Unique).
    assert_eq!(plan.card(th_outs[2]), StaticCard::Dynamic);
    assert_eq!(
        plan.func_return_cards.get(FuncId(0)),
        Some(&vec![StaticCard::Dynamic])
    );
}

#[test]
fn load_param_unique_transfer_and_else_scalar_output() {
    let mut it = Interner::new();
    let f_helper = it.intern("helper");
    let f_main = it.intern("main");
    let mut mb = ModuleBuilder::new();

    // Private helper receiving a Unique array param, loading it via LoadParam(0),
    // and returning a scalar via ElseHandle.
    let (h_fid, hr, _hps) = mb
        .begin_function(f_helper, &[ParamSpec::new(arr_fact())], false, sp())
        .expect("begin helper");
    let (_, loaded) = mb
        .emit_node(
            hr,
            NodeKind::LoadParam { index: 0 },
            &[],
            &[arr_fact()],
            sp(),
        )
        .expect("load param 0");

    let (eb, _eps) = mb.create_region(RegionKind::ElseBody, &[]).expect("eb");
    let b_fact = EdgeFact::typed(ZirType::Bool);
    let (_, c7) = mb
        .emit_const(eb, ConstVal::Bool(true), b_fact.clone(), sp())
        .expect("c7");
    mb.set_region_results(eb, &[c7]).expect("eb res");
    let (_, e_outs) = mb
        .emit_else_handle(hr, eb, &[], None, &[], std::slice::from_ref(&b_fact), sp())
        .expect("else handle");
    mb.set_region_results(hr, &[loaded[0], e_outs[0]])
        .expect("helper res");

    // Main constructs a fresh Unique array and passes it to helper.
    let (main_fid, mr, _mps) = mb
        .begin_function(f_main, &[], true, sp())
        .expect("begin main");
    mb.set_entry(main_fid);
    let (_, c1) = mb
        .emit_const(mr, ConstVal::Int(Int::from(1)), i64_fact(), sp())
        .expect("c1");
    let (_, fresh) = mb
        .emit_prim(mr, PrimOp::ArrayMake, &[c1], arr_fact(), sp())
        .expect("fresh");
    let (_, call_outs) = mb
        .emit_apply(
            mr,
            ApplyTarget::Direct(h_fid),
            &[fresh],
            &[arr_fact(), b_fact],
            sp(),
        )
        .expect("apply helper");
    mb.set_region_results(mr, &[call_outs[1]])
        .expect("main res");

    let module = mb.finish();
    let rc = plan_module_rc(&module).expect("rc");
    let plan = plan_static_memory(&module, &rc).expect("plan");
    assert_eq!(plan.card(loaded[0]), StaticCard::Unique);
    assert_eq!(plan.card(e_outs[0]), StaticCard::Scalar);
}
