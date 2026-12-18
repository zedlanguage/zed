//! Unit tests for [`super`] (`dead_arg_elim`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, ZirType,
    plan_module_rc, validate_module, verify_rc_balance,
};

use super::{DeadArgElimReport, eliminate_dead_args, eliminate_dead_args_validated};

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn arr_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

#[test]
fn drops_dead_params_transitively_and_preserves_rc_balance() {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();

    // Leaf private helper: `leaf(live_x, dead_y, dead_arr)` -> `live_x + 1`.
    let (leaf_fid, leaf_rid, leaf_ps) = b
        .begin_function(
            it.intern("leaf"),
            &[
                ParamSpec::new(int_f()),
                ParamSpec::new(int_f()),
                ParamSpec::new(arr_f()),
            ],
            false,
            sp,
        )
        .expect("leaf");
    // Include a dead LoadParam on param 1 and a live LoadParam on param 0.
    let _dead_lp = b.emit_load_param(leaf_rid, 1, int_f(), sp).expect("dlp");
    let (_, live_lp) = b.emit_load_param(leaf_rid, 0, int_f(), sp).expect("llp");
    let (_, c1) = b
        .emit_const(leaf_rid, ConstVal::Int(Int::from(1)), int_f(), sp)
        .expect("c1");
    let (_, sum) = b
        .emit_prim(leaf_rid, PrimOp::Add, &[live_lp, c1], int_f(), sp)
        .expect("add");
    b.set_region_results(leaf_rid, &[sum]).expect("lr");

    // Mid private helper: `mid(a, dead_thru, dead_arr)` -> `leaf(a, dead_thru, dead_arr)`.
    // Round 1 drops `dead_y` & `dead_arr` from `leaf`; Round 2 drops `dead_thru` & `dead_arr` from `mid`.
    let (mid_fid, mid_rid, mid_ps) = b
        .begin_function(
            it.intern("mid"),
            &[
                ParamSpec::new(int_f()),
                ParamSpec::new(int_f()),
                ParamSpec::new(arr_f()),
            ],
            false,
            sp,
        )
        .expect("mid");
    let (_, leaf_outs) = b
        .emit_apply(
            mid_rid,
            ApplyTarget::Direct(leaf_fid),
            &[mid_ps[0], mid_ps[1], mid_ps[2]],
            &[int_f()],
            sp,
        )
        .expect("call leaf");
    b.set_region_results(mid_rid, &[leaf_outs[0]]).expect("mr");

    // Exported entry: `main(x, unused_exported)` -> builds heap array, passes to `mid`.
    let (main_fid, main_rid, main_ps) = b
        .begin_function(
            it.intern("main"),
            &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
            true,
            sp,
        )
        .expect("main");
    let (_, c7) = b
        .emit_const(main_rid, ConstVal::Int(Int::from(7)), int_f(), sp)
        .expect("c7");
    let (_, arr) = b
        .emit_prim(main_rid, PrimOp::ArrayMake, &[c7], arr_f(), sp)
        .expect("arr");
    let (_, mid_outs) = b
        .emit_apply(
            main_rid,
            ApplyTarget::Direct(mid_fid),
            &[main_ps[0], main_ps[1], arr],
            &[int_f()],
            sp,
        )
        .expect("call mid");
    b.set_region_results(main_rid, &[mid_outs[0]])
        .expect("mainr");
    b.set_entry(main_fid);

    let mut m = b.finish();
    let rep = eliminate_dead_args(&mut m).expect("dae");
    assert!(rep.changed());
    assert_eq!(rep.params_eliminated, 4);
    assert_eq!(rep.total_rewrites(), 4);
    assert_eq!(
        m.regions
            .get(m.funcs.get(leaf_fid).expect("func").body)
            .expect("reg")
            .params
            .len(),
        1
    );
    assert_eq!(
        m.regions
            .get(m.funcs.get(mid_fid).expect("func").body)
            .expect("reg")
            .params
            .len(),
        1
    );
    // Exported `main` keeps all 2 params.
    assert_eq!(
        m.regions
            .get(m.funcs.get(main_fid).expect("func").body)
            .expect("reg")
            .params
            .len(),
        2
    );

    validate_module(&m).expect("valid");
    let rc = plan_module_rc(&m).expect("rc");
    verify_rc_balance(&m, &rc).expect("rc balanced");
    let _ = leaf_ps;
}

#[test]
fn drops_unused_return_slot_from_multi_result_private_callee() {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();

    // Private helper returning 2 values; caller only uses slot 1.
    let (pair_fid, pair_rid, pair_ps) = b
        .begin_function(it.intern("pair_fn"), &[ParamSpec::new(int_f())], false, sp)
        .expect("pair");
    let (_, c10) = b
        .emit_const(pair_rid, ConstVal::Int(Int::from(10)), int_f(), sp)
        .expect("c10");
    let (_, plus) = b
        .emit_prim(pair_rid, PrimOp::Add, &[pair_ps[0], c10], int_f(), sp)
        .expect("plus");
    b.set_region_results(pair_rid, &[c10, plus]).expect("pr");

    let (main_fid, main_rid, main_ps) = b
        .begin_function(it.intern("main"), &[ParamSpec::new(int_f())], true, sp)
        .expect("main");
    let (_, outs) = b
        .emit_apply(
            main_rid,
            ApplyTarget::Direct(pair_fid),
            &[main_ps[0]],
            &[int_f(), int_f()],
            sp,
        )
        .expect("call pair");
    b.set_region_results(main_rid, &[outs[1]]).expect("mr");
    b.set_entry(main_fid);

    let mut m = b.finish();
    let rep = eliminate_dead_args(&mut m).expect("dae");
    assert_eq!(rep.return_slots_eliminated, 1);
    assert_eq!(
        m.regions
            .get(m.funcs.get(pair_fid).expect("func").body)
            .expect("reg")
            .results
            .len(),
        1
    );
    validate_module(&m).expect("valid");
}

#[test]
fn respects_cryptosafe_memoized_and_state_token_guards() {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let state_f = EdgeFact::typed(ZirType::State(it.intern("io")));

    // @cryptosafe private helper with dead param -> must be skipped.
    let (crypto_fid, crypto_rid, crypto_ps) = b
        .begin_function(
            it.intern("crypto_h"),
            &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
            false,
            sp,
        )
        .expect("ch");
    b.set_region_results(crypto_rid, &[crypto_ps[0]])
        .expect("chr");

    // @memoized private helper with dead param -> must be pinned.
    let (memo_fid, memo_rid, memo_ps) = b
        .begin_function(
            it.intern("memo_h"),
            &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
            false,
            sp,
        )
        .expect("mh");
    b.set_region_results(memo_rid, &[memo_ps[0]]).expect("mhr");

    // Private helper with unused State token -> State param must NOT be dropped.
    let (st_fid, st_rid, st_ps) = b
        .begin_function(
            it.intern("state_h"),
            &[ParamSpec::new(int_f()), ParamSpec::new(state_f.clone())],
            false,
            sp,
        )
        .expect("sh");
    b.set_region_results(st_rid, &[st_ps[0]]).expect("shr");

    let (main_fid, main_rid, main_ps) = b
        .begin_function(
            it.intern("main"),
            &[ParamSpec::new(int_f()), ParamSpec::new(state_f)],
            true,
            sp,
        )
        .expect("main");
    let (_, o1) = b
        .emit_apply(
            main_rid,
            ApplyTarget::Direct(crypto_fid),
            &[main_ps[0], main_ps[0]],
            &[int_f()],
            sp,
        )
        .expect("c1");
    let (_, o2) = b
        .emit_apply(
            main_rid,
            ApplyTarget::Direct(memo_fid),
            &[o1[0], main_ps[0]],
            &[int_f()],
            sp,
        )
        .expect("c2");
    let (_, o3) = b
        .emit_apply(
            main_rid,
            ApplyTarget::Direct(st_fid),
            &[o2[0], main_ps[1]],
            &[int_f()],
            sp,
        )
        .expect("c3");
    b.set_region_results(main_rid, &[o3[0]]).expect("mr");
    b.set_entry(main_fid);

    let mut m = b.finish();
    m.cryptosafe_funcs.push(crypto_fid);
    m.memoized_funcs.push(memo_fid);

    let rep = eliminate_dead_args(&mut m).expect("dae");
    assert_eq!(rep.cryptosafe_skipped, 1);
    assert!(!rep.changed());
    assert_eq!(
        m.regions
            .get(m.funcs.get(crypto_fid).expect("func").body)
            .expect("reg")
            .params
            .len(),
        2
    );
    assert_eq!(
        m.regions
            .get(m.funcs.get(memo_fid).expect("func").body)
            .expect("reg")
            .params
            .len(),
        2
    );
    assert_eq!(
        m.regions
            .get(m.funcs.get(st_fid).expect("func").body)
            .expect("reg")
            .params
            .len(),
        2
    );

    // Invalid module returns Err from eliminate_dead_args and stays fail-closed in validated.
    let mut bad = m.clone();
    bad.entry = Some(FuncId(999));
    assert!(eliminate_dead_args(&mut bad).is_err());
    assert_eq!(
        eliminate_dead_args_validated(&mut bad),
        DeadArgElimReport {
            cryptosafe_skipped: 1,
            ..DeadArgElimReport::default()
        }
    );
}
