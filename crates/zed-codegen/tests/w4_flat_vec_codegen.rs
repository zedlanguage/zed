//! Targeted `W4` codegen coverage & soundness tests for `ssa_flat_vec`,
//! `ssa_flat_else`, `jit_move` (`JitArg::Move` / `call_func_move` /
//! `validate_arg_word`), `rt_shims`, `rt_coll`, and `rt_restitute`.

use std::error::Error;

use zed_codegen::{
    AotConfig, AtomTable, JitArg, JitConfig, JitModule, OptLevel, emit_module_object,
};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_rt::{ObjTag, OwnedWord, RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IntInterval, ModuleBuilder,
    ParamSpec, PrimOp, RegionKind, ZirType, plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
fn jit_move_linear_ownership_transfer_and_validation_guards() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let oob = interner.intern("outOfBounds");
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let idx_f = bounded(0, 100);
    let set_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(oob))]));

    let mut b = ModuleBuilder::new();
    // 1. Owned array + borrowed array + bounded i64 + unit + bool + f64 + bare atom.
    let f_upd_sym = interner.intern("upd_arr");
    let (fid_upd, r_upd, ps) = b.begin_function(
        f_upd_sym,
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(idx_f.clone()),
            ParamSpec::new(EdgeFact::typed(ZirType::Unit)),
            ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
            ParamSpec::new(EdgeFact::typed(ZirType::F64)),
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob)))),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid_upd);
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, s_out) = b.emit_prim(eb, PrimOp::ArraySet, &[ps[0], ps[2], ps[2]], set_f, sp)?;
    b.set_region_results(eb, &[s_out])?;
    let (ha, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob))))],
    )?;
    b.set_region_results(ha, &[ps[0]])?;
    let (_, merged) = b.emit_else_handle(
        r_upd,
        eb,
        &[ElseArm {
            atom: oob,
            handler: ha,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    let (_, _len) = b.emit_prim(r_upd, PrimOp::ArrayLen, &[ps[1]], idx_f.clone(), sp)?;
    b.set_region_results(r_upd, &[merged[0]])?;

    // 2. Indirect-apply function & lambda-returning function (exported so tree-shake keeps them!).
    let f_ind_sym = interner.intern("call_ind");
    let dyn_f = EdgeFact::typed(ZirType::Unknown);
    let (fid_ind, r_ind, p_ind) =
        b.begin_function(f_ind_sym, &[ParamSpec::new(dyn_f.clone())], true, sp)?;
    let (_, ind_out) = b.emit_apply(
        r_ind,
        ApplyTarget::Indirect,
        &[p_ind[0]],
        std::slice::from_ref(&dyn_f),
        sp,
    )?;
    b.set_region_results(r_ind, &[ind_out[0]])?;

    let f_lam_sym = interner.intern("mk_lam");
    let (fid_lam, r_lam, _) = b.begin_function(f_lam_sym, &[], true, sp)?;
    let (lam_body, _) = b.create_region(RegionKind::Lambda, &[])?;
    let (_, c1) = b.emit_const(lam_body, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    b.set_region_results(lam_body, &[c1])?;
    let (_, lam_v) = b.emit_lambda(r_lam, lam_body, 0, 1, &[], dyn_f, sp)?;
    b.set_region_results(r_lam, &[lam_v])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    verify_rc_balance(&m, &rc)?;
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;

    let mut ctx = RtContext::default();
    let arr1 = OwnedWord::from_scalar(Word::unit())?;
    let _ = arr1;
    // Allocate two FlatI64 arrays cleanly via safe API + helper.
    let a_owned = alloc_flat_i64_owned(&mut ctx, &[10, 20, 30])?;
    let a_borrowed = alloc_flat_i64_owned(&mut ctx, &[1, 2])?;
    let u = OwnedWord::unit();
    let bl = OwnedWord::bool(true);
    let fl = OwnedWord::f64(1.5);
    let at = OwnedWord::atom(oob.0);
    let idx = OwnedWord::int(1);

    // Move owned arg (rc == 1 in-place, 0 allocs!) + Move borrowed arg (dropped after call!).
    let allocs0 = ctx.heap.stats().total_allocs;
    let res = jit.call_by_name_move(
        f_upd_sym,
        &mut ctx,
        &mut [
            JitArg::Move(a_owned),
            JitArg::Move(a_borrowed),
            JitArg::Borrow(&idx),
            JitArg::Borrow(&u),
            JitArg::Borrow(&bl),
            JitArg::Borrow(&fl),
            JitArg::Borrow(&at),
        ],
    )?;
    assert_eq!(ctx.heap.stats().total_allocs, allocs0);
    assert_eq!(
        ctx.heap.inspect_flat_i64_slice(res.as_ref(&ctx.heap)?)?,
        &[10, 1, 30]
    );

    // Borrowed -> Owned arg retains automatically so caller keeps `res`.
    let b2 = alloc_flat_i64_owned(&mut ctx, &[5])?;
    let res2 = jit.call_func_move(
        fid_upd,
        &mut ctx,
        &mut [
            JitArg::Borrow(&res),
            JitArg::Borrow(&b2),
            JitArg::Borrow(&idx),
            JitArg::Borrow(&u),
            JitArg::Borrow(&bl),
            JitArg::Borrow(&fl),
            JitArg::Borrow(&at),
        ],
    )?;
    ctx.heap.release(res2)?;

    // Error paths: invalid FuncId, arity mismatch, cross-heap handle, every validate_arg_word failure.
    let mv_drop = alloc_flat_i64_owned(&mut ctx, &[9])?;
    assert!(
        jit.call_func_move(FuncId(999), &mut ctx, &mut [JitArg::Move(mv_drop)])
            .is_err()
    );
    let mv_arity = alloc_flat_i64_owned(&mut ctx, &[9])?;
    assert!(
        jit.call_func_move(fid_upd, &mut ctx, &mut [JitArg::Move(mv_arity)])
            .is_err()
    );

    // Cross-heap OwnedWord rejected with rollback of prior retained args!
    let mut other_ctx = RtContext::default();
    let foreign = alloc_flat_i64_owned(&mut other_ctx, &[1])?;
    assert!(
        jit.call_func_move(
            fid_upd,
            &mut ctx,
            &mut [
                JitArg::Borrow(&res),
                JitArg::Borrow(&foreign),
                JitArg::Borrow(&idx),
                JitArg::Borrow(&u),
                JitArg::Borrow(&bl),
                JitArg::Borrow(&fl),
                JitArg::Borrow(&at),
            ],
        )
        .is_err()
    );
    other_ctx.heap.release(foreign)?;
    assert_eq!(other_ctx.heap.live_objects(), 0);

    // Bad tags: require_heap on int, non-unit, non-bool, non-int, out-of-domain int, non-f64, non-atom.
    let bad_hi = OwnedWord::int(999);
    for mut bad_args in [
        vec![
            JitArg::Borrow(&idx),
            JitArg::Borrow(&b2),
            JitArg::Borrow(&idx),
            JitArg::Borrow(&u),
            JitArg::Borrow(&bl),
            JitArg::Borrow(&fl),
            JitArg::Borrow(&at),
        ],
        vec![
            JitArg::Borrow(&res),
            JitArg::Borrow(&b2),
            JitArg::Borrow(&u),
            JitArg::Borrow(&u),
            JitArg::Borrow(&bl),
            JitArg::Borrow(&fl),
            JitArg::Borrow(&at),
        ],
        vec![
            JitArg::Borrow(&res),
            JitArg::Borrow(&b2),
            JitArg::Borrow(&bad_hi),
            JitArg::Borrow(&u),
            JitArg::Borrow(&bl),
            JitArg::Borrow(&fl),
            JitArg::Borrow(&at),
        ],
        vec![
            JitArg::Borrow(&res),
            JitArg::Borrow(&b2),
            JitArg::Borrow(&idx),
            JitArg::Borrow(&idx),
            JitArg::Borrow(&bl),
            JitArg::Borrow(&fl),
            JitArg::Borrow(&at),
        ],
        vec![
            JitArg::Borrow(&res),
            JitArg::Borrow(&b2),
            JitArg::Borrow(&idx),
            JitArg::Borrow(&u),
            JitArg::Borrow(&idx),
            JitArg::Borrow(&fl),
            JitArg::Borrow(&at),
        ],
        vec![
            JitArg::Borrow(&res),
            JitArg::Borrow(&b2),
            JitArg::Borrow(&idx),
            JitArg::Borrow(&u),
            JitArg::Borrow(&bl),
            JitArg::Borrow(&idx),
            JitArg::Borrow(&at),
        ],
        vec![
            JitArg::Borrow(&res),
            JitArg::Borrow(&b2),
            JitArg::Borrow(&idx),
            JitArg::Borrow(&u),
            JitArg::Borrow(&bl),
            JitArg::Borrow(&fl),
            JitArg::Borrow(&idx),
        ],
    ] {
        assert!(
            jit.call_func_move(fid_upd, &mut ctx, &mut bad_args)
                .is_err()
        );
    }

    // Closure boundary rejection + null heap-ptr `map_rt_err` path!
    assert!(jit.call_func_move(fid_lam, &mut ctx, &mut []).is_err());
    let clo = alloc_closure_owned(&mut ctx)?;
    assert!(
        jit.call_func_move(fid_ind, &mut ctx, &mut [JitArg::Move(clo)])
            .is_err()
    );
    #[expect(
        unsafe_code,
        reason = "exercises validate_arg_word null-heap-ptr map_rt_err path"
    )]
    // SAFETY: `validate_arg_word` rejects null HEAP_PTR before dereferencing or calling JIT code.
    let bad_heap_res = unsafe {
        jit.call_func(
            fid_ind,
            &mut ctx,
            &[Word::from_raw_parts(zed_rt::tag::HEAP_PTR, 0)],
        )
    };
    assert!(bad_heap_res.is_err());

    ctx.heap.release(res)?;
    ctx.heap.release(b2)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn ssa_flat_vec_and_else_all_reprs_jit_and_aot_coverage() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let oob = interner.intern("outOfBounds");
    let ok_a = interner.intern("ok");
    let int_f = bounded(0, 100);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let f32_f = EdgeFact::typed(ZirType::F32);
    let dyn_f = EdgeFact::typed(ZirType::Unknown);
    let arr_f64_t = ZirType::Array(Box::new(ZirType::F64));
    let arr_f64_f = EdgeFact::typed(arr_f64_t.clone());
    let arr_bool_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bool)));
    let arr_int_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let atom_f = EdgeFact::typed(ZirType::Atom(Some(ok_a)));
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));

    let mut b = ModuleBuilder::new();
    // Covers: non-fused ArrayGet (UnboxedF64, UnboxedBool, BoxedWord, non-I64 index),
    // ArrayLen (UnboxedI64, BoxedWord, UnboxedUnit), ArraySet/ArrayPush (F64, Word, Bool),
    // fused ElseHandle(ArrayGet F64 + BoxedWord, ArraySet F64 + Word), select Gamma (Bool, F64, F32, Atom, I64)!
    let f_all = interner.intern("flat_all_paths");
    let (fid, r, ps) = b.begin_function(
        f_all,
        &[
            ParamSpec::new(arr_f64_f.clone()),
            ParamSpec::new(arr_bool_f.clone()),
            ParamSpec::new(arr_int_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(dyn_f.clone()),
            ParamSpec::new(f32_f.clone()),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);

    // Direct non-fused ArrayGet: UnboxedF64, UnboxedBool, BoxedWord (Word idx), and non-I64 idx (Bool).
    let (_, _gf) = b.emit_prim(r, PrimOp::ArrayGet, &[ps[0], ps[3]], f64_f.clone(), sp)?;
    let (_, _gb) = b.emit_prim(r, PrimOp::ArrayGet, &[ps[1], ps[3]], bool_f.clone(), sp)?;
    let (_, _gw) = b.emit_prim(r, PrimOp::ArrayGet, &[ps[2], ps[6]], dyn_f.clone(), sp)?;
    let (_, _gbad) = b.emit_prim(r, PrimOp::ArrayGet, &[ps[2], ps[5]], int_f.clone(), sp)?;

    // ArrayLen: UnboxedI64, BoxedWord, UnboxedUnit (non-I64/Word fallback).
    let (_, _l1) = b.emit_prim(r, PrimOp::ArrayLen, &[ps[0]], int_f.clone(), sp)?;
    let (_, _l2) = b.emit_prim(r, PrimOp::ArrayLen, &[ps[2]], dyn_f.clone(), sp)?;
    let (_, _l3) = b.emit_prim(
        r,
        PrimOp::ArrayLen,
        &[ps[2]],
        EdgeFact::typed(ZirType::Unit),
        sp,
    )?;

    // Direct non-fused ArraySet & ArrayPush: F64, Word, Bool (fallback).
    let (_, s_f64) = b.emit_prim(
        r,
        PrimOp::ArraySet,
        &[ps[0], ps[3], ps[4]],
        arr_f64_f.clone(),
        sp,
    )?;
    let (_, p_f64) = b.emit_prim(r, PrimOp::ArrayPush, &[s_f64, ps[4]], arr_f64_f.clone(), sp)?;
    let (_, p_bool) = b.emit_prim(
        r,
        PrimOp::ArrayPush,
        &[ps[1], ps[5]],
        arr_bool_f.clone(),
        sp,
    )?;
    let (_, _s_bool) = b.emit_prim(
        r,
        PrimOp::ArraySet,
        &[p_bool, ps[3], ps[5]],
        arr_bool_f.clone(),
        sp,
    )?;
    let (_, p_word) = b.emit_prim(r, PrimOp::ArrayPush, &[ps[2], ps[6]], arr_int_f.clone(), sp)?;
    let (_, s_word) = b.emit_prim(
        r,
        PrimOp::ArraySet,
        &[p_word, ps[6], ps[6]],
        arr_int_f.clone(),
        sp,
    )?;

    // Fused ElseHandle(ArrayGet F64) with forwarded param + LoadParam + Const + Add + CSE + dead node!
    let (eb_g, _eb_g_ps) =
        b.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, lp_i) = b.emit_load_param(eb_g, 0, int_f.clone(), sp)?;
    let (_, c0) = b.emit_const(eb_g, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, c1_cf) = b.emit_const(eb_g, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, _dead_fold) = b.emit_prim(eb_g, PrimOp::Add, &[c0, c1_cf], bounded(1, 1), sp)?;
    let (_, idx0) = b.emit_prim(eb_g, PrimOp::Add, &[lp_i, c0], int_f.clone(), sp)?;
    let (_, idx0_cse) = b.emit_prim(eb_g, PrimOp::Add, &[lp_i, c0], int_f.clone(), sp)?;
    let (_, eg) = b.emit_prim(
        eb_g,
        PrimOp::ArrayGet,
        &[p_f64, idx0_cse],
        EdgeFact::typed(ZirType::Union(vec![ZirType::F64, ZirType::Atom(Some(oob))])),
        sp,
    )?;
    let _ = idx0;
    b.set_region_results(eb_g, &[eg])?;
    let (hb_g, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(oob_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, cz) = b.emit_const(hb_g, ConstVal::F64(CanonF64::new(0.0)), f64_f.clone(), sp)?;
    b.set_region_results(hb_g, &[cz])?;
    let (_, fg_out) = b.emit_else_handle(
        r,
        eb_g,
        &[ElseArm {
            atom: oob,
            handler: hb_g,
        }],
        None,
        &[ps[3]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;

    // Non-fusable ElseHandle (returns UnboxedBool from ArrayGet) + non-trivial 4-op GammaBranch.
    let (eb_b, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, egb) = b.emit_prim(
        eb_b,
        PrimOp::ArrayGet,
        &[ps[1], ps[3]],
        EdgeFact::typed(ZirType::Union(vec![
            ZirType::Bool,
            ZirType::Atom(Some(oob)),
        ])),
        sp,
    )?;
    b.set_region_results(eb_b, &[egb])?;
    let (hb_b, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f.clone())])?;
    let (_, cf) = b.emit_const(hb_b, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b.set_region_results(hb_b, &[cf])?;
    let (_, _fb_out) = b.emit_else_handle(
        r,
        eb_b,
        &[ElseArm {
            atom: oob,
            handler: hb_b,
        }],
        None,
        &[],
        std::slice::from_ref(&bool_f),
        sp,
    )?;

    let (b_big0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, k1) = b.emit_const(b_big0, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, s1) = b.emit_prim(b_big0, PrimOp::Add, &[ps[3], k1], bounded(1, 101), sp)?;
    let (_, s2) = b.emit_prim(b_big0, PrimOp::Add, &[s1, k1], bounded(2, 102), sp)?;
    let (_, s3) = b.emit_prim(b_big0, PrimOp::Add, &[s2, k1], bounded(3, 103), sp)?;
    b.set_region_results(b_big0, &[s3])?;
    let (b_big1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, k2) = b.emit_const(b_big1, ConstVal::Int(Int::from(2)), bounded(2, 2), sp)?;
    let (_, _dv) = b.emit_prim(b_big1, PrimOp::Div, &[ps[3], k2], bounded(0, 100), sp)?;
    b.set_region_results(b_big1, &[ps[3]])?;
    let (_, _big_g) = b.emit_gamma(
        r,
        ps[5],
        &[],
        &[b_big0, b_big1],
        std::slice::from_ref(&bounded(0, 103)),
        sp,
    )?;

    let (eb_s, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, es) = b.emit_prim(
        eb_s,
        PrimOp::ArraySet,
        &[p_f64, ps[3], fg_out[0]],
        EdgeFact::typed(ZirType::Union(vec![arr_f64_t, ZirType::Atom(Some(oob))])),
        sp,
    )?;
    b.set_region_results(eb_s, &[es])?;
    let (hb_s, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f.clone())])?;
    b.set_region_results(hb_s, &[p_f64])?;
    let (_, _fs_out) = b.emit_else_handle(
        r,
        eb_s,
        &[ElseArm {
            atom: oob,
            handler: hb_s,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_f64_f),
        sp,
    )?;

    // Empty scalar ElseBody (0 nodes, 0 entry_ops) + Bool-index/Bool-val ElseHandle fallbacks!
    let (eb_emp, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(eb_emp, &[ps[3]])?;
    let (hb_emp, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f.clone())])?;
    b.set_region_results(hb_emp, &[ps[3]])?;
    let (_, _emp_out) = b.emit_else_handle(
        r,
        eb_emp,
        &[ElseArm {
            atom: oob,
            handler: hb_emp,
        }],
        None,
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;

    let (_, fb_b1) = b.emit_prim(r, PrimOp::ArrayMake, &[ps[5]], arr_bool_f.clone(), sp)?;
    let (_, fb_b2) = b.emit_prim(r, PrimOp::ArrayMake, &[ps[5]], arr_bool_f.clone(), sp)?;
    for (op, ins, body_f, out_f, fallback_v) in [
        (
            PrimOp::ArrayGet,
            vec![ps[2], ps[5]],
            EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(oob))])),
            int_f.clone(),
            ps[3],
        ),
        (
            PrimOp::ArraySet,
            vec![fb_b1, ps[5], ps[5]],
            EdgeFact::typed(ZirType::Union(vec![
                ZirType::Array(Box::new(ZirType::Bool)),
                ZirType::Atom(Some(oob)),
            ])),
            arr_bool_f.clone(),
            ps[1],
        ),
        (
            PrimOp::ArraySet,
            vec![fb_b2, ps[3], ps[5]],
            EdgeFact::typed(ZirType::Union(vec![
                ZirType::Array(Box::new(ZirType::Bool)),
                ZirType::Atom(Some(oob)),
            ])),
            arr_bool_f.clone(),
            ps[1],
        ),
    ] {
        let (eb_fb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, r_fb) = b.emit_prim(eb_fb, op, &ins, body_f, sp)?;
        b.set_region_results(eb_fb, &[r_fb])?;
        let (hb_fb, _) =
            b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f.clone())])?;
        b.set_region_results(hb_fb, &[fallback_v])?;
        let (_, _) = b.emit_else_handle(
            r,
            eb_fb,
            &[ElseArm {
                atom: oob,
                handler: hb_fb,
            }],
            None,
            &[],
            std::slice::from_ref(&out_f),
            sp,
        )?;
    }

    let (_, k0) = b.emit_const(r, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, fixed_a) = b.emit_prim(r, PrimOp::ArrayMake, &[k0, k0], arr_int_f.clone(), sp)?;
    let (eb_el, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, set_el) = b.emit_prim(
        eb_el,
        PrimOp::ArraySet,
        &[fixed_a, k0, k0],
        EdgeFact::typed(ZirType::Union(vec![
            ZirType::Array(Box::new(ZirType::Int)),
            ZirType::Atom(Some(oob)),
        ])),
        sp,
    )?;
    b.set_region_results(eb_el, &[set_el])?;
    let (hb_el, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])?;
    b.set_region_results(hb_el, &[fixed_a])?;
    let (_, _el_out) = b.emit_else_handle(
        r,
        eb_el,
        &[ElseArm {
            atom: oob,
            handler: hb_el,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_int_f),
        sp,
    )?;

    // Trivial select Gammas covering Bool, F64, F32, Atom!
    let emit_sel = |b: &mut ModuleBuilder,
                    v_f: zed_zir::ValueId,
                    v_t: zed_zir::ValueId,
                    ef: &EdgeFact|
     -> Result<zed_zir::ValueId, Box<dyn Error>> {
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(b0, &[v_f])?;
        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(b1, &[v_t])?;
        let (_, go) = b.emit_gamma(r, ps[5], &[], &[b0, b1], std::slice::from_ref(ef), sp)?;
        Ok(go[0])
    };
    let (_, a_const) = b.emit_const(r, ConstVal::Atom(ok_a), atom_f.clone(), sp)?;
    let _ = emit_sel(&mut b, ps[5], ps[5], &bool_f)?;
    let _ = emit_sel(&mut b, ps[4], fg_out[0], &f64_f)?;
    let _ = emit_sel(&mut b, ps[7], ps[7], &f32_f)?;
    let _ = emit_sel(&mut b, a_const, a_const, &atom_f)?;

    b.set_region_results(r, &[s_word])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    verify_rc_balance(&m, &rc)?;

    // Compile via BOTH JITModule and ObjectModule so both monomorphizations are covered!
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let obj = emit_module_object(
        &m,
        &rc,
        None,
        Some(&interner),
        &AotConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
            emit_main: false,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    assert!(!obj.bytes.is_empty());
    let mut ctx = RtContext::default();
    let f_arr = alloc_flat_f64_owned(&mut ctx, &[1.0, 2.0])?;
    let b_arr = ctx.heap.alloc_pvec_owned(&[&OwnedWord::bool(true)])?;
    let i_arr = alloc_flat_i64_owned(&mut ctx, &[7, 8])?;
    let out = jit.call_by_name_owned(
        f_all,
        &mut ctx,
        &[
            &f_arr,
            &b_arr,
            &i_arr,
            &OwnedWord::int(0),
            &OwnedWord::f64(3.5),
            &OwnedWord::bool(true),
            &OwnedWord::int(0),
            &OwnedWord::f64(2.0),
        ],
    )?;
    assert_eq!(
        ctx.heap.inspect_obj_tag(out.as_ref(&ctx.heap)?)?,
        ObjTag::FlatI64
    );
    for w in [f_arr, b_arr, i_arr, out] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[expect(
    unsafe_code,
    reason = "test helper wrapping alloc_flat_i64 into OwnedWord"
)]
fn alloc_flat_i64_owned(ctx: &mut RtContext, xs: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
    let raw = ctx.heap.alloc_flat_i64(xs, xs.len())?;
    // SAFETY: `raw` was freshly allocated on `ctx.heap` with refcount 1.
    Ok(unsafe { OwnedWord::from_raw_word(&ctx.heap, raw)? })
}

#[expect(
    unsafe_code,
    reason = "test helper wrapping alloc_flat_f64 into OwnedWord"
)]
fn alloc_flat_f64_owned(ctx: &mut RtContext, xs: &[f64]) -> Result<OwnedWord, Box<dyn Error>> {
    let raw = ctx.heap.alloc_flat_f64(xs, xs.len())?;
    // SAFETY: `raw` was freshly allocated on `ctx.heap` with refcount 1.
    Ok(unsafe { OwnedWord::from_raw_word(&ctx.heap, raw)? })
}

#[expect(
    unsafe_code,
    reason = "test helper wrapping alloc_closure into OwnedWord"
)]
fn alloc_closure_owned(ctx: &mut RtContext) -> Result<OwnedWord, Box<dyn Error>> {
    // SAFETY: Empty capture slice has no heap words; fresh closure belongs to `ctx.heap`.
    unsafe {
        let raw = ctx.heap.alloc_closure(0x1234, 0, &[])?;
        Ok(OwnedWord::from_raw_word(&ctx.heap, raw)?)
    }
}
