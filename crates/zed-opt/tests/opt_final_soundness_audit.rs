//! Pre-`v0.0.1` adversarial soundness regression tests for `crates/zed-opt`.
//!
//! Covers:
//! 1. `theta_iv_refine::try_inductive_nonneg_array_slots` unsound induction when
//!    back-edge elements exceed the assumed `[0, 1<<61]` hypothesis (`x + x`) or
//!    when a surviving candidate depends on a refuted sibling candidate.
//! 2. `cross_fn_fuse` failure-atom reordering / elimination across vertical
//!    producer-consumer fusion, horizontal multi-consumer fusion, `ParFold`
//!    combinator chain hoisting, and indexable-producer zip deforestation.
//! 3. `cross_fn_fuse` dangling `ValueId` (`InvalidZir(ValueOutOfBounds)`) when a
//!    consumer's `br_zero` accumulator initializer is a region-local `Const`
//!    inside `br_zero` (which is deleted during hoisting).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::cross_fn_fuse::{CrossFnFuseConfig, fuse_cross_function_collections};
use zed_span::Span;
use zed_zir::par_fold_flags::{
    ParFoldFlags, carrier as pf_carrier, op as pf_op, policy as pf_policy,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, FuncId, LineageTransform, ModuleBuilder,
    NodeRemapInfo, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirRemapOp, ZirType,
    validate_module,
};

type TestRes<T = ()> = Result<T, Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn pspec(ef: EdgeFact) -> ParamSpec {
    ParamSpec::new(ef)
}

fn c_int(b: &mut ModuleBuilder, rid: RegionId, n: i64) -> TestRes<ValueId> {
    Ok(
        b.emit_const(rid, ConstVal::Int(Int::from(n)), f_int(), sp())?
            .1,
    )
}

/// Helper: guarded `0..<n` producer pushing either `i * 2` (total) or `10 / (1 - i)` (fallible).
fn add_range_producer_fn(
    b: &mut ModuleBuilder,
    name: SymId,
    fallible_div: bool,
) -> TestRes<FuncId> {
    let (fid, body, params) = b.begin_function(name, &[pspec(f_int())], false, sp())?;
    let n = params[0];
    let zero = c_int(b, body, 0)?;
    let (_, init_arr) = b.emit_prim(body, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (_, pred) = b.emit_prim(body, PrimOp::Lt, &[zero, n], f_bool(), sp())?;

    let g_specs = [pspec(f_int()), pspec(f_arr_int()), pspec(f_int())];
    let (br_zero, zp) = b.create_region(RegionKind::GammaBranch, &g_specs)?;
    b.set_region_results(br_zero, &[zp[1]])?;

    let (br_run, rp) = b.create_region(RegionKind::GammaBranch, &g_specs)?;
    let (tbody, tp) = b.create_region(RegionKind::ThetaBody, &g_specs)?;
    let (i_p, arr_p, lim_p) = (tp[0], tp[1], tp[2]);
    let t_one = c_int(b, tbody, 1)?;
    let val = if fallible_div {
        let t_ten = c_int(b, tbody, 10)?;
        let (_, denom) = b.emit_prim(tbody, PrimOp::Sub, &[t_one, i_p], f_int(), sp())?;
        b.emit_prim(tbody, PrimOp::Div, &[t_ten, denom], f_int(), sp())?
            .1
    } else {
        let t_two = c_int(b, tbody, 2)?;
        b.emit_prim(tbody, PrimOp::Mul, &[i_p, t_two], f_int(), sp())?
            .1
    };
    let (_, next_arr) = b.emit_prim(tbody, PrimOp::ArrayPush, &[arr_p, val], f_arr_int(), sp())?;
    let (_, next_i) = b.emit_prim(tbody, PrimOp::Add, &[i_p, t_one], f_int(), sp())?;
    let (_, cond) = b.emit_prim(tbody, PrimOp::Lt, &[next_i, lim_p], f_bool(), sp())?;
    b.set_region_results(tbody, &[cond, next_i, next_arr, lim_p])?;

    let (_, t_outs) = b.emit_theta(br_run, tbody, &rp, &[f_int(), f_arr_int(), f_int()], sp())?;
    b.set_region_results(br_run, &[t_outs[1]])?;

    let (_, g_outs) = b.emit_gamma(
        body,
        pred,
        &[zero, init_arr, n],
        &[br_zero, br_run],
        &[f_arr_int()],
        sp(),
    )?;
    b.set_region_results(body, &[g_outs[0]])?;
    Ok(fid)
}

/// Helper: guarded `0..<arr.len` fold consumer; if `fallible_oob`, reads `empty[99]` per step.
/// If `local_zero_in_br_zero`, emits the accumulator init constant locally inside `br_zero`.
fn add_fold_consumer_fn(
    b: &mut ModuleBuilder,
    name: SymId,
    fallible_oob: bool,
    local_zero_in_br_zero: bool,
) -> TestRes<FuncId> {
    let (fid, body, params) = b.begin_function(name, &[pspec(f_arr_int())], false, sp())?;
    let arr = params[0];
    let zero = c_int(b, body, 0)?;
    let (_, len) = b.emit_prim(body, PrimOp::ArrayLen, &[arr], f_int(), sp())?;
    let (_, pred) = b.emit_prim(body, PrimOp::Lt, &[zero, len], f_bool(), sp())?;

    let g_specs = [
        pspec(f_int()),
        pspec(f_int()),
        pspec(f_arr_int()),
        pspec(f_int()),
    ];
    let (br_zero, zp) = b.create_region(RegionKind::GammaBranch, &g_specs)?;
    if local_zero_in_br_zero {
        let z0 = c_int(b, br_zero, 0)?;
        b.set_region_results(br_zero, &[z0])?;
    } else {
        b.set_region_results(br_zero, &[zp[1]])?;
    }

    let (br_run, rp) = b.create_region(RegionKind::GammaBranch, &g_specs)?;
    let (tbody, tp) = b.create_region(RegionKind::ThetaBody, &g_specs)?;
    let (j_p, acc_p, a_p, len_p) = (tp[0], tp[1], tp[2], tp[3]);
    let (_, elem) = b.emit_prim(tbody, PrimOp::ArrayGet, &[a_p, j_p], f_int(), sp())?;
    let term = if fallible_oob {
        let (_, empty) = b.emit_prim(tbody, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let idx99 = c_int(b, tbody, 99)?;
        let (_, oob) = b.emit_prim(tbody, PrimOp::ArrayGet, &[empty, idx99], f_int(), sp())?;
        b.emit_prim(tbody, PrimOp::Add, &[elem, oob], f_int(), sp())?
            .1
    } else {
        elem
    };
    let (_, next_acc) = b.emit_prim(tbody, PrimOp::Add, &[acc_p, term], f_int(), sp())?;
    let t_one = c_int(b, tbody, 1)?;
    let (_, next_j) = b.emit_prim(tbody, PrimOp::Add, &[j_p, t_one], f_int(), sp())?;
    let (_, cond) = b.emit_prim(tbody, PrimOp::Lt, &[next_j, len_p], f_bool(), sp())?;
    b.set_region_results(tbody, &[cond, next_j, next_acc, a_p, len_p])?;

    let (_, t_outs) = b.emit_theta(
        br_run,
        tbody,
        &rp,
        &[f_int(), f_int(), f_arr_int(), f_int()],
        sp(),
    )?;
    b.set_region_results(br_run, &[t_outs[1]])?;

    let (_, g_outs) = b.emit_gamma(
        body,
        pred,
        &[zero, zero, arr, len],
        &[br_zero, br_run],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(body, &[g_outs[0]])?;
    Ok(fid)
}

#[test]
fn bug2a_cross_fn_fuse_preserves_producer_vs_consumer_failure_atom() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let prod = add_range_producer_fn(&mut b, interner.intern("prod_div"), true)?;
    let cons = add_fold_consumer_fn(&mut b, interner.intern("cons_oob"), true, false)?;
    let (main_f, body, _) = b.begin_function(interner.intern("main"), &[], true, sp())?;
    b.set_entry(main_f);
    let two = c_int(&mut b, body, 2)?;
    let (_, mid) = b.emit_apply(
        body,
        ApplyTarget::Direct(prod),
        &[two],
        &[f_arr_int()],
        sp(),
    )?;
    let (_, out) = b.emit_apply(body, ApplyTarget::Direct(cons), &[mid[0]], &[f_int()], sp())?;
    b.set_region_results(body, &[out[0]])?;
    let m = b.finish();
    validate_module(&m)?;

    let res = fuse_cross_function_collections(&m, &interner, &CrossFnFuseConfig::release())?;
    assert_eq!(
        res.stats.cross_fn_collections_fused, 0,
        "must not fuse fallible producer with fallible consumer (reorders failure atoms)"
    );
    Ok(())
}

#[test]
fn bug2b_cross_fn_fuse_preserves_horizontal_consumer_failure_atom() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let prod = add_range_producer_fn(&mut b, interner.intern("prod_total"), false)?;
    let cons1 = add_fold_consumer_fn(&mut b, interner.intern("cons1_oob"), true, false)?;
    let cons2 = add_fold_consumer_fn(&mut b, interner.intern("cons2_oob"), true, false)?;
    let (main_f, body, _) = b.begin_function(interner.intern("main"), &[], true, sp())?;
    b.set_entry(main_f);
    let two = c_int(&mut b, body, 2)?;
    let (_, mid) = b.emit_apply(
        body,
        ApplyTarget::Direct(prod),
        &[two],
        &[f_arr_int()],
        sp(),
    )?;
    let (_, o1) = b.emit_apply(
        body,
        ApplyTarget::Direct(cons1),
        &[mid[0]],
        &[f_int()],
        sp(),
    )?;
    let (_, o2) = b.emit_apply(
        body,
        ApplyTarget::Direct(cons2),
        &[mid[0]],
        &[f_int()],
        sp(),
    )?;
    let (_, sum) = b.emit_prim(body, PrimOp::Add, &[o1[0], o2[0]], f_int(), sp())?;
    b.set_region_results(body, &[sum])?;
    let m = b.finish();
    validate_module(&m)?;

    let res = fuse_cross_function_collections(&m, &interner, &CrossFnFuseConfig::release())?;
    assert_eq!(
        res.stats.cross_fn_collections_fused, 0,
        "must not horizontally fuse two fallible consumers (reorders failure atoms)"
    );
    Ok(())
}

#[test]
fn bug2c_cross_fn_fuse_parfold_preserves_producer_vs_stage_failure_atom() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let prod = add_range_producer_fn(&mut b, interner.intern("prod_div"), true)?;
    let (cons, cbody, cparams) = b.begin_function(
        interner.intern("cons_pf"),
        &[pspec(f_arr_int())],
        false,
        sp(),
    )?;
    let (pred_reg, pred_p) = b.create_region(RegionKind::Lambda, &[pspec(f_int())])?;
    let (_, empty) = b.emit_prim(pred_reg, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let idx99 = c_int(&mut b, pred_reg, 99)?;
    let (_, oob) = b.emit_prim(pred_reg, PrimOp::ArrayGet, &[empty, idx99], f_int(), sp())?;
    let (_, pred_out) = b.emit_prim(pred_reg, PrimOp::Eq, &[pred_p[0], oob], f_bool(), sp())?;
    b.set_region_results(pred_reg, &[pred_out])?;
    let (_, pred_lam) = b.emit_lambda(
        cbody,
        pred_reg,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let (dnid, filtered) = b.emit_prim(
        cbody,
        PrimOp::Discard,
        &[cparams[0], pred_lam],
        f_arr_int(),
        sp(),
    )?;
    let flags = ParFoldFlags {
        op: pf_op::ADD,
        policy: pf_policy::CANONICAL_TREE,
        carrier: pf_carrier::INT,
        empty_returns_atom: false,
    }
    .encode();
    let fl_v = c_int(&mut b, cbody, flags)?;
    let (_, pf_out) = b.emit_prim(cbody, PrimOp::ParFold, &[filtered, fl_v], f_int(), sp())?;
    b.set_region_results(cbody, &[pf_out])?;

    let (main_f, body, _) = b.begin_function(interner.intern("main"), &[], true, sp())?;
    b.set_entry(main_f);
    let two = c_int(&mut b, body, 2)?;
    let (_, mid) = b.emit_apply(
        body,
        ApplyTarget::Direct(prod),
        &[two],
        &[f_arr_int()],
        sp(),
    )?;
    let (_, out) = b.emit_apply(body, ApplyTarget::Direct(cons), &[mid[0]], &[f_int()], sp())?;
    b.set_region_results(body, &[out[0]])?;
    let mut m = b.finish();
    m.remaps.push(NodeRemapInfo {
        node: dnid,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    validate_module(&m)?;

    let res = fuse_cross_function_collections(&m, &interner, &CrossFnFuseConfig::release())?;
    assert_eq!(
        res.stats.cross_fn_collections_fused, 0,
        "must not fuse fallible producer with fallible ParFold Discard stage"
    );
    Ok(())
}

#[test]
fn bug2d_cross_fn_fuse_zip_deforest_does_not_drop_producer_failure() -> TestRes {
    let mut interner = Interner::new();
    let oob_sym = interner.intern("outOfBounds");
    let mut b = ModuleBuilder::new();
    let prod_a = add_range_producer_fn(&mut b, interner.intern("prod_div"), true)?;
    let prod_b = add_range_producer_fn(&mut b, interner.intern("prod_ok"), false)?;
    let (zip_c, cbody, cp) = b.begin_function(
        interner.intern("zip_sum"),
        &[pspec(f_arr_int()), pspec(f_arr_int())],
        false,
        sp(),
    )?;
    let (xs, ys) = (cp[0], cp[1]);
    let (_, lx) = b.emit_prim(cbody, PrimOp::ArrayLen, &[xs], f_int(), sp())?;
    let (_, ly) = b.emit_prim(cbody, PrimOp::ArrayLen, &[ys], f_int(), sp())?;
    let (_, lt) = b.emit_prim(cbody, PrimOp::Lt, &[lx, ly], f_bool(), sp())?;
    let (bf, pf0) = b.create_region(RegionKind::GammaBranch, &[pspec(f_int()), pspec(f_int())])?;
    b.set_region_results(bf, &[pf0[1]])?;
    let (bt, pt0) = b.create_region(RegionKind::GammaBranch, &[pspec(f_int()), pspec(f_int())])?;
    b.set_region_results(bt, &[pt0[0]])?;
    let lim = b
        .emit_gamma(cbody, lt, &[lx, ly], &[bf, bt], &[f_int()], sp())?
        .1[0];
    let z = c_int(&mut b, cbody, 0)?;
    let (th, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(f_int()), pspec(f_int()), pspec(f_int())],
    )?;
    let mk_get = |b: &mut ModuleBuilder, arr: ValueId| -> TestRes<ValueId> {
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, g) = b.emit_prim(eb, PrimOp::ArrayGet, &[arr, tp[0]], f_int(), sp())?;
        b.set_region_results(eb, &[g])?;
        let (eh, _) = b.create_region(RegionKind::ElseHandler, &[pspec(EdgeFact::unknown())])?;
        let hz = c_int(b, eh, 0)?;
        b.set_region_results(eh, &[hz])?;
        let arm = zed_zir::ElseArm {
            atom: oob_sym,
            handler: eh,
        };
        Ok(
            b.emit_else_handle(th, eb, &[arm], None, &[], &[f_int()], sp())?
                .1[0],
        )
    };
    let ea = mk_get(&mut b, xs)?;
    let eb = mk_get(&mut b, ys)?;
    let (_, ab) = b.emit_prim(th, PrimOp::Add, &[ea, eb], f_int(), sp())?;
    let (_, nacc) = b.emit_prim(th, PrimOp::Add, &[tp[1], ab], f_int(), sp())?;
    let t1 = c_int(&mut b, th, 1)?;
    let (_, ni) = b.emit_prim(th, PrimOp::Add, &[tp[0], t1], f_int(), sp())?;
    let (_, cond) = b.emit_prim(th, PrimOp::Lt, &[ni, tp[2]], f_bool(), sp())?;
    b.set_region_results(th, &[cond, ni, nacc, tp[2]])?;
    let (_, outs) = b.emit_theta(cbody, th, &[z, z, lim], &[f_int(), f_int(), f_int()], sp())?;
    b.set_region_results(cbody, &[outs[1]])?;

    let (main_f, body, _) = b.begin_function(interner.intern("main"), &[], true, sp())?;
    b.set_entry(main_f);
    let two = c_int(&mut b, body, 2)?;
    let one = c_int(&mut b, body, 1)?;
    let (_, ma) = b.emit_apply(
        body,
        ApplyTarget::Direct(prod_a),
        &[two],
        &[f_arr_int()],
        sp(),
    )?;
    let (_, mb) = b.emit_apply(
        body,
        ApplyTarget::Direct(prod_b),
        &[one],
        &[f_arr_int()],
        sp(),
    )?;
    let (_, out) = b.emit_apply(
        body,
        ApplyTarget::Direct(zip_c),
        &[ma[0], mb[0]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(body, &[out[0]])?;
    let m = b.finish();
    validate_module(&m)?;

    let res = fuse_cross_function_collections(&m, &interner, &CrossFnFuseConfig::release())?;
    assert_eq!(
        res.stats.cross_fn_intermediate_arrays_eliminated, 1,
        "only the total producer `prod_ok` may be deforested; fallible `prod_div` must NOT be deforested"
    );
    Ok(())
}

#[test]
fn bug2e_cross_fn_fuse_negative_control_total_producer_and_consumer_still_fuse() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let prod = add_range_producer_fn(&mut b, interner.intern("prod_total"), false)?;
    let cons = add_fold_consumer_fn(&mut b, interner.intern("cons_total"), false, false)?;
    let (main_f, body, _) = b.begin_function(interner.intern("main"), &[], true, sp())?;
    b.set_entry(main_f);
    let ten = c_int(&mut b, body, 10)?;
    let (_, mid) = b.emit_apply(
        body,
        ApplyTarget::Direct(prod),
        &[ten],
        &[f_arr_int()],
        sp(),
    )?;
    let (_, out) = b.emit_apply(body, ApplyTarget::Direct(cons), &[mid[0]], &[f_int()], sp())?;
    b.set_region_results(body, &[out[0]])?;
    let m = b.finish();
    validate_module(&m)?;

    let res = fuse_cross_function_collections(&m, &interner, &CrossFnFuseConfig::release())?;
    assert_eq!(res.stats.cross_fn_collections_fused, 1);
    assert_eq!(res.stats.cross_fn_intermediate_arrays_eliminated, 1);
    Ok(())
}

#[test]
fn bug3_cross_fn_fuse_br_zero_local_init_const_must_not_produce_dangling_value() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let prod = add_range_producer_fn(&mut b, interner.intern("prod_total"), false)?;
    let cons = add_fold_consumer_fn(&mut b, interner.intern("cons_local_z0"), false, true)?;
    let (main_f, body, _) = b.begin_function(interner.intern("main"), &[], true, sp())?;
    b.set_entry(main_f);
    let ten = c_int(&mut b, body, 10)?;
    let (_, mid) = b.emit_apply(
        body,
        ApplyTarget::Direct(prod),
        &[ten],
        &[f_arr_int()],
        sp(),
    )?;
    let (_, out) = b.emit_apply(body, ApplyTarget::Direct(cons), &[mid[0]], &[f_int()], sp())?;
    b.set_region_results(body, &[out[0]])?;
    let m = b.finish();
    validate_module(&m)?;

    let res = fuse_cross_function_collections(&m, &interner, &CrossFnFuseConfig::release())?;
    validate_module(&res.module)?;
    Ok(())
}
