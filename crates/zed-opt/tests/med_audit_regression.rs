//! Regression tests for `OPT-3` (`nested_licm` trapping outer-guard soundness)
//! and `OPT-B-4` (`revolve_min_reps` `O(log n)` & `plan_revolve` DoS cap).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::OptLevel;
use zed_opt::ad_opt::{
    AdOptError, MAX_REVOLVE_STEPS, plan_revolve, revolve_beta, revolve_min_reps,
};
use zed_opt::loop_nest_opt::optimize_loop_nests;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ValueId, ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn dom_iv(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn pspec(fact: EdgeFact) -> ParamSpec {
    ParamSpec { fact, name: None }
}

#[test]
fn opt_3_nested_licm_refuses_non_monotonic_trapping_outer_guard() -> TestRes {
    // Outer loop: i = 0..n; if i == 1 { acc += sum_{j=0..n} (j / u) } else { acc }
    // `i == 1` is FALSE on iteration 0 and TRUE on iteration 1.
    // Guarding a hoisted trapping inner loop by `0 == 1` (false) would skip the inner
    // loop and add 0 on iteration 1 — silent miscompilation! Must be refused.
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let name = interner.intern("non_mono_guard");
    let specs = [pspec(dom_iv(0, 64)), pspec(f_int.clone())];
    let (fid, root, pv) = b.begin_function(name, &specs, true, sp)?;
    b.set_entry(fid);
    let (_, z0) = b.emit_const(root, ConstVal::Int(Int::from(0)), dom_iv(0, 0), sp)?;
    let (_, acc0) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int.clone(), sp)?;
    let (ob, op) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(dom_iv(0, 64)), pspec(f_int.clone())],
    )?;
    let (_, c1) = b.emit_const(ob, ConstVal::Int(Int::from(1)), dom_iv(1, 1), sp)?;
    // Non-monotonic guard: `iv == 1`
    let (_, eq1) = b.emit_prim(ob, PrimOp::Eq, &[op[0], c1], f_bool.clone(), sp)?;
    let (br_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_f, &[op[1]])?;
    let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    // Inner trapping loop: `sum_{j=0..n} (j / u)`
    let (_, j0) = b.emit_const(br_t, ConstVal::Int(Int::from(0)), dom_iv(0, 0), sp)?;
    let (ib, ip) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(dom_iv(0, 64)), pspec(f_int.clone())],
    )?;
    let (_, q) = b.emit_prim(ib, PrimOp::Div, &[ip[0], pv[1]], f_int.clone(), sp)?;
    let (_, a_next) = b.emit_prim(ib, PrimOp::Add, &[ip[1], q], f_int.clone(), sp)?;
    let (_, j1) = b.emit_const(ib, ConstVal::Int(Int::from(1)), dom_iv(1, 1), sp)?;
    let (_, j_next) = b.emit_prim(ib, PrimOp::Add, &[ip[0], j1], dom_iv(1, 65), sp)?;
    let (_, j_cond) = b.emit_prim(ib, PrimOp::Lt, &[j_next, pv[0]], f_bool.clone(), sp)?;
    b.set_region_results(ib, &[j_cond, j_next, a_next])?;
    let (_, th_out) = b.emit_theta(br_t, ib, &[j0, op[1]], &[dom_iv(0, 64), f_int.clone()], sp)?;
    b.set_region_results(br_t, &[th_out[1]])?;
    let (_, g_out) = b.emit_gamma(
        ob,
        eq1,
        &[],
        &[br_f, br_t],
        std::slice::from_ref(&f_int),
        sp,
    )?;
    let (_, i_next) = b.emit_prim(ob, PrimOp::Add, &[op[0], c1], dom_iv(1, 65), sp)?;
    let (_, i_cond) = b.emit_prim(ob, PrimOp::Lt, &[i_next, pv[0]], f_bool, sp)?;
    b.set_region_results(ob, &[i_cond, i_next, g_out[0]])?;
    let (_, outer_out) = b.emit_theta(root, ob, &[z0, acc0], &[dom_iv(0, 64), f_int], sp)?;
    b.set_region_results(root, &[outer_out[1]])?;

    let m = b.finish();
    validate_module(&m)?;
    let opt = optimize_loop_nests(&m, OptLevel::Release);
    validate_module(&opt.module)?;
    assert_eq!(
        opt.report.nested_reductions_hoisted, 0,
        "non-monotonic `i == 1` trapping guard must NOT be hoisted"
    );
    Ok(())
}

#[test]
fn opt_3_nested_licm_accepts_invariant_and_flipped_monotonic_trapping_guards() -> TestRes {
    // Also exercise invariant selector `u > 0` and flipped `bound > iv` branches in
    // `outer_guard_is_zero_trip_sound`.
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let name = interner.intern("inv_and_flipped_guard");
    let specs = [pspec(dom_iv(0, 64)), pspec(f_int.clone())];
    let (fid, root, pv) = b.begin_function(name, &specs, true, sp)?;
    b.set_entry(fid);
    let (_, z0) = b.emit_const(root, ConstVal::Int(Int::from(0)), dom_iv(0, 0), sp)?;
    let (_, acc0) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int.clone(), sp)?;
    let (_, inv_p) = b.emit_prim(root, PrimOp::Gt, &[pv[1], z0], f_bool.clone(), sp)?;
    let (ob, op) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(dom_iv(0, 64)), pspec(f_int.clone())],
    )?;
    let (_, c1) = b.emit_const(ob, ConstVal::Int(Int::from(1)), dom_iv(1, 1), sp)?;

    let emit_div_branch = |b: &mut ModuleBuilder, acc_v: ValueId| -> Result<_, Box<dyn Error>> {
        let (br_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(br_f, &[acc_v])?;
        let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, j0) = b.emit_const(br_t, ConstVal::Int(Int::from(0)), dom_iv(0, 0), sp)?;
        let (ib, ip) = b.create_region(
            RegionKind::ThetaBody,
            &[pspec(dom_iv(0, 64)), pspec(f_int.clone())],
        )?;
        let (_, q) = b.emit_prim(ib, PrimOp::Div, &[ip[0], pv[1]], f_int.clone(), sp)?;
        let (_, a_next) = b.emit_prim(ib, PrimOp::Add, &[ip[1], q], f_int.clone(), sp)?;
        let (_, j1) = b.emit_const(ib, ConstVal::Int(Int::from(1)), dom_iv(1, 1), sp)?;
        let (_, j_next) = b.emit_prim(ib, PrimOp::Add, &[ip[0], j1], dom_iv(1, 65), sp)?;
        let (_, j_cond) = b.emit_prim(ib, PrimOp::Lt, &[j_next, pv[0]], f_bool.clone(), sp)?;
        b.set_region_results(ib, &[j_cond, j_next, a_next])?;
        let (_, th_out) =
            b.emit_theta(br_t, ib, &[j0, acc_v], &[dom_iv(0, 64), f_int.clone()], sp)?;
        b.set_region_results(br_t, &[th_out[1]])?;
        Ok((br_f, br_t))
    };

    // Guard 1: invariant `inv_p`
    let (bf1, bt1) = emit_div_branch(&mut b, op[1])?;
    let (_, g1) = b.emit_gamma(
        ob,
        inv_p,
        &[],
        &[bf1, bt1],
        std::slice::from_ref(&f_int),
        sp,
    )?;
    // Guard 2: flipped monotonic `pv[0] > op[0]`
    let (_, gt_p) = b.emit_prim(ob, PrimOp::Gt, &[pv[0], op[0]], f_bool.clone(), sp)?;
    let (bf2, bt2) = emit_div_branch(&mut b, op[1])?;
    let (_, g2) = b.emit_gamma(ob, gt_p, &[], &[bf2, bt2], std::slice::from_ref(&f_int), sp)?;
    // Guard 3: false-arm monotonic `op[0] >= pv[0]` (runs inner loop when false, i.e. op[0] < pv[0])
    let (_, ge_p) = b.emit_prim(ob, PrimOp::Ge, &[op[0], pv[0]], f_bool.clone(), sp)?;
    let (bf3, bt3) = emit_div_branch(&mut b, op[1])?;
    let (_, g3) = b.emit_gamma(ob, ge_p, &[], &[bt3, bf3], std::slice::from_ref(&f_int), sp)?;
    let (_, c12) = b.emit_prim(ob, PrimOp::Add, &[g1[0], g2[0]], f_int.clone(), sp)?;
    let (_, comb) = b.emit_prim(ob, PrimOp::Add, &[c12, g3[0]], f_int.clone(), sp)?;
    let (_, i_next) = b.emit_prim(ob, PrimOp::Add, &[op[0], c1], dom_iv(1, 65), sp)?;
    let (_, i_cond) = b.emit_prim(ob, PrimOp::Lt, &[i_next, pv[0]], f_bool, sp)?;
    b.set_region_results(ob, &[i_cond, i_next, comb])?;
    let (_, outer_out) = b.emit_theta(root, ob, &[z0, acc0], &[dom_iv(0, 64), f_int], sp)?;
    b.set_region_results(root, &[outer_out[1]])?;

    let m = b.finish();
    validate_module(&m)?;
    let opt = optimize_loop_nests(&m, OptLevel::Release);
    validate_module(&opt.module)?;
    assert_eq!(opt.report.nested_reductions_hoisted, 3);
    assert_eq!(opt.report.nested_zero_trip_guarded, 3);
    Ok(())
}

#[test]
fn opt_3_nested_licm_covers_lt_le_and_non_monotonic_guard_edges() -> TestRes {
    // Exercises remaining `outer_guard_is_zero_trip_sound` branches in `signs.rs`:
    // `Lt` (true & flipped false), `Le` (true & flipped false), `Le` with non-invariant RHS,
    // `Gt` with non-IV loop param RHS, unary `Not` selector, and `RegionParam` selector.
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let name = interner.intern("lt_le_and_refused_guards");
    let specs = [pspec(dom_iv(0, 64)), pspec(f_int.clone())];
    let (fid, root, pv) = b.begin_function(name, &specs, true, sp)?;
    b.set_entry(fid);
    let (_, z0) = b.emit_const(root, ConstVal::Int(Int::from(0)), dom_iv(0, 0), sp)?;
    let (_, acc0) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int.clone(), sp)?;
    let (_, b0) = b.emit_const(root, ConstVal::Bool(false), f_bool.clone(), sp)?;
    let (ob, op) = b.create_region(
        RegionKind::ThetaBody,
        &[
            pspec(dom_iv(0, 64)),
            pspec(f_int.clone()),
            pspec(f_bool.clone()),
        ],
    )?;
    let (_, c1) = b.emit_const(ob, ConstVal::Int(Int::from(1)), dom_iv(1, 1), sp)?;

    let emit_guarded = |b: &mut ModuleBuilder,
                        sel: ValueId,
                        run_on_true: bool|
     -> Result<ValueId, Box<dyn Error>> {
        let (br_pass, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(br_pass, &[op[1]])?;
        let (br_loop, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, j0) = b.emit_const(br_loop, ConstVal::Int(Int::from(0)), dom_iv(0, 0), sp)?;
        let (ib, ip) = b.create_region(
            RegionKind::ThetaBody,
            &[pspec(dom_iv(0, 64)), pspec(f_int.clone())],
        )?;
        let (_, q) = b.emit_prim(ib, PrimOp::Div, &[ip[0], pv[1]], f_int.clone(), sp)?;
        let (_, a_next) = b.emit_prim(ib, PrimOp::Add, &[ip[1], q], f_int.clone(), sp)?;
        let (_, j1) = b.emit_const(ib, ConstVal::Int(Int::from(1)), dom_iv(1, 1), sp)?;
        let (_, j_next) = b.emit_prim(ib, PrimOp::Add, &[ip[0], j1], dom_iv(1, 65), sp)?;
        let (_, j_cond) = b.emit_prim(ib, PrimOp::Lt, &[j_next, pv[0]], f_bool.clone(), sp)?;
        b.set_region_results(ib, &[j_cond, j_next, a_next])?;
        let (_, th_out) = b.emit_theta(
            br_loop,
            ib,
            &[j0, op[1]],
            &[dom_iv(0, 64), f_int.clone()],
            sp,
        )?;
        b.set_region_results(br_loop, &[th_out[1]])?;
        let arms = if run_on_true {
            [br_pass, br_loop]
        } else {
            [br_loop, br_pass]
        };
        let (_, g) = b.emit_gamma(ob, sel, &[], &arms, std::slice::from_ref(&f_int), sp)?;
        Ok(g[0])
    };

    // 4 sound monotonic guards (`Lt`/`Le` on true and flipped false arms) -> hoisted.
    let (_, s_lt_t) = b.emit_prim(ob, PrimOp::Lt, &[op[0], pv[0]], f_bool.clone(), sp)?;
    let (_, s_lt_f) = b.emit_prim(ob, PrimOp::Lt, &[pv[0], op[0]], f_bool.clone(), sp)?;
    let (_, s_le_t) = b.emit_prim(ob, PrimOp::Le, &[op[0], pv[0]], f_bool.clone(), sp)?;
    let (_, s_le_f) = b.emit_prim(ob, PrimOp::Le, &[pv[0], op[0]], f_bool.clone(), sp)?;
    // 4 unsound guards (non-inv RHS, non-IV param RHS, unary `Not`, and `RegionParam`) -> refused.
    let (_, s_le_bad) = b.emit_prim(ob, PrimOp::Le, &[op[0], op[1]], f_bool.clone(), sp)?;
    let (_, s_gt_bad) = b.emit_prim(ob, PrimOp::Gt, &[pv[0], op[1]], f_bool.clone(), sp)?;
    let (_, eq1) = b.emit_prim(ob, PrimOp::Eq, &[op[0], c1], f_bool.clone(), sp)?;
    let (_, s_not) = b.emit_prim(ob, PrimOp::Not, &[eq1], f_bool.clone(), sp)?;

    let mut sum = emit_guarded(&mut b, s_lt_t, true)?;
    for (sel, on_true) in [
        (s_lt_f, false),
        (s_le_t, true),
        (s_le_f, false),
        (s_le_bad, true),
        (s_gt_bad, true),
        (s_not, true),
        (op[2], true),
    ] {
        let g = emit_guarded(&mut b, sel, on_true)?;
        sum = b
            .emit_prim(ob, PrimOp::Add, &[sum, g], f_int.clone(), sp)?
            .1;
    }
    let (_, i_next) = b.emit_prim(ob, PrimOp::Add, &[op[0], c1], dom_iv(1, 65), sp)?;
    let (_, b_next) = b.emit_prim(ob, PrimOp::Not, &[op[2]], f_bool.clone(), sp)?;
    let (_, i_cond) = b.emit_prim(ob, PrimOp::Lt, &[i_next, pv[0]], f_bool.clone(), sp)?;
    b.set_region_results(ob, &[i_cond, i_next, sum, b_next])?;
    let (_, outer_out) = b.emit_theta(
        root,
        ob,
        &[z0, acc0, b0],
        &[dom_iv(0, 64), f_int, f_bool],
        sp,
    )?;
    b.set_region_results(root, &[outer_out[1]])?;

    let m = b.finish();
    validate_module(&m)?;
    let opt = optimize_loop_nests(&m, OptLevel::Release);
    validate_module(&opt.module)?;
    assert_eq!(opt.report.nested_reductions_hoisted, 4);
    assert_eq!(opt.report.nested_zero_trip_guarded, 4);
    Ok(())
}

#[test]
fn opt_b_4_revolve_min_reps_and_plan_revolve_dos_guards() {
    // Huge `steps` with `slots = 1` previously spun O(steps) iterations (DoS).
    assert_eq!(
        revolve_min_reps(1_000_000_000_000_000, 1),
        999_999_999_999_999
    );
    // Exactness check for slots >= 2 at huge `steps`.
    for slots in [2usize, 3, 4, 8] {
        let steps = 1_000_000_000_000usize;
        let r = revolve_min_reps(steps, slots);
        assert!(revolve_beta(slots, r) >= steps);
        assert!(revolve_beta(slots, r - 1) < steps);
    }
    // `plan_revolve` fails closed above `MAX_REVOLVE_STEPS` without OOM.
    let err = plan_revolve(MAX_REVOLVE_STEPS + 1, 4).unwrap_err();
    assert_eq!(
        err,
        AdOptError::InvalidRevolveBudget {
            steps: MAX_REVOLVE_STEPS + 1,
            max_slots: 4,
        }
    );
}
