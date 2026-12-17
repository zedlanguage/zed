//! Wave P2B unit & adversarial soundness tests closing `ssa_flat_mut*.rs` to >= 95%
//! unrounded Regions, Functions, and Lines (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionId, RegionKind, ValueId, ZirType, plan_module_rc,
};

use super::super::ssa_flat_mut_tail_cond::{collect_lt_bound_from_cond, cond_proves_min_val};
use super::{detect_general_theta_ind, unwrap_load_param};
use crate::{JitConfig, JitModule, OptLevel};

type TestRes = Result<(), Box<dyn Error>>;
type BuildRes<T> = Result<T, Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn ps(f: &EdgeFact) -> ParamSpec {
    ParamSpec::new(f.clone())
}
fn int_f(lo: i64, hi: i64) -> EdgeFact {
    let iv = IntInterval::closed(Int::from(lo), Int::from(hi));
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}
fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn arr_i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn k_int(b: &mut ModuleBuilder, r: RegionId, v: i64) -> BuildRes<ValueId> {
    Ok(
        b.emit_const(r, ConstVal::Int(Int::from(v)), int_f(v, v), sp())?
            .1,
    )
}
fn k_bool(b: &mut ModuleBuilder, r: RegionId, v: bool) -> BuildRes<ValueId> {
    Ok(b.emit_const(r, ConstVal::Bool(v), bool_f(), sp())?.1)
}

#[test]
fn cond_proves_min_val_and_lt_bound_cover_all_ops_not_and_gamma_and_overflow() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (_, r, p) = b.begin_function(
        it.intern("cond_all"),
        &[
            ps(&int_f(0, 1000)),
            ps(&int_f(0, 1000)),
            ps(&int_f(0, 1000)),
        ],
        true,
        sp(),
    )?;
    let (x, y, bound) = (p[0], p[1], p[2]);
    let c0 = k_int(&mut b, r, 0)?;
    let c1 = k_int(&mut b, r, 1)?;
    let c4 = k_int(&mut b, r, 4)?;
    let cmax = k_int(&mut b, r, i64::MAX)?;
    let cneg = k_int(&mut b, r, -2)?;

    let (_, eq0_rev) = b.emit_prim(r, PrimOp::Eq, &[c0, x], bool_f(), sp())?;
    let (_, gt0) = b.emit_prim(r, PrimOp::Gt, &[x, c0], bool_f(), sp())?;
    let (_, gt_max) = b.emit_prim(r, PrimOp::Gt, &[x, cmax], bool_f(), sp())?;
    let (_, gt_other) = b.emit_prim(r, PrimOp::Gt, &[y, c0], bool_f(), sp())?;
    let (_, lt_rev) = b.emit_prim(r, PrimOp::Lt, &[c4, x], bool_f(), sp())?;
    let (_, lt_other) = b.emit_prim(r, PrimOp::Lt, &[c4, y], bool_f(), sp())?;
    let (_, ge4) = b.emit_prim(r, PrimOp::Ge, &[x, c4], bool_f(), sp())?;
    let (_, ge_other) = b.emit_prim(r, PrimOp::Ge, &[y, c4], bool_f(), sp())?;
    let (_, le_rev) = b.emit_prim(r, PrimOp::Le, &[c4, x], bool_f(), sp())?;
    let (_, le_other) = b.emit_prim(r, PrimOp::Le, &[c4, y], bool_f(), sp())?;
    let (_, le_neg) = b.emit_prim(r, PrimOp::Le, &[cneg, x], bool_f(), sp())?;
    let (_, not_lt4) = b.emit_prim(r, PrimOp::Not, &[lt_rev], bool_f(), sp())?;
    let (_, and_c) = b.emit_prim(r, PrimOp::And, &[gt0, ge4], bool_f(), sp())?;
    let (_, and_one) = b.emit_prim(r, PrimOp::And, &[gt_other, ge4], bool_f(), sp())?;
    let (_, add_comm) = b.emit_prim(r, PrimOp::Add, &[c1, x], int_f(0, 1001), sp())?;
    let (_, lt_comm) = b.emit_prim(r, PrimOp::Lt, &[add_comm, bound], bool_f(), sp())?;
    let (_, not_lt_comm) = b.emit_prim(r, PrimOp::Not, &[lt_comm], bool_f(), sp())?;

    // Short-circuit Gamma && with false branch = false, and non-matching Gamma with true branch
    let (gf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let f_val = k_bool(&mut b, gf, false)?;
    b.set_region_results(gf, &[f_val])?;
    let (gt_b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let t_val = k_bool(&mut b, gt_b, true)?;
    b.set_region_results(gt_b, &[t_val])?;
    let (_, g_and) = b.emit_gamma(r, ge4, &[], &[gf, gt_b], &[bool_f()], sp())?;
    let (gf2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let t_val2 = k_bool(&mut b, gf2, true)?;
    b.set_region_results(gf2, &[t_val2])?;
    let (gt2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let f_val2 = k_bool(&mut b, gt2, false)?;
    b.set_region_results(gt2, &[f_val2])?;
    let (_, g_not_and) = b.emit_gamma(r, ge4, &[], &[gf2, gt2], &[bool_f()], sp())?;
    let (_, add_other) = b.emit_prim(r, PrimOp::Add, &[x, c1], int_f(0, 1001), sp())?;

    b.set_region_results(r, &[x])?;
    let zir = b.finish();
    let aliases = FastHashMap::default();
    assert_eq!(
        cond_proves_min_val(&zir, &aliases, eq0_rev, false, x, 0),
        Some(1)
    );
    assert_eq!(
        cond_proves_min_val(&zir, &aliases, gt0, true, x, 0),
        Some(1)
    );
    assert_eq!(
        cond_proves_min_val(&zir, &aliases, gt_max, true, x, 0),
        None
    );
    assert_eq!(
        cond_proves_min_val(&zir, &aliases, gt_other, true, x, 0),
        None
    );
    assert_eq!(
        cond_proves_min_val(&zir, &aliases, lt_rev, true, x, 0),
        Some(5)
    );
    assert_eq!(
        cond_proves_min_val(&zir, &aliases, lt_other, true, x, 0),
        None
    );
    assert_eq!(
        cond_proves_min_val(&zir, &aliases, ge4, true, x, 0),
        Some(4)
    );
    assert_eq!(
        cond_proves_min_val(&zir, &aliases, ge_other, true, x, 0),
        None
    );
    assert_eq!(
        cond_proves_min_val(&zir, &aliases, le_rev, true, x, 0),
        Some(4)
    );
    assert_eq!(
        cond_proves_min_val(&zir, &aliases, le_other, true, x, 0),
        None
    );
    assert_eq!(
        cond_proves_min_val(&zir, &aliases, le_neg, true, x, 0),
        None
    );
    assert_eq!(
        cond_proves_min_val(&zir, &aliases, not_lt4, false, x, 0),
        Some(5)
    );
    assert_eq!(
        cond_proves_min_val(&zir, &aliases, and_c, true, x, 0),
        Some(4)
    );
    assert_eq!(
        cond_proves_min_val(&zir, &aliases, and_one, true, x, 0),
        Some(4)
    );
    assert_eq!(
        cond_proves_min_val(&zir, &aliases, g_and[0], true, x, 0),
        Some(4)
    );
    assert_eq!(
        cond_proves_min_val(&zir, &aliases, g_not_and[0], true, x, 0),
        None
    );
    assert_eq!(
        cond_proves_min_val(&zir, &aliases, add_other, true, x, 0),
        None
    );
    assert_eq!(cond_proves_min_val(&zir, &aliases, ge4, true, x, 6), None);

    let mut nonneg = FastHashSet::default();
    nonneg.insert(x);
    nonneg.insert(add_comm);
    let in_b = FastHashSet::default();
    let mut out = Vec::new();
    collect_lt_bound_from_cond(
        &zir,
        &aliases,
        &nonneg,
        &in_b,
        not_lt_comm,
        false,
        bound,
        &mut out,
        0,
    );
    assert!(out.contains(&(add_comm, 0)) && out.contains(&(x, 1)));
    Ok(())
}

/// Builds a `Theta` loop with configurable `step` (`+2`, `-1`, `-2`, etc.) and exit cmp,
/// writing `arr[iv] = iv + 10` and returning `arr[0] + arr[len - 1]`.
fn build_general_theta_mod(
    it: &mut Interner,
    step: i64,
    op: PrimOp,
    rev_cmp: bool,
    checks_next: bool,
) -> BuildRes<zed_zir::ZirModule> {
    let mut b = ModuleBuilder::new();
    let (_, r, p) = b.begin_function(
        it.intern("run"),
        &[ps(&int_f(-4, 20)), ps(&int_f(-4, 20))],
        true,
        sp(),
    )?;
    let (init_iv, bound) = (p[0], p[1]);
    let mut elems = Vec::new();
    for v in 0..8i64 {
        elems.push(k_int(&mut b, r, v)?);
    }
    let (_, arr0) = b.emit_prim(r, PrimOp::ArrayMake, &elems, arr_i64_f(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ps(&int_f(-4, 20)), ps(&int_f(-4, 20)), ps(&arr_i64_f())],
    )?;
    let (_, lp_iv) = b.emit_load_param(tb, 0, int_f(-4, 20), sp())?;
    let (_, lp_b) = b.emit_load_param(tb, 1, int_f(-4, 20), sp())?;
    let c10 = k_int(&mut b, tb, 10)?;
    let (_, val) = b.emit_prim(tb, PrimOp::Add, &[lp_iv, c10], int_f(0, 40), sp())?;
    let (_, set_v) = b.emit_prim(
        tb,
        PrimOp::ArraySet,
        &[tp[2], lp_iv, val],
        arr_i64_f(),
        sp(),
    )?;
    let arr1 = [set_v];
    let step_abs = k_int(&mut b, tb, step.abs())?;
    let next_iv = if step >= 0 {
        b.emit_prim(tb, PrimOp::Add, &[lp_iv, step_abs], int_f(-4, 40), sp())?
            .1
    } else {
        b.emit_prim(tb, PrimOp::Sub, &[lp_iv, step_abs], int_f(-20, 20), sp())?
            .1
    };
    let lhs_v = if checks_next { next_iv } else { lp_iv };
    let (ca, cb) = if rev_cmp {
        (lp_b, lhs_v)
    } else {
        (lhs_v, lp_b)
    };
    let (_, cont) = b.emit_prim(tb, op, &[ca, cb], bool_f(), sp())?;
    b.set_region_results(tb, &[cont, next_iv, tp[1], arr1[0]])?;
    let (gb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, t_out) = b.emit_theta(
        gb,
        tb,
        &[init_iv, bound, arr0],
        &[int_f(-4, 20), int_f(-4, 20), arr_i64_f()],
        sp(),
    )?;
    let c0 = k_int(&mut b, gb, 0)?;
    let c7 = k_int(&mut b, gb, 7)?;
    let (_, g0) = b.emit_prim(gb, PrimOp::ArrayGet, &[t_out[2], c0], int_f(0, 100), sp())?;
    let (_, g7) = b.emit_prim(gb, PrimOp::ArrayGet, &[t_out[2], c7], int_f(0, 100), sp())?;
    let (_, sum) = b.emit_prim(gb, PrimOp::Add, &[g0, g7], int_f(0, 200), sp())?;
    b.set_region_results(gb, &[sum])?;
    let (gh, _) = b.create_region(RegionKind::ElseHandler, &[ps(&EdgeFact::unknown())])?;
    let cz = k_int(&mut b, gh, -1)?;
    b.set_region_results(gh, &[cz])?;
    let (_, fin) = b.emit_else_handle(
        r,
        gb,
        &[ElseArm {
            atom: it.intern("outOfBounds"),
            handler: gh,
        }],
        None,
        &[],
        &[int_f(-1, 200)],
        sp(),
    )?;
    b.set_region_results(r, &fin)?;
    Ok(b.finish())
}

#[test]
fn general_theta_strided_and_decrementing_bce_execute_with_parity() -> TestRes {
    let cases = [
        (2, PrimOp::Lt, false, true, 0, 8, 17),
        (2, PrimOp::Gt, true, false, 0, 6, 17),
        (-1, PrimOp::Gt, false, true, 7, 0, 17),
        (-1, PrimOp::Ge, false, false, 7, 1, 27),
        (-2, PrimOp::Lt, true, true, 7, 0, 17),
        (-1, PrimOp::Le, true, false, 7, 1, 27),
        (-1, PrimOp::Ne, false, true, 7, 0, 17),
        (-1, PrimOp::Ne, true, false, 7, 0, 27),
        // Conservative failing preheader (step=-3, Gt, cn=false, bnd=1 < min_b=2) falls back cleanly!
        (-3, PrimOp::Gt, false, false, 7, 1, 17),
    ];
    for (step, op, rev, cn, s, bnd, want) in cases {
        let mut it = Interner::new();
        let zir = build_general_theta_mod(&mut it, step, op, rev, cn)?;
        let rc = plan_module_rc(&zir)?;
        let jit_ref = JitModule::compile(
            &zir,
            &rc,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: false,
                atoms: crate::AtomTable::from_interner(&mut it),
            },
        )?;
        let jit = JitModule::compile(
            &zir,
            &rc,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms: crate::AtomTable::from_interner(&mut it),
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let (sw, bw) = (OwnedWord::int(s), OwnedWord::int(bnd));
        let ref_out = jit_ref.call_by_name_owned(it.intern("run"), &mut ctx, &[&sw, &bw])?;
        let out = jit.call_by_name_owned(it.intern("run"), &mut ctx, &[&sw, &bw])?;
        assert_eq!(
            out.as_int(),
            ref_out.as_int(),
            "Pre-PE vs Post-PE mismatch: step={step} op={op:?} rev={rev} cn={cn} s={s} bnd={bnd} want={want}"
        );
        assert_eq!(
            out.as_int(),
            Some(want),
            "unexpected result: step={step} op={op:?}"
        );
        let _ = ctx.heap.release(ref_out);
        for w in [out, sw, bw] {
            let _ = ctx.heap.release(w);
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    // Also exercise FlatF64 decrementing Theta BCE (hits ObjTag::FlatF64 => ValRepr::UnboxedF64).
    {
        let mut it = Interner::new();
        let mut b = ModuleBuilder::new();
        let f64_f = EdgeFact::typed(ZirType::F64);
        let af_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
        let (_, r, p) = b.begin_function(
            it.intern("f64_decr"),
            &[ps(&int_f(0, 8)), ps(&int_f(0, 8))],
            true,
            sp(),
        )?;
        let mut elems = Vec::new();
        for i in 0..4u32 {
            elems.push(
                b.emit_const(
                    r,
                    ConstVal::F64(zed_num::CanonF64::new(f64::from(i))),
                    f64_f.clone(),
                    sp(),
                )?
                .1,
            );
        }
        let (_, a0) = b.emit_prim(r, PrimOp::ArrayMake, &elems, af_f.clone(), sp())?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ps(&int_f(0, 8)), ps(&int_f(0, 8)), ps(&af_f)],
        )?;
        let fv = b
            .emit_const(
                tb,
                ConstVal::F64(zed_num::CanonF64::new(2.5)),
                f64_f.clone(),
                sp(),
            )?
            .1;
        let (_, a1) = b.emit_prim(
            tb,
            PrimOp::ArraySet,
            &[tp[2], tp[0], fv],
            af_f.clone(),
            sp(),
        )?;
        let c1 = k_int(&mut b, tb, 1)?;
        let (_, nx) = b.emit_prim(tb, PrimOp::Sub, &[tp[0], c1], int_f(-2, 8), sp())?;
        let (_, go) = b.emit_prim(tb, PrimOp::Ge, &[nx, tp[1]], bool_f(), sp())?;
        b.set_region_results(tb, &[go, nx, tp[1], a1])?;
        let (_, tout) = b.emit_theta(
            r,
            tb,
            &[p[0], p[1], a0],
            &[int_f(0, 8), int_f(0, 8), af_f.clone()],
            sp(),
        )?;
        let c0 = k_int(&mut b, r, 0)?;
        let (_, g0) = b.emit_prim(r, PrimOp::ArrayGet, &[tout[2], c0], f64_f.clone(), sp())?;
        b.set_region_results(r, &[g0])?;
        let zir = b.finish();
        let rc = plan_module_rc(&zir)?;
        let jit = JitModule::compile(
            &zir,
            &rc,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                ..Default::default()
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let (sw, bw) = (OwnedWord::int(3), OwnedWord::int(0));
        let out = jit.call_by_name_owned(it.intern("f64_decr"), &mut ctx, &[&sw, &bw])?;
        assert_eq!(out.as_f64(), Some(2.5));
        for w in [out, sw, bw] {
            let _ = ctx.heap.release(w);
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
fn detect_general_theta_ind_rejects_bad_steps_and_unwraps_load_param() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (_, r, p) = b.begin_function(it.intern("bad"), &[ps(&int_f(0, 10))], true, sp())?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ps(&int_f(0, 10))])?;
    let (_, lp) = b.emit_load_param(tb, 0, int_f(0, 10), sp())?;
    let big = k_int(&mut b, tb, 2048)?;
    let (_, next) = b.emit_prim(tb, PrimOp::Add, &[lp, big], int_f(0, 3000), sp())?;
    let (_, cond) = b.emit_prim(tb, PrimOp::Lt, &[next, big], bool_f(), sp())?;
    b.set_region_results(tb, &[cond, next])?;
    let (_, out) = b.emit_theta(r, tb, &[p[0]], &[int_f(0, 10)], sp())?;
    b.set_region_results(r, &out)?;
    // Second theta with RegionParam cond (hits non-NodeOutput cond bailout)
    let (tb2, tp2) = b.create_region(RegionKind::ThetaBody, &[ps(&bool_f())])?;
    b.set_region_results(tb2, &[tp2[0], tp2[0]])?;
    let fb2 = k_bool(&mut b, r, false)?;
    let (_, _o2) = b.emit_theta(r, tb2, &[fb2], &[bool_f()], sp())?;
    // Third theta with wrong-direction cmp (step=+2, Gt on lhs -> hits `_ => continue`)
    let (tb3, tp3) = b.create_region(RegionKind::ThetaBody, &[ps(&int_f(0, 10))])?;
    let c2_3 = k_int(&mut b, tb3, 2)?;
    let (_, nx3) = b.emit_prim(tb3, PrimOp::Add, &[tp3[0], c2_3], int_f(0, 12), sp())?;
    let (_, gt3) = b.emit_prim(tb3, PrimOp::Gt, &[nx3, c2_3], bool_f(), sp())?;
    b.set_region_results(tb3, &[gt3, nx3])?;
    let (_, _o3) = b.emit_theta(r, tb3, &[p[0]], &[int_f(0, 10)], sp())?;
    let zir = b.finish();
    assert_eq!(unwrap_load_param(&zir, lp), tp[0]);
    assert!(detect_general_theta_ind(&zir, tb, &tp).is_none());
    assert!(detect_general_theta_ind(&zir, tb2, &tp2).is_none());
    assert!(detect_general_theta_ind(&zir, tb3, &tp3).is_none());
    Ok(())
}

#[path = "ssa_flat_mut_p2b_tail_tests.rs"]
mod tail_part;
