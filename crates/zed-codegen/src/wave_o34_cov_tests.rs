//! Targeted Wave O34 coverage & negative-control tests:
//! - `ssa_flat_mut_tail_cond.rs` & `ssa_flat_mut_tail_bce.rs` monotone predecessor slack BCE
//! - `ssa_flat_mut_unswitch.rs`, `ssa_flat_mut_bce.rs`, `ssa_flat_else.rs`, `ssa_ctrl.rs`
//!   preheader loop unswitching (FlatI64 & FlatF64 fast paths, shared-RC & OOB cold fallbacks,
//!   multi-array `band` chain, and fueled non-unswitched path)
//! - `ssa_slp.rs` `atoms_ptr_val()` `GlobalValue` deduplication

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::RtContext;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionId, RegionKind, ValueId, ZirModule, ZirType,
};

use super::ssa_flat_mut_bce::HoistedMutFlatTable;
use super::ssa_flat_mut_tail_cond::collect_lt_bound_from_cond;
use crate::jit::{JitConfig, JitModule};
use crate::{FuelLimits, OptLevel};

pub(super) type TestRes = Result<(), Box<dyn std::error::Error>>;
type ZRes = Result<ValueId, zed_zir::ZirError>;

pub(super) fn sp() -> Span {
    Span::synthetic()
}
pub(super) fn ps(f: &EdgeFact) -> ParamSpec {
    ParamSpec {
        name: None,
        fact: f.clone(),
    }
}
pub(super) fn i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(-1_000_000),
        Int::from(1_000_000),
    )))
}
pub(super) fn nn_i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(1_000_000),
    )))
}
pub(super) fn f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
pub(super) fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
pub(super) fn arr_i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
pub(super) fn arr_f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}
pub(super) fn konst(b: &mut ModuleBuilder, r: RegionId, n: i64) -> ZRes {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(n)), i64_f(), sp())?
        .1)
}

pub(super) fn run_jit_i64(zir: &ZirModule, fuel: Option<u64>) -> i64 {
    let rc = zed_zir::plan_module_rc(zir).expect("rc");
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        ..JitConfig::default()
    };
    let eng = match fuel {
        Some(lim) => {
            let mut fl = FuelLimits::default();
            for (fid, _) in zir.funcs.iter_enumerated() {
                fl.insert(fid, lim);
            }
            JitModule::compile_with_fuel(zir, &rc, cfg, &fl).expect("jit fueled")
        }
        None => JitModule::compile(zir, &rc, cfg).expect("jit"),
    };
    let mut ctx = RtContext::default();
    let v = eng
        .call_entry_owned(&mut ctx)
        .expect("run")
        .as_int()
        .expect("i64");
    assert_eq!(ctx.heap.live_objects(), 0, "leaked heap objects");
    v
}
pub(super) fn run_jit_f64(zir: &ZirModule) -> f64 {
    let rc = zed_zir::plan_module_rc(zir).expect("rc");
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        ..JitConfig::default()
    };
    let eng = JitModule::compile(zir, &rc, cfg).expect("jit");
    let mut ctx = RtContext::default();
    let v = eng
        .call_entry_owned(&mut ctx)
        .expect("run")
        .as_f64()
        .expect("f64");
    assert_eq!(ctx.heap.live_objects(), 0, "leaked heap objects");
    v
}

pub(super) fn emit_else(
    b: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    ins: &[ValueId],
    _in_f: &[EdgeFact],
    out_f: EdgeFact,
    fb_const: Option<i64>,
) -> ZRes {
    let (br, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, res) = b.emit_prim(br, op, ins, EdgeFact::unknown(), sp())?;
    b.set_region_results(br, &[res])?;
    let (ar, _) = b.create_region(RegionKind::ElseHandler, &[ps(&EdgeFact::unknown())])?;
    let fb_v = match fb_const {
        Some(n) if matches!(out_f.ty, ZirType::F64) => {
            b.emit_const(
                ar,
                ConstVal::F64(zed_num::CanonF64::new(n as f64)),
                f64_f(),
                sp(),
            )?
            .1
        }
        Some(n) => konst(b, ar, n)?,
        None => {
            b.emit_prim(ar, PrimOp::ArrayMake, &[], out_f.clone(), sp())?
                .1
        }
    };
    b.set_region_results(ar, &[fb_v])?;
    let (_, outs) = b.emit_else_handle(r, br, &[], Some(ar), &[], &[out_f], sp())?;
    Ok(outs[0])
}

#[test]
fn o34_slack_bce_positive_and_negative_controls() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, r, p) = b.begin_function(
        it.intern("slack_loop"),
        &[ps(&arr_i64_f()), ps(&nn_i64_f()), ps(&nn_i64_f())],
        true,
        sp(),
    )?;
    let bound = p[2];
    let (c0, c1, c2, c3, c4, cm1) = (
        konst(&mut b, r, 0)?,
        konst(&mut b, r, 1)?,
        konst(&mut b, r, 2)?,
        konst(&mut b, r, 3)?,
        konst(&mut b, r, 4)?,
        konst(&mut b, r, -1)?,
    );
    let (_, lp_arr) = b.emit_load_param(r, 0, arr_i64_f(), sp())?;
    let (_, lp_i) = b.emit_load_param(r, 1, nn_i64_f(), sp())?;
    let (_, i_p2) = b.emit_prim(r, PrimOp::Add, &[lp_i, c2], nn_i64_f(), sp())?;
    let (_, i_p3) = b.emit_prim(r, PrimOp::Add, &[lp_i, c3], nn_i64_f(), sp())?;
    let (_, i_p0) = b.emit_prim(r, PrimOp::Add, &[lp_i, c0], nn_i64_f(), sp())?;
    let (_, i_m1) = b.emit_prim(r, PrimOp::Add, &[lp_i, cm1], i64_f(), sp())?;
    let (_, cond_p2) = b.emit_prim(r, PrimOp::Lt, &[i_p2, bound], bool_f(), sp())?;
    let (_, cond_ok) = b.emit_prim(r, PrimOp::Lt, &[i_p3, bound], bool_f(), sp())?;
    let (_, cond_both) = b.emit_prim(r, PrimOp::And, &[cond_p2, cond_ok], bool_f(), sp())?;
    let (_, cond_z) = b.emit_prim(r, PrimOp::Lt, &[i_p0, bound], bool_f(), sp())?;
    let (_, cond_n) = b.emit_prim(r, PrimOp::Lt, &[i_m1, bound], bool_f(), sp())?;

    let gps = [ps(&arr_i64_f()), ps(&nn_i64_f()), ps(&nn_i64_f())];
    let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &gps)?;
    b.set_region_results(g0, &[gp0[0]])?;
    let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &gps)?;
    let (_, i1) = b.emit_prim(g1, PrimOp::Add, &[gp1[1], c1], nn_i64_f(), sp())?;
    let (_, i2) = b.emit_prim(g1, PrimOp::Add, &[gp1[1], c2], nn_i64_f(), sp())?;
    let (_, i3) = b.emit_prim(g1, PrimOp::Add, &[gp1[1], c3], nn_i64_f(), sp())?;
    let gi = [arr_i64_f(), nn_i64_f()];
    let v0 = emit_else(
        &mut b,
        g1,
        PrimOp::ArrayGet,
        &[gp1[0], gp1[1]],
        &gi,
        i64_f(),
        Some(0),
    )?;
    let v1 = emit_else(
        &mut b,
        g1,
        PrimOp::ArrayGet,
        &[gp1[0], i1],
        &gi,
        i64_f(),
        Some(0),
    )?;
    let v2 = emit_else(
        &mut b,
        g1,
        PrimOp::ArrayGet,
        &[gp1[0], i2],
        &gi,
        i64_f(),
        Some(0),
    )?;
    let v3 = emit_else(
        &mut b,
        g1,
        PrimOp::ArrayGet,
        &[gp1[0], i3],
        &gi,
        i64_f(),
        Some(0),
    )?;
    let (_, s01) = b.emit_prim(g1, PrimOp::Add, &[v0, v1], i64_f(), sp())?;
    let (_, s23) = b.emit_prim(g1, PrimOp::Add, &[v2, v3], i64_f(), sp())?;
    let (_, sum) = b.emit_prim(g1, PrimOp::Add, &[s01, s23], i64_f(), sp())?;
    let si = [arr_i64_f(), nn_i64_f(), i64_f()];
    let a1 = emit_else(
        &mut b,
        g1,
        PrimOp::ArraySet,
        &[gp1[0], i2, sum],
        &si,
        arr_i64_f(),
        None,
    )?;
    let (_, ni) = b.emit_prim(g1, PrimOp::Add, &[gp1[1], c4], nn_i64_f(), sp())?;
    let (_, more) = b.emit_prim(g1, PrimOp::Lt, &[ni, gp1[2]], bool_f(), sp())?;
    let (s0, sp0) = b.create_region(RegionKind::GammaBranch, &gps)?;
    b.set_region_results(s0, &[sp0[0]])?;
    let (s1, sp1) = b.create_region(RegionKind::GammaBranch, &gps)?;
    let (_, call) = b.emit_apply(
        s1,
        ApplyTarget::Direct(fid),
        &[sp1[0], sp1[1], sp1[2]],
        &[arr_i64_f()],
        sp(),
    )?;
    b.set_region_results(s1, &call)?;
    let (_, sout) = b.emit_gamma(g1, more, &[a1, ni, gp1[2]], &[s0, s1], &[arr_i64_f()], sp())?;
    b.set_region_results(g1, &sout)?;

    let (_, go) = b.emit_gamma(
        r,
        cond_both,
        &[lp_arr, lp_i, bound],
        &[g0, g1],
        &[arr_i64_f()],
        sp(),
    )?;
    b.set_region_results(r, &go)?;

    let (eid, er, _) = b.begin_function(it.intern("entry"), &[], true, sp())?;
    b.set_entry(eid);
    let (e0, e1, e2, e3, e4) = (
        konst(&mut b, er, 0)?,
        konst(&mut b, er, 1)?,
        konst(&mut b, er, 2)?,
        konst(&mut b, er, 3)?,
        konst(&mut b, er, 4)?,
    );
    let (_, a0) = b.emit_prim(er, PrimOp::ArrayMake, &[e1, e2, e3, e4], arr_i64_f(), sp())?;
    let (_, out_a) = b.emit_apply(
        er,
        ApplyTarget::Direct(fid),
        &[a0, e0, e4],
        &[arr_i64_f()],
        sp(),
    )?;
    let (_, got) = b.emit_prim(er, PrimOp::ArrayGet, &[out_a[0], e2], i64_f(), sp())?;
    b.set_region_results(er, &[got])?;
    let zir = b.finish();

    let aliases = FastHashMap::default();
    let ib = FastHashSet::default();
    let nn_with: FastHashSet<ValueId> = [lp_i, i_p3, i_p0].into_iter().collect();
    let nn_no_base: FastHashSet<ValueId> = [i_p3].into_iter().collect();

    let mut out = Vec::new();
    collect_lt_bound_from_cond(
        &zir, &aliases, &nn_with, &ib, cond_ok, true, bound, &mut out, 0,
    );
    assert!(out.contains(&(i_p3, 0)) && out.contains(&(lp_i, 3)));

    let mut out_no_nn = Vec::new();
    collect_lt_bound_from_cond(
        &zir,
        &aliases,
        &nn_no_base,
        &ib,
        cond_ok,
        true,
        bound,
        &mut out_no_nn,
        0,
    );
    assert!(out_no_nn.contains(&(i_p3, 0)) && !out_no_nn.iter().any(|&(v, _)| v == lp_i));

    let mut out_z = Vec::new();
    collect_lt_bound_from_cond(
        &zir, &aliases, &nn_with, &ib, cond_z, true, bound, &mut out_z, 0,
    );
    assert!(!out_z.iter().any(|&(v, s)| v == lp_i && s > 0));
    let mut out_n = Vec::new();
    collect_lt_bound_from_cond(
        &zir, &aliases, &nn_with, &ib, cond_n, true, bound, &mut out_n, 0,
    );
    assert!(!out_n.iter().any(|&(v, _)| v == lp_i));

    let mut tbl = HoistedMutFlatTable::default();
    assert!(!tbl.is_unswitched() && tbl.invariant_ok_values().is_empty());
    tbl.set_unswitched(true);
    assert!(tbl.is_unswitched());
    tbl.clear();
    assert!(!tbl.is_unswitched());
    assert_eq!(run_jit_i64(&zir, None), 10);
    Ok(())
}

fn build_unswitched_i64_module(scenario: u8) -> Result<ZirModule, zed_zir::ZirError> {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, r, p) = b.begin_function(
        it.intern("fill_two"),
        &[
            ps(&arr_i64_f()),
            ps(&arr_i64_f()),
            ps(&nn_i64_f()),
            ps(&nn_i64_f()),
        ],
        true,
        sp(),
    )?;
    let bound = p[3];
    let c1 = konst(&mut b, r, 1)?;
    let (_, lp_a) = b.emit_load_param(r, 0, arr_i64_f(), sp())?;
    let (_, lp_b) = b.emit_load_param(r, 1, arr_i64_f(), sp())?;
    let (_, lp_i) = b.emit_load_param(r, 2, nn_i64_f(), sp())?;
    let (_, cond) = b.emit_prim(r, PrimOp::Lt, &[lp_i, bound], bool_f(), sp())?;

    let gps = [
        ps(&arr_i64_f()),
        ps(&arr_i64_f()),
        ps(&nn_i64_f()),
        ps(&nn_i64_f()),
    ];
    let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &gps)?;
    b.set_region_results(g0, &[gp0[0]])?;
    let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &gps)?;
    let gi = [arr_i64_f(), nn_i64_f()];
    let si = [arr_i64_f(), nn_i64_f(), i64_f()];
    let bv = emit_else(
        &mut b,
        g1,
        PrimOp::ArrayGet,
        &[gp1[1], gp1[2]],
        &gi,
        i64_f(),
        Some(-99),
    )?;
    let (_, val) = b.emit_prim(g1, PrimOp::Add, &[bv, gp1[2]], i64_f(), sp())?;
    let a1 = emit_else(
        &mut b,
        g1,
        PrimOp::ArraySet,
        &[gp1[0], gp1[2], val],
        &si,
        arr_i64_f(),
        None,
    )?;
    let b1 = emit_else(
        &mut b,
        g1,
        PrimOp::ArraySet,
        &[gp1[1], gp1[2], val],
        &si,
        arr_i64_f(),
        None,
    )?;
    let (_, ni) = b.emit_prim(g1, PrimOp::Add, &[gp1[2], c1], nn_i64_f(), sp())?;
    let (_, more) = b.emit_prim(g1, PrimOp::Lt, &[ni, gp1[3]], bool_f(), sp())?;
    let (t0, tp0) = b.create_region(RegionKind::GammaBranch, &gps)?;
    b.set_region_results(t0, &[tp0[0]])?;
    let (t1, tp1) = b.create_region(RegionKind::GammaBranch, &gps)?;
    let (_, call) = b.emit_apply(
        t1,
        ApplyTarget::Direct(fid),
        &[tp1[0], tp1[1], tp1[2], tp1[3]],
        &[arr_i64_f()],
        sp(),
    )?;
    b.set_region_results(t1, &call)?;
    let (_, tout) = b.emit_gamma(
        g1,
        more,
        &[a1, b1, ni, gp1[3]],
        &[t0, t1],
        &[arr_i64_f()],
        sp(),
    )?;
    b.set_region_results(g1, &tout)?;

    let (_, go) = b.emit_gamma(
        r,
        cond,
        &[lp_a, lp_b, lp_i, bound],
        &[g0, g1],
        &[arr_i64_f()],
        sp(),
    )?;
    b.set_region_results(r, &go)?;

    let (eid, er, _) = b.begin_function(it.intern("entry"), &[], true, sp())?;
    b.set_entry(eid);
    let (e0, e1, e2, e3, e5, e10) = (
        konst(&mut b, er, 0)?,
        konst(&mut b, er, 1)?,
        konst(&mut b, er, 2)?,
        konst(&mut b, er, 3)?,
        konst(&mut b, er, 5)?,
        konst(&mut b, er, 10)?,
    );
    let (_, a0) = b.emit_prim(er, PrimOp::ArrayMake, &[e0, e0, e0, e0], arr_i64_f(), sp())?;
    let (_, b0) = b.emit_prim(
        er,
        PrimOp::ArrayMake,
        &[e10, e10, e10, e10],
        arr_i64_f(),
        sp(),
    )?;
    let n_arg = if scenario == 2 { e5 } else { e3 };
    let (_, out_a) = b.emit_apply(
        er,
        ApplyTarget::Direct(fid),
        &[a0, b0, e0, n_arg],
        &[arr_i64_f()],
        sp(),
    )?;
    let ret = if scenario == 2 {
        b.emit_prim(er, PrimOp::ArrayLen, &[out_a[0]], i64_f(), sp())?
            .1
    } else if scenario == 1 {
        let (_, v2) = b.emit_prim(er, PrimOp::ArrayGet, &[out_a[0], e2], i64_f(), sp())?;
        let (_, orig2) = b.emit_prim(er, PrimOp::ArrayGet, &[a0, e2], i64_f(), sp())?;
        b.emit_prim(er, PrimOp::Add, &[v2, orig2], i64_f(), sp())?.1
    } else {
        let (_, v1) = b.emit_prim(er, PrimOp::ArrayGet, &[out_a[0], e1], i64_f(), sp())?;
        let (_, v2) = b.emit_prim(er, PrimOp::ArrayGet, &[out_a[0], e2], i64_f(), sp())?;
        b.emit_prim(er, PrimOp::Add, &[v1, v2], i64_f(), sp())?.1
    };
    b.set_region_results(er, &[ret])?;
    Ok(b.finish())
}

#[test]
fn o34_unswitched_self_tail_flat_i64_fast_cold_and_fueled() -> TestRes {
    let m_fast = build_unswitched_i64_module(0)?;
    assert_eq!(run_jit_i64(&m_fast, None), 23);
    assert_eq!(run_jit_i64(&m_fast, Some(100_000)), 23);
    assert_eq!(run_jit_i64(&build_unswitched_i64_module(1)?, None), 12);
    assert_eq!(run_jit_i64(&build_unswitched_i64_module(2)?, None), 0);
    Ok(())
}
