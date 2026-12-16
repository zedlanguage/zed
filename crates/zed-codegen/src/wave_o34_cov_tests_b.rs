//! Targeted Wave O34 coverage tests (Part B): FlatF64 unswitched self-tail loop
//! and `atoms_ptr_val()` `GlobalValue` deduplication in AOT lowering.

#![forbid(unsafe_code)]

use cranelift_module::default_libcall_names;
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_intern::Interner;
use zed_num::CanonF64;
use zed_zir::{ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, PrimOp, RegionKind, ZirType};

use super::wave_o34_cov_tests::{
    TestRes, arr_f64_f, arr_i64_f, bool_f, emit_else, f64_f, i64_f, konst, nn_i64_f, ps,
    run_jit_f64, run_jit_i64, sp,
};
use crate::abi_map::AtomTable;
use crate::obj_emit_main::define_atoms_rodata;
use crate::proof_opts::analyze_module_opts;
use crate::rt_symbols::declare_rt_symbols;
use crate::ssa_lower::lower_module_aot;
use crate::{OptLevel, host_isa};

#[test]
fn o34_unswitched_self_tail_flat_f64_fast_path() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, r, p) = b.begin_function(
        it.intern("scale_f64"),
        &[ps(&arr_f64_f()), ps(&nn_i64_f()), ps(&nn_i64_f())],
        true,
        sp(),
    )?;
    let bound = p[2];
    let c1 = konst(&mut b, r, 1)?;
    let (_, f2) = b.emit_const(r, ConstVal::F64(CanonF64::new(2.0)), f64_f(), sp())?;
    let (_, lp_a) = b.emit_load_param(r, 0, arr_f64_f(), sp())?;
    let (_, lp_i) = b.emit_load_param(r, 1, nn_i64_f(), sp())?;
    let (_, cond) = b.emit_prim(r, PrimOp::Lt, &[lp_i, bound], bool_f(), sp())?;

    let gps = [ps(&arr_f64_f()), ps(&nn_i64_f()), ps(&nn_i64_f())];
    let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &gps)?;
    b.set_region_results(g0, &[gp0[0]])?;
    let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &gps)?;
    let cur = emit_else(
        &mut b,
        g1,
        PrimOp::ArrayGet,
        &[gp1[0], gp1[1]],
        &[arr_f64_f(), nn_i64_f()],
        f64_f(),
        Some(0),
    )?;
    let (_, dbl) = b.emit_prim(g1, PrimOp::Mul, &[cur, f2], f64_f(), sp())?;
    let a1 = emit_else(
        &mut b,
        g1,
        PrimOp::ArraySet,
        &[gp1[0], gp1[1], dbl],
        &[arr_f64_f(), nn_i64_f(), f64_f()],
        arr_f64_f(),
        None,
    )?;
    let (_, ni) = b.emit_prim(g1, PrimOp::Add, &[gp1[1], c1], nn_i64_f(), sp())?;
    let (_, more) = b.emit_prim(g1, PrimOp::Lt, &[ni, gp1[2]], bool_f(), sp())?;
    let (t0, tp0) = b.create_region(RegionKind::GammaBranch, &gps)?;
    b.set_region_results(t0, &[tp0[0]])?;
    let (t1, tp1) = b.create_region(RegionKind::GammaBranch, &gps)?;
    let (_, call) = b.emit_apply(
        t1,
        ApplyTarget::Direct(fid),
        &[tp1[0], tp1[1], tp1[2]],
        &[arr_f64_f()],
        sp(),
    )?;
    b.set_region_results(t1, &call)?;
    let (_, tout) = b.emit_gamma(g1, more, &[a1, ni, gp1[2]], &[t0, t1], &[arr_f64_f()], sp())?;
    b.set_region_results(g1, &tout)?;

    let (_, go) = b.emit_gamma(
        r,
        cond,
        &[lp_a, lp_i, bound],
        &[g0, g1],
        &[arr_f64_f()],
        sp(),
    )?;
    b.set_region_results(r, &go)?;

    let (eid, er, _) = b.begin_function(it.intern("entry"), &[], true, sp())?;
    b.set_entry(eid);
    let (e0, e1, e2) = (
        konst(&mut b, er, 0)?,
        konst(&mut b, er, 1)?,
        konst(&mut b, er, 2)?,
    );
    let (_, fv1) = b.emit_const(er, ConstVal::F64(CanonF64::new(3.5)), f64_f(), sp())?;
    let (_, fv2) = b.emit_const(er, ConstVal::F64(CanonF64::new(7.5)), f64_f(), sp())?;
    let (_, a0) = b.emit_prim(er, PrimOp::ArrayMake, &[fv1, fv2], arr_f64_f(), sp())?;
    let (_, out_a) = b.emit_apply(
        er,
        ApplyTarget::Direct(fid),
        &[a0, e0, e2],
        &[arr_f64_f()],
        sp(),
    )?;
    let (_, got) = b.emit_prim(er, PrimOp::ArrayGet, &[out_a[0], e1], f64_f(), sp())?;
    b.set_region_results(er, &[got])?;
    assert!((run_jit_f64(&b.finish()) - 15.0).abs() < 1e-12);
    Ok(())
}

#[test]
fn o34_atoms_ptr_val_dedup_in_aot() -> TestRes {
    let mut it = Interner::new();
    let (a1, a2) = (it.intern("alpha"), it.intern("beta"));
    let mut b = ModuleBuilder::new();
    let (eid, r, _) = b.begin_function(it.intern("entry"), &[], true, sp())?;
    b.set_entry(eid);
    let (c1, c2) = (konst(&mut b, r, 1)?, konst(&mut b, r, 2)?);
    let (_, w1) = b.emit_prim(
        r,
        PrimOp::AtomWrap(a1),
        &[c1],
        EdgeFact::typed(ZirType::Atom(Some(a1))),
        sp(),
    )?;
    let (_, w2) = b.emit_prim(
        r,
        PrimOp::AtomWrap(a2),
        &[c2],
        EdgeFact::typed(ZirType::Atom(Some(a2))),
        sp(),
    )?;
    let (_, p1) = b.emit_prim(r, PrimOp::IsAnyAtom, &[w1], bool_f(), sp())?;
    let (_, p2) = b.emit_prim(r, PrimOp::IsAnyAtom, &[w2], bool_f(), sp())?;
    let (_, both) = b.emit_prim(r, PrimOp::And, &[p1, p2], bool_f(), sp())?;
    b.set_region_results(r, &[both])?;
    let zir = b.finish();

    let rc = zed_zir::plan_module_rc(&zir)?;
    let opt = analyze_module_opts(&zir, &rc, true);
    let isa = host_isa(OptLevel::Speed)?;
    let mut om = ObjectModule::new(ObjectBuilder::new(
        isa,
        "o34_atoms_dedup",
        default_libcall_names(),
    )?);
    let syms = declare_rt_symbols(&mut om)?;
    let atoms = AtomTable::from_interner(&mut it);
    let atoms_data = define_atoms_rodata(&mut om, atoms)?;
    let _ = lower_module_aot(
        &zir,
        &rc,
        &opt,
        &mut om,
        syms,
        atoms,
        atoms_data,
        Some(&it),
        false,
    )?;
    assert!(!om.finish().emit()?.is_empty());
    Ok(())
}

#[test]
fn o34_fueled_tail_borrow_non_tail_and_worker_cov() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let i64_ty = EdgeFact::typed(ZirType::Int);
    let (fid, r, ps_fn) = b.begin_function(
        it.intern("tb_fuel"),
        &[ps(&arr_f), ps(&i64_ty)],
        false,
        sp(),
    )?;
    let (c0, c1, c2) = (
        konst(&mut b, r, 0)?,
        konst(&mut b, r, 1)?,
        konst(&mut b, r, 2)?,
    );
    let (_, is_base) = b.emit_prim(r, PrimOp::Le, &[ps_fn[1], c0], bool_f(), sp())?;
    let gps = [ps(&arr_f), ps(&i64_ty)];
    let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &gps)?;
    let (_, len0) = b.emit_prim(g0, PrimOp::ArrayLen, &[gp0[0]], i64_ty.clone(), sp())?;
    b.set_region_results(g0, &[len0])?;
    let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &gps)?;
    let (_, is_two) = b.emit_prim(g1, PrimOp::Eq, &[gp1[1], c2], bool_f(), sp())?;
    let (m0, mp0) = b.create_region(RegionKind::GammaBranch, &gps)?;
    let (_, nm0) = b.emit_prim(m0, PrimOp::Sub, &[mp0[1], c1], i64_ty.clone(), sp())?;
    let (_, tcall) = b.emit_apply(
        m0,
        ApplyTarget::Direct(fid),
        &[mp0[0], nm0],
        std::slice::from_ref(&i64_ty),
        sp(),
    )?;
    b.set_region_results(m0, &tcall)?;
    let (m1, mp1) = b.create_region(RegionKind::GammaBranch, &gps)?;
    let (_, nm1) = b.emit_prim(m1, PrimOp::Sub, &[mp1[1], c1], i64_ty.clone(), sp())?;
    let (_, ntcall) = b.emit_apply(
        m1,
        ApplyTarget::Direct(fid),
        &[mp1[0], nm1],
        std::slice::from_ref(&i64_ty),
        sp(),
    )?;
    let (_, plus1) = b.emit_prim(m1, PrimOp::Add, &[ntcall[0], c1], i64_ty.clone(), sp())?;
    b.set_region_results(m1, &[plus1])?;
    let (_, m_out) = b.emit_gamma(
        g1,
        is_two,
        &[gp1[0], gp1[1]],
        &[m0, m1],
        std::slice::from_ref(&i64_ty),
        sp(),
    )?;
    b.set_region_results(g1, &m_out)?;
    let (_, go) = b.emit_gamma(
        r,
        is_base,
        &[ps_fn[0], ps_fn[1]],
        &[g1, g0],
        std::slice::from_ref(&i64_ty),
        sp(),
    )?;
    b.set_region_results(r, &go)?;

    let (eid, er, _) = b.begin_function(it.intern("entry"), &[], true, sp())?;
    b.set_entry(eid);
    let (e1, e3) = (konst(&mut b, er, 1)?, konst(&mut b, er, 3)?);
    let (_, a0) = b.emit_prim(er, PrimOp::ArrayMake, &[e1, e1], arr_f, sp())?;
    let (_, out) = b.emit_apply(er, ApplyTarget::Direct(fid), &[a0, e3], &[i64_ty], sp())?;
    b.set_region_results(er, &out)?;
    let zir = b.finish();
    let rc = zed_zir::plan_module_rc(&zir)?;
    let mut fuel = crate::FuelLimits::default();
    fuel.insert(fid, 100_000);
    let jit = crate::JitModule::compile_with_fuel(&zir, &rc, crate::JitConfig::default(), &fuel)?;
    let mut ctx = zed_rt::RtContext::new(256);
    let res = jit.call_entry(&mut ctx)?;
    assert_eq!(res.as_int(), Some(3));
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn o34_unswitch_scalar_ret_and_stack_guard() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    // Non-leaf recursive helper so caller gets needs_stack_guard == true.
    let (hid, hr, hps) = b.begin_function(it.intern("rec_h"), &[ps(&nn_i64_f())], false, sp())?;
    let (hc0, hc1) = (konst(&mut b, hr, 0)?, konst(&mut b, hr, 1)?);
    let (_, hle) = b.emit_prim(hr, PrimOp::Le, &[hps[0], hc0], bool_f(), sp())?;
    let (hg0, _) = b.create_region(RegionKind::GammaBranch, &[ps(&nn_i64_f())])?;
    let hret0 = konst(&mut b, hg0, 1)?;
    b.set_region_results(hg0, &[hret0])?;
    let (hg1, hgp1) = b.create_region(RegionKind::GammaBranch, &[ps(&nn_i64_f())])?;
    let (_, hsub) = b.emit_prim(hg1, PrimOp::Sub, &[hgp1[0], hc1], nn_i64_f(), sp())?;
    let (_, hrec) = b.emit_apply(hg1, ApplyTarget::Direct(hid), &[hsub], &[i64_f()], sp())?;
    let (_, hadd) = b.emit_prim(hg1, PrimOp::Add, &[hrec[0], hc1], i64_f(), sp())?;
    b.set_region_results(hg1, &[hadd])?;
    let (_, hgo) = b.emit_gamma(hr, hle, &[hps[0]], &[hg1, hg0], &[i64_f()], sp())?;
    b.set_region_results(hr, &hgo)?;

    let (fid, r, ps_fn) = b.begin_function(
        it.intern("unsw_scalar"),
        &[ps(&arr_i64_f()), ps(&nn_i64_f()), ps(&nn_i64_f())],
        false,
        sp(),
    )?;
    let (c0, c1) = (konst(&mut b, r, 0)?, konst(&mut b, r, 1)?);
    let (_, lp_a) = b.emit_load_param(r, 0, arr_i64_f(), sp())?;
    let (_, lp_i) = b.emit_load_param(r, 1, nn_i64_f(), sp())?;
    let (_, cond) = b.emit_prim(r, PrimOp::Lt, &[lp_i, ps_fn[2]], bool_f(), sp())?;
    let gps = [ps(&arr_i64_f()), ps(&nn_i64_f()), ps(&nn_i64_f())];
    let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &gps)?;
    let (_, r0) = b.emit_prim(g0, PrimOp::ArrayGet, &[gp0[0], c0], i64_f(), sp())?;
    b.set_region_results(g0, &[r0])?;
    let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &gps)?;
    let (_, hv) = b.emit_apply(g1, ApplyTarget::Direct(hid), &[c0], &[i64_f()], sp())?;
    let (_, a1) = b.emit_prim(
        g1,
        PrimOp::ArraySet,
        &[gp1[0], gp1[1], hv[0]],
        arr_i64_f(),
        sp(),
    )?;
    let (_, ni) = b.emit_prim(g1, PrimOp::Add, &[gp1[1], c1], nn_i64_f(), sp())?;
    let (_, more) = b.emit_prim(g1, PrimOp::Lt, &[ni, gp1[2]], bool_f(), sp())?;
    let (t0, tp0) = b.create_region(RegionKind::GammaBranch, &gps)?;
    let (_, tr0) = b.emit_prim(t0, PrimOp::ArrayGet, &[tp0[0], c0], i64_f(), sp())?;
    b.set_region_results(t0, &[tr0])?;
    let (t1, tp1) = b.create_region(RegionKind::GammaBranch, &gps)?;
    let (_, call) = b.emit_apply(
        t1,
        ApplyTarget::Direct(fid),
        &[tp1[0], tp1[1], tp1[2]],
        &[i64_f()],
        sp(),
    )?;
    b.set_region_results(t1, &call)?;
    let (_, tout) = b.emit_gamma(g1, more, &[a1, ni, gp1[2]], &[t0, t1], &[i64_f()], sp())?;
    b.set_region_results(g1, &tout)?;
    let (_, go) = b.emit_gamma(
        r,
        cond,
        &[lp_a, lp_i, ps_fn[2]],
        &[g0, g1],
        &[i64_f()],
        sp(),
    )?;
    b.set_region_results(r, &go)?;

    let (eid, er, _) = b.begin_function(it.intern("entry"), &[], true, sp())?;
    b.set_entry(eid);
    let (e0, e2) = (konst(&mut b, er, 0)?, konst(&mut b, er, 2)?);
    let (_, a0) = b.emit_prim(er, PrimOp::ArrayMake, &[e0, e0], arr_i64_f(), sp())?;
    let (_, out) = b.emit_apply(
        er,
        ApplyTarget::Direct(fid),
        &[a0, e0, e2],
        &[i64_f()],
        sp(),
    )?;
    b.set_region_results(er, &out)?;
    assert_eq!(run_jit_i64(&b.finish(), None), 1);
    Ok(())
}
