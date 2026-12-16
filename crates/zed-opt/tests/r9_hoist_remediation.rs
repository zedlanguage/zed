//! Audit-18 remediation regression suite for `zed_opt::hoist` (`P1-4`):
//! - Loop-invariant node inside `Theta` nested inside `GammaBranch` hoists cleanly to `GammaBranch`
//!   (NOT function root) with bit-exact Cranelift JIT parity (`live_objects() == 0`)
//! - Node inside `GammaBranch` nested inside `ThetaBody` is refused with `ConditionalRegion`
//! - `InitOnce` hoist out of `GammaBranch` is refused with `NotInLoop`

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::hoist::{
    HoistDirective, HoistKind, HoistPlan, HoistRefusalReason, hoist_invariant_subgraphs,
};
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeId, ParamSpec, PrimOp, RegionId, RegionKind,
    ZirModule, ZirType, plan_module_rc, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

struct HoistFixture {
    interner: Interner,
    module: ZirModule,
    fid: FuncId,
    rg1: RegionId,
    n_th: NodeId,
    n_inv: NodeId,
    n_inner_cond: NodeId,
    n_g0_add: NodeId,
}

fn build_theta_in_gamma_fixture() -> Result<HoistFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let pi = ParamSpec::typed(None, ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (fid, r_fn, fp) = b.begin_function(
        interner.intern("theta_in_gamma"),
        &[ParamSpec::typed(None, ZirType::Bool), pi.clone()],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(r_fn, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    let (_, c1) = b.emit_const(r_fn, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let (_, c3) = b.emit_const(r_fn, ConstVal::Int(Int::from(3)), fi.clone(), sp)?;

    let (rg0, gp0) = b.create_region(RegionKind::GammaBranch, std::slice::from_ref(&pi))?;
    let (n_g0_add, v_g0) = b.emit_prim(rg0, PrimOp::Add, &[gp0[0], c1], fi.clone(), sp)?;
    b.set_region_results(rg0, &[v_g0])?;

    let (rg1, gp1) = b.create_region(RegionKind::GammaBranch, std::slice::from_ref(&pi))?;
    let (r_th, tp) = b.create_region(RegionKind::ThetaBody, &[pi.clone(), pi.clone(), pi])?;
    let (n_inv, v_inv) = b.emit_prim(r_th, PrimOp::Mul, &[tp[1], c3], fi.clone(), sp)?;
    let (ri0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (n_inner_cond, v_ic) = b.emit_prim(ri0, PrimOp::Add, &[tp[1], c1], fi.clone(), sp)?;
    b.set_region_results(ri0, &[v_ic])?;
    let (ri1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(ri1, &[c0])?;
    let (_, ig_out) = b.emit_gamma(r_th, fp[0], &[], &[ri0, ri1], std::slice::from_ref(&fi), sp)?;
    let (_, v_step) = b.emit_prim(r_th, PrimOp::Add, &[v_inv, ig_out[0]], fi.clone(), sp)?;
    let (_, v_acc) = b.emit_prim(r_th, PrimOp::Add, &[tp[2], v_step], fi.clone(), sp)?;
    let (_, v_next) = b.emit_prim(r_th, PrimOp::Sub, &[tp[0], c1], fi.clone(), sp)?;
    let (_, v_cont) = b.emit_prim(r_th, PrimOp::Gt, &[v_next, c0], fb, sp)?;
    b.set_region_results(r_th, &[v_cont, v_next, tp[1], v_acc])?;
    let (n_th, th_outs) = b.emit_theta(
        rg1,
        r_th,
        &[gp1[0], gp1[0], c0],
        &[fi.clone(), fi.clone(), fi.clone()],
        sp,
    )?;
    b.set_region_results(rg1, &[th_outs[2]])?;

    let (_, g_outs) = b.emit_gamma(r_fn, fp[0], &[fp[1]], &[rg0, rg1], &[fi], sp)?;
    b.set_region_results(r_fn, &[g_outs[0]])?;
    let module = b.finish();
    validate_module(&module)?;
    Ok(HoistFixture {
        interner,
        module,
        fid,
        rg1,
        n_th,
        n_inv,
        n_inner_cond,
        n_g0_add,
    })
}

#[test]
fn p1_4_hoist_theta_in_gamma_jit_parity_and_conditional_refusals() -> TestRes {
    let mut fx = build_theta_in_gamma_fixture()?;
    let mut hp = HoistPlan::default();
    hp.known_non_zero_trip_loops.insert(fx.n_th);
    hp.directives = vec![
        HoistDirective {
            node: fx.n_inv,
            kind: HoistKind::LoopInvariant {
                target_depth: 0,
                lazy_guarded: false,
            },
        },
        HoistDirective {
            node: fx.n_inner_cond,
            kind: HoistKind::LoopInvariant {
                target_depth: 0,
                lazy_guarded: false,
            },
        },
        HoistDirective {
            node: fx.n_g0_add,
            kind: HoistKind::InitOnce,
        },
    ];

    let out = hoist_invariant_subgraphs(&fx.module, &hp)?;
    validate_module(&out.module)?;
    assert_eq!(out.report.hoisted_loop_invariant, 1);
    assert_eq!(out.report.witnesses.len(), 1);
    assert_eq!(out.report.witnesses[0].node, fx.n_inv);
    assert_eq!(out.report.witnesses[0].to_region, fx.rg1);
    assert!(out.report.refusals.iter().any(|r| {
        r.node == fx.n_inner_cond && r.reason == HoistRefusalReason::ConditionalRegion
    }));
    assert!(
        out.report
            .refusals
            .iter()
            .any(|r| { r.node == fx.n_g0_add && r.reason == HoistRefusalReason::NotInLoop })
    );

    let rc_orig = plan_module_rc(&fx.module)?;
    let rc_hoist = plan_module_rc(&out.module)?;
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: AtomTable::from_interner(&mut fx.interner),
    };
    let jit_orig = JitModule::compile(&fx.module, &rc_orig, cfg)?;
    let jit_hoist = JitModule::compile(&out.module, &rc_hoist, cfg)?;
    let mut ctx = RtContext::default();
    for (cond, n) in [(false, 0i64), (false, 7), (true, 1), (true, 7)] {
        let (a0, a1) = (OwnedWord::bool(cond), OwnedWord::int(n));
        let r0 = jit_orig.call_func_owned(fx.fid, &mut ctx, &[&a0, &a1])?;
        let r1 = jit_hoist.call_func_owned(fx.fid, &mut ctx, &[&a0, &a1])?;
        assert_eq!(r0.as_int(), r1.as_int(), "mismatch for ({cond}, {n})");
        ctx.heap.release(r0)?;
        ctx.heap.release(r1)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn wave_o30_build_hoist_cert_covers_init_once_and_loop_invariant()
-> Result<(), Box<dyn std::error::Error>> {
    let fx = build_theta_in_gamma_fixture()?;
    // 1. LoopInvariant certificate with multi-element non-zero trip loop & discharged sets.
    let mut hp_li = HoistPlan::default();
    hp_li.known_non_zero_trip_loops.insert(fx.n_th);
    hp_li.known_non_zero_trip_loops.insert(fx.n_g0_add);
    hp_li.discharged_fallible_nodes.insert(fx.n_inv);
    hp_li.discharged_fallible_nodes.insert(fx.n_g0_add);
    hp_li.directives.push(HoistDirective {
        node: fx.n_inv,
        kind: HoistKind::LoopInvariant {
            target_depth: 0,
            lazy_guarded: false,
        },
    });
    let out_li = hoist_invariant_subgraphs(&fx.module, &hp_li)?;
    let cert_li = zed_opt::hoist::build_hoist_cert(&fx.module, &out_li, &hp_li, &fx.interner)?;
    let rep_li = zed_verify::verify_hoist_cert(&fx.module, &out_li.module, &cert_li, &fx.interner)?;
    assert_eq!(rep_li.grade, zed_verify::Grade::Proved);

    // 2. InitOnce certificate on a Unique-aliased invariant node hoisted out of Theta.
    let mut unique_mod = fx.module.clone();
    if let Some(&v) = unique_mod.node_outputs(fx.n_inv).and_then(|os| os.first())
        && let Some(fact) = unique_mod.edge_facts.get_mut(v.0 as usize)
    {
        fact.alias = zed_zir::AliasClass::Unique;
    }
    let mut hp_io = HoistPlan::default();
    hp_io.known_non_zero_trip_loops.insert(fx.n_th);
    hp_io.directives.push(HoistDirective {
        node: fx.n_inv,
        kind: HoistKind::InitOnce,
    });
    let out_io = hoist_invariant_subgraphs(&unique_mod, &hp_io)?;
    let cert_io = zed_opt::hoist::build_hoist_cert(&unique_mod, &out_io, &hp_io, &fx.interner)?;
    let rep_io =
        zed_verify::verify_hoist_cert(&unique_mod, &out_io.module, &cert_io, &fx.interner)?;
    assert_eq!(rep_io.grade, zed_verify::Grade::Proved);
    Ok(())
}
