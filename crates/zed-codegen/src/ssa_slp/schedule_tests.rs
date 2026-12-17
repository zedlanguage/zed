//! Unit regression tests for `ssa_slp::schedule`.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirType, plan_module_rc,
};

use crate::{AtomTable, InspectConfig, inspect_module_codegen};

#[test]
fn partial_order_extracts_lanes_used_by_omitted_tail_gamma()
-> Result<(), Box<dyn std::error::Error>> {
    let (mut interner, sp, mut b) = (Interner::new(), Span::synthetic(), ModuleBuilder::new());
    let i_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(1000)),
    ));
    let st_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(1)),
    ));
    let b_f = EdgeFact::typed(ZirType::Bool);
    let specs = [
        ParamSpec::new(st_f.clone()),
        ParamSpec::new(i_f.clone()),
        ParamSpec::new(i_f.clone()),
    ];
    let (_, frid, fp) = b.begin_function(interner.intern("sm_slp"), &specs, true, sp)?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &specs)?;
    let (s0_r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1a) = b.emit_const(s0_r, ConstVal::Int(Int::from(1)), i_f.clone(), sp)?;
    let (_, d0) = b.emit_prim(s0_r, PrimOp::Sub, &[tp[1], c1a], i_f.clone(), sp)?;
    let (_, c1b) = b.emit_const(s0_r, ConstVal::Int(Int::from(1)), i_f.clone(), sp)?;
    let (_, d1) = b.emit_prim(s0_r, PrimOp::Sub, &[tp[2], c1b], i_f.clone(), sp)?;
    let (_, cmp) = b.emit_prim(s0_r, PrimOp::Lt, &[tp[1], tp[2]], b_f.clone(), sp)?;
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ct0) = b.emit_const(g0, ConstVal::Bool(true), b_f.clone(), sp)?;
    let (_, ns0) = b.emit_const(g0, ConstVal::Int(Int::from(1)), st_f.clone(), sp)?;
    b.set_region_results(g0, &[ct0, ns0, d0, d1])?;
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ct1) = b.emit_const(g1, ConstVal::Bool(true), b_f.clone(), sp)?;
    let (_, ns1) = b.emit_const(g1, ConstVal::Int(Int::from(1)), st_f.clone(), sp)?;
    b.set_region_results(g1, &[ct1, ns1, d1, d0])?;
    let rfs = [b_f.clone(), st_f.clone(), i_f.clone(), i_f.clone()];
    let (_, go) = b.emit_gamma(s0_r, cmp, &[], &[g0, g1], &rfs, sp)?;
    b.set_region_results(s0_r, &go)?;
    let (s1_r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cf) = b.emit_const(s1_r, ConstVal::Bool(false), b_f, sp)?;
    b.set_region_results(s1_r, &[cf, tp[0], tp[1], tp[2]])?;
    let (_, top_g) = b.emit_gamma(tb, tp[0], &[], &[s0_r, s1_r], &rfs, sp)?;
    b.set_region_results(tb, &top_g)?;
    let (_, to) = b.emit_theta(frid, tb, &fp, &[st_f, i_f.clone(), i_f.clone()], sp)?;
    let (_, sum) = b.emit_prim(frid, PrimOp::Add, &[to[1], to[2]], i_f, sp)?;
    b.set_region_results(frid, &[sum])?;
    let zir = b.finish();
    let clifs = inspect_module_codegen(
        &zir,
        &plan_module_rc(&zir)?,
        AtomTable::default(),
        Some(&interner),
        InspectConfig::default(),
    )?;
    assert!(
        clifs[0].clif.contains("extractlane"),
        "missing extractlane:\n{}",
        clifs[0].clif
    );
    Ok(())
}
