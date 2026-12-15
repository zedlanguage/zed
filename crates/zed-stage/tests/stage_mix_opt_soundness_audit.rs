//! Adversarial soundness & hardware-PMU scaling regression suite for
//! `zed-stage::interval_set_pe` (`ISP-1`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_stage::fold_static_interval_sets;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, INTERVAL_SET_MAKE_MAGIC, ModuleBuilder,
    NodeKind, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirError, ZirModule, ZirType,
    validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn param(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}

fn emit_static_iset(
    mb: &mut ModuleBuilder,
    rid: RegionId,
    lo: i64,
    hi: i64,
    sp: Span,
) -> Result<ValueId, ZirError> {
    let int_f = EdgeFact::typed(ZirType::Int);
    let rng_f = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let (_, c_lo) = mb.emit_const(rid, ConstVal::Int(Int::from(lo)), int_f.clone(), sp)?;
    let (_, c_hi) = mb.emit_const(rid, ConstVal::Int(Int::from(hi)), int_f, sp)?;
    let (_, rng) = mb.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: true },
        &[c_lo, c_hi],
        rng_f,
        sp,
    )?;
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown)));
    let (_, arr) = mb.emit_prim(rid, PrimOp::ArrayMake, &[rng], arr_f, sp)?;
    let mk_val = ConstVal::Bytes(INTERVAL_SET_MAKE_MAGIC.to_vec());
    let (_, mk) = mb.emit_const(rid, mk_val, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, iset) = mb.emit_prim(
        rid,
        PrimOp::SetMake,
        &[mk, arr],
        EdgeFact::typed(ZirType::Record(Vec::new())),
        sp,
    )?;
    Ok(iset)
}

fn build_caller_with_contains(
    mb: &mut ModuleBuilder,
    interner: &mut Interner,
    callee: FuncId,
    sp: Span,
) -> Result<(), ZirError> {
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let is_f = EdgeFact::typed(ZirType::Record(Vec::new()));
    let (m_rid, params) = mb.create_region(RegionKind::Function, &[param(int_f)])?;
    let (_, s_vals) = mb.emit_apply(m_rid, ApplyTarget::Direct(callee), &[], &[is_f], sp)?;
    let (_, hit) = mb.emit_prim(
        m_rid,
        PrimOp::SetContains,
        &[s_vals[0], params[0]],
        bool_f,
        sp,
    )?;
    mb.set_region_results(m_rid, &[hit])?;
    mb.add_function(interner.intern("main"), m_rid, true, sp)?;
    Ok(())
}

#[test]
fn isp1_rejects_impure_direct_apply_inside_static_interval_set_fn() -> Result<(), ZirError> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unit_f = EdgeFact::typed(ZirType::Unit);

    // Potentially non-terminating helper containing a Theta loop.
    let (imp_rid, _) = mb.create_region(RegionKind::Function, &[])?;
    let (tbody, tparams) = mb.create_region(RegionKind::ThetaBody, &[param(unit_f.clone())])?;
    let (_, ctrue) = mb.emit_const(tbody, ConstVal::Bool(true), bool_f, sp)?;
    mb.set_region_results(tbody, &[ctrue, tparams[0]])?;
    let (_, u0) = mb.emit_const(imp_rid, ConstVal::Unit, unit_f.clone(), sp)?;
    let (_, touts) = mb.emit_theta(imp_rid, tbody, &[u0], std::slice::from_ref(&unit_f), sp)?;
    mb.set_region_results(imp_rid, &[touts[0]])?;
    let imp_fid = mb.add_function(interner.intern("spin_theta"), imp_rid, false, sp)?;

    let (h_rid, _) = mb.create_region(RegionKind::Function, &[])?;
    let _ = mb.emit_apply(h_rid, ApplyTarget::Direct(imp_fid), &[], &[unit_f], sp)?;
    let iset = emit_static_iset(&mut mb, h_rid, 1, 10, sp)?;
    mb.set_region_results(h_rid, &[iset])?;
    let h_fid = mb.add_function(interner.intern("effectful_set"), h_rid, false, sp)?;

    build_caller_with_contains(&mut mb, &mut interner, h_fid, sp)?;
    let module = mb.finish();
    validate_module(&module)?;

    let (out, folded) = fold_static_interval_sets(module)?;
    validate_module(&out)?;
    assert_eq!(
        folded, 0,
        "effectful_set() must NOT be folded or eliminated"
    );
    let has_apply = out.nodes.iter_enumerated().any(
        |(_, n)| matches!(n.kind, NodeKind::Apply { target: ApplyTarget::Direct(f) } if f == h_fid),
    );
    assert!(has_apply, "call to effectful_set() must be preserved");
    Ok(())
}

#[test]
fn isp1_rejects_recursive_and_indirect_apply_inside_static_interval_set_fn() -> Result<(), ZirError>
{
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let is_f = EdgeFact::typed(ZirType::Record(Vec::new()));

    // Self-recursive 0-param function must not be folded.
    let (rec_rid, _) = mb.create_region(RegionKind::Function, &[])?;
    let rec_fid = FuncId(0);
    let _ = mb.emit_apply(rec_rid, ApplyTarget::Direct(rec_fid), &[], &[is_f], sp)?;
    let iset = emit_static_iset(&mut mb, rec_rid, 0, 5, sp)?;
    mb.set_region_results(rec_rid, &[iset])?;
    assert_eq!(
        mb.add_function(interner.intern("spin"), rec_rid, false, sp)?,
        rec_fid
    );
    build_caller_with_contains(&mut mb, &mut interner, rec_fid, sp)?;
    let module = mb.finish();
    validate_module(&module)?;
    let (out, folded) = fold_static_interval_sets(module)?;
    validate_module(&out)?;
    assert_eq!(folded, 0, "self-recursive spin() must NOT be folded");

    // Indirect Apply inside a 0-param function must also be rejected.
    let mut mb2 = ModuleBuilder::new();
    let (ind_rid, _) = mb2.create_region(RegionKind::Function, &[])?;
    let unit_f = EdgeFact::typed(ZirType::Unit);
    let (_, lam_val) = mb2.emit_const(ind_rid, ConstVal::Unit, unit_f.clone(), sp)?;
    let _ = mb2.emit_apply(ind_rid, ApplyTarget::Indirect, &[lam_val], &[unit_f], sp)?;
    let iset2 = emit_static_iset(&mut mb2, ind_rid, 0, 5, sp)?;
    mb2.set_region_results(ind_rid, &[iset2])?;
    let ind_fid = mb2.add_function(interner.intern("indirect_set"), ind_rid, false, sp)?;
    build_caller_with_contains(&mut mb2, &mut interner, ind_fid, sp)?;
    let mod2 = mb2.finish();
    validate_module(&mod2)?;
    let (out2, folded2) = fold_static_interval_sets(mod2)?;
    validate_module(&out2)?;
    assert_eq!(
        folded2, 0,
        "indirect apply inside 0-param fn must NOT be folded"
    );
    Ok(())
}

#[test]
fn isp1_still_folds_two_hop_pure_static_interval_set_fn() -> Result<(), ZirError> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let is_f = EdgeFact::typed(ZirType::Record(Vec::new()));

    let (g_rid, _) = mb.create_region(RegionKind::Function, &[])?;
    let g_iset = emit_static_iset(&mut mb, g_rid, 1, 10, sp)?;
    mb.set_region_results(g_rid, &[g_iset])?;
    let g_fid = mb.add_function(interner.intern("base_set"), g_rid, false, sp)?;

    let (f_rid, _) = mb.create_region(RegionKind::Function, &[])?;
    let (_, g_vals) = mb.emit_apply(
        f_rid,
        ApplyTarget::Direct(g_fid),
        &[],
        std::slice::from_ref(&is_f),
        sp,
    )?;
    let extra = emit_static_iset(&mut mb, f_rid, 20, 30, sp)?;
    let (_, merged) = mb.emit_prim(f_rid, PrimOp::SetUnion, &[g_vals[0], extra], is_f, sp)?;
    mb.set_region_results(f_rid, &[merged])?;
    let f_fid = mb.add_function(interner.intern("ext_set"), f_rid, false, sp)?;

    build_caller_with_contains(&mut mb, &mut interner, f_fid, sp)?;
    let module = mb.finish();
    validate_module(&module)?;

    let (out, folded) = fold_static_interval_sets(module)?;
    validate_module(&out)?;
    assert!(folded >= 1, "pure 2-hop ext_set() must still fold");
    assert!(
        out.nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::RangeContains))),
        "x in ext_set() must lower to TestIntervalSet"
    );
    Ok(())
}

fn build_scaling_module(n_queries: usize) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let is_f = EdgeFact::typed(ZirType::Record(Vec::new()));

    let (g_rid, _) = mb.create_region(RegionKind::Function, &[])?;
    let g_iset = emit_static_iset(&mut mb, g_rid, 0, 100, sp)?;
    mb.set_region_results(g_rid, &[g_iset])?;
    let g_fid = mb.add_function(interner.intern("base"), g_rid, false, sp)?;

    let (m_rid, params) = mb.create_region(RegionKind::Function, &[param(int_f)])?;
    let (_, s_vals) = mb.emit_apply(m_rid, ApplyTarget::Direct(g_fid), &[], &[is_f], sp)?;
    let mut acc = None;
    for _ in 0..n_queries {
        let (_, hit) = mb.emit_prim(
            m_rid,
            PrimOp::SetContains,
            &[s_vals[0], params[0]],
            bool_f.clone(),
            sp,
        )?;
        acc = Some(match acc {
            None => hit,
            Some(prev) => {
                mb.emit_prim(m_rid, PrimOp::Or, &[prev, hit], bool_f.clone(), sp)?
                    .1
            }
        });
    }
    mb.set_region_results(m_rid, &[acc.unwrap_or(params[0])])?;
    mb.add_function(interner.intern("main"), m_rid, true, sp)?;
    Ok(mb.finish())
}

fn assert_linear(report: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    println!(
        "[scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.small_n,
        report.large_n,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    Ok(())
}

#[test]
fn isp1_pmu_linear_scaling_and_negative_controls() -> Result<(), Box<dyn Error>> {
    let rep = check_scaling(
        "interval_set_pe_linear",
        64,
        512,
        |n| build_scaling_module(n).ok(),
        |m| {
            if let Some(module) = m
                && let Ok((out, cnt)) = fold_static_interval_sets(module.clone())
            {
                black_box((out.nodes.len(), cnt));
            }
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)?;

    let quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_neg = check_scaling(
        "neg_ctrl_unexpected_alloc",
        32,
        256,
        |n| n,
        |&n| {
            let v = vec![1u8; n * 64];
            black_box(v.len());
        },
    )?;
    assert!(matches!(
        alloc_neg.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

#[test]
fn isp1_region_is_pure_covers_gamma_else_handle_unit_len_and_range_contains() -> Result<(), ZirError>
{
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unit_f = EdgeFact::typed(ZirType::Unit);
    let is_f = EdgeFact::typed(ZirType::Record(Vec::new()));
    let err_sym = interner.intern("err");

    let (h_rid, _) = mb.create_region(RegionKind::Function, &[])?;
    let (_, cond) = mb.emit_const(h_rid, ConstVal::Bool(true), bool_f.clone(), sp)?;
    let (g0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, u0) = mb.emit_const(g0, ConstVal::Unit, unit_f.clone(), sp)?;
    mb.set_region_results(g0, &[u0])?;
    let (g1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, u1) = mb.emit_const(g1, ConstVal::Unit, unit_f.clone(), sp)?;
    mb.set_region_results(g1, &[u1])?;
    let _ = mb.emit_gamma(
        h_rid,
        cond,
        &[],
        &[g0, g1],
        std::slice::from_ref(&unit_f),
        sp,
    )?;

    let (ebody, _) = mb.create_region(RegionKind::ElseBody, &[])?;
    let (_, eu) = mb.emit_const(ebody, ConstVal::Unit, unit_f.clone(), sp)?;
    mb.set_region_results(ebody, &[eu])?;
    let atom_param = param(EdgeFact::typed(ZirType::Atom(Some(err_sym))));
    let (earm, _) = mb.create_region(RegionKind::ElseHandler, std::slice::from_ref(&atom_param))?;
    let (_, eau) = mb.emit_const(earm, ConstVal::Unit, unit_f.clone(), sp)?;
    mb.set_region_results(earm, &[eau])?;
    let (edef, _) = mb.create_region(RegionKind::ElseHandler, &[atom_param])?;
    let (_, edu) = mb.emit_const(edef, ConstVal::Unit, unit_f.clone(), sp)?;
    mb.set_region_results(edef, &[edu])?;
    let arm = ElseArm {
        atom: err_sym,
        handler: earm,
    };
    let _ = mb.emit_else_handle(
        h_rid,
        ebody,
        &[arm],
        Some(edef),
        &[],
        std::slice::from_ref(&unit_f),
        sp,
    )?;

    let (_, c1) = mb.emit_const(h_rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, c5) = mb.emit_const(h_rid, ConstVal::Int(Int::from(5)), int_f.clone(), sp)?;
    let rng_f = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let (_, r1) = mb.emit_prim(
        h_rid,
        PrimOp::RangeMake { inclusive: true },
        &[c1, c5],
        rng_f,
        sp,
    )?;
    let (_, unit_c) = mb.emit_const(h_rid, ConstVal::Unit, unit_f.clone(), sp)?;
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown)));
    let (_, arr) = mb.emit_prim(h_rid, PrimOp::ArrayMake, &[r1, unit_c], arr_f, sp)?;
    let mk_val = ConstVal::Bytes(INTERVAL_SET_MAKE_MAGIC.to_vec());
    let (_, mk) = mb.emit_const(h_rid, mk_val, unit_f, sp)?;
    let (_, iset) = mb.emit_prim(h_rid, PrimOp::SetMake, &[mk, arr], is_f.clone(), sp)?;
    mb.set_region_results(h_rid, &[iset])?;
    let h_fid = mb.add_function(interner.intern("rich_pure_set"), h_rid, false, sp)?;

    let (m_rid, params) = mb.create_region(RegionKind::Function, &[param(int_f.clone())])?;
    let (_, s_vals) = mb.emit_apply(m_rid, ApplyTarget::Direct(h_fid), &[], &[is_f], sp)?;
    let (_, slen) = mb.emit_prim(m_rid, PrimOp::SetLen, &[s_vals[0]], int_f.clone(), sp)?;
    let (_, _rlen) = mb.emit_prim(m_rid, PrimOp::RangeLen, &[s_vals[0]], int_f.clone(), sp)?;
    let (_, c5m) = mb.emit_const(m_rid, ConstVal::Int(Int::from(5)), int_f, sp)?;
    let (_, eq_ok) = mb.emit_prim(m_rid, PrimOp::Eq, &[slen, c5m], bool_f.clone(), sp)?;
    let (_, rc_ok) = mb.emit_prim(
        m_rid,
        PrimOp::RangeContains,
        &[s_vals[0], params[0]],
        bool_f.clone(),
        sp,
    )?;
    let (_, sc_ok) = mb.emit_prim(
        m_rid,
        PrimOp::SetContains,
        &[s_vals[0], params[0]],
        bool_f.clone(),
        sp,
    )?;
    let (_, not_ok) = mb.emit_prim(m_rid, PrimOp::Not, &[sc_ok], bool_f.clone(), sp)?;
    let (_, p1) = mb.emit_prim(m_rid, PrimOp::Or, &[eq_ok, rc_ok], bool_f.clone(), sp)?;
    let (_, p2) = mb.emit_prim(m_rid, PrimOp::Or, &[p1, not_ok], bool_f, sp)?;
    mb.set_region_results(m_rid, &[p2])?;
    mb.add_function(interner.intern("main"), m_rid, true, sp)?;

    let module = mb.finish();
    validate_module(&module)?;
    let (out, folded) = fold_static_interval_sets(module)?;
    validate_module(&out)?;
    assert!(
        folded >= 4,
        "expected SetLen, RangeLen, Eq, RangeContains, Not to fold"
    );
    Ok(())
}

#[test]
fn isp1_covers_dynamic_prim_operands_and_impure_output_skip() -> Result<(), ZirError> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let unit_f = EdgeFact::typed(ZirType::Unit);
    let is_f = EdgeFact::typed(ZirType::Record(Vec::new()));

    let (imp_rid, _) = mb.create_region(RegionKind::Function, &[])?;
    let mut imp_int = int_f.clone();
    imp_int.purity = zed_zir::Purity::Impure;
    let (_, c0) = mb.emit_const(imp_rid, ConstVal::Int(Int::from(0)), imp_int, sp)?;
    mb.set_region_results(imp_rid, &[c0])?;
    let _ = mb.add_function(interner.intern("impure_const_fn"), imp_rid, false, sp)?;

    let (m_rid, params) = mb.create_region(RegionKind::Function, &[param(int_f.clone())])?;
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let (_, dyn_arr) = mb.emit_prim(m_rid, PrimOp::ArrayMake, &[params[0]], arr_f, sp)?;
    let mk_val = ConstVal::Bytes(INTERVAL_SET_MAKE_MAGIC.to_vec());
    let (_, mk) = mb.emit_const(m_rid, mk_val, unit_f, sp)?;
    let (_, dyn_iset) = mb.emit_prim(m_rid, PrimOp::SetMake, &[mk, dyn_arr], is_f.clone(), sp)?;
    let (_, dyn_u) = mb.emit_prim(
        m_rid,
        PrimOp::SetUnion,
        &[dyn_iset, dyn_iset],
        is_f.clone(),
        sp,
    )?;
    let (_, c1) = mb.emit_const(m_rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, c2) = mb.emit_const(m_rid, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, _non_iset) = mb.emit_prim(m_rid, PrimOp::SetUnion, &[c1, c2], is_f, sp)?;
    let (_, dyn_len) = mb.emit_prim(m_rid, PrimOp::SetLen, &[dyn_u], int_f, sp)?;
    mb.set_region_results(m_rid, &[dyn_len])?;
    mb.add_function(interner.intern("main"), m_rid, true, sp)?;

    let mut module = mb.finish();
    module.cryptosafe_funcs.push(FuncId(0));
    validate_module(&module)?;
    let (out, folded) = fold_static_interval_sets(module)?;
    validate_module(&out)?;
    assert_eq!(folded, 0);
    Ok(())
}
