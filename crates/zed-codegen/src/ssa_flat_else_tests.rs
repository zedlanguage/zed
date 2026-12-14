use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, NodeId, ParamSpec,
    PrimOp, RegionId, RegionKind, ValueId, ZirType, plan_module_rc, verify_rc_balance,
};

use crate::proof_opts::analyze_module_opts;
use crate::ssa_flat_else::{
    AnalysisCtx, find_flat_body_tail_node, is_guaranteed_heap_array, is_pure_unboxed_prefix_node,
    trivial_select_branch_result,
};
use crate::ssa_share::ShareLowerIndex;
use crate::{AtomTable, JitConfig, JitModule, OptLevel};

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn emit_else_arr_get(
    b: &mut ModuleBuilder,
    parent: RegionId,
    arr: ValueId,
    idx: ValueId,
    oob: SymId,
    out_fact: EdgeFact,
    sp: Span,
) -> ValueId {
    let get_u = EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(oob))]));
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[]).expect("eb");
    let (_, gv) = b
        .emit_prim(eb, PrimOp::ArrayGet, &[arr, idx], get_u, sp)
        .expect("get");
    b.set_region_results(eb, &[gv]).expect("eb res");
    let (ha, _) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob))))],
        )
        .expect("ha");
    let (_, z) = b
        .emit_const(ha, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)
        .expect("z");
    b.set_region_results(ha, &[z]).expect("ha res");
    let (_, mv) = b
        .emit_else_handle(
            parent,
            eb,
            &[ElseArm {
                atom: oob,
                handler: ha,
            }],
            None,
            &[],
            &[out_fact],
            sp,
        )
        .expect("else");
    mv[0]
}

#[test]
fn is_guaranteed_heap_array_and_invalid_id_guards() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let idx_f = EdgeFact::typed(ZirType::Int);
    let sym = interner.intern("heap_arr_check");

    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b
        .begin_function(
            sym,
            &[ParamSpec::new(arr_f.clone()), ParamSpec::new(idx_f)],
            true,
            sp,
        )
        .expect("begin_function");
    let (_, mk_v) = b
        .emit_prim(r, PrimOp::ArrayMake, &[], arr_f.clone(), sp)
        .expect("ArrayMake");
    let (_, get_v) = b
        .emit_prim(r, PrimOp::ArrayGet, &[ps[0], ps[1]], arr_f.clone(), sp)
        .expect("ArrayGet");
    let (empty_eb, _) = b
        .create_region(RegionKind::ElseBody, &[])
        .expect("empty_eb");
    b.set_region_results(empty_eb, &[ps[0]])
        .expect("empty_eb res");
    let (empty_eh, _) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))],
        )
        .expect("empty_eh");
    b.set_region_results(empty_eh, &[ps[0]])
        .expect("empty_eh res");
    let _ = b
        .emit_else_handle(
            r,
            empty_eb,
            &[],
            Some(empty_eh),
            &[],
            std::slice::from_ref(&arr_f),
            sp,
        )
        .expect("empty_else");
    b.set_region_results(r, &[ps[0]]).expect("results");

    let m = b.finish();
    let rc = plan_module_rc(&m).expect("rc");
    let opt = analyze_module_opts(&m, &rc, true);
    let share = ShareLowerIndex::build(&m, None, false).expect("share");
    let actx = AnalysisCtx {
        zir: &m,
        rc: &rc,
        opt: &opt,
        share: &share,
    };

    assert!(is_guaranteed_heap_array(&opt, &m, ps[0]));
    assert!(!is_guaranteed_heap_array(&opt, &m, ps[1]));
    assert!(!is_guaranteed_heap_array(&opt, &m, mk_v));
    assert!(is_guaranteed_heap_array(&opt, &m, get_v));
    assert!(!is_pure_unboxed_prefix_node(actx, NodeId(9999)));
    assert!(find_flat_body_tail_node(actx, RegionId(9999), &[]).is_none());
    assert!(find_flat_body_tail_node(actx, empty_eb, &[ps[0]]).is_none());
    assert!(find_flat_body_tail_node(actx, r, &[ps[0], ps[1]]).is_none());
    assert!(trivial_select_branch_result(actx, RegionId(9999)).is_none());
}

#[test]
fn theta_hoisted_flat_licm_else_get_and_elided_bounds() {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let oob = interner.intern("outOfBounds");
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let idx_f = bounded(0, 100);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let mut b = ModuleBuilder::new();
    let sym = interner.intern("theta_licm_else_get");
    let (_, r, ps) = b
        .begin_function(
            sym,
            &[ParamSpec::new(arr_f.clone()), ParamSpec::new(idx_f.clone())],
            true,
            sp,
        )
        .expect("begin_function");
    let (_, c0) = b
        .emit_const(r, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)
        .expect("c0");
    let (tb, tps) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(idx_f.clone()),
                ParamSpec::new(idx_f.clone()),
                ParamSpec::new(bounded(0, 10_000)),
            ],
        )
        .expect("theta_body");
    let mv = emit_else_arr_get(&mut b, tb, ps[0], tps[1], oob, idx_f.clone(), sp);
    let (_, c1) = b
        .emit_const(tb, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)
        .expect("c1");
    let (_, ni) = b
        .emit_prim(tb, PrimOp::Add, &[tps[1], c1], idx_f.clone(), sp)
        .expect("ni");
    let (_, nacc) = b
        .emit_prim(tb, PrimOp::Add, &[tps[3], mv], bounded(0, 10_000), sp)
        .expect("nacc");
    let (_, cond) = b
        .emit_prim(tb, PrimOp::Lt, &[ni, tps[2]], bool_f, sp)
        .expect("cond");
    b.set_region_results(tb, &[cond, tps[0], ni, tps[2], nacc])
        .expect("tb res");
    let (_, tout) = b
        .emit_theta(
            r,
            tb,
            &[ps[0], c0, ps[1], c0],
            &[arr_f, idx_f.clone(), idx_f, bounded(0, 10_000)],
            sp,
        )
        .expect("theta");
    b.set_region_results(r, &[tout[3]]).expect("r res");

    let m = b.finish();
    let rc = plan_module_rc(&m).expect("rc");
    verify_rc_balance(&m, &rc).expect("verify");
    let _jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )
    .expect("compile");
}

#[test]
fn else_get_elide_bounds_and_hoisted_boxed_idx() {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let oob = interner.intern("outOfBounds");
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let idx_f = bounded(0, 10);
    let dyn_f = EdgeFact::typed(ZirType::Unknown);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let s1 = interner.intern("elide_else_get");
    let (_, r1, _) = b.begin_function(s1, &[], true, sp).expect("fn1");
    let (_, k10) = b
        .emit_const(r1, ConstVal::Int(Int::from(10)), bounded(10, 10), sp)
        .expect("k10");
    let (_, k20) = b
        .emit_const(r1, ConstVal::Int(Int::from(20)), bounded(20, 20), sp)
        .expect("k20");
    let (_, k0) = b
        .emit_const(r1, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)
        .expect("k0");
    let (_, mk) = b
        .emit_prim(r1, PrimOp::ArrayMake, &[k10, k20], arr_f.clone(), sp)
        .expect("mk");
    let m1 = emit_else_arr_get(&mut b, r1, mk, k0, oob, bounded(0, 100), sp);
    b.set_region_results(r1, &[m1]).expect("r1 res");
    let s2 = interner.intern("hoisted_boxed_idx");
    let (_, r2, p2) = b
        .begin_function(
            s2,
            &[ParamSpec::new(arr_f.clone()), ParamSpec::new(dyn_f.clone())],
            true,
            sp,
        )
        .expect("fn2");
    let (_, c0) = b
        .emit_const(r2, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)
        .expect("c0");
    let (tb, tps) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(idx_f.clone()),
                ParamSpec::new(dyn_f.clone()),
            ],
        )
        .expect("tb");
    let _m2 = emit_else_arr_get(&mut b, tb, tps[0], tps[2], oob, idx_f.clone(), sp);
    let (_, c1) = b
        .emit_const(tb, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)
        .expect("c1");
    let (_, ni) = b
        .emit_prim(tb, PrimOp::Add, &[tps[1], c1], idx_f.clone(), sp)
        .expect("ni");
    let (_, cond) = b
        .emit_prim(tb, PrimOp::Lt, &[ni, c1], bool_f, sp)
        .expect("cond");
    b.set_region_results(tb, &[cond, tps[0], ni, tps[2]])
        .expect("tb res");
    let (_, tout) = b
        .emit_theta(r2, tb, &[p2[0], c0, p2[1]], &[arr_f, idx_f, dyn_f], sp)
        .expect("theta");
    b.set_region_results(r2, &[tout[1]]).expect("r2 res");
    let m = b.finish();
    let rc = plan_module_rc(&m).expect("rc");
    verify_rc_balance(&m, &rc).expect("verify");
    let _jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )
    .expect("compile");
}
