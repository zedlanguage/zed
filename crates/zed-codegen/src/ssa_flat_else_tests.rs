use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, NodeId, ParamSpec,
    PrimOp, RegionId, RegionKind, ShareRoots, ValueId, ZirType, plan_module_rc, verify_rc_balance,
};

use crate::proof_opts::analyze_module_opts;
use crate::ssa_flat_else::{
    AnalysisCtx, find_flat_body_tail_node, is_guaranteed_heap_array, is_pure_unboxed_prefix_node,
    trivial_select_branch_result,
};
use crate::ssa_share::ShareLowerIndex;
use crate::{AtomTable, JitConfig, JitModule, OptLevel};

#[path = "ssa_flat_else_tests_ext.rs"]
mod ext;

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn compile_speed(b: ModuleBuilder, atoms: AtomTable) {
    let m = b.finish();
    let rc = plan_module_rc(&m).expect("rc");
    verify_rc_balance(&m, &rc).expect("verify");
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
    };
    let _jit = JitModule::compile(&m, &rc, cfg).expect("compile");
    let aot_cfg = crate::AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
        emit_main: false,
        ..crate::AotConfig::default()
    };
    let _obj = crate::emit_module_object(&m, &rc, None, None, &aot_cfg).expect("aot");
}

fn emit_else_prim(
    b: &mut ModuleBuilder,
    parent: RegionId,
    op: PrimOp,
    ins: &[ValueId],
    body_res_ty: ZirType,
    oob: SymId,
    out_fact: EdgeFact,
) -> ValueId {
    let sp = Span::synthetic();
    let u = EdgeFact::typed(ZirType::Union(vec![body_res_ty, ZirType::Atom(Some(oob))]));
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[]).expect("eb");
    let (_, gv) = b.emit_prim(eb, op, ins, u, sp).expect("prim");
    b.set_region_results(eb, &[gv]).expect("eb res");
    let (ha, _) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob))))],
        )
        .expect("ha");
    let (_, fb) = if matches!(op, PrimOp::ArraySet) {
        b.emit_prim(ha, PrimOp::ArrayMake, &[], out_fact.clone(), sp)
            .expect("fb_arr")
    } else {
        b.emit_const(ha, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)
            .expect("z")
    };
    b.set_region_results(ha, &[fb]).expect("ha res");
    let arm = ElseArm {
        atom: oob,
        handler: ha,
    };
    let (_, mv) = b
        .emit_else_handle(parent, eb, &[arm], None, &[], &[out_fact], sp)
        .expect("else");
    mv[0]
}

fn emit_else_arr_get(
    b: &mut ModuleBuilder,
    parent: RegionId,
    arr: ValueId,
    idx: ValueId,
    oob: SymId,
    out_fact: EdgeFact,
) -> ValueId {
    emit_else_prim(
        b,
        parent,
        PrimOp::ArrayGet,
        &[arr, idx],
        ZirType::Int,
        oob,
        out_fact,
    )
}

#[test]
fn is_guaranteed_heap_array_and_invalid_id_guards() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let idx_f = EdgeFact::typed(ZirType::Int);
    let sym = interner.intern("heap_arr_check");

    let mut b = ModuleBuilder::new();
    let (fid, r, ps) = b
        .begin_function(
            sym,
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(idx_f.clone()),
                ParamSpec::new(bounded(0, 10)),
                ParamSpec::new(bounded(0, 10)),
                ParamSpec::new(EdgeFact::typed(ZirType::F64)),
            ],
            true,
            sp,
        )
        .expect("begin_function");
    let (mk_nid, mk_v) = b
        .emit_prim(r, PrimOp::ArrayMake, &[], arr_f.clone(), sp)
        .expect("ArrayMake");
    let (drop_mk_nid, _) = b
        .emit_prim(r, PrimOp::ArrayMake, &[ps[2]], arr_f.clone(), sp)
        .expect("UnusedArrayMake");
    let (push_rc_nid, _) = b
        .emit_prim(r, PrimOp::ArrayPush, &[ps[0], ps[2]], arr_f.clone(), sp)
        .expect("ArrayPushRc");
    let (get_nid, get_v) = b
        .emit_prim(r, PrimOp::ArrayGet, &[ps[0], ps[1]], arr_f.clone(), sp)
        .expect("ArrayGet");
    let b_f = EdgeFact::typed(ZirType::Bool);
    let u_f = bounded(0, 100);
    let f_f = EdgeFact::typed(ZirType::F64);
    let (bit_nid, bit_v) = b
        .emit_prim(r, PrimOp::BitAnd, &[ps[2], ps[3]], u_f.clone(), sp)
        .expect("BitAnd");
    let (lt_nid, lt_v) = b
        .emit_prim(r, PrimOp::Lt, &[ps[2], ps[3]], b_f.clone(), sp)
        .expect("Lt");
    let (fadd_nid, fadd_v) = b
        .emit_prim(r, PrimOp::Add, &[ps[4], ps[4]], f_f, sp)
        .expect("FAdd");
    let (div_nid, div_v) = b
        .emit_prim(r, PrimOp::Div, &[ps[2], ps[3]], u_f.clone(), sp)
        .expect("Div");
    let (box_in_nid, box_in_v) = b
        .emit_prim(r, PrimOp::Lt, &[ps[1], ps[1]], b_f.clone(), sp)
        .expect("BoxedLt");
    let (box_const_nid, box_const_v) = b
        .emit_const(r, ConstVal::Int(Int::from(7)), idx_f, sp)
        .expect("BoxConst");
    let (long_br, _) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(u_f.clone())])
        .expect("long_br");
    let (lp_nid, lp_v) = b.emit_load_param(long_br, 0, u_f.clone(), sp).expect("lp");
    let (_, s1) = b
        .emit_prim(long_br, PrimOp::BitAnd, &[lp_v, ps[3]], u_f.clone(), sp)
        .expect("s1");
    let (_, s2) = b
        .emit_prim(long_br, PrimOp::BitOr, &[s1, ps[2]], u_f.clone(), sp)
        .expect("s2");
    let (_, s3) = b
        .emit_prim(long_br, PrimOp::BitXor, &[s2, ps[3]], u_f.clone(), sp)
        .expect("s3");
    let (_, s4) = b
        .emit_prim(long_br, PrimOp::BitAnd, &[s3, lp_v], u_f.clone(), sp)
        .expect("s4");
    b.set_region_results(long_br, &[s4]).expect("long_br res");
    let (impure_br, _) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(u_f.clone())])
        .expect("impure_br");
    let (_, bad_br_v) = b
        .emit_prim(impure_br, PrimOp::Div, &[ps[2], ps[3]], u_f.clone(), sp)
        .expect("bad_br");
    b.set_region_results(impure_br, &[bad_br_v])
        .expect("impure_br res");
    let (gamma_nid, gamma_vs) = b
        .emit_gamma(
            r,
            lt_v,
            &[ps[2]],
            &[long_br, impure_br],
            std::slice::from_ref(&u_f),
            sp,
        )
        .expect("long_gamma");
    let _ = fid;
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
    let (_, empty_else_vs) = b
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
    let (bad_tail_eb, _) = b
        .create_region(RegionKind::ElseBody, &[])
        .expect("bad_tail_eb");
    let (_, bt_v) = b
        .emit_prim(
            bad_tail_eb,
            PrimOp::BitAnd,
            &[ps[2], ps[3]],
            u_f.clone(),
            sp,
        )
        .expect("bt_v");
    b.set_region_results(bad_tail_eb, &[bt_v])
        .expect("bad_tail_eb res");
    let (bad_tail_eh, _) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))],
        )
        .expect("bad_tail_eh");
    b.set_region_results(bad_tail_eh, &[ps[2]])
        .expect("bad_tail_eh res");
    let (_, bt_else_vs) = b
        .emit_else_handle(
            r,
            bad_tail_eb,
            &[],
            Some(bad_tail_eh),
            &[],
            std::slice::from_ref(&u_f),
            sp,
        )
        .expect("bt_else");
    let (impure_pref_eb, _) = b
        .create_region(RegionKind::ElseBody, &[])
        .expect("impure_pref_eb");
    let (_, ip_div) = b
        .emit_prim(
            impure_pref_eb,
            PrimOp::Div,
            &[ps[2], ps[3]],
            u_f.clone(),
            sp,
        )
        .expect("ip_div");
    let (_, ip_get) = b
        .emit_prim(
            impure_pref_eb,
            PrimOp::ArrayGet,
            &[ps[0], ip_div],
            u_f.clone(),
            sp,
        )
        .expect("ip_get");
    b.set_region_results(impure_pref_eb, &[ip_get])
        .expect("impure_pref_eb res");
    let (impure_pref_eh, _) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))],
        )
        .expect("impure_pref_eh");
    b.set_region_results(impure_pref_eh, &[ps[2]])
        .expect("impure_pref_eh res");
    let (_, ip_else_vs) = b
        .emit_else_handle(
            r,
            impure_pref_eb,
            &[],
            Some(impure_pref_eh),
            &[],
            std::slice::from_ref(&u_f),
            sp,
        )
        .expect("ip_else");
    b.set_region_results(
        r,
        &[
            ps[0],
            mk_v,
            get_v,
            bit_v,
            lt_v,
            fadd_v,
            div_v,
            box_in_v,
            box_const_v,
            gamma_vs[0],
            empty_else_vs[0],
            bt_else_vs[0],
            ip_else_vs[0],
        ],
    )
    .expect("results");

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
    let par_roots = ShareRoots::new().with_parallel_node(get_nid);
    let par_share = ShareLowerIndex::build(&m, Some(&par_roots), false).expect("par_share");
    let par_actx = AnalysisCtx {
        share: &par_share,
        ..actx
    };

    assert!(rc.node(push_rc_nid).is_some_and(|o| !o.pre.is_empty()));
    assert!(
        rc.node(drop_mk_nid)
            .is_some_and(|o| o.pre.is_empty() && !o.post.is_empty())
    );
    assert!(par_share.has_node_promotions(get_nid));
    assert!(is_guaranteed_heap_array(&opt, &m, ps[0]));
    assert!(!is_guaranteed_heap_array(&opt, &m, ps[1]));
    assert!(!is_guaranteed_heap_array(&opt, &m, mk_v));
    assert!(is_guaranteed_heap_array(&opt, &m, get_v));
    assert!(!is_pure_unboxed_prefix_node(actx, NodeId(9999)));
    assert!(!is_pure_unboxed_prefix_node(actx, mk_nid));
    assert!(!is_pure_unboxed_prefix_node(actx, push_rc_nid));
    assert!(!is_pure_unboxed_prefix_node(actx, drop_mk_nid));
    assert!(!is_pure_unboxed_prefix_node(par_actx, get_nid));
    assert!(is_pure_unboxed_prefix_node(actx, bit_nid));
    assert!(is_pure_unboxed_prefix_node(actx, lt_nid));
    assert!(is_pure_unboxed_prefix_node(actx, fadd_nid));
    assert!(!is_pure_unboxed_prefix_node(actx, div_nid));
    assert!(!is_pure_unboxed_prefix_node(actx, box_in_nid));
    assert!(!is_pure_unboxed_prefix_node(actx, box_const_nid));
    assert!(!is_pure_unboxed_prefix_node(actx, gamma_nid));
    assert!(is_pure_unboxed_prefix_node(actx, lp_nid));
    assert!(trivial_select_branch_result(actx, long_br).is_none());
    assert!(trivial_select_branch_result(actx, impure_br).is_none());
    assert!(trivial_select_branch_result(actx, r).is_none());
    assert!(find_flat_body_tail_node(actx, RegionId(9999), &[]).is_none());
    assert!(find_flat_body_tail_node(actx, empty_eb, &[ps[0]]).is_none());
    assert!(find_flat_body_tail_node(actx, bad_tail_eb, &[bt_v]).is_none());
    assert!(find_flat_body_tail_node(actx, impure_pref_eb, &[ip_get]).is_none());
    assert!(find_flat_body_tail_node(actx, r, &[ps[0]]).is_none());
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
    let mv = emit_else_arr_get(&mut b, tb, ps[0], tps[1], oob, idx_f.clone());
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
    compile_speed(b, atoms);
}

#[test]
fn pure_prefix_covers_float_add_cmp_and_div_reject() -> Result<(), Box<dyn std::error::Error>> {
    let sp = Span::synthetic();
    let (f64_f, i_f, b_f) = (
        EdgeFact::typed(ZirType::F64),
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let mut it = Interner::new();
    let atoms = AtomTable::from_interner(&mut it);
    let oob = atoms.out_of_bounds;
    let mut b = ModuleBuilder::new();
    let ps_def = [
        ParamSpec::new(arr_f),
        ParamSpec::new(f64_f.clone()),
        ParamSpec::new(i_f.clone()),
    ];
    let (fid, r, ps) = b.begin_function(it.intern("prefix_mix"), &ps_def, true, sp)?;
    b.set_entry(fid);
    let (eb1, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, fsum) = b.emit_prim(eb1, PrimOp::Add, &[ps[1], ps[1]], f64_f, sp)?;
    let _ = b.emit_prim(eb1, PrimOp::Lt, &[fsum, ps[1]], b_f, sp)?;
    let (_, g1) = b.emit_prim(eb1, PrimOp::ArrayGet, &[ps[0], ps[2]], i_f.clone(), sp)?;
    b.set_region_results(eb1, &[g1])?;
    let (eh1, _) = b.create_region(RegionKind::ElseHandler, &[])?;
    let (_, z1) = b.emit_const(eh1, ConstVal::Int(Int::from(0)), i_f.clone(), sp)?;
    b.set_region_results(eh1, &[z1])?;
    let (_, e1) = b.emit_else_handle(r, eb1, &[(oob, eh1)], None, i_f.clone(), sp)?;
    let (eb2, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, q) = b.emit_prim(eb2, PrimOp::Div, &[e1, ps[2]], i_f.clone(), sp)?;
    let (_, g2) = b.emit_prim(eb2, PrimOp::ArrayGet, &[ps[0], q], i_f.clone(), sp)?;
    b.set_region_results(eb2, &[g2])?;
    let (eh2, _) = b.create_region(RegionKind::ElseHandler, &[])?;
    let (_, z2) = b.emit_const(eh2, ConstVal::Int(Int::from(7)), i_f.clone(), sp)?;
    b.set_region_results(eh2, &[z2])?;
    let (_, e2) = b.emit_else_handle(r, eb2, &[(oob, eh2)], None, i_f, sp)?;
    b.set_region_results(r, &[e2])?;
    let jit = compile_speed(b, atoms);
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (v9, xf, i0) = (OwnedWord::int(9), OwnedWord::f64(1.5), OwnedWord::int(0));
    let arr = ctx.heap.alloc_array_owned(&[&v9])?;
    let out = jit.call_by_name_owned(it.intern("prefix_mix"), &mut ctx, &[&arr, &xf, &i0])?;
    for w in [out, arr, v9, xf, i0] {
        let _ = ctx.heap.release(w);
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
