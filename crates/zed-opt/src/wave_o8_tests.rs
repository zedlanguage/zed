//! Comprehensive unit tests for Wave O8 (`gamma_refine`, `theta_licm`, `wave_o8_util`).

use std::error::Error;

use zed_ds::Id;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    Congruence, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, RegionId, RegionKind, ValueId, ZirType, validate_module,
};

use crate::wave_o8_util::{
    compute_region_preorder_and_crypto, domain_i128_bounds_of, domain_singleton,
    rewrite_uses_in_region_tree, value_i128_interval, value_used_in_region_tree,
};
use crate::{hoist_pure_theta_invariants, refine_gamma_predicates};

type Res = Result<(), Box<dyn Error>>;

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
fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}
fn dom_iv(lo: i64, hi: i64) -> EdgeFact {
    let mut f = f_int();
    f.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )));
    f
}

#[test]
fn wave_o8_gamma_compound_predicates_rel_bounds_and_param_forwarding() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let mut fset_fact = dom_iv(0, 5);
    if let Some(d) = &mut fset_fact.domain {
        d.finite_set = Some(vec![Int::from(0), Int::from(3), Int::from(5)]);
    }
    let params = [p(fset_fact), p(dom_iv(1, 10))];
    let (fid, root, pv) = b.begin_function(interner.intern("compound"), &params, true, sp())?;
    b.set_entry(fid);
    // ArrayMake of length 3 -> ArrayLen gives known const 3.
    let (_, c1) = b.emit_const(root, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, c5) = b.emit_const(root, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, arr) = b.emit_prim(root, PrimOp::ArrayMake, &[c1, c1, c1], f_arr_int(), sp())?;
    let (_, alen) = b.emit_prim(root, PrimOp::ArrayLen, &[arr], f_int(), sp())?;

    // Build !(x >= alen || x == 5) && (x < y) && (x <= y) && (y > x) && (y >= x) && (x != 5)
    let (_, g_ge) = b.emit_prim(root, PrimOp::Ge, &[pv[0], alen], f_bool(), sp())?;
    let (_, g_eq5) = b.emit_prim(root, PrimOp::Eq, &[pv[0], c5], f_bool(), sp())?;
    let (_, g_or) = b.emit_prim(root, PrimOp::Or, &[g_ge, g_eq5], f_bool(), sp())?;
    let (_, g_not) = b.emit_prim(root, PrimOp::Not, &[g_or], f_bool(), sp())?;
    let (_, g_lt) = b.emit_prim(root, PrimOp::Lt, &[pv[0], pv[1]], f_bool(), sp())?;
    let (_, g_le) = b.emit_prim(root, PrimOp::Le, &[pv[0], pv[1]], f_bool(), sp())?;
    let (_, g_gt) = b.emit_prim(root, PrimOp::Gt, &[pv[1], pv[0]], f_bool(), sp())?;
    let (_, g_and1) = b.emit_prim(root, PrimOp::And, &[g_not, g_lt], f_bool(), sp())?;
    let (_, g_and2) = b.emit_prim(root, PrimOp::And, &[g_le, g_gt], f_bool(), sp())?;
    let (_, pred) = b.emit_prim(root, PrimOp::And, &[g_and1, g_and2], f_bool(), sp())?;

    // Arms capture pv[0] directly (NOT forwarded yet) to exercise ensure_arm_param slow path!
    let (rf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, rf_add) = b.emit_prim(rf, PrimOp::Add, &[pv[0], pv[1]], f_int(), sp())?;
    b.set_region_results(rf, &[rf_add])?;
    let (rt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, rt_add) = b.emit_prim(rt, PrimOp::Add, &[pv[0], pv[1]], f_int(), sp())?;
    b.set_region_results(rt, &[rt_add])?;
    let (_, go) = b.emit_gamma(root, pred, &[], &[rf, rt], &[f_int()], sp())?;

    // Exercise Ne on hi==5 (tightens hi to 4) and Le negation (false arm -> Gt) + ArrayLen interval.
    let (_, ne5) = b.emit_prim(root, PrimOp::Ne, &[pv[0], c5], f_bool(), sp())?;
    let (_, le_len) = b.emit_prim(root, PrimOp::Le, &[pv[0], alen], f_bool(), sp())?;
    let (_, ne_and_le) = b.emit_prim(root, PrimOp::And, &[ne5, le_len], f_bool(), sp())?;
    let (rf_n, fpn) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
    b.set_region_results(rf_n, &[fpn[0]])?;
    let (rt_n, tpn) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
    b.set_region_results(rt_n, &[tpn[0]])?;
    let (_, _gon) = b.emit_gamma(root, ne_and_le, &[pv[0]], &[rf_n, rt_n], &[f_int()], sp())?;

    // Exercise standalone Le so false arm negates Le -> Gt.
    let (rf_l, fpl) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
    b.set_region_results(rf_l, &[fpl[0]])?;
    let (rt_l, tpl) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
    b.set_region_results(rt_l, &[tpl[0]])?;
    let (_, _gol) = b.emit_gamma(root, le_len, &[pv[0]], &[rf_l, rt_l], &[f_int()], sp())?;

    // Contradictory predicate: (x < 1) && (x > 5) -> DomainSummary::bottom() in true arm.
    let (_, lt1) = b.emit_prim(root, PrimOp::Lt, &[pv[0], c1], f_bool(), sp())?;
    let (_, gt5) = b.emit_prim(root, PrimOp::Gt, &[pv[0], c5], f_bool(), sp())?;
    let (_, bad_p) = b.emit_prim(root, PrimOp::And, &[lt1, gt5], f_bool(), sp())?;
    let (rf2, fp2) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
    b.set_region_results(rf2, &[fp2[0]])?;
    let (rt2, tp2) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
    b.set_region_results(rt2, &[tp2[0]])?;
    let (_, go2) = b.emit_gamma(root, bad_p, &[pv[0]], &[rf2, rt2], &[f_int()], sp())?;
    let (_, fin) = b.emit_prim(root, PrimOp::Add, &[go[0], go2[0]], f_int(), sp())?;
    b.set_region_results(root, &[fin])?;

    let mut m = b.finish();
    validate_module(&m)?;
    let rep = refine_gamma_predicates(&mut m)?;
    assert!(rep.facts_refined >= 2 && rep.params_forwarded >= 1);
    assert!(
        m.edge_fact(tp2[0])
            .and_then(|f| f.domain.as_ref())
            .is_some_and(|d| d.is_bottom)
    );
    Ok(())
}

#[test]
fn wave_o8_theta_div_mod_tuple_record_and_return_sync() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let tup_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    let field_a = interner.intern("a");
    let rec_ty = ZirType::Record(vec![(field_a, ZirType::Int)]);
    let params = [
        p(dom_iv(10, 100)),
        p(dom_iv(2, 10)),
        p(dom_iv(-5, -2)),
        p(EdgeFact::typed(tup_ty.clone())),
        p(EdgeFact::typed(rec_ty.clone())),
    ];
    let (fid, root, pv) = b.begin_function(interner.intern("licm_ops"), &params, true, sp())?;
    b.set_entry(fid);
    let (_, zero) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let lf = [
        f_int(),
        dom_iv(10, 100),
        dom_iv(2, 10),
        dom_iv(-5, -2),
        EdgeFact::typed(tup_ty),
        EdgeFact::typed(rec_ty),
    ];
    let lp: Vec<ParamSpec> = lf.iter().cloned().map(p).collect();
    let (body, bp) = b.create_region(RegionKind::ThetaBody, &lp)?;
    // Proved-safe Div (positive & negative divisor), Mod (blo >= 1), TupleGet, RecordGet.
    let (_, d1) = b.emit_prim(body, PrimOp::Div, &[bp[1], bp[2]], f_int(), sp())?;
    let (_, d2) = b.emit_prim(body, PrimOp::Div, &[bp[1], bp[3]], f_int(), sp())?;
    let mut neg1_f = dom_iv(-1, -1);
    neg1_f.purity = zed_zir::Purity::Pure;
    let (_, neg1) = b.emit_const(body, ConstVal::Int(Int::from(-1)), neg1_f, sp())?;
    let (_, _d3_dead) = b.emit_prim(body, PrimOp::Div, &[bp[1], neg1], f_int(), sp())?;
    let (_, md) = b.emit_prim(body, PrimOp::Mod, &[bp[1], bp[2]], f_int(), sp())?;
    let (_, tg) = b.emit_prim(body, PrimOp::TupleGet(0), &[bp[4]], f_int(), sp())?;
    let (_, rg) = b.emit_prim(body, PrimOp::RecordGet(field_a), &[bp[5]], f_int(), sp())?;
    let (_, s1) = b.emit_prim(body, PrimOp::Add, &[d1, d2], f_int(), sp())?;
    let (_, s2) = b.emit_prim(body, PrimOp::Add, &[md, tg], f_int(), sp())?;
    let (_, s3) = b.emit_prim(body, PrimOp::Add, &[s1, s2], f_int(), sp())?;
    let (_, s4) = b.emit_prim(body, PrimOp::Add, &[s3, rg], f_int(), sp())?;
    let (_, next) = b.emit_prim(body, PrimOp::Add, &[bp[0], s4], f_int(), sp())?;
    let (_, cond) = b.emit_prim(body, PrimOp::Lt, &[next, bp[1]], f_bool(), sp())?;
    let res = [cond, next, bp[1], bp[2], bp[3], bp[4], bp[5]];
    b.set_region_results(body, &res)?;
    b.emit_return(body, &res, sp())?;

    let (_, outs) = b.emit_theta(
        root,
        body,
        &[zero, pv[0], pv[1], pv[2], pv[3], pv[4]],
        &lf,
        sp(),
    )?;
    b.set_region_results(root, &[outs[0]])?;
    let mut m = b.finish();
    validate_module(&m)?;

    let rep = hoist_pure_theta_invariants(&mut m)?;
    assert!(rep.nodes_hoisted >= 9 && rep.invariant_slots_added >= 1);
    validate_module(&m)?;
    Ok(())
}

#[test]
fn wave_o8_util_helpers_and_else_handle_lambda_traversal() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let atom_fail = interner.intern("fail");
    let (fid, root, pv) =
        b.begin_function(interner.intern("util_walk"), &[p(f_int())], true, sp())?;
    b.set_entry(fid);
    b.record_cryptosafe(fid);

    // ElseHandle + default arm + Lambda child regions
    let (eb, ep) = b.create_region(RegionKind::ElseBody, &[p(f_int())])?;
    b.set_region_results(eb, &[ep[0]])?;
    let (ea, eap) = b.create_region(RegionKind::ElseHandler, &[p(f_int())])?;
    b.set_region_results(ea, &[eap[0]])?;
    let (ed, edp) = b.create_region(RegionKind::ElseHandler, &[p(f_int())])?;
    b.set_region_results(ed, &[edp[0]])?;
    let (_, eo) = b.emit_else_handle(
        root,
        eb,
        &[ElseArm {
            atom: atom_fail,
            handler: ea,
        }],
        Some(ed),
        &[pv[0]],
        &[f_int()],
        sp(),
    )?;
    let (lb, lp) = b.create_region(RegionKind::Lambda, &[p(f_int())])?;
    b.set_region_results(lb, &[lp[0]])?;
    let (_, _lam) = b.emit_lambda(root, lb, 0, 1, &[], EdgeFact::typed(ZirType::Unknown), sp())?;
    b.set_region_results(root, &eo)?;
    let mut m = b.finish();

    let (preorder, in_crypto) = compute_region_preorder_and_crypto(&m);
    assert!(preorder.len() >= 5 && in_crypto.iter().all(|&c| c));
    assert!(value_used_in_region_tree(&m, root, pv[0]));
    rewrite_uses_in_region_tree(&mut m, root, pv[0], pv[0]);

    // Domain helpers: bottom, singleton congruence, finite_set, interval, array_lens
    let bot = DomainSummary::bottom();
    assert_eq!(domain_singleton(&bot), None);
    let cong_dom = DomainSummary {
        congruence: Congruence::new(Int::from(42), Int::zero()),
        ..Default::default()
    };
    assert_eq!(domain_singleton(&cong_dom), Some(42));
    let fset_dom = DomainSummary {
        finite_set: Some(vec![Int::from(9)]),
        ..Default::default()
    };
    assert_eq!(domain_singleton(&fset_dom), Some(9));
    if let Some(ef) = m.edge_facts.get_mut(pv[0].index()) {
        ef.domain = Some(cong_dom);
    }
    assert_eq!(domain_i128_bounds_of(&m, pv[0]), Some((42, 42)));
    if let Some(ef) = m.edge_facts.get_mut(pv[0].index()) {
        ef.domain = Some(DomainSummary::from_interval(IntInterval::closed(
            Int::from(1),
            Int::from(9),
        )));
    }
    assert_eq!(domain_i128_bounds_of(&m, pv[0]), Some((1, 9)));
    assert_eq!(
        value_i128_interval(&m, pv[0], &[]),
        Some((Some(1), Some(9)))
    );
    Ok(())
}

#[test]
fn wave_o8_edge_cases_dead_hoist_and_non_binary_gamma() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) = b.begin_function(
        interner.intern("edge_cases"),
        &[p(f_int()), p(f_bool())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, c1) = b.emit_const(root, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, arr) = b.emit_prim(root, PrimOp::ArrayMake, &[c1, c1], f_arr_int(), sp())?;
    let (_, alen) = b.emit_prim(root, PrimOp::ArrayLen, &[arr], f_int(), sp())?;

    // 3-way Gamma (br_ids.len() != 2) + bare bool param Gamma (empty pred constraints)
    let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
    b.set_region_results(g0, &[gp0[0]])?;
    let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
    b.set_region_results(g1, &[gp1[0]])?;
    let (g2, gp2) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
    b.set_region_results(g2, &[gp2[0]])?;
    let (_, _g3) = b.emit_gamma(root, pv[0], &[pv[0]], &[g0, g1, g2], &[f_int()], sp())?;

    let (b0, bp0) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
    b.set_region_results(b0, &[bp0[0]])?;
    let (b1, bp1) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
    b.set_region_results(b1, &[bp1[0]])?;
    let (_, _gb) = b.emit_gamma(root, pv[1], &[pv[0]], &[b0, b1], &[f_int()], sp())?;

    // Theta with ONLY a dead hoistable invariant node (exercises needed.is_empty() early return)
    let (tb, tbp) = b.create_region(RegionKind::ThetaBody, &[p(f_int())])?;
    let (_, _dead_inv) = b.emit_prim(tb, PrimOp::Add, &[tbp[0], tbp[0]], f_int(), sp())?;
    let (_, cond) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(tb, &[cond, tbp[0]])?;
    let (_, tout) = b.emit_theta(root, tb, &[pv[0]], &[f_int()], sp())?;
    let (_, res) = b.emit_prim(root, PrimOp::Add, &[tout[0], alen], f_int(), sp())?;
    b.set_region_results(root, &[res])?;

    let mut m = b.finish();
    validate_module(&m)?;
    let mut lens = vec![None; m.values.len()];
    lens[arr.index()] = Some(2);
    assert_eq!(
        value_i128_interval(&m, alen, &lens),
        Some((Some(2), Some(2)))
    );
    assert!(!value_used_in_region_tree(&m, RegionId(999), ValueId(999)));
    rewrite_uses_in_region_tree(&mut m, RegionId(999), ValueId(999), ValueId(999));

    let rg = refine_gamma_predicates(&mut m)?;
    assert_eq!(rg.facts_refined, 0);
    let rt = hoist_pure_theta_invariants(&mut m)?;
    assert_eq!(rt.nodes_hoisted, 1);
    assert_eq!(rt.invariant_slots_added, 0);
    validate_module(&m)?;
    Ok(())
}

#[test]
fn wave_o8_error_and_boundary_paths() -> Res {
    // 1. Invalid ZIR rejected by both passes (covers validate_module(module)? error paths)
    let mut bad = zed_zir::ZirModule::new();
    bad.entry = Some(zed_zir::FuncId(99));
    assert!(refine_gamma_predicates(&mut bad).is_err());
    assert!(hoist_pure_theta_invariants(&mut bad).is_err());

    // 2. Half-open interval & missing domain in domain_singleton / domain_i128_bounds_of
    let half_open = DomainSummary {
        interval: Some(IntInterval {
            lo: None,
            hi: Some(Int::from(5)),
        }),
        ..Default::default()
    };
    assert_eq!(domain_singleton(&half_open), None);
    assert_eq!(domain_singleton(&DomainSummary::default()), None);
    assert_eq!(domain_i128_bounds_of(&bad, ValueId(99)), None);

    // 3. Impure Gamma selector + Gamma where predicate target is unused in arm
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) = b.begin_function(
        interner.intern("impure_and_unused"),
        &[p(f_int()), p(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, z) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let mut imp_b = f_bool();
    imp_b.purity = zed_zir::Purity::Impure;
    let (_, imp_sel) = b.emit_prim(root, PrimOp::Ne, &[pv[0], z], imp_b, sp())?;
    let (r0, p0) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
    b.set_region_results(r0, &[p0[0]])?;
    let (r1, p1) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
    b.set_region_results(r1, &[p1[0]])?;
    let (_, g1) = b.emit_gamma(root, imp_sel, &[pv[1]], &[r0, r1], &[f_int()], sp())?;

    // Pure selector `pv[0] == 0`, but arms only return `pv[1]` (pv[0] is UNUSED in arms!)
    let (_, eq0) = b.emit_prim(root, PrimOp::Eq, &[pv[0], z], f_bool(), sp())?;
    let (u0, up0) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
    b.set_region_results(u0, &[up0[0]])?;
    let (u1, up1) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
    b.set_region_results(u1, &[up1[0]])?;
    let (_, g2) = b.emit_gamma(root, eq0, &[pv[1]], &[u0, u1], &[f_int()], sp())?;
    let (_, out) = b.emit_prim(root, PrimOp::Add, &[g1[0], g2[0]], f_int(), sp())?;
    b.set_region_results(root, &[out])?;

    let mut m = b.finish();
    validate_module(&m)?;
    let rep = refine_gamma_predicates(&mut m)?;
    assert_eq!(rep.facts_refined, 0);
    Ok(())
}

#[test]
fn o3_cov_theta_licm_gamma_refine_and_ml_view() -> Res {
    use crate::ml_view::MlView;
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_f64 = EdgeFact::typed(ZirType::F64);
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let (h_fid, h_root, h_pv) =
        b.begin_function(interner.intern("hlp"), &[p(f_int())], true, sp())?;
    b.set_region_results(h_root, &[h_pv[0]])?;

    // Main fn with: (a) Theta hoisting CastToF64 + non-hoistable ArrayNew, (b) Theta with direct Apply,
    // (c) Theta with empty hoisted set, (d) Gamma with Ne(i128::MAX/MIN) + bottom domain + non-prim cond.
    let mut bot = f_int();
    bot.domain = Some(DomainSummary::bottom());
    let iv_max = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(i128::MAX), Int::from(i128::MAX)),
    ));
    let iv_min = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(i128::MIN), Int::from(i128::MIN)),
    ));
    let (fid, root, pv) = b.begin_function(
        interner.intern("o3_main"),
        &[
            p(f_int()),
            p(f_bool()),
            p(iv_max),
            p(iv_min),
            p(bot),
            p(f_arr.clone()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    // (a) Theta hoisting CastToF64
    let (tb1, tp1) = b.create_region(RegionKind::ThetaBody, &[p(f_int()), p(f_f64.clone())])?;
    let (c_f64_nid, c_f64) = b.emit_prim(tb1, PrimOp::CastToF64, &[tp1[0]], f_f64.clone(), sp())?;
    let (_, _arr_n) = b.emit_prim(tb1, PrimOp::ArrayMake, &[], f_arr, sp())?;
    let (_, z1) = b.emit_const(tb1, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(tb1, &[z1, tp1[0], c_f64])?;
    let (_, f0) = b.emit_const(
        root,
        ConstVal::F64(zed_num::CanonF64::new(0.0)),
        f_f64.clone(),
        sp(),
    )?;
    let (_, t1_out) = b.emit_theta(root, tb1, &[pv[0], f0], &[f_int(), f_f64], sp())?;
    // (b) Theta with direct Apply (skipped by theta_contains_direct_apply)
    let (tb2, tp2) = b.create_region(RegionKind::ThetaBody, &[p(f_int())])?;
    let (_, app_out) = b.emit_apply(
        tb2,
        zed_zir::ApplyTarget::Direct(h_fid),
        &[tp2[0]],
        &[f_int()],
        sp(),
    )?;
    let (_, z2) = b.emit_const(tb2, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(tb2, &[z2, app_out[0]])?;
    let (_, _) = b.emit_theta(root, tb2, &[t1_out[0]], &[f_int()], sp())?;
    // (c) Theta with zero hoistable prims (only const)
    let (tb3, tp3) = b.create_region(RegionKind::ThetaBody, &[p(f_int())])?;
    let (_, z3) = b.emit_const(tb3, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(tb3, &[z3, tp3[0]])?;
    let (_, _) = b.emit_theta(root, tb3, &[pv[0]], &[f_int()], sp())?;
    // (d) Gammas for gamma_refine: non-prim cond (pv[1]), Ne(i128::MAX), Ne(i128::MIN), bottom domain
    let (_, cmax) = b.emit_const(root, ConstVal::Int(Int::from(i128::MAX)), f_int(), sp())?;
    let (_, cmin) = b.emit_const(root, ConstVal::Int(Int::from(i128::MIN)), f_int(), sp())?;
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, ne_max) = b.emit_prim(root, PrimOp::Ne, &[pv[2], cmax], f_bool(), sp())?;
    let (_, ne_min) = b.emit_prim(root, PrimOp::Ne, &[pv[3], cmin], f_bool(), sp())?;
    let (_, eq_bot) = b.emit_prim(root, PrimOp::Eq, &[pv[4], c0], f_bool(), sp())?;
    let (_, alen) = b.emit_prim(root, PrimOp::ArrayLen, &[pv[5]], f_int(), sp())?;
    for (cond, target) in [
        (pv[1], pv[0]),
        (ne_max, pv[2]),
        (ne_min, pv[3]),
        (eq_bot, pv[4]),
    ] {
        let (b0, p0) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
        b.set_region_results(b0, &[p0[0]])?;
        let (b1, p1) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
        b.set_region_results(b1, &[p1[0]])?;
        let _ = b.emit_gamma(root, cond, &[target], &[b0, b1], &[f_int()], sp())?;
    }
    let (_, res) = b.emit_prim(root, PrimOp::Add, &[t1_out[0], alen], f_int(), sp())?;
    b.set_region_results(root, &[res])?;

    // Cryptosafe fn with a Theta to cover theta_licm cryptosafe_skipped + MlView::in_cryptosafe
    let (cs_fid, cs_root, cs_pv) =
        b.begin_function(interner.intern("cs_fn"), &[p(f_int())], true, sp())?;
    let (cs_tb, cs_tp) = b.create_region(RegionKind::ThetaBody, &[p(f_int())])?;
    let (_, cs_z) = b.emit_const(cs_tb, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(cs_tb, &[cs_z, cs_tp[0]])?;
    let (_, cs_out) = b.emit_theta(cs_root, cs_tb, &[cs_pv[0]], &[f_int()], sp())?;
    b.set_region_results(cs_root, &[cs_out[0]])?;

    let mut m = b.finish();
    m.cryptosafe_funcs.push(cs_fid);
    validate_module(&m)?;
    let mv = MlView::new(&m);
    assert!(mv.in_cryptosafe(cs_tb));
    assert!(!mv.in_cryptosafe(tb1));
    assert_eq!(mv.theta_depth(c_f64_nid), 1);
    assert_eq!(mv.producer(pv[0]), None);
    let gr = refine_gamma_predicates(&mut m)?;
    assert!(gr.facts_refined > 0);
    let tl = hoist_pure_theta_invariants(&mut m)?;
    assert!(tl.nodes_hoisted >= 1 && tl.cryptosafe_skipped >= 1);
    Ok(())
}
