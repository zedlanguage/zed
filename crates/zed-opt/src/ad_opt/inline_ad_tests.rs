//! Unit tests covering pure AD callee inlining, bit-exact constant dedup/folding,
//! IEEE-754-safe pure CSE, and fail-closed guards (`@cryptosafe`, recursion,
//! impurity, oversized callees, `StrictIeee` vs `Reals`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, NodeKind, ParBoolOp,
    ParamSpec, PortOp, PrimOp, Purity, RegionKind, ValueId, ZirAdKind, ZirAdSite, ZirModule,
    ZirType,
};

use crate::ad_opt::{AdOptConfig, optimize_ad_module};

fn sp() -> Span {
    Span::synthetic()
}

fn f64_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}

fn f32_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::F32)
}

fn int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn bool_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn count_apply(m: &ZirModule, fid: FuncId) -> usize {
    let mut n = 0;
    let mut stack = vec![m.funcs.as_slice()[fid.index()].body];
    while let Some(rid) = stack.pop() {
        for &nid in &m.regions.as_slice()[rid.index()].nodes {
            match m.nodes.as_slice()[nid.index()].kind {
                NodeKind::Apply { .. } => n += 1,
                NodeKind::Gamma { branches } => {
                    stack.extend(m.gamma_branches(branches).unwrap_or(&[]).iter().copied());
                }
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    for a in m.else_arms(arms).unwrap_or(&[]) {
                        stack.push(a.handler);
                    }
                    if let Some(d) = default_arm {
                        stack.push(d);
                    }
                }
                _ => {}
            }
        }
    }
    n
}

#[test]
fn const_fold_and_cse_f64_f32_int_strict_and_reals() -> Result<(), Box<dyn std::error::Error>> {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let params = [
        ParamSpec::new(f64_fact()),
        ParamSpec::new(f64_fact()),
        ParamSpec::new(f32_fact()),
        ParamSpec::new(int_fact()),
    ];
    let (f, r, p) = b.begin_function(it.intern("f_cse"), &params, true, sp())?;
    let (_, c2) = b.emit_const(r, ConstVal::F64(CanonF64::new(2.0)), f64_fact(), sp())?;
    let (_, c3) = b.emit_const(r, ConstVal::F64(CanonF64::new(3.0)), f64_fact(), sp())?;
    let (_, c2_dup) = b.emit_const(r, ConstVal::F64(CanonF64::new(2.0)), f64_fact(), sp())?;
    let (_, f64_add) = b.emit_prim(r, PrimOp::Add, &[c2, c3], f64_fact(), sp())?;
    let (_, f64_sub) = b.emit_prim(r, PrimOp::Sub, &[f64_add, c2_dup], f64_fact(), sp())?;
    let (_, f64_mul) = b.emit_prim(r, PrimOp::Mul, &[f64_sub, c2], f64_fact(), sp())?;
    let (_, f64_div) = b.emit_prim(r, PrimOp::Div, &[f64_mul, c2], f64_fact(), sp())?;
    let (_, f64_neg) = b.emit_prim(r, PrimOp::Neg, &[f64_div], f64_fact(), sp())?;
    let (_, f64_abs) = b.emit_prim(r, PrimOp::Abs, &[f64_neg], f64_fact(), sp())?;
    // Non-finite div by 0.0 must NOT fold.
    let (_, z0) = b.emit_const(r, ConstVal::F64(CanonF64::new(0.0)), f64_fact(), sp())?;
    let (_, inf_div) = b.emit_prim(r, PrimOp::Div, &[c3, z0], f64_fact(), sp())?;
    // Commutative CSE with known constant in StrictIeee: c2 * x == x * c2, c2 + x == x + c2.
    let (_, m1) = b.emit_prim(r, PrimOp::Mul, &[c2, p[0]], f64_fact(), sp())?;
    let (_, m2) = b.emit_prim(r, PrimOp::Mul, &[p[0], c2], f64_fact(), sp())?;
    let (_, a1) = b.emit_prim(r, PrimOp::Add, &[c2, p[0]], f64_fact(), sp())?;
    let (_, a2) = b.emit_prim(r, PrimOp::Add, &[p[0], c2], f64_fact(), sp())?;
    // Non-commutative and unary CSE.
    let (_, s1) = b.emit_prim(r, PrimOp::Sub, &[p[0], p[1]], f64_fact(), sp())?;
    let (_, s2) = b.emit_prim(r, PrimOp::Sub, &[p[0], p[1]], f64_fact(), sp())?;
    let (_, d1) = b.emit_prim(r, PrimOp::Div, &[p[0], p[1]], f64_fact(), sp())?;
    let (_, d2) = b.emit_prim(r, PrimOp::Div, &[p[0], p[1]], f64_fact(), sp())?;
    let (_, n1) = b.emit_prim(r, PrimOp::Neg, &[p[0]], f64_fact(), sp())?;
    let (_, n2) = b.emit_prim(r, PrimOp::Neg, &[p[0]], f64_fact(), sp())?;
    let (_, ab1) = b.emit_prim(r, PrimOp::Abs, &[p[0]], f64_fact(), sp())?;
    let (_, ab2) = b.emit_prim(r, PrimOp::Abs, &[p[0]], f64_fact(), sp())?;
    // Two unknown F64 params: NOT commuted in StrictIeee, commuted in Reals.
    let (_, u1) = b.emit_prim(r, PrimOp::Mul, &[p[0], p[1]], f64_fact(), sp())?;
    let (_, u2) = b.emit_prim(r, PrimOp::Mul, &[p[1], p[0]], f64_fact(), sp())?;
    // F32 const folding + CSE.
    let (_, f32_a) = b.emit_const(r, ConstVal::F32(CanonF32::new(4.0)), f32_fact(), sp())?;
    let (_, f32_b) = b.emit_const(r, ConstVal::F32(CanonF32::new(2.0)), f32_fact(), sp())?;
    let (_, f32_add) = b.emit_prim(r, PrimOp::Add, &[f32_a, f32_b], f32_fact(), sp())?;
    let (_, f32_sub) = b.emit_prim(r, PrimOp::Sub, &[f32_add, f32_b], f32_fact(), sp())?;
    let (_, f32_mul) = b.emit_prim(r, PrimOp::Mul, &[f32_sub, f32_b], f32_fact(), sp())?;
    let (_, f32_div) = b.emit_prim(r, PrimOp::Div, &[f32_mul, f32_b], f32_fact(), sp())?;
    let (_, f32_neg) = b.emit_prim(r, PrimOp::Neg, &[f32_div], f32_fact(), sp())?;
    let (_, f32_abs) = b.emit_prim(r, PrimOp::Abs, &[f32_neg], f32_fact(), sp())?;
    let (_, f32_c1) = b.emit_prim(r, PrimOp::Mul, &[f32_b, p[2]], f32_fact(), sp())?;
    let (_, f32_c2) = b.emit_prim(r, PrimOp::Mul, &[p[2], f32_b], f32_fact(), sp())?;
    // Int const folding + dedup + overflow/div0 non-fold + Bool/Atom/Unit/Str consts.
    let (_, i4) = b.emit_const(r, ConstVal::Int(Int::from(4)), int_fact(), sp())?;
    let (_, i2) = b.emit_const(r, ConstVal::Int(Int::from(2)), int_fact(), sp())?;
    let (_, i0) = b.emit_const(r, ConstVal::Int(Int::from(0)), int_fact(), sp())?;
    let (_, i_add) = b.emit_prim(r, PrimOp::Add, &[i4, i2], int_fact(), sp())?;
    let (_, i_sub) = b.emit_prim(r, PrimOp::Sub, &[i_add, i2], int_fact(), sp())?;
    let (_, i_mul) = b.emit_prim(r, PrimOp::Mul, &[i_sub, i2], int_fact(), sp())?;
    let (_, i_div) = b.emit_prim(r, PrimOp::Div, &[i_mul, i2], int_fact(), sp())?;
    let (_, i_neg) = b.emit_prim(r, PrimOp::Neg, &[i_div], int_fact(), sp())?;
    let (_, i_abs) = b.emit_prim(r, PrimOp::Abs, &[i_neg], int_fact(), sp())?;
    let (_, i_div0) = b.emit_prim(r, PrimOp::Div, &[i4, i0], int_fact(), sp())?;
    let (_, i_c1) = b.emit_prim(r, PrimOp::Add, &[p[3], i2], int_fact(), sp())?;
    let (_, i_c2) = b.emit_prim(r, PrimOp::Add, &[i2, p[3]], int_fact(), sp())?;
    let (_, b_t) = b.emit_const(r, ConstVal::Bool(true), bool_fact(), sp())?;
    let (_, b_t2) = b.emit_const(r, ConstVal::Bool(true), bool_fact(), sp())?;
    let sym_a = it.intern("ok");
    let atom_f = EdgeFact::typed(ZirType::Atom(Some(sym_a)));
    let (_, at1) = b.emit_const(r, ConstVal::Atom(sym_a), atom_f.clone(), sp())?;
    let (_, at2) = b.emit_const(r, ConstVal::Atom(sym_a), atom_f, sp())?;
    let unit_f = EdgeFact::typed(ZirType::Unit);
    let (_, un1) = b.emit_const(r, ConstVal::Unit, unit_f.clone(), sp())?;
    let (_, un2) = b.emit_const(r, ConstVal::Unit, unit_f, sp())?;
    let str_f = EdgeFact::typed(ZirType::Str);
    let (_, st1) = b.emit_const(r, ConstVal::Str("hi".into()), str_f, sp())?;
    let (_, eq_n) = b.emit_prim(r, PrimOp::Eq, &[p[3], i2], bool_fact(), sp())?;
    let mut imp_f = f64_fact();
    imp_f.purity = Purity::Impure;
    let (_, imp_n) = b.emit_prim(r, PrimOp::Add, &[c2, c3], imp_f, sp())?;
    b.set_region_results(
        r,
        &[
            f64_abs, inf_div, m1, m2, a1, a2, s1, s2, d1, d2, n1, n2, ab1, ab2, u1, u2, f32_abs,
            f32_c1, f32_c2, i_abs, i_div0, i_c1, i_c2, b_t, b_t2, at1, at2, un1, un2, st1, eq_n,
            imp_n,
        ],
    )?;
    b.set_entry(f);
    let m = b.finish();
    let strict = optimize_ad_module(&m, &AdOptConfig::strict_ieee())?;
    let reals = optimize_ad_module(&m, &AdOptConfig::reals())?;
    assert!(strict.stats.identities_folded >= 15);
    assert!(reals.stats.nodes_after < strict.stats.nodes_after);
    Ok(())
}

#[test]
fn inline_ad_callees_across_regions_and_nested_helpers() -> Result<(), Box<dyn std::error::Error>> {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    // Leaf AD helper (0x7800_0001): returns x * x.
    let (f_leaf, r_leaf, p_leaf) = b.begin_function(
        SymId(0x7800_0001),
        &[ParamSpec::new(f64_fact())],
        false,
        sp(),
    )?;
    let (_, sq) = b.emit_prim(
        r_leaf,
        PrimOp::Mul,
        &[p_leaf[0], p_leaf[0]],
        f64_fact(),
        sp(),
    )?;
    b.set_region_results(r_leaf, &[sq])?;
    // Outer AD grad (0x7000_0000): calls f_leaf + Gamma + TupleMake(gx, dead_gy).
    let (f_grad, r_grad, p_grad) = b.begin_function(
        SymId(0x7000_0000),
        &[ParamSpec::new(f64_fact()), ParamSpec::new(f64_fact())],
        false,
        sp(),
    )?;
    let (_, sq_call) = b.emit_apply(
        r_grad,
        ApplyTarget::Direct(f_leaf),
        &[p_grad[0]],
        &[f64_fact()],
        sp(),
    )?;
    let (_, bt) = b.emit_const(r_grad, ConstVal::Bool(true), bool_fact(), sp())?;
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb0, &[sq_call[0]])?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb1, &[p_grad[0]])?;
    let (_, gv) = b.emit_gamma(r_grad, bt, &[], &[gb0, gb1], &[f64_fact()], sp())?;
    let (_, dead_gy) = b.emit_prim(
        r_grad,
        PrimOp::Add,
        &[p_grad[1], p_grad[1]],
        f64_fact(),
        sp(),
    )?;
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::F64, ZirType::F64]));
    let (_, tup) = b.emit_prim(
        r_grad,
        PrimOp::TupleMake,
        &[gv[0], dead_gy],
        tup_f.clone(),
        sp(),
    )?;
    b.set_region_results(r_grad, &[tup])?;
    // Caller with Theta, Lambda, ElseHandle (arm + default), ParBool, LoadParam, PortCall, Return.
    let (f_main, r_main, p_main) =
        b.begin_function(it.intern("main"), &[ParamSpec::new(f64_fact())], true, sp())?;
    let (_, lp) = b.emit_load_param(r_main, 0, f64_fact(), sp())?;
    let (_, half) = b.emit_const(r_main, ConstVal::F64(CanonF64::new(0.5)), f64_fact(), sp())?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f64_fact())])?;
    let (_, call1) = b.emit_apply(
        tb,
        ApplyTarget::Direct(f_grad),
        &[tp[0], half],
        std::slice::from_ref(&tup_f),
        sp(),
    )?;
    let (_, gx) = b.emit_prim(tb, PrimOp::TupleGet(0), &[call1[0]], f64_fact(), sp())?;
    let (_, bf) = b.emit_const(tb, ConstVal::Bool(false), bool_fact(), sp())?;
    b.set_region_results(tb, &[bf, gx])?;
    let (_, tv) = b.emit_theta(r_main, tb, &[lp], &[f64_fact()], sp())?;
    // Lambda, ElseHandle, ParBool, and PortCall in caller to exercise every scoped copy arm.
    let (lb, lpar) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f64_fact())])?;
    b.set_region_results(lb, &[lpar[0]])?;
    let lam_f = EdgeFact::unknown();
    let (_, _lam) = b.emit_lambda(r_main, lb, 1, 1, &[], lam_f, sp())?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(eb, &[tv[0]])?;
    let (ea, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    b.set_region_results(ea, &[p_main[0]])?;
    let (ed, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    b.set_region_results(ed, &[p_main[0]])?;
    let arm = ElseArm {
        atom: it.intern("err"),
        handler: ea,
    };
    let (_, ev) = b.emit_else_handle(r_main, eb, &[arm], Some(ed), &[], &[f64_fact()], sp())?;
    let (pb0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, pbt) = b.emit_const(pb0, ConstVal::Bool(true), bool_fact(), sp())?;
    b.set_region_results(pb0, &[pbt])?;
    let (pb1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, pbt1) = b.emit_const(pb1, ConstVal::Bool(true), bool_fact(), sp())?;
    b.set_region_results(pb1, &[pbt1])?;
    let (_, _pb) = b.emit_par_bool(
        r_main,
        ParBoolOp::And,
        false,
        &[],
        &[pb0, pb1],
        bool_fact(),
        sp(),
    )?;
    let io_sym = it.intern("io");
    let (_, u_st) = b.emit_const(r_main, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp())?;
    let mut eff_u = EdgeFact::typed(ZirType::State(io_sym));
    eff_u.purity = Purity::Impure;
    let (_, _) = b.emit_port_call(r_main, io_sym, PortOp::Push, &[u_st, ev[0]], &[eff_u], sp())?;
    b.emit_return(r_main, &[ev[0]], sp())?;
    b.set_region_results(r_main, &[ev[0]])?;
    b.set_entry(f_main);
    let mut m = b.finish();
    m.ad_sites.push(ZirAdSite {
        func: f_grad,
        primal_func: f_main,
        kind: ZirAdKind::Grad,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: true,
    });
    let res = optimize_ad_module(&m, &AdOptConfig::strict_ieee())?;
    assert_eq!(count_apply(&res.module, f_main), 0);
    assert_eq!(res.module.funcs.len(), m.funcs.len());
    Ok(())
}

#[test]
fn inline_ad_fail_closed_guards() -> Result<(), Box<dyn std::error::Error>> {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    // 1. Recursive AD callee (0x7000_0001) -> NOT inlined.
    let (f_rec, r_rec, p_rec) = b.begin_function(
        SymId(0x7000_0001),
        &[ParamSpec::new(f64_fact())],
        false,
        sp(),
    )?;
    let (_, rc) = b.emit_apply(
        r_rec,
        ApplyTarget::Direct(f_rec),
        &[p_rec[0]],
        &[f64_fact()],
        sp(),
    )?;
    b.set_region_results(r_rec, &[rc[0]])?;
    // 2. Cryptosafe AD callee (0x7000_0002) -> NOT inlined.
    let (f_cs, r_cs, p_cs) = b.begin_function(
        SymId(0x7000_0002),
        &[ParamSpec::new(f64_fact())],
        false,
        sp(),
    )?;
    b.set_region_results(r_cs, &[p_cs[0]])?;
    // 3. Impure AD callee (0x7000_0003) -> NOT inlined.
    let (f_imp, r_imp, p_imp) = b.begin_function(
        SymId(0x7000_0003),
        &[ParamSpec::new(f64_fact())],
        false,
        sp(),
    )?;
    let mut imp_f = f64_fact();
    imp_f.purity = Purity::Impure;
    let (_, im) = b.emit_prim(r_imp, PrimOp::Neg, &[p_imp[0]], imp_f, sp())?;
    b.set_region_results(r_imp, &[im])?;
    // 4. Oversized AD callee (> 128 nodes, 0x7000_0004) -> NOT inlined.
    let (f_big, r_big, p_big) = b.begin_function(
        SymId(0x7000_0004),
        &[ParamSpec::new(f64_fact())],
        false,
        sp(),
    )?;
    let mut acc = p_big[0];
    for _ in 0..130 {
        let (_, nxt) = b.emit_prim(r_big, PrimOp::Add, &[acc, p_big[0]], f64_fact(), sp())?;
        acc = nxt;
    }
    b.set_region_results(r_big, &[acc])?;
    // 5. Disallowed node kind (ElseHandle) in AD callee (0x7000_0005) -> NOT inlined.
    let (f_else, r_else, p_else) = b.begin_function(
        SymId(0x7000_0005),
        &[ParamSpec::new(f64_fact())],
        false,
        sp(),
    )?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(eb, &[p_else[0]])?;
    let (_, ev) = b.emit_else_handle(r_else, eb, &[], None, &[], &[f64_fact()], sp())?;
    b.set_region_results(r_else, &[ev[0]])?;
    // 6. Eligible AD callee (0x7000_0006) called ONLY from a @cryptosafe caller -> NOT inlined.
    let (f_ok, r_ok, p_ok) = b.begin_function(
        SymId(0x7000_0006),
        &[ParamSpec::new(f64_fact())],
        false,
        sp(),
    )?;
    let (_, okv) = b.emit_prim(r_ok, PrimOp::Mul, &[p_ok[0], p_ok[0]], f64_fact(), sp())?;
    b.set_region_results(r_ok, &[okv])?;
    let (f_cs_caller, r_csc, p_csc) = b.begin_function(
        it.intern("cs_caller"),
        &[ParamSpec::new(f64_fact())],
        true,
        sp(),
    )?;
    let (_, c_ok) = b.emit_apply(
        r_csc,
        ApplyTarget::Direct(f_ok),
        &[p_csc[0]],
        &[f64_fact()],
        sp(),
    )?;
    b.set_region_results(r_csc, &[c_ok[0]])?;
    // Main caller invoking all rejected callees.
    let (f_main, r_main, p_main) =
        b.begin_function(it.intern("main"), &[ParamSpec::new(f64_fact())], true, sp())?;
    let mut cur: ValueId = p_main[0];
    for callee in [f_rec, f_cs, f_imp, f_big, f_else] {
        let (_, r) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(callee),
            &[cur],
            &[f64_fact()],
            sp(),
        )?;
        cur = r[0];
    }
    b.set_region_results(r_main, &[cur])?;
    b.set_entry(f_main);
    let mut m = b.finish();
    m.cryptosafe_funcs.push(f_cs);
    m.cryptosafe_funcs.push(f_cs_caller);
    let res = optimize_ad_module(&m, &AdOptConfig::strict_ieee())?;
    assert_eq!(count_apply(&res.module, f_main), 5);
    assert_eq!(count_apply(&res.module, f_cs_caller), 1);
    Ok(())
}

#[test]
fn cov_topoff_lambda_theta_intrinsic_and_const_overrides() -> Result<(), Box<dyn std::error::Error>>
{
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let fp = ParamSpec::new(f64_fact());
    let mut pure_unk = EdgeFact::unknown();
    pure_unk.purity = Purity::Pure;
    let (f_cal, r_cal, cv) = b.begin_function(
        it.intern("ad_theta_lam"),
        std::slice::from_ref(&fp),
        false,
        sp(),
    )?;
    let (rt, tv) = b.create_region(RegionKind::ThetaBody, std::slice::from_ref(&fp))?;
    let (_, tcond) = b.emit_const(rt, ConstVal::Bool(false), bool_fact(), sp())?;
    b.set_region_results(rt, &[tcond, tv[0]])?;
    let (_, tr) = b.emit_theta(r_cal, rt, &[cv[0]], &[f64_fact()], sp())?;
    let (rl, lv) = b.create_region(RegionKind::Lambda, std::slice::from_ref(&fp))?;
    b.set_region_results(rl, &[lv[0]])?;
    let (_, lam) = b.emit_lambda(r_cal, rl, 1, 1, &[], pure_unk.clone(), sp())?;
    b.set_region_results(r_cal, &[tr[0], lam])?;

    let (f_main, r_main, mv) =
        b.begin_function(it.intern("main"), std::slice::from_ref(&fp), true, sp())?;
    let (_, call_r) = b.emit_apply(
        r_main,
        ApplyTarget::Direct(f_cal),
        &[mv[0]],
        &[f64_fact(), pure_unk.clone()],
        sp(),
    )?;
    let (rl2, lv2) = b.create_region(RegionKind::Lambda, &[fp])?;
    b.set_region_results(rl2, &[lv2[0]])?;
    let (_, lam2) = b.emit_lambda(r_main, rl2, 1, 1, &[], pure_unk.clone(), sp())?;
    let (_, c2) = b.emit_const(r_main, ConstVal::F64(CanonF64::new(2.0)), f64_fact(), sp())?;
    let (_, c3) = b.emit_const(r_main, ConstVal::F64(CanonF64::new(3.0)), f64_fact(), sp())?;
    let (_, c5) = b.emit_prim(r_main, PrimOp::Add, &[c2, c3], f64_fact(), sp())?;
    let (_, cnan) = b.emit_const(
        r_main,
        ConstVal::F64(CanonF64::new(f64::NAN)),
        f64_fact(),
        sp(),
    )?;
    let (_, n_nan) = b.emit_prim(r_main, PrimOp::Neg, &[cnan], f64_fact(), sp())?;
    let (_, a_nan) = b.emit_prim(r_main, PrimOp::Abs, &[cnan], f64_fact(), sp())?;
    let (_, u_add) = b.emit_prim(r_main, PrimOp::Add, &[c2, c3], pure_unk, sp())?;
    let (_, out) = b.emit_prim(r_main, PrimOp::Add, &[call_r[0], c5], f64_fact(), sp())?;
    let rets = [out, call_r[1], lam2, n_nan, a_nan, u_add];
    b.emit_return(r_main, &rets, sp())?;
    b.set_region_results(r_main, &rets)?;
    b.set_entry(f_main);
    b.record_intrinsic(f_main, zed_zir::IntrinsicId::BitPopcount);
    let mut m = b.finish();
    m.ad_sites.push(ZirAdSite {
        func: f_cal,
        primal_func: f_main,
        kind: ZirAdKind::Grad,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: true,
    });
    let res = optimize_ad_module(&m, &AdOptConfig::default())?;
    zed_zir::validate_module(&res.module)?;
    assert_eq!(count_apply(&res.module, f_main), 0);
    assert_eq!(res.module.intrinsics.len(), 1);
    Ok(())
}
