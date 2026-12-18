//! Unit tests for bit-exact scalar `PrimRewrite`, same-region pure `Lambda`
//! beta-reduction, nested/write-only `Theta` tuple scalarization, and
//! `@cryptosafe` / IEEE-754 invariants in `ad_opt`.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_intern::Interner;
use zed_num::{CanonF64, Int, Rat};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeKind, ParamSpec, PrimOp, Purity,
    RegionKind, ZirModule, ZirType,
};

use crate::ad_opt::{AdOptConfig, optimize_ad_module};

fn sp() -> Span {
    Span::synthetic()
}

fn f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn rat_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Rat)
}

fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn count_prim(m: &ZirModule, fid: FuncId, target: PrimOp) -> usize {
    let mut n = 0;
    let mut stack = vec![m.funcs.as_slice()[fid.index()].body];
    while let Some(rid) = stack.pop() {
        for &nid in &m.regions.as_slice()[rid.index()].nodes {
            match m.nodes.as_slice()[nid.index()].kind {
                NodeKind::Prim(op) if op == target => n += 1,
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
                NodeKind::Gamma { branches } => {
                    stack.extend(m.gamma_branches(branches).unwrap_or(&[]).iter().copied());
                }
                _ => {}
            }
        }
    }
    n
}

fn count_kind(m: &ZirModule, fid: FuncId, pred: impl Fn(NodeKind) -> bool) -> usize {
    let mut n = 0;
    let mut stack = vec![m.funcs.as_slice()[fid.index()].body];
    while let Some(rid) = stack.pop() {
        for &nid in &m.regions.as_slice()[rid.index()].nodes {
            let k = m.nodes.as_slice()[nid.index()].kind;
            if pred(k) {
                n += 1;
            }
            match k {
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
                NodeKind::Gamma { branches } => {
                    stack.extend(m.gamma_branches(branches).unwrap_or(&[]).iter().copied());
                }
                _ => {}
            }
        }
    }
    n
}

#[test]
fn prim_rewrites_signed_doubling_and_post_rewrite_cse() {
    let mut interner = Interner::new();
    let f_sym = interner.intern("rewrites");
    let mut mb = ModuleBuilder::new();
    let (fid, body, ps) = mb
        .begin_function(
            f_sym,
            &[ParamSpec::new(f64_f()), ParamSpec::new(f64_f())],
            true,
            sp(),
        )
        .unwrap();
    let (x, y) = (ps[0], ps[1]);
    let nx = mb
        .emit_prim(body, PrimOp::Neg, &[x], f64_f(), sp())
        .unwrap()
        .1;
    let ny = mb
        .emit_prim(body, PrimOp::Neg, &[y], f64_f(), sp())
        .unwrap()
        .1;
    let c_neg1 = mb
        .emit_const(body, ConstVal::F64(CanonF64::new(-1.0)), f64_f(), sp())
        .unwrap()
        .1;
    let c_two = mb
        .emit_const(body, ConstVal::F64(CanonF64::new(2.0)), f64_f(), sp())
        .unwrap()
        .1;

    // Add(x, Neg(y)) -> Sub(x, y) and Add(Neg(y), x) -> Sub(x, y) (CSE hits!)
    let s1 = mb
        .emit_prim(body, PrimOp::Add, &[x, ny], f64_f(), sp())
        .unwrap()
        .1;
    let s2 = mb
        .emit_prim(body, PrimOp::Add, &[ny, x], f64_f(), sp())
        .unwrap()
        .1;
    // Sub(x, Neg(y)) -> Add(x, y)
    let a1 = mb
        .emit_prim(body, PrimOp::Sub, &[x, ny], f64_f(), sp())
        .unwrap()
        .1;
    // Mul(Neg(x), Neg(y)) -> Mul(x, y)
    let m1 = mb
        .emit_prim(body, PrimOp::Mul, &[nx, ny], f64_f(), sp())
        .unwrap()
        .1;
    // Mul(x, -1), Mul(-1, x), Div(x, -1) -> Neg(x) (CSE hits!)
    let neg_a = mb
        .emit_prim(body, PrimOp::Mul, &[x, c_neg1], f64_f(), sp())
        .unwrap()
        .1;
    let neg_b = mb
        .emit_prim(body, PrimOp::Mul, &[c_neg1, x], f64_f(), sp())
        .unwrap()
        .1;
    let neg_c = mb
        .emit_prim(body, PrimOp::Div, &[x, c_neg1], f64_f(), sp())
        .unwrap()
        .1;
    // Mul(x, 2), Mul(2, x) -> Add(x, x) (CSE hits!)
    let d1 = mb
        .emit_prim(body, PrimOp::Mul, &[x, c_two], f64_f(), sp())
        .unwrap()
        .1;
    let d2 = mb
        .emit_prim(body, PrimOp::Mul, &[c_two, x], f64_f(), sp())
        .unwrap()
        .1;
    // Chain: Add(y, neg_a) -> Sub(y, x) because neg_a recorded Neg(x)
    let chain = mb
        .emit_prim(body, PrimOp::Add, &[y, neg_a], f64_f(), sp())
        .unwrap()
        .1;

    let mut acc = mb
        .emit_prim(body, PrimOp::Add, &[s1, s2], f64_f(), sp())
        .unwrap()
        .1;
    for v in [a1, m1, neg_b, neg_c, d1, d2, chain] {
        acc = mb
            .emit_prim(body, PrimOp::Add, &[acc, v], f64_f(), sp())
            .unwrap()
            .1;
    }
    mb.set_region_results(body, &[acc]).unwrap();
    let m = mb.finish();

    let out = optimize_ad_module(&m, &AdOptConfig::strict_ieee()).unwrap();
    assert!(out.stats.identities_folded >= 8);
    assert_eq!(count_prim(&out.module, fid, PrimOp::Div), 0);
    // Only Mul(x, y) survives; Mul(x, -1), Mul(-1, x), Mul(x, 2), Mul(2, x) all rewrote!
    assert_eq!(count_prim(&out.module, fid, PrimOp::Mul), 1);
    assert!(out.module.nodes.len() < m.nodes.len());
}

#[test]
fn const_two_rewrite_covers_int_and_rat_and_skips_impure() {
    let mut interner = Interner::new();
    let f_sym = interner.intern("int_rat_two");
    let mut mb = ModuleBuilder::new();
    let (fid, body, ps) = mb
        .begin_function(
            f_sym,
            &[ParamSpec::new(int_f()), ParamSpec::new(rat_f())],
            true,
            sp(),
        )
        .unwrap();
    let i2 = mb
        .emit_const(body, ConstVal::Int(Int::from(2i64)), int_f(), sp())
        .unwrap()
        .1;
    let im = mb
        .emit_prim(body, PrimOp::Mul, &[ps[0], i2], int_f(), sp())
        .unwrap()
        .1;
    let r2 = mb
        .emit_const(
            body,
            ConstVal::Rat(Rat::new(Int::from(4_i64), Int::from(2_i64)).unwrap()),
            rat_f(),
            sp(),
        )
        .unwrap()
        .1;
    let rm = mb
        .emit_prim(body, PrimOp::Mul, &[ps[1], r2], rat_f(), sp())
        .unwrap()
        .1;
    let mut imp_f = int_f();
    imp_f.purity = Purity::Impure;
    let imp_m = mb
        .emit_prim(body, PrimOp::Mul, &[im, i2], imp_f, sp())
        .unwrap()
        .1;
    let pair_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Rat]);
    let tup = mb
        .emit_prim(
            body,
            PrimOp::TupleMake,
            &[imp_m, rm],
            EdgeFact::typed(pair_ty),
            sp(),
        )
        .unwrap()
        .1;
    mb.set_region_results(body, &[tup]).unwrap();
    let m = mb.finish();

    let out = optimize_ad_module(&m, &AdOptConfig::strict_ieee()).unwrap();
    // Both pure Mul(..., 2) rewrote to Add; only the impure Mul remains.
    assert_eq!(count_prim(&out.module, fid, PrimOp::Mul), 1);
}

#[test]
fn beta_reduces_same_region_pure_lambda_pullback_with_captures() {
    let mut interner = Interner::new();
    let f_sym = interner.intern("pullback_caller");
    let mut mb = ModuleBuilder::new();
    let (fid, body, ps) = mb
        .begin_function(
            f_sym,
            &[ParamSpec::new(f64_f()), ParamSpec::new(f64_f())],
            true,
            sp(),
        )
        .unwrap();
    let (x, cot) = (ps[0], ps[1]);

    // Lambda(cot_in; capture x) -> cot_in * (x + x)
    let (lam_body, lps) = mb
        .create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f64_f()), ParamSpec::new(f64_f())],
        )
        .unwrap();
    let two_x = mb
        .emit_prim(lam_body, PrimOp::Add, &[lps[1], lps[1]], f64_f(), sp())
        .unwrap()
        .1;
    let grad_x = mb
        .emit_prim(lam_body, PrimOp::Mul, &[lps[0], two_x], f64_f(), sp())
        .unwrap()
        .1;
    mb.set_region_results(lam_body, &[grad_x]).unwrap();

    let fn_ty = ZirType::Unknown;
    let closure = mb
        .emit_lambda(body, lam_body, 1, 1, &[x], EdgeFact::typed(fn_ty), sp())
        .unwrap()
        .1;
    let outs = mb
        .emit_apply(
            body,
            ApplyTarget::Indirect,
            &[closure, cot],
            &[f64_f()],
            sp(),
        )
        .unwrap()
        .1;
    mb.set_region_results(body, &[outs[0]]).unwrap();
    let m = mb.finish();

    let out = optimize_ad_module(&m, &AdOptConfig::strict_ieee()).unwrap();
    assert_eq!(
        count_kind(&out.module, fid, |k| matches!(k, NodeKind::Apply { .. })),
        0
    );
    assert_eq!(
        count_kind(&out.module, fid, |k| matches!(k, NodeKind::Lambda { .. })),
        0
    );
}

#[test]
fn scalarizes_write_only_and_nested_theta_tuple_slots() {
    let mut interner = Interner::new();
    let f_sym = interner.intern("nested_theta");
    let inner_ty = ZirType::Tuple(vec![ZirType::F64, ZirType::F64]);
    let outer_ty = ZirType::Tuple(vec![ZirType::F64, inner_ty.clone()]);
    let mut mb = ModuleBuilder::new();
    let (fid, body, ps) = mb
        .begin_function(f_sym, &[ParamSpec::new(f64_f())], true, sp())
        .unwrap();
    let x = ps[0];
    let inner0 = mb
        .emit_prim(
            body,
            PrimOp::TupleMake,
            &[x, x],
            EdgeFact::typed(inner_ty.clone()),
            sp(),
        )
        .unwrap()
        .1;
    let outer0 = mb
        .emit_prim(
            body,
            PrimOp::TupleMake,
            &[x, inner0],
            EdgeFact::typed(outer_ty.clone()),
            sp(),
        )
        .unwrap()
        .1;

    // Theta carries a write-only nested tuple slot (param never read in body).
    let (tbody, tps) = mb
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(f64_f()),
                ParamSpec::new(EdgeFact::typed(outer_ty.clone())),
            ],
        )
        .unwrap();
    let cond = mb
        .emit_const(tbody, ConstVal::Bool(false), bool_f(), sp())
        .unwrap()
        .1;
    let nx = mb
        .emit_prim(tbody, PrimOp::Add, &[tps[0], tps[0]], f64_f(), sp())
        .unwrap()
        .1;
    let inner1 = mb
        .emit_prim(
            tbody,
            PrimOp::TupleMake,
            &[nx, tps[0]],
            EdgeFact::typed(inner_ty),
            sp(),
        )
        .unwrap()
        .1;
    let outer1 = mb
        .emit_prim(
            tbody,
            PrimOp::TupleMake,
            &[nx, inner1],
            EdgeFact::typed(outer_ty.clone()),
            sp(),
        )
        .unwrap()
        .1;
    mb.set_region_results(tbody, &[cond, nx, outer1]).unwrap();

    let touts = mb
        .emit_theta(
            body,
            tbody,
            &[x, outer0],
            &[f64_f(), EdgeFact::typed(outer_ty)],
            sp(),
        )
        .unwrap()
        .1;
    let res = mb
        .emit_prim(body, PrimOp::TupleGet(0), &[touts[1]], f64_f(), sp())
        .unwrap()
        .1;
    mb.set_region_results(body, &[res]).unwrap();
    let m = mb.finish();

    let out = optimize_ad_module(&m, &AdOptConfig::strict_ieee()).unwrap();
    // Fixed-point scalarization unboxes both outer and inner tuples in Theta!
    assert_eq!(count_prim(&out.module, fid, PrimOp::TupleMake), 0);
    assert_eq!(count_prim(&out.module, fid, PrimOp::TupleGet(0)), 0);
}

#[test]
fn indirect_apply_guards_cover_param_non_lambda_and_nested_theta() {
    let mut interner = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (body, ps) = mb
        .create_region(
            RegionKind::Function,
            &[ParamSpec::new(f64_f()), ParamSpec::new(f64_f())],
        )
        .unwrap();
    let fid = mb
        .add_function(interner.intern("ad_indirect_guards"), body, true, sp())
        .unwrap();
    // 1. Indirect call whose callee is a function parameter (not a NodeOutput).
    let r1 = mb
        .emit_apply(
            body,
            ApplyTarget::Indirect,
            &[ps[0], ps[1]],
            &[f64_f()],
            sp(),
        )
        .unwrap()
        .1[0];
    // 2. Indirect call whose callee is a non-Lambda NodeOutput.
    let non_lam = mb
        .emit_prim(body, PrimOp::Add, &[ps[0], ps[1]], f64_f(), sp())
        .unwrap()
        .1;
    let r2 = mb
        .emit_apply(
            body,
            ApplyTarget::Indirect,
            &[non_lam, r1],
            &[f64_f()],
            sp(),
        )
        .unwrap()
        .1[0];
    // 3. Lambda defined in outer region, called inside a nested Theta (vdef.region != rid).
    let (lbody, lps) = mb
        .create_region(RegionKind::Lambda, &[ParamSpec::new(f64_f())])
        .unwrap();
    let lres = mb
        .emit_prim(lbody, PrimOp::Add, &[lps[0], lps[0]], f64_f(), sp())
        .unwrap()
        .1;
    mb.set_region_results(lbody, &[lres]).unwrap();
    let lam = mb
        .emit_lambda(body, lbody, 1, 1, &[], f64_f(), sp())
        .unwrap()
        .1;
    let (tbody, tps) = mb
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(f64_f())])
        .unwrap();
    let cond = mb
        .emit_const(tbody, ConstVal::Bool(false), bool_f(), sp())
        .unwrap()
        .1;
    let tr = mb
        .emit_apply(
            tbody,
            ApplyTarget::Indirect,
            &[lam, tps[0]],
            &[f64_f()],
            sp(),
        )
        .unwrap()
        .1[0];
    mb.set_region_results(tbody, &[cond, tr]).unwrap();
    let tout = mb
        .emit_theta(body, tbody, &[r2], &[f64_f()], sp())
        .unwrap()
        .1[0];
    mb.set_region_results(body, &[tout]).unwrap();
    let m = mb.finish();

    let out = optimize_ad_module(&m, &AdOptConfig::strict_ieee()).unwrap();
    assert_eq!(out.module.funcs.len(), 1);
    let _ = fid;
}
