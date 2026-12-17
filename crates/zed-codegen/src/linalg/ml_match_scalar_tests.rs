//! Structural pattern matcher & Cranelift bridge tests for `FlatLinear*`,
//! `ElemF64Map` (including unary + 3-arg higher-order finite-difference
//! helpers), `TruncF64ToInt`, `Pow2IntToF64`, and `ZirView` (`Wave O27`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind,
    ValueId, ZirModule, ZirType, plan_module_rc,
};

use super::super::ml_match::{MlKernel, ScalarF64Expr, recognize_ml_kernel};
use super::super::ml_view_cg::ZirView;
use crate::{JitConfig, JitModule, OptLevel};

fn sp() -> Span {
    Span::synthetic()
}
fn unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}
fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn ps(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}
fn ci(b: &mut ModuleBuilder, r: RegionId, v: i64) -> ValueId {
    b.emit_const(r, ConstVal::Int(v.into()), int_f(), sp())
        .unwrap()
        .1
}
fn cf(b: &mut ModuleBuilder, r: RegionId, v: f64) -> ValueId {
    b.emit_const(r, ConstVal::F64(zed_num::CanonF64::new(v)), f64_f(), sp())
        .unwrap()
        .1
}
fn pr(b: &mut ModuleBuilder, r: RegionId, op: PrimOp, ins: &[ValueId], f: EdgeFact) -> ValueId {
    b.emit_prim(r, op, ins, f, sp()).unwrap().1
}

fn compile_speed(m: &ZirModule) {
    let rc = plan_module_rc(m).expect("rc");
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        ..Default::default()
    };
    let _jit = JitModule::compile(m, &rc, cfg).expect("jit speed");
}

#[test]
fn elem_f64_map_ho_fd_trunc_pow2_and_zir_view_edges() {
    // 1. ElemF64Map with unary helper + 3-arg higher-order central finite difference
    {
        let mut b = ModuleBuilder::new();
        // Unary helper: u(x) = -x
        let (ur, up) = b
            .create_region(RegionKind::Function, &[ps(f64_f())])
            .unwrap();
        let uneg = pr(&mut b, ur, PrimOp::Neg, &[up[0]], f64_f());
        let c1 = cf(&mut b, ur, 1.0);
        let uadd = pr(&mut b, ur, PrimOp::Add, &[uneg, c1], f64_f());
        b.set_region_results(ur, &[uadd]).unwrap();
        let u_fid = b.add_function(SymId(40), ur, false, sp()).unwrap();

        // 3-arg HO helper: fd(f, x, eps) = (f(x + eps) - f(x - eps)) / (2.0 * eps)
        let (hr, hp) = b
            .create_region(RegionKind::Function, &[ps(unk()), ps(f64_f()), ps(f64_f())])
            .unwrap();
        let xp = pr(&mut b, hr, PrimOp::Add, &[hp[1], hp[2]], f64_f());
        let xm = pr(&mut b, hr, PrimOp::Sub, &[hp[1], hp[2]], f64_f());
        let (_, fp1) = b
            .emit_apply(hr, ApplyTarget::Indirect, &[hp[0], xp], &[f64_f()], sp())
            .unwrap();
        let (_, fm1) = b
            .emit_apply(hr, ApplyTarget::Indirect, &[hp[0], xm], &[f64_f()], sp())
            .unwrap();
        let diff = pr(&mut b, hr, PrimOp::Sub, &[fp1[0], fm1[0]], f64_f());
        let two = cf(&mut b, hr, 2.0);
        let den = pr(&mut b, hr, PrimOp::Mul, &[two, hp[2]], f64_f());
        let quo = pr(&mut b, hr, PrimOp::Div, &[diff, den], f64_f());
        b.set_region_results(hr, &[quo]).unwrap();
        let fd_fid = b.add_function(SymId(41), hr, false, sp()).unwrap();

        // Main map function
        let (fr, fp) = b.create_region(RegionKind::Function, &[ps(unk())]).unwrap();
        let i0 = ci(&mut b, fr, 0);
        let empty = pr(&mut b, fr, PrimOp::ArrayMake, &[], unk());
        let unit_c = b
            .emit_const(fr, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp())
            .unwrap()
            .1;
        let (tb, tp) = b
            .create_region(
                RegionKind::ThetaBody,
                &[
                    ps(int_f()),
                    ps(unk()),
                    ps(unk()),
                    ps(EdgeFact::typed(ZirType::Unit)),
                ],
            )
            .unwrap();
        let (ti, oa, ox, tu) = (tp[0], tp[1], tp[2], tp[3]);
        let alen = pr(&mut b, tb, PrimOp::ArrayLen, &[ox], int_f());
        let cond = pr(&mut b, tb, PrimOp::Lt, &[ti, alen], bool_f());
        let xval = pr(&mut b, tb, PrimOp::ArrayGet, &[ox, ti], f64_f());
        let (_, ux) = b
            .emit_apply(tb, ApplyTarget::Direct(u_fid), &[xval], &[f64_f()], sp())
            .unwrap();
        let (lr, lp) = b.create_region(RegionKind::Lambda, &[ps(f64_f())]).unwrap();
        let (_, lu) = b
            .emit_apply(lr, ApplyTarget::Direct(u_fid), &[lp[0]], &[f64_f()], sp())
            .unwrap();
        let lsq = pr(&mut b, lr, PrimOp::Mul, &[lu[0], lp[0]], f64_f());
        b.set_region_results(lr, &[lsq]).unwrap();
        let (_, lam) = b.emit_lambda(tb, lr, 1, 1, &[], unk(), sp()).unwrap();
        let eps = cf(&mut b, tb, 1e-5);
        let (_, fdv) = b
            .emit_apply(
                tb,
                ApplyTarget::Direct(fd_fid),
                &[lam, ux[0], eps],
                &[f64_f()],
                sp(),
            )
            .unwrap();
        let oa_n = pr(&mut b, tb, PrimOp::ArrayPush, &[oa, fdv[0]], unk());
        let one = ci(&mut b, tb, 1);
        let ti_n = pr(&mut b, tb, PrimOp::Add, &[ti, one], int_f());
        b.set_region_results(tb, &[cond, ti_n, oa_n, ox, tu])
            .unwrap();
        let (_, tres) = b
            .emit_theta(
                fr,
                tb,
                &[i0, empty, fp[0], unit_c],
                &[int_f(), unk(), unk(), EdgeFact::typed(ZirType::Unit)],
                sp(),
            )
            .unwrap();
        b.set_region_results(fr, &[tres[1]]).unwrap();
        let fid = b.add_function(SymId(42), fr, true, sp()).unwrap();
        let mut m = b.finish();
        m.entry = Some(fid);
        let k = recognize_ml_kernel(&m, fid).expect("ElemF64Map");
        assert!(matches!(
            k,
            MlKernel::ElemF64Map {
                expr: ScalarF64Expr::Div(..)
            }
        ));
        compile_speed(&m);
    }

    // 2. TruncF64ToInt
    {
        let mut b = ModuleBuilder::new();
        let (fr, fp) = b
            .create_region(RegionKind::Function, &[ps(f64_f())])
            .unwrap();
        let z0 = cf(&mut b, fr, 0.0);
        let lt = pr(&mut b, fr, PrimOp::Lt, &[fp[0], z0], bool_f());
        let mut branches = Vec::new();
        for is_first in [true, false] {
            let (gb, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
            let a0 = ci(&mut b, gb, 0);
            let a1 = ci(&mut b, gb, 0);
            let a2 = cf(&mut b, gb, 1.0);
            let a3 = cf(&mut b, gb, 0.0);
            let (tb, tp) = b
                .create_region(
                    RegionKind::ThetaBody,
                    &[ps(int_f()), ps(int_f()), ps(f64_f()), ps(f64_f())],
                )
                .unwrap();
            let c = if is_first {
                ci(&mut b, tb, 53)
            } else {
                let _ = cf(&mut b, tb, 0.5);
                ci(&mut b, tb, 53)
            };
            let cond = pr(&mut b, tb, PrimOp::Lt, &[tp[0], c], bool_f());
            b.set_region_results(tb, &[cond, tp[0], tp[1], tp[2], tp[3]])
                .unwrap();
            let (_, tr) = b
                .emit_theta(
                    gb,
                    tb,
                    &[a0, a1, a2, a3],
                    &[int_f(), int_f(), f64_f(), f64_f()],
                    sp(),
                )
                .unwrap();
            b.set_region_results(gb, &[tr[1]]).unwrap();
            branches.push(gb);
        }
        let (_, gres) = b
            .emit_gamma(fr, lt, &[], &branches, &[int_f()], sp())
            .unwrap();
        b.set_region_results(fr, &[gres[0]]).unwrap();
        let fid = b.add_function(SymId(43), fr, true, sp()).unwrap();
        let mut m = b.finish();
        m.entry = Some(fid);
        assert_eq!(recognize_ml_kernel(&m, fid), Some(MlKernel::TruncF64ToInt));
        compile_speed(&m);
    }

    // 3. Pow2IntToF64
    {
        let mut b = ModuleBuilder::new();
        let (fr, fp) = b
            .create_region(RegionKind::Function, &[ps(int_f())])
            .unwrap();
        let acc0 = cf(&mut b, fr, 1.0);
        let base0 = cf(&mut b, fr, 2.0);
        let _half = cf(&mut b, fr, 0.5);
        let (tb, tp) = b
            .create_region(
                RegionKind::ThetaBody,
                &[ps(int_f()), ps(f64_f()), ps(f64_f())],
            )
            .unwrap();
        let z = ci(&mut b, tb, 0);
        let cond = pr(&mut b, tb, PrimOp::Gt, &[tp[0], z], bool_f());
        let one = ci(&mut b, tb, 1);
        let e_n = pr(&mut b, tb, PrimOp::Shr, &[tp[0], one], int_f());
        let acc_n = pr(&mut b, tb, PrimOp::Mul, &[tp[1], tp[2]], f64_f());
        let base_n = pr(&mut b, tb, PrimOp::Mul, &[tp[2], tp[2]], f64_f());
        b.set_region_results(tb, &[cond, e_n, acc_n, base_n])
            .unwrap();
        let (_, tr) = b
            .emit_theta(
                fr,
                tb,
                &[fp[0], acc0, base0],
                &[int_f(), f64_f(), f64_f()],
                sp(),
            )
            .unwrap();
        b.set_region_results(fr, &[tr[1]]).unwrap();
        let fid = b.add_function(SymId(44), fr, true, sp()).unwrap();
        let mut m = b.finish();
        m.entry = Some(fid);
        assert_eq!(recognize_ml_kernel(&m, fid), Some(MlKernel::Pow2IntToF64));
        compile_speed(&m);

        // Exercise ZirView::first_theta_in directly
        let view = ZirView::new(&m);
        assert!(view.first_theta_in(fr).is_some());
    }
}

#[test]
fn zir_view_else_helper_theta_and_scalar_rejections() {
    let mut b = ModuleBuilder::new();
    // 1-hop helper wrapping ElseHandle(ArrayGet(p0, p1))
    let (gr, gp) = b
        .create_region(RegionKind::Function, &[ps(unk()), ps(int_f())])
        .unwrap();
    let (eb, ep) = b
        .create_region(RegionKind::ElseBody, &[ps(unk()), ps(int_f())])
        .unwrap();
    let _ = ep;
    let ag = pr(&mut b, eb, PrimOp::ArrayGet, &[gp[0], gp[1]], f64_f());
    b.set_region_results(eb, &[ag]).unwrap();
    let (_, er) = b
        .emit_else_handle(gr, eb, &[], None, &[gp[0], gp[1]], &[f64_f()], sp())
        .unwrap();
    b.set_region_results(gr, &[er[0]]).unwrap();
    let get_fid = b.add_function(SymId(60), gr, false, sp()).unwrap();

    // Main fn exercising Gamma param resolve, 1-hop array_read, theta_of via TupleGet,
    // and const_atom(int) -> None.
    let (fr, fp) = b
        .create_region(RegionKind::Function, &[ps(unk()), ps(int_f())])
        .unwrap();
    let c_int = ci(&mut b, fr, 7);
    let pred = b
        .emit_const(fr, ConstVal::Bool(true), bool_f(), sp())
        .unwrap()
        .1;
    let (gb, gbp) = b
        .create_region(RegionKind::GammaBranch, &[ps(unk()), ps(int_f())])
        .unwrap();
    let (_, hget) = b
        .emit_apply(
            gb,
            ApplyTarget::Direct(get_fid),
            &[gbp[0], gbp[1]],
            &[f64_f()],
            sp(),
        )
        .unwrap();
    let (tb, tp) = b
        .create_region(RegionKind::ThetaBody, &[ps(int_f())])
        .unwrap();
    let tc = b
        .emit_const(tb, ConstVal::Bool(false), bool_f(), sp())
        .unwrap()
        .1;
    b.set_region_results(tb, &[tc, tp[0]]).unwrap();
    let (_, tr) = b.emit_theta(gb, tb, &[gbp[1]], &[int_f()], sp()).unwrap();
    let tg = pr(&mut b, gb, PrimOp::TupleGet(0), &[tr[0]], int_f());
    b.set_region_results(gb, &[hget[0], tg]).unwrap();
    let (_, gres) = b
        .emit_gamma(fr, pred, &[fp[0], fp[1]], &[gb], &[f64_f(), int_f()], sp())
        .unwrap();
    b.set_region_results(fr, &[gres[0]]).unwrap();
    let fid = b.add_function(SymId(61), fr, true, sp()).unwrap();
    let m = b.finish();
    let v = ZirView::new(&m);
    assert!(v.const_atom(c_int).is_none());
    assert_eq!(v.resolve(gbp[0]), fp[0]);
    assert!(v.array_read(hget[0]).is_some());
    assert!(v.theta_of(tg).is_some());
    assert!(v.theta_of(c_int).is_none());
    assert_eq!(recognize_ml_kernel(&m, fid), None);
}

#[test]
fn ml_match_scalar_unsupported_prim_fails_closed() {
    let mut b = ModuleBuilder::new();
    let (fr, fp) = b.create_region(RegionKind::Function, &[ps(unk())]).unwrap();
    let i0 = ci(&mut b, fr, 0);
    let empty = pr(&mut b, fr, PrimOp::ArrayMake, &[], unk());
    let (tb, tp) = b
        .create_region(RegionKind::ThetaBody, &[ps(int_f()), ps(unk()), ps(unk())])
        .unwrap();
    let alen = pr(&mut b, tb, PrimOp::ArrayLen, &[tp[2]], int_f());
    let cond = pr(&mut b, tb, PrimOp::Lt, &[tp[0], alen], bool_f());
    let xv = pr(&mut b, tb, PrimOp::ArrayGet, &[tp[2], tp[0]], f64_f());
    let bad = pr(&mut b, tb, PrimOp::Mod, &[xv, xv], f64_f());
    let oa_n = pr(&mut b, tb, PrimOp::ArrayPush, &[tp[1], bad], unk());
    let one = ci(&mut b, tb, 1);
    let ti_n = pr(&mut b, tb, PrimOp::Add, &[tp[0], one], int_f());
    b.set_region_results(tb, &[cond, ti_n, oa_n, tp[2]])
        .unwrap();
    let (_, tres) = b
        .emit_theta(fr, tb, &[i0, empty, fp[0]], &[int_f(), unk(), unk()], sp())
        .unwrap();
    b.set_region_results(fr, &[tres[1]]).unwrap();
    let fid = b.add_function(SymId(62), fr, true, sp()).unwrap();
    let m = b.finish();
    assert_eq!(recognize_ml_kernel(&m, fid), None);
}

#[test]
fn ml_match_scalar_depth_and_gamma_edges() {
    let sp = Span::synthetic();
    let ff = EdgeFact::typed(ZirType::F64);
    let bf = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (h, _hps) = b
        .create_region(
            RegionKind::Function,
            &[
                ParamSpec {
                    name: None,
                    fact: ff.clone(),
                },
                ParamSpec {
                    name: None,
                    fact: ff.clone(),
                },
            ],
        )
        .unwrap();
    let (_, cond) = b.emit_const(h, ConstVal::Bool(true), bf, sp).unwrap();
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let (_, c0) = b
        .emit_const(
            g0,
            ConstVal::F64(zed_num::CanonF64::new(1.0)),
            ff.clone(),
            sp,
        )
        .unwrap();
    b.set_region_results(g0, &[c0]).unwrap();
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let (_, c1) = b
        .emit_const(
            g1,
            ConstVal::F64(zed_num::CanonF64::new(2.0)),
            ff.clone(),
            sp,
        )
        .unwrap();
    b.set_region_results(g1, &[c1]).unwrap();
    let (_, gres) = b
        .emit_gamma(h, cond, &[], &[g0, g1], std::slice::from_ref(&ff), sp)
        .unwrap();
    b.set_region_results(h, &[gres[0]]).unwrap();
    let hfid = b.add_function(SymId(10), h, false, sp).unwrap();

    let (r, rps) = b
        .create_region(
            RegionKind::Function,
            &[
                ParamSpec {
                    name: None,
                    fact: EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64))),
                },
                ParamSpec {
                    name: None,
                    fact: EdgeFact::typed(ZirType::Int),
                },
            ],
        )
        .unwrap();
    let (_, x) = b
        .emit_const(
            r,
            ConstVal::F64(zed_num::CanonF64::new(3.0)),
            ff.clone(),
            sp,
        )
        .unwrap();
    let (_, call2s) = b
        .emit_apply(r, zed_zir::ApplyTarget::Direct(hfid), &[x, x], &[ff], sp)
        .unwrap();
    let call2 = call2s[0];
    b.set_region_results(r, &[call2]).unwrap();
    let _ = b.add_function(SymId(1), r, true, sp).unwrap();
    let m = b.finish();
    let v = ZirView::new(&m);
    assert!(super::extract_scalar_f64_expr(&v, x, rps[0], rps[1], 25).is_none());
    assert!(super::extract_scalar_f64_expr(&v, call2, rps[0], rps[1], 0).is_none());
    assert!(!v.has_effects_or_indirect(h));
}
