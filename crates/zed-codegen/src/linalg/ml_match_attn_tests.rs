//! Structural pattern matcher & Cranelift bridge tests for `Q4Q8Gemv`,
//! `RmsNorm`, `AdamW`, `ExpF64`, and `MultiHeadAttnStep` (`Wave O27`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;
use zed_zir::IntrinsicTag;
use zed_zir::intrinsics::IntrinsicId;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PortOp, PrimOp, RegionId,
    RegionKind, ValueId, ZirModule, ZirType, plan_module_rc,
};

use super::super::ml_match::{MlKernel, recognize_ml_kernel};
use super::super::ml_view_cg::ZirView;
use super::match_mha_attn;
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
#[allow(dead_code)]
fn ca(b: &mut ModuleBuilder, r: RegionId, s: SymId) -> ValueId {
    b.emit_const(r, ConstVal::Atom(s), unk(), sp()).unwrap().1
}
fn pr(b: &mut ModuleBuilder, r: RegionId, op: PrimOp, ins: &[ValueId], f: EdgeFact) -> ValueId {
    b.emit_prim(r, op, ins, f, sp()).unwrap().1
}

fn add_sqrt_intrinsic(b: &mut ModuleBuilder) -> FuncId {
    let (r, p) = b
        .create_region(RegionKind::Function, &[ps(f64_f())])
        .unwrap();
    b.set_region_results(r, &[p[0]]).unwrap();
    b.add_function(SymId(900), r, false, sp()).unwrap()
}

fn finish_with_sqrt(b: ModuleBuilder, sqrt_fid: Option<FuncId>, entry: FuncId) -> ZirModule {
    let mut m = b.finish();
    m.entry = Some(entry);
    if let Some(sf) = sqrt_fid {
        m.intrinsics.push(IntrinsicTag {
            func: sf,
            id: IntrinsicId::MathSqrt,
        });
    }
    m
}

fn compile_speed(m: &ZirModule) {
    let rc = plan_module_rc(m).expect("rc");
    let mut cfg = JitConfig::default();
    cfg.opt_level = OptLevel::Speed;
    let _jit = JitModule::compile(m, &rc, cfg).expect("jit speed");
}

#[test]
fn exp_f64_mha_attn_and_negative_controls() {
    // 1. ExpF64 (with Gamma branch holding one constant to cover Gamma walk)
    {
        let mut b = ModuleBuilder::new();
        let (fr, fp) = b
            .create_region(RegionKind::Function, &[ps(f64_f())])
            .unwrap();
        let _c1 = cf(&mut b, fr, std::f64::consts::LOG2_E);
        let _c2 = cf(&mut b, fr, std::f64::consts::LN_2);
        let _c3 = cf(&mut b, fr, 3_628_800.0);
        let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
        let c4 = cf(&mut b, g0, 700.0);
        b.set_region_results(g0, &[c4]).unwrap();
        let pred = b
            .emit_const(fr, ConstVal::Bool(true), bool_f(), sp())
            .unwrap()
            .1;
        let (_, gres) = b
            .emit_gamma(fr, pred, &[], &[g0], &[f64_f()], sp())
            .unwrap();
        let sum = pr(&mut b, fr, PrimOp::Add, &[fp[0], gres[0]], f64_f());
        b.set_region_results(fr, &[sum]).unwrap();
        let fid = b.add_function(SymId(4), fr, true, sp()).unwrap();
        let mut m = finish_with_sqrt(b, None, fid);
        assert_eq!(recognize_ml_kernel(&m, fid), Some(MlKernel::ExpF64));
        compile_speed(&m);

        // Negative control: @cryptosafe must fail closed (None)
        m.cryptosafe_funcs.push(fid);
        assert_eq!(recognize_ml_kernel(&m, fid), None);
    }

    // 2. MultiHeadAttnStep (both CastToF64(ConstInt) and direct ConstF64)
    for direct_f64 in [false, true] {
        let mut b = ModuleBuilder::new();
        let sq_fid = add_sqrt_intrinsic(&mut b);
        let (fr, fp) = b
            .create_region(RegionKind::Function, &[ps(unk()), ps(unk()), ps(int_f())])
            .unwrap();
        let (q_p, kv_p, win_p) = (fp[0], fp[1], fp[2]);
        let (sk, sv) = (SymId(30), SymId(31));
        let hd_f = if direct_f64 {
            cf(&mut b, fr, 4.0)
        } else {
            let hd_i = ci(&mut b, fr, 4);
            pr(&mut b, fr, PrimOp::CastToF64, &[hd_i], f64_f())
        };
        let (_, sqv) = b
            .emit_apply(fr, ApplyTarget::Direct(sq_fid), &[hd_f], &[f64_f()], sp())
            .unwrap();
        let one_f = cf(&mut b, fr, 1.0);
        let _inv_s = pr(&mut b, fr, PrimOp::Div, &[one_f, sqv[0]], f64_f());

        let h0 = ci(&mut b, fr, 0);
        let empty = pr(&mut b, fr, PrimOp::ArrayMake, &[], unk());
        let (ob, op) = b
            .create_region(
                RegionKind::ThetaBody,
                &[ps(int_f()), ps(unk()), ps(unk()), ps(unk()), ps(int_f())],
            )
            .unwrap();
        let (hi, oa, oq, okv, owin) = (op[0], op[1], op[2], op[3], op[4]);
        let nh = ci(&mut b, ob, 2);
        let ocond = pr(&mut b, ob, PrimOp::Lt, &[hi, nh], bool_f());
        let _kf = pr(&mut b, ob, PrimOp::RecordGet(sk), &[okv], unk());
        let _vf = pr(&mut b, ob, PrimOp::RecordGet(sv), &[okv], unk());
        let _qr = pr(&mut b, ob, PrimOp::ArrayGet, &[oq, hi], f64_f());

        // 3 inner thetas: 2 win-bounded + 1 head_dim-bounded
        for bound_is_win in [true, true, false] {
            let z = ci(&mut b, ob, 0);
            let (tb, tp) = b
                .create_region(RegionKind::ThetaBody, &[ps(int_f()), ps(int_f())])
                .unwrap();
            let bnd = if bound_is_win {
                tp[1]
            } else {
                ci(&mut b, tb, 4)
            };
            let tc = pr(&mut b, tb, PrimOp::Lt, &[tp[0], bnd], bool_f());
            let o1 = ci(&mut b, tb, 1);
            let tn = pr(&mut b, tb, PrimOp::Add, &[tp[0], o1], int_f());
            b.set_region_results(tb, &[tc, tn, tp[1]]).unwrap();
            let _ = b
                .emit_theta(ob, tb, &[z, owin], &[int_f(), int_f()], sp())
                .unwrap();
        }
        let one_h = ci(&mut b, ob, 1);
        let hn = pr(&mut b, ob, PrimOp::Add, &[hi, one_h], int_f());
        b.set_region_results(ob, &[ocond, hn, oa, oq, okv, owin])
            .unwrap();
        let (_, ores) = b
            .emit_theta(
                fr,
                ob,
                &[h0, empty, q_p, kv_p, win_p],
                &[int_f(), unk(), unk(), unk(), int_f()],
                sp(),
            )
            .unwrap();
        b.set_region_results(fr, &[ores[1]]).unwrap();
        let fid = b.add_function(SymId(5), fr, true, sp()).unwrap();
        let m = finish_with_sqrt(b, Some(sq_fid), fid);
        assert_eq!(
            recognize_ml_kernel(&m, fid),
            Some(MlKernel::MultiHeadAttnStep {
                k_field: sk,
                v_field: sv,
                n_heads: 2,
                head_dim: 4,
                d_model: 8,
            })
        );
        compile_speed(&m);
        // Reject when params.len() != 3
        let view = ZirView::new(&m);
        assert!(match_mha_attn(&view, &[q_p], ores[1]).is_none());
    }

    // 3. Negative control: effectful function must fail closed (None)
    {
        let mut b = ModuleBuilder::new();
        let (fr, fp) = b
            .create_region(RegionKind::Function, &[ps(int_f())])
            .unwrap();
        let _ = b
            .emit_port_call(fr, SymId(1), PortOp::Read, &[fp[0]], &[int_f()], sp())
            .unwrap();
        b.set_region_results(fr, &[fp[0]]).unwrap();
        let fid = b.add_function(SymId(6), fr, true, sp()).unwrap();
        let m = finish_with_sqrt(b, None, fid);
        assert_eq!(recognize_ml_kernel(&m, fid), None);
    }
}

#[test]
fn ml_match_attn_gamma_else_and_negative_walks() {
    let mut b = ModuleBuilder::new();
    let sq_fid = add_sqrt_intrinsic(&mut b);
    let (fr, fp) = b
        .create_region(RegionKind::Function, &[ps(unk()), ps(unk()), ps(int_f())])
        .unwrap();
    let (q_p, kv_p, win_p) = (fp[0], fp[1], fp[2]);
    let (sk, sv) = (SymId(30), SymId(31));
    // Put inv_sqrt_head_dim inside a Gamma branch so find_inv_sqrt_head_dim walks Gamma
    let pred = b
        .emit_const(fr, ConstVal::Bool(true), bool_f(), sp())
        .unwrap()
        .1;
    let (gb_dim, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let hd_f = cf(&mut b, gb_dim, 4.0);
    let (_, sqv) = b
        .emit_apply(
            gb_dim,
            ApplyTarget::Direct(sq_fid),
            &[hd_f],
            &[f64_f()],
            sp(),
        )
        .unwrap();
    let one_f = cf(&mut b, gb_dim, 1.0);
    let inv_s = pr(&mut b, gb_dim, PrimOp::Div, &[one_f, sqv[0]], f64_f());
    b.set_region_results(gb_dim, &[inv_s]).unwrap();
    let _ = b
        .emit_gamma(fr, pred, &[], &[gb_dim], &[f64_f()], sp())
        .unwrap();

    let h0 = ci(&mut b, fr, 0);
    let empty = pr(&mut b, fr, PrimOp::ArrayMake, &[], unk());
    let (ob, op) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ps(int_f()), ps(unk()), ps(unk()), ps(unk()), ps(int_f())],
        )
        .unwrap();
    let (hi, oa, oq, okv, owin) = (op[0], op[1], op[2], op[3], op[4]);
    let nh = ci(&mut b, ob, 2);
    let ocond = pr(&mut b, ob, PrimOp::Lt, &[hi, nh], bool_f());
    // Put RecordGet + inner Thetas + ElseHandle(ArrayGet(q)) inside a Gamma inside outer_body
    let gpred = b
        .emit_const(ob, ConstVal::Bool(true), bool_f(), sp())
        .unwrap()
        .1;
    let (gb, gp) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ps(int_f()), ps(unk()), ps(unk()), ps(int_f())],
        )
        .unwrap();
    let _kf = pr(&mut b, gb, PrimOp::RecordGet(sk), &[gp[2]], unk());
    let _vf = pr(&mut b, gb, PrimOp::RecordGet(sv), &[gp[2]], unk());
    let (eb, ep) = b
        .create_region(RegionKind::ElseBody, &[ps(unk()), ps(int_f())])
        .unwrap();
    let _ = ep;
    let qr = pr(&mut b, eb, PrimOp::ArrayGet, &[gp[1], gp[0]], f64_f());
    b.set_region_results(eb, &[qr]).unwrap();
    let _ = b
        .emit_else_handle(gb, eb, &[], None, &[gp[1], gp[0]], &[f64_f()], sp())
        .unwrap();
    for bound_is_win in [true, true, false] {
        let z = ci(&mut b, gb, 0);
        let (tb, tp) = b
            .create_region(RegionKind::ThetaBody, &[ps(int_f()), ps(int_f())])
            .unwrap();
        let bnd = if bound_is_win {
            tp[1]
        } else {
            ci(&mut b, tb, 4)
        };
        let tc = pr(&mut b, tb, PrimOp::Lt, &[tp[0], bnd], bool_f());
        let o1 = ci(&mut b, tb, 1);
        let tn = pr(&mut b, tb, PrimOp::Add, &[tp[0], o1], int_f());
        b.set_region_results(tb, &[tc, tn, tp[1]]).unwrap();
        let _ = b
            .emit_theta(gb, tb, &[z, gp[3]], &[int_f(), int_f()], sp())
            .unwrap();
    }
    b.set_region_results(gb, &[gp[0]]).unwrap();
    let _ = b
        .emit_gamma(ob, gpred, &[hi, oq, okv, owin], &[gb], &[int_f()], sp())
        .unwrap();
    let one_h = ci(&mut b, ob, 1);
    let hn = pr(&mut b, ob, PrimOp::Add, &[hi, one_h], int_f());
    b.set_region_results(ob, &[ocond, hn, oa, oq, okv, owin])
        .unwrap();
    let (_, ores) = b
        .emit_theta(
            fr,
            ob,
            &[h0, empty, q_p, kv_p, win_p],
            &[int_f(), unk(), unk(), unk(), int_f()],
            sp(),
        )
        .unwrap();
    b.set_region_results(fr, &[ores[1]]).unwrap();
    let fid = b.add_function(SymId(50), fr, true, sp()).unwrap();
    let m = finish_with_sqrt(b, Some(sq_fid), fid);
    assert!(matches!(
        recognize_ml_kernel(&m, fid),
        Some(MlKernel::MultiHeadAttnStep { .. })
    ));
}
