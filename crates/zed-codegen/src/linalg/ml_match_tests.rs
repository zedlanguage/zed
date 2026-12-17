//! Structural pattern matcher & Cranelift bridge tests for `Q4Q8Gemv`,
//! `RmsNorm`, `AdamW`, `ExpF64`, and `MultiHeadAttnStep` (`Wave O27`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;
use zed_zir::IntrinsicTag;
use zed_zir::intrinsics::IntrinsicId;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirModule, ZirType, plan_module_rc,
};

use super::{MlKernel, recognize_ml_kernel};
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
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        ..Default::default()
    };
    let _jit = JitModule::compile(m, &rc, cfg).expect("jit speed");
}

#[test]
fn q4_q8_gemv_recognizes_and_compiles_both_div_and_shr_layouts() {
    for use_shr in [false, true] {
        let mut b = ModuleBuilder::new();
        let (fr, fp) = b
            .create_region(RegionKind::Function, &[ps(unk()), ps(unk())])
            .unwrap();
        let (w_p, x_p) = (fp[0], fp[1]);
        let (s_rows, s_cols, s_wsc, s_wqs, s_xsc, s_xqs) = (
            SymId(10),
            SymId(11),
            SymId(12),
            SymId(13),
            SymId(14),
            SymId(15),
        );

        let r0 = ci(&mut b, fr, 0);
        let empty = pr(&mut b, fr, PrimOp::ArrayMake, &[], unk());
        let (ob, op) = b
            .create_region(
                RegionKind::ThetaBody,
                &[ps(int_f()), ps(unk()), ps(unk()), ps(unk())],
            )
            .unwrap();
        let (r_i, out_a, ow, ox) = (op[0], op[1], op[2], op[3]);
        let rows_v = pr(&mut b, ob, PrimOp::RecordGet(s_rows), &[ow], int_f());
        let ocond = pr(&mut b, ob, PrimOp::Lt, &[r_i, rows_v], bool_f());

        let b0 = ci(&mut b, ob, 0);
        let acc0 = cf(&mut b, ob, 0.0);
        let (mb, mp) = b
            .create_region(
                RegionKind::ThetaBody,
                &[ps(int_f()), ps(f64_f()), ps(unk()), ps(unk())],
            )
            .unwrap();
        let (b_i, acc, mw, mx) = (mp[0], mp[1], mp[2], mp[3]);
        let cols_v = pr(&mut b, mb, PrimOp::RecordGet(s_cols), &[mw], int_f());
        let nb = if use_shr {
            let sh = ci(&mut b, mb, 5);
            pr(&mut b, mb, PrimOp::Shr, &[cols_v, sh], int_f())
        } else {
            let bs = ci(&mut b, mb, 32);
            pr(&mut b, mb, PrimOp::Div, &[cols_v, bs], int_f())
        };
        let mcond = pr(&mut b, mb, PrimOp::Lt, &[b_i, nb], bool_f());

        // Inner dot loop (j < 16)
        let j0 = ci(&mut b, mb, 0);
        let isum0 = ci(&mut b, mb, 0);
        let (ib, ip) = b
            .create_region(
                RegionKind::ThetaBody,
                &[ps(int_f()), ps(int_f()), ps(unk()), ps(unk())],
            )
            .unwrap();
        let (j_i, isum, iw, ix) = (ip[0], ip[1], ip[2], ip[3]);
        let half = ci(&mut b, ib, 16);
        let icond = pr(&mut b, ib, PrimOp::Lt, &[j_i, half], bool_f());
        let wqs_a = pr(&mut b, ib, PrimOp::RecordGet(s_wqs), &[iw], unk());
        let xqs_a = pr(&mut b, ib, PrimOp::RecordGet(s_xqs), &[ix], unk());
        let byte_v = pr(&mut b, ib, PrimOp::ArrayGet, &[wqs_a, j_i], int_f());
        let mask_c = ci(&mut b, ib, 15);
        let sh4 = ci(&mut b, ib, 4);
        let zp_c = ci(&mut b, ib, 8);
        let hi_src = pr(&mut b, ib, PrimOp::Shr, &[byte_v, sh4], int_f());
        let lo_m = pr(&mut b, ib, PrimOp::BitAnd, &[byte_v, mask_c], int_f());
        let hi_m = pr(&mut b, ib, PrimOp::BitAnd, &[mask_c, hi_src], int_f());
        let lo_q = pr(&mut b, ib, PrimOp::Sub, &[lo_m, zp_c], int_f());
        let hi_q = pr(&mut b, ib, PrimOp::Sub, &[hi_m, zp_c], int_f());
        let xv = pr(&mut b, ib, PrimOp::ArrayGet, &[xqs_a, j_i], int_f());
        let t1 = pr(&mut b, ib, PrimOp::Mul, &[lo_q, xv], int_f());
        let t2 = pr(&mut b, ib, PrimOp::Mul, &[xv, hi_q], int_f());
        let isum_next = if use_shr {
            let pair = pr(&mut b, ib, PrimOp::Add, &[t2, t1], int_f());
            pr(&mut b, ib, PrimOp::Add, &[pair, isum], int_f())
        } else {
            let p1 = pr(&mut b, ib, PrimOp::Add, &[isum, t1], int_f());
            pr(&mut b, ib, PrimOp::Add, &[p1, t2], int_f())
        };
        let one_j = ci(&mut b, ib, 1);
        let j_next = pr(&mut b, ib, PrimOp::Add, &[j_i, one_j], int_f());
        b.set_region_results(ib, &[icond, j_next, isum_next, iw, ix])
            .unwrap();
        let (_, ires) = b
            .emit_theta(
                mb,
                ib,
                &[j0, isum0, mw, mx],
                &[int_f(), int_f(), unk(), unk()],
                sp(),
            )
            .unwrap();

        let idot_f = pr(&mut b, mb, PrimOp::CastToF64, &[ires[1]], f64_f());
        let wsc_a = pr(&mut b, mb, PrimOp::RecordGet(s_wsc), &[mw], unk());
        let xsc_a = pr(&mut b, mb, PrimOp::RecordGet(s_xsc), &[mx], unk());
        let ws = pr(&mut b, mb, PrimOp::ArrayGet, &[wsc_a, b_i], f64_f());
        let xs = pr(&mut b, mb, PrimOp::ArrayGet, &[xsc_a, b_i], f64_f());
        let sc_p = if use_shr {
            pr(&mut b, mb, PrimOp::Mul, &[xs, ws], f64_f())
        } else {
            pr(&mut b, mb, PrimOp::Mul, &[ws, xs], f64_f())
        };
        let term = pr(&mut b, mb, PrimOp::Mul, &[sc_p, idot_f], f64_f());
        let acc_next = pr(&mut b, mb, PrimOp::Add, &[acc, term], f64_f());
        let one_b = ci(&mut b, mb, 1);
        let b_next = pr(&mut b, mb, PrimOp::Add, &[b_i, one_b], int_f());
        b.set_region_results(mb, &[mcond, b_next, acc_next, mw, mx])
            .unwrap();
        let (_, mres) = b
            .emit_theta(
                ob,
                mb,
                &[b0, acc0, ow, ox],
                &[int_f(), f64_f(), unk(), unk()],
                sp(),
            )
            .unwrap();

        let out_next = pr(&mut b, ob, PrimOp::ArrayPush, &[out_a, mres[1]], unk());
        let one_r = ci(&mut b, ob, 1);
        let r_next = pr(&mut b, ob, PrimOp::Add, &[r_i, one_r], int_f());
        b.set_region_results(ob, &[ocond, r_next, out_next, ow, ox])
            .unwrap();
        let (_, ores) = b
            .emit_theta(
                fr,
                ob,
                &[r0, empty, w_p, x_p],
                &[int_f(), unk(), unk(), unk()],
                sp(),
            )
            .unwrap();
        b.set_region_results(fr, &[ores[1]]).unwrap();
        let fid = b.add_function(SymId(1), fr, true, sp()).unwrap();
        let m = finish_with_sqrt(b, None, fid);
        let k = recognize_ml_kernel(&m, fid).expect("Q4Q8Gemv");
        assert!(matches!(
            k,
            MlKernel::Q4Q8Gemv {
                block_size: 32,
                nibble_mask: 15,
                nibble_shift: 4,
                zero_point: 8,
                ..
            }
        ));
        compile_speed(&m);
    }
}

#[test]
fn rms_norm_and_adamw_recognize_and_compile() {
    // 1. RMSNorm
    {
        let mut b = ModuleBuilder::new();
        let sq_fid = add_sqrt_intrinsic(&mut b);
        let (fr, fp) = b
            .create_region(RegionKind::Function, &[ps(unk()), ps(unk())])
            .unwrap();
        let (x_p, w_p) = (fp[0], fp[1]);

        let i0 = ci(&mut b, fr, 0);
        let ss0 = cf(&mut b, fr, 0.0);
        let (sb, sp_) = b
            .create_region(
                RegionKind::ThetaBody,
                &[ps(int_f()), ps(f64_f()), ps(unk())],
            )
            .unwrap();
        let (si, ss, sx) = (sp_[0], sp_[1], sp_[2]);
        let slen = pr(&mut b, sb, PrimOp::ArrayLen, &[sx], int_f());
        let scond = pr(&mut b, sb, PrimOp::Lt, &[si, slen], bool_f());
        let xv = pr(&mut b, sb, PrimOp::ArrayGet, &[sx, si], f64_f());
        let x2 = pr(&mut b, sb, PrimOp::Mul, &[xv, xv], f64_f());
        let ss_n = pr(&mut b, sb, PrimOp::Add, &[ss, x2], f64_f());
        let one = ci(&mut b, sb, 1);
        let si_n = pr(&mut b, sb, PrimOp::Add, &[si, one], int_f());
        b.set_region_results(sb, &[scond, si_n, ss_n, sx]).unwrap();
        let (_, sres) = b
            .emit_theta(fr, sb, &[i0, ss0, x_p], &[int_f(), f64_f(), unk()], sp())
            .unwrap();

        let len_i = pr(&mut b, fr, PrimOp::ArrayLen, &[x_p], int_f());
        let len_f = pr(&mut b, fr, PrimOp::CastToF64, &[len_i], f64_f());
        let mean = pr(&mut b, fr, PrimOp::Div, &[sres[1], len_f], f64_f());
        let eps = cf(&mut b, fr, 1e-6);
        let me = pr(&mut b, fr, PrimOp::Add, &[mean, eps], f64_f());
        let (_, sqv) = b
            .emit_apply(fr, ApplyTarget::Direct(sq_fid), &[me], &[f64_f()], sp())
            .unwrap();
        let one_f = cf(&mut b, fr, 1.0);
        let inv = pr(&mut b, fr, PrimOp::Div, &[one_f, sqv[0]], f64_f());

        let j0 = ci(&mut b, fr, 0);
        let empty = pr(&mut b, fr, PrimOp::ArrayMake, &[], unk());
        let (ob, op) = b
            .create_region(
                RegionKind::ThetaBody,
                &[ps(int_f()), ps(unk()), ps(unk()), ps(unk()), ps(f64_f())],
            )
            .unwrap();
        let (oi, oa, ox, ow, oinv) = (op[0], op[1], op[2], op[3], op[4]);
        let olen = pr(&mut b, ob, PrimOp::ArrayLen, &[ox], int_f());
        let ocond = pr(&mut b, ob, PrimOp::Lt, &[oi, olen], bool_f());
        let xr = pr(&mut b, ob, PrimOp::ArrayGet, &[ox, oi], f64_f());
        let wr = pr(&mut b, ob, PrimOp::ArrayGet, &[ow, oi], f64_f());
        let p1 = pr(&mut b, ob, PrimOp::Mul, &[xr, oinv], f64_f());
        let elem = pr(&mut b, ob, PrimOp::Mul, &[p1, wr], f64_f());
        let oa_n = pr(&mut b, ob, PrimOp::ArrayPush, &[oa, elem], unk());
        let one2 = ci(&mut b, ob, 1);
        let oi_n = pr(&mut b, ob, PrimOp::Add, &[oi, one2], int_f());
        b.set_region_results(ob, &[ocond, oi_n, oa_n, ox, ow, oinv])
            .unwrap();
        let (_, ores) = b
            .emit_theta(
                fr,
                ob,
                &[j0, empty, x_p, w_p, inv],
                &[int_f(), unk(), unk(), unk(), f64_f()],
                sp(),
            )
            .unwrap();
        b.set_region_results(fr, &[ores[1]]).unwrap();
        let fid = b.add_function(SymId(2), fr, true, sp()).unwrap();
        let m = finish_with_sqrt(b, Some(sq_fid), fid);
        assert!(matches!(
            recognize_ml_kernel(&m, fid),
            Some(MlKernel::RmsNorm { .. })
        ));
        compile_speed(&m);
    }

    // 2. AdamW
    {
        let mut b = ModuleBuilder::new();
        let sq_fid = add_sqrt_intrinsic(&mut b);
        let (fr, fp) = b
            .create_region(RegionKind::Function, &[ps(unk()), ps(unk()), ps(int_f())])
            .unwrap();
        let (po_p, g_p, _step_p) = (fp[0], fp[1], fp[2]);
        let (sw, sm, sv) = (SymId(20), SymId(21), SymId(22));
        let i0 = ci(&mut b, fr, 0);
        let e1 = pr(&mut b, fr, PrimOp::ArrayMake, &[], unk());
        let e2 = pr(&mut b, fr, PrimOp::ArrayMake, &[], unk());
        let e3 = pr(&mut b, fr, PrimOp::ArrayMake, &[], unk());
        let (tb, tp) = b
            .create_region(
                RegionKind::ThetaBody,
                &[
                    ps(int_f()),
                    ps(unk()),
                    ps(unk()),
                    ps(unk()),
                    ps(unk()),
                    ps(unk()),
                ],
            )
            .unwrap();
        let (ti, wa, ma, va, tpo, tg) = (tp[0], tp[1], tp[2], tp[3], tp[4], tp[5]);
        let w_arr = pr(&mut b, tb, PrimOp::RecordGet(sw), &[tpo], unk());
        let m_arr = pr(&mut b, tb, PrimOp::RecordGet(sm), &[tpo], unk());
        let v_arr = pr(&mut b, tb, PrimOp::RecordGet(sv), &[tpo], unk());
        let tlen = pr(&mut b, tb, PrimOp::ArrayLen, &[w_arr], int_f());
        let tcond = pr(&mut b, tb, PrimOp::Lt, &[ti, tlen], bool_f());
        let wr = pr(&mut b, tb, PrimOp::ArrayGet, &[w_arr, ti], f64_f());
        let mr = pr(&mut b, tb, PrimOp::ArrayGet, &[m_arr, ti], f64_f());
        let vr = pr(&mut b, tb, PrimOp::ArrayGet, &[v_arr, ti], f64_f());
        let gr = pr(&mut b, tb, PrimOp::ArrayGet, &[tg, ti], f64_f());

        let b1 = cf(&mut b, tb, 0.9);
        let ob1 = cf(&mut b, tb, 0.1);
        let m_l = pr(&mut b, tb, PrimOp::Mul, &[b1, mr], f64_f());
        let m_r = pr(&mut b, tb, PrimOp::Mul, &[ob1, gr], f64_f());
        let m_new = pr(&mut b, tb, PrimOp::Add, &[m_l, m_r], f64_f());

        let b2 = cf(&mut b, tb, 0.999);
        let ob2 = cf(&mut b, tb, 0.001);
        let v_l = pr(&mut b, tb, PrimOp::Mul, &[b2, vr], f64_f());
        let v_g1 = pr(&mut b, tb, PrimOp::Mul, &[ob2, gr], f64_f());
        let v_r = pr(&mut b, tb, PrimOp::Mul, &[v_g1, gr], f64_f());
        let v_new = pr(&mut b, tb, PrimOp::Add, &[v_l, v_r], f64_f());

        // Exercise eval_const_f64 Add/Sub/Mul/Div
        let c1 = cf(&mut b, tb, 1.0);
        let c_lr = cf(&mut b, tb, 0.001);
        let c_wd = cf(&mut b, tb, 0.01);
        let lr_wd = pr(&mut b, tb, PrimOp::Mul, &[c_lr, c_wd], f64_f());
        let decay = pr(&mut b, tb, PrimOp::Sub, &[c1, lr_wd], f64_f());
        let w_dec = pr(&mut b, tb, PrimOp::Mul, &[wr, decay], f64_f());
        let c_eps_num = cf(&mut b, tb, 2e-8);
        let c_two = cf(&mut b, tb, 2.0);
        let c_eps_half = pr(&mut b, tb, PrimOp::Div, &[c_eps_num, c_two], f64_f());
        let c_zero = cf(&mut b, tb, 0.0);
        let eps_v = pr(&mut b, tb, PrimOp::Add, &[c_eps_half, c_zero], f64_f());
        let (_, sq_v) = b
            .emit_apply(tb, ApplyTarget::Direct(sq_fid), &[v_new], &[f64_f()], sp())
            .unwrap();
        let den = pr(&mut b, tb, PrimOp::Add, &[sq_v[0], eps_v], f64_f());
        let num = pr(&mut b, tb, PrimOp::Mul, &[c_lr, m_new], f64_f());
        let step_upd = pr(&mut b, tb, PrimOp::Div, &[num, den], f64_f());
        let w_new = pr(&mut b, tb, PrimOp::Sub, &[w_dec, step_upd], f64_f());

        let wa_n = pr(&mut b, tb, PrimOp::ArrayPush, &[wa, w_new], unk());
        let ma_n = pr(&mut b, tb, PrimOp::ArrayPush, &[ma, m_new], unk());
        let va_n = pr(&mut b, tb, PrimOp::ArrayPush, &[va, v_new], unk());
        let one = ci(&mut b, tb, 1);
        let ti_n = pr(&mut b, tb, PrimOp::Add, &[ti, one], int_f());
        b.set_region_results(tb, &[tcond, ti_n, wa_n, ma_n, va_n, tpo, tg])
            .unwrap();
        let (_, tres) = b
            .emit_theta(
                fr,
                tb,
                &[i0, e1, e2, e3, po_p, g_p],
                &[int_f(), unk(), unk(), unk(), unk(), unk()],
                sp(),
            )
            .unwrap();
        let aw = ca(&mut b, fr, sw);
        let am = ca(&mut b, fr, sm);
        let av = ca(&mut b, fr, sv);
        let rec = pr(
            &mut b,
            fr,
            PrimOp::RecordMake,
            &[aw, tres[1], am, tres[2], av, tres[3]],
            unk(),
        );
        b.set_region_results(fr, &[rec]).unwrap();
        let fid = b.add_function(SymId(3), fr, true, sp()).unwrap();
        let m = finish_with_sqrt(b, Some(sq_fid), fid);
        assert!(matches!(
            recognize_ml_kernel(&m, fid),
            Some(MlKernel::AdamW { .. })
        ));
        compile_speed(&m);
    }
}

#[test]
fn ml_match_negative_q4_bad_shift() {
    let mut b = ModuleBuilder::new();
    let (fr, fp) = b
        .create_region(RegionKind::Function, &[ps(unk()), ps(unk())])
        .unwrap();
    let c0 = ci(&mut b, fr, 0);
    let p_sum = pr(&mut b, fr, PrimOp::Add, &[c0, c0], int_f());
    b.set_region_results(fr, &[p_sum]).unwrap();
    let fid = b.add_function(SymId(99), fr, true, sp()).unwrap();
    let m = finish_with_sqrt(b, None, fid);
    let _ = fp;
    assert_eq!(recognize_ml_kernel(&m, fid), None);
    let v = super::super::ml_view_cg::ZirView::new(&m);
    assert!(super::match_mul_comm(&v, p_sum, |_| true).is_none());
    assert!(super::strip_add(&v, c0, c0).is_none());
}

#[test]
fn ml_match_two_acc_terms_rhs_grouped() {
    let sp = Span::synthetic();
    let inf = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (r, ps) = b
        .create_region(
            RegionKind::Function,
            &[
                ParamSpec {
                    name: None,
                    fact: inf.clone(),
                },
                ParamSpec {
                    name: None,
                    fact: inf.clone(),
                },
                ParamSpec {
                    name: None,
                    fact: inf.clone(),
                },
            ],
        )
        .unwrap();
    let (_, t12) = b
        .emit_prim(r, PrimOp::Add, &[ps[1], ps[2]], inf.clone(), sp)
        .unwrap();
    let (_, next1) = b
        .emit_prim(r, PrimOp::Add, &[ps[0], t12], inf.clone(), sp)
        .unwrap();
    let (_, next2) = b
        .emit_prim(r, PrimOp::Add, &[t12, ps[0]], inf.clone(), sp)
        .unwrap();
    b.set_region_results(r, &[next1]).unwrap();
    let _ = b.add_function(SymId(1), r, true, sp).unwrap();
    let m = b.finish();
    let v = crate::linalg::ml_view_cg::ZirView::new(&m);
    assert_eq!(
        super::match_two_acc_terms(&v, next1, ps[0]),
        Some((ps[1], ps[2]))
    );
    assert_eq!(
        super::match_two_acc_terms(&v, next2, ps[0]),
        Some((ps[1], ps[2]))
    );
}
