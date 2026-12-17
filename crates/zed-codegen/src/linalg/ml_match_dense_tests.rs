//! Structural pattern matcher & Cranelift bridge tests for `FlatLinear*`,
//! `ElemF64Map` (including unary + 3-arg higher-order finite-difference
//! helpers), `TruncF64ToInt`, `Pow2IntToF64`, and `ZirView` (`Wave O27`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirModule, ZirType, plan_module_rc,
};

use super::super::ml_match::{MlKernel, recognize_ml_kernel};
use super::{DimSpec, DimVal};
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

fn build_flat_linear_fwd(use_const_pow2: bool) -> (ZirModule, FuncId) {
    let mut b = ModuleBuilder::new();
    let params = if use_const_pow2 {
        vec![ps(unk()), ps(unk()), ps(unk())]
    } else {
        vec![
            ps(unk()),
            ps(unk()),
            ps(unk()),
            ps(int_f()),
            ps(int_f()),
            ps(int_f()),
        ]
    };
    let (fr, fp) = b.create_region(RegionKind::Function, &params).unwrap();
    let (xp, wp, bp) = (fp[0], fp[1], fp[2]);
    let i0 = ci(&mut b, fr, 0);
    let empty = pr(&mut b, fr, PrimOp::ArrayMake, &[], unk());
    let mut ob_ps = vec![ps(int_f()), ps(unk()), ps(unk()), ps(unk()), ps(unk())];
    let mut ob_in = vec![i0, empty, xp, wp, bp];
    let mut ob_fs = vec![int_f(), unk(), unk(), unk(), unk()];
    if !use_const_pow2 {
        ob_ps.extend([ps(int_f()), ps(int_f()), ps(int_f())]);
        ob_in.extend([fp[3], fp[4], fp[5]]);
        ob_fs.extend([int_f(), int_f(), int_f()]);
    }
    let (ob, op) = b.create_region(RegionKind::ThetaBody, &ob_ps).unwrap();
    let (idx, oa, ox, ow, obias) = (op[0], op[1], op[2], op[3], op[4]);
    let obnd = if use_const_pow2 {
        ci(&mut b, ob, 8)
    } else {
        pr(&mut b, ob, PrimOp::Mul, &[op[5], op[7]], int_f())
    };
    let ocond = pr(&mut b, ob, PrimOp::Lt, &[idx, obnd], bool_f());
    let (b_var, o_var) = if use_const_pow2 {
        let sh = ci(&mut b, ob, 2);
        let m3 = ci(&mut b, ob, 3);
        (
            pr(&mut b, ob, PrimOp::Shr, &[idx, sh], int_f()),
            pr(&mut b, ob, PrimOp::BitAnd, &[idx, m3], int_f()),
        )
    } else {
        (
            pr(&mut b, ob, PrimOp::Div, &[idx, op[7]], int_f()),
            pr(&mut b, ob, PrimOp::Mod, &[idx, op[7]], int_f()),
        )
    };
    let s_init = pr(&mut b, ob, PrimOp::ArrayGet, &[obias, o_var], f64_f());
    let k0 = ci(&mut b, ob, 0);
    let mut ib_ps = vec![
        ps(int_f()),
        ps(f64_f()),
        ps(unk()),
        ps(unk()),
        ps(int_f()),
        ps(int_f()),
    ];
    let mut ib_in = vec![k0, s_init, ox, ow, b_var, o_var];
    let mut ib_fs = vec![int_f(), f64_f(), unk(), unk(), int_f(), int_f()];
    if !use_const_pow2 {
        ib_ps.push(ps(int_f()));
        ib_in.push(op[6]);
        ib_fs.push(int_f());
    }
    let (ib, ip) = b.create_region(RegionKind::ThetaBody, &ib_ps).unwrap();
    let (ki, acc, ix, iw, ibv, iov) = (ip[0], ip[1], ip[2], ip[3], ip[4], ip[5]);
    let in_d_v = if use_const_pow2 {
        ci(&mut b, ib, 4)
    } else {
        ip[6]
    };
    let icond = pr(&mut b, ib, PrimOp::Lt, &[ki, in_d_v], bool_f());
    let (xi, wi) = if use_const_pow2 {
        let sh2 = ci(&mut b, ib, 2);
        let xb = pr(&mut b, ib, PrimOp::Shl, &[ibv, sh2], int_f());
        let wb = pr(&mut b, ib, PrimOp::Shl, &[iov, sh2], int_f());
        (
            pr(&mut b, ib, PrimOp::Add, &[xb, ki], int_f()),
            pr(&mut b, ib, PrimOp::Add, &[ki, wb], int_f()),
        )
    } else {
        let xb = pr(&mut b, ib, PrimOp::Mul, &[ibv, in_d_v], int_f());
        let wb = pr(&mut b, ib, PrimOp::Mul, &[in_d_v, iov], int_f());
        (
            pr(&mut b, ib, PrimOp::Add, &[xb, ki], int_f()),
            pr(&mut b, ib, PrimOp::Add, &[wb, ki], int_f()),
        )
    };
    let xv = pr(&mut b, ib, PrimOp::ArrayGet, &[ix, xi], f64_f());
    let wv = pr(&mut b, ib, PrimOp::ArrayGet, &[iw, wi], f64_f());
    let prod = pr(&mut b, ib, PrimOp::Mul, &[xv, wv], f64_f());
    let acc_n = pr(&mut b, ib, PrimOp::Add, &[acc, prod], f64_f());
    let one_k = ci(&mut b, ib, 1);
    let k_n = pr(&mut b, ib, PrimOp::Add, &[ki, one_k], int_f());
    let mut ib_res = vec![icond, k_n, acc_n, ix, iw, ibv, iov];
    if !use_const_pow2 {
        ib_res.push(ip[6]);
    }
    b.set_region_results(ib, &ib_res).unwrap();
    let (_, ires) = b.emit_theta(ob, ib, &ib_in, &ib_fs, sp()).unwrap();

    let oa_n = pr(&mut b, ob, PrimOp::ArrayPush, &[oa, ires[1]], unk());
    let one_o = ci(&mut b, ob, 1);
    let idx_n = pr(&mut b, ob, PrimOp::Add, &[idx, one_o], int_f());
    let mut ob_res = vec![ocond, idx_n, oa_n, ox, ow, obias];
    if !use_const_pow2 {
        ob_res.extend([op[5], op[6], op[7]]);
    }
    b.set_region_results(ob, &ob_res).unwrap();
    let (_, ores) = b.emit_theta(fr, ob, &ob_in, &ob_fs, sp()).unwrap();
    b.set_region_results(fr, &[ores[1]]).unwrap();
    let fid = b.add_function(SymId(10), fr, true, sp()).unwrap();
    let mut m = b.finish();
    m.entry = Some(fid);
    (m, fid)
}

#[test]
fn flat_linear_fwd_dw_dx_db_recognize_and_compile() {
    // 1. FlatLinearFwd (both dynamic Param dims and Const pow2 shift/mask dims)
    let (m_dyn, f_dyn) = build_flat_linear_fwd(false);
    assert_eq!(
        recognize_ml_kernel(&m_dyn, f_dyn),
        Some(MlKernel::FlatLinearFwd {
            dims: DimSpec {
                rows: DimVal::Param(3),
                in_d: DimVal::Param(4),
                out_d: DimVal::Param(5),
            },
            has_bias: true,
        })
    );
    compile_speed(&m_dyn);

    let (m_c, f_c) = build_flat_linear_fwd(true);
    assert_eq!(
        recognize_ml_kernel(&m_c, f_c),
        Some(MlKernel::FlatLinearFwd {
            dims: DimSpec {
                rows: DimVal::Const(2),
                in_d: DimVal::Const(4),
                out_d: DimVal::Const(4),
            },
            has_bias: true,
        })
    );
    compile_speed(&m_c);

    // 2. FlatLinearDw (2 params, Const dims: rows=2, in_d=4, out_d=3)
    {
        let mut b = ModuleBuilder::new();
        let (fr, fp) = b
            .create_region(RegionKind::Function, &[ps(unk()), ps(unk())])
            .unwrap();
        let i0 = ci(&mut b, fr, 0);
        let empty = pr(&mut b, fr, PrimOp::ArrayMake, &[], unk());
        let (ob, op) = b
            .create_region(
                RegionKind::ThetaBody,
                &[ps(int_f()), ps(unk()), ps(unk()), ps(unk())],
            )
            .unwrap();
        let (idx, oa, ox, ody) = (op[0], op[1], op[2], op[3]);
        let obnd = ci(&mut b, ob, 12);
        let ocond = pr(&mut b, ob, PrimOp::Lt, &[idx, obnd], bool_f());
        let d4 = ci(&mut b, ob, 4);
        let o_var = pr(&mut b, ob, PrimOp::Div, &[idx, d4], int_f());
        let k_var = pr(&mut b, ob, PrimOp::Mod, &[idx, d4], int_f());
        let b0 = ci(&mut b, ob, 0);
        let acc0 = cf(&mut b, ob, 0.0);
        let (ib, ip) = b
            .create_region(
                RegionKind::ThetaBody,
                &[
                    ps(int_f()),
                    ps(f64_f()),
                    ps(unk()),
                    ps(unk()),
                    ps(int_f()),
                    ps(int_f()),
                ],
            )
            .unwrap();
        let (bi, acc, ix, idy, iov, ikv) = (ip[0], ip[1], ip[2], ip[3], ip[4], ip[5]);
        let rows_c = ci(&mut b, ib, 2);
        let icond = pr(&mut b, ib, PrimOp::Lt, &[bi, rows_c], bool_f());
        let c3 = ci(&mut b, ib, 3);
        let c4 = ci(&mut b, ib, 4);
        let dy_m = pr(&mut b, ib, PrimOp::Mul, &[bi, c3], int_f());
        let dyi = pr(&mut b, ib, PrimOp::Add, &[dy_m, iov], int_f());
        let x_m = pr(&mut b, ib, PrimOp::Mul, &[bi, c4], int_f());
        let xi = pr(&mut b, ib, PrimOp::Add, &[x_m, ikv], int_f());
        let dyv = pr(&mut b, ib, PrimOp::ArrayGet, &[idy, dyi], f64_f());
        let xv = pr(&mut b, ib, PrimOp::ArrayGet, &[ix, xi], f64_f());
        let prod = pr(&mut b, ib, PrimOp::Mul, &[dyv, xv], f64_f());
        let acc_n = pr(&mut b, ib, PrimOp::Add, &[acc, prod], f64_f());
        let one = ci(&mut b, ib, 1);
        let b_n = pr(&mut b, ib, PrimOp::Add, &[bi, one], int_f());
        b.set_region_results(ib, &[icond, b_n, acc_n, ix, idy, iov, ikv])
            .unwrap();
        let (_, ires) = b
            .emit_theta(
                ob,
                ib,
                &[b0, acc0, ox, ody, o_var, k_var],
                &[int_f(), f64_f(), unk(), unk(), int_f(), int_f()],
                sp(),
            )
            .unwrap();
        let oa_n = pr(&mut b, ob, PrimOp::ArrayPush, &[oa, ires[1]], unk());
        let one_o = ci(&mut b, ob, 1);
        let idx_n = pr(&mut b, ob, PrimOp::Add, &[idx, one_o], int_f());
        b.set_region_results(ob, &[ocond, idx_n, oa_n, ox, ody])
            .unwrap();
        let (_, ores) = b
            .emit_theta(
                fr,
                ob,
                &[i0, empty, fp[0], fp[1]],
                &[int_f(), unk(), unk(), unk()],
                sp(),
            )
            .unwrap();
        b.set_region_results(fr, &[ores[1]]).unwrap();
        let fid = b.add_function(SymId(11), fr, true, sp()).unwrap();
        let mut m = b.finish();
        m.entry = Some(fid);
        assert!(matches!(
            recognize_ml_kernel(&m, fid),
            Some(MlKernel::FlatLinearDw { .. })
        ));
        compile_speed(&m);
    }

    // 3. FlatLinearDx (2 params, Const dims: rows=2, in_d=4, out_d=3)
    {
        let mut b = ModuleBuilder::new();
        let (fr, fp) = b
            .create_region(RegionKind::Function, &[ps(unk()), ps(unk())])
            .unwrap();
        let i0 = ci(&mut b, fr, 0);
        let empty = pr(&mut b, fr, PrimOp::ArrayMake, &[], unk());
        let (ob, op) = b
            .create_region(
                RegionKind::ThetaBody,
                &[ps(int_f()), ps(unk()), ps(unk()), ps(unk())],
            )
            .unwrap();
        let (idx, oa, ody, ow) = (op[0], op[1], op[2], op[3]);
        let obnd = ci(&mut b, ob, 8);
        let ocond = pr(&mut b, ob, PrimOp::Lt, &[idx, obnd], bool_f());
        let d4 = ci(&mut b, ob, 4);
        let b_var = pr(&mut b, ob, PrimOp::Div, &[idx, d4], int_f());
        let k_var = pr(&mut b, ob, PrimOp::Mod, &[idx, d4], int_f());
        let o0 = ci(&mut b, ob, 0);
        let acc0 = cf(&mut b, ob, 0.0);
        let (ib, ip) = b
            .create_region(
                RegionKind::ThetaBody,
                &[
                    ps(int_f()),
                    ps(f64_f()),
                    ps(unk()),
                    ps(unk()),
                    ps(int_f()),
                    ps(int_f()),
                ],
            )
            .unwrap();
        let (oi, acc, idy, iw, ibv, ikv) = (ip[0], ip[1], ip[2], ip[3], ip[4], ip[5]);
        let out_c = ci(&mut b, ib, 3);
        let icond = pr(&mut b, ib, PrimOp::Lt, &[oi, out_c], bool_f());
        let c4 = ci(&mut b, ib, 4);
        let dy_m = pr(&mut b, ib, PrimOp::Mul, &[ibv, out_c], int_f());
        let dyi = pr(&mut b, ib, PrimOp::Add, &[dy_m, oi], int_f());
        let w_m = pr(&mut b, ib, PrimOp::Mul, &[oi, c4], int_f());
        let wi = pr(&mut b, ib, PrimOp::Add, &[w_m, ikv], int_f());
        let dyv = pr(&mut b, ib, PrimOp::ArrayGet, &[idy, dyi], f64_f());
        let wv = pr(&mut b, ib, PrimOp::ArrayGet, &[iw, wi], f64_f());
        let prod = pr(&mut b, ib, PrimOp::Mul, &[dyv, wv], f64_f());
        let acc_n = pr(&mut b, ib, PrimOp::Add, &[acc, prod], f64_f());
        let one = ci(&mut b, ib, 1);
        let o_n = pr(&mut b, ib, PrimOp::Add, &[oi, one], int_f());
        b.set_region_results(ib, &[icond, o_n, acc_n, idy, iw, ibv, ikv])
            .unwrap();
        let (_, ires) = b
            .emit_theta(
                ob,
                ib,
                &[o0, acc0, ody, ow, b_var, k_var],
                &[int_f(), f64_f(), unk(), unk(), int_f(), int_f()],
                sp(),
            )
            .unwrap();
        let oa_n = pr(&mut b, ob, PrimOp::ArrayPush, &[oa, ires[1]], unk());
        let one_o = ci(&mut b, ob, 1);
        let idx_n = pr(&mut b, ob, PrimOp::Add, &[idx, one_o], int_f());
        b.set_region_results(ob, &[ocond, idx_n, oa_n, ody, ow])
            .unwrap();
        let (_, ores) = b
            .emit_theta(
                fr,
                ob,
                &[i0, empty, fp[0], fp[1]],
                &[int_f(), unk(), unk(), unk()],
                sp(),
            )
            .unwrap();
        b.set_region_results(fr, &[ores[1]]).unwrap();
        let fid = b.add_function(SymId(12), fr, true, sp()).unwrap();
        let mut m = b.finish();
        m.entry = Some(fid);
        assert!(matches!(
            recognize_ml_kernel(&m, fid),
            Some(MlKernel::FlatLinearDx { .. })
        ));
        compile_speed(&m);
    }

    // 4. FlatLinearDb (1 param, Const dims: rows=2, out_d=3)
    {
        let mut b = ModuleBuilder::new();
        let (fr, fp) = b.create_region(RegionKind::Function, &[ps(unk())]).unwrap();
        let o0 = ci(&mut b, fr, 0);
        let empty = pr(&mut b, fr, PrimOp::ArrayMake, &[], unk());
        let (ob, op) = b
            .create_region(RegionKind::ThetaBody, &[ps(int_f()), ps(unk()), ps(unk())])
            .unwrap();
        let (oi, oa, ody) = (op[0], op[1], op[2]);
        let c3 = ci(&mut b, ob, 3);
        let ocond = pr(&mut b, ob, PrimOp::Lt, &[oi, c3], bool_f());
        let b0 = ci(&mut b, ob, 0);
        let acc0 = cf(&mut b, ob, 0.0);
        let (ib, ip) = b
            .create_region(
                RegionKind::ThetaBody,
                &[ps(int_f()), ps(f64_f()), ps(unk()), ps(int_f())],
            )
            .unwrap();
        let (bi, acc, idy, iov) = (ip[0], ip[1], ip[2], ip[3]);
        let c2 = ci(&mut b, ib, 2);
        let icond = pr(&mut b, ib, PrimOp::Lt, &[bi, c2], bool_f());
        let c3i = ci(&mut b, ib, 3);
        let bm = pr(&mut b, ib, PrimOp::Mul, &[bi, c3i], int_f());
        let dyi = pr(&mut b, ib, PrimOp::Add, &[bm, iov], int_f());
        let dyv = pr(&mut b, ib, PrimOp::ArrayGet, &[idy, dyi], f64_f());
        let acc_n = pr(&mut b, ib, PrimOp::Add, &[acc, dyv], f64_f());
        let one = ci(&mut b, ib, 1);
        let b_n = pr(&mut b, ib, PrimOp::Add, &[bi, one], int_f());
        b.set_region_results(ib, &[icond, b_n, acc_n, idy, iov])
            .unwrap();
        let (_, ires) = b
            .emit_theta(
                ob,
                ib,
                &[b0, acc0, ody, oi],
                &[int_f(), f64_f(), unk(), int_f()],
                sp(),
            )
            .unwrap();
        let oa_n = pr(&mut b, ob, PrimOp::ArrayPush, &[oa, ires[1]], unk());
        let one_o = ci(&mut b, ob, 1);
        let o_n = pr(&mut b, ob, PrimOp::Add, &[oi, one_o], int_f());
        b.set_region_results(ob, &[ocond, o_n, oa_n, ody]).unwrap();
        let (_, ores) = b
            .emit_theta(fr, ob, &[o0, empty, fp[0]], &[int_f(), unk(), unk()], sp())
            .unwrap();
        b.set_region_results(fr, &[ores[1]]).unwrap();
        let fid = b.add_function(SymId(13), fr, true, sp()).unwrap();
        let mut m = b.finish();
        m.entry = Some(fid);
        assert_eq!(
            recognize_ml_kernel(&m, fid),
            Some(MlKernel::FlatLinearDb {
                rows: DimVal::Const(2),
                out_d: DimVal::Const(3),
            })
        );
        compile_speed(&m);
    }
}

#[test]
fn flat_linear_fwd_rejects_mismatched_bias_array() {
    let mut b = ModuleBuilder::new();
    let (fr, fp) = b
        .create_region(RegionKind::Function, &[ps(unk()), ps(unk()), ps(unk())])
        .unwrap();
    let i0 = ci(&mut b, fr, 0);
    let empty = pr(&mut b, fr, PrimOp::ArrayMake, &[], unk());
    let (ob, op) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ps(int_f()), ps(unk()), ps(unk()), ps(unk()), ps(unk())],
        )
        .unwrap();
    let (idx, oa, ox, ow, obias) = (op[0], op[1], op[2], op[3], op[4]);
    let bound = ci(&mut b, ob, 8);
    let ocond = pr(&mut b, ob, PrimOp::Lt, &[idx, bound], bool_f());
    let s0 = cf(&mut b, ob, 0.0);
    let k0 = ci(&mut b, ob, 0);
    let (ib, ip) = b
        .create_region(RegionKind::ThetaBody, &[ps(int_f()), ps(f64_f())])
        .unwrap();
    let c4 = ci(&mut b, ib, 4);
    let icond = pr(&mut b, ib, PrimOp::Lt, &[ip[0], c4], bool_f());
    let one = ci(&mut b, ib, 1);
    let kn = pr(&mut b, ib, PrimOp::Add, &[ip[0], one], int_f());
    let sn = pr(&mut b, ib, PrimOp::Add, &[ip[1], ip[1]], f64_f());
    b.set_region_results(ib, &[icond, kn, sn]).unwrap();
    let (_, ires) = b
        .emit_theta(ob, ib, &[k0, s0], &[int_f(), f64_f()], sp())
        .unwrap();
    let oa_n = pr(&mut b, ob, PrimOp::ArrayPush, &[oa, ires[1]], unk());
    let one_o = ci(&mut b, ob, 1);
    let idx_n = pr(&mut b, ob, PrimOp::Add, &[idx, one_o], int_f());
    b.set_region_results(ob, &[ocond, idx_n, oa_n, ox, ow, obias])
        .unwrap();
    let (_, ores) = b
        .emit_theta(
            fr,
            ob,
            &[i0, empty, fp[0], fp[1], fp[2]],
            &[int_f(), unk(), unk(), unk(), unk()],
            sp(),
        )
        .unwrap();
    b.set_region_results(fr, &[ores[1]]).unwrap();
    let fid = b.add_function(SymId(14), fr, true, sp()).unwrap();
    let m = b.finish();
    assert_eq!(recognize_ml_kernel(&m, fid), None);
}
