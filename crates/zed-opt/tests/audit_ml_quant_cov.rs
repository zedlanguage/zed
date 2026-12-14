//! Audit coverage for `quant_gemm_fuse` and `ml_view` over real RVSDG `Theta` loops.

#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration test fixtures"
)]

use zed_intern::SymId;
use zed_num::{CanonF64, Int, Rat};
use zed_opt::quant_gemm_fuse::{QuantFuseConfig, plan_quant_kernels};
use zed_span::Span;
use zed_zir::ml_kernel::{KernelShape, QuantFormat};
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirType,
};

fn sp() -> Span {
    Span::synthetic()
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
fn arr_i_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn arr_f_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}

struct QuantSpec {
    mask: i64,
    zp: i64,
    shift_word: Option<i64>,
    lut: bool,
    scale_shifts: &'static [i64],
    nest_depth: usize,
    swap_acc: bool,
    guarded_read: bool,
}

fn emit_guarded_get(
    b: &mut ModuleBuilder,
    rid: RegionId,
    arr: ValueId,
    idx: ValueId,
    ef: EdgeFact,
) -> ValueId {
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[]).expect("eb");
    let (_, gv) = b
        .emit_prim(eb, PrimOp::ArrayGet, &[arr, idx], ef.clone(), sp())
        .expect("get");
    b.set_region_results(eb, &[gv]).expect("ebr");
    let (hd, _) = b
        .create_region(RegionKind::ElseHandler, &[ParamSpec::new(int_f())])
        .expect("hd");
    let (_, z) = b
        .emit_const(hd, ConstVal::F64(CanonF64::new(0.0)), ef.clone(), sp())
        .expect("hz");
    b.set_region_results(hd, &[z]).expect("hdr");
    let (_, out) = b
        .emit_else_handle(
            rid,
            eb,
            &[ElseArm {
                atom: SymId(1),
                handler: hd,
            }],
            None,
            &[],
            &[ef],
            sp(),
        )
        .expect("eh");
    out[0]
}

fn emit_code_leaf(
    b: &mut ModuleBuilder,
    tb: RegionId,
    i: ValueId,
    p: &[ValueId],
    spec: &QuantSpec,
) -> ValueId {
    let (w, lut, off) = (p[0], p[4], p[6]);
    let shifted = if let Some(sh) = spec.shift_word {
        let (_, k) = b
            .emit_const(tb, ConstVal::Int(Int::from(sh)), int_f(), sp())
            .expect("sh");
        let (_, wi) = b
            .emit_prim(tb, PrimOp::Shr, &[i, k], int_f(), sp())
            .expect("wi");
        let (_, wv) = b
            .emit_prim(tb, PrimOp::ArrayGet, &[w, wi], int_f(), sp())
            .expect("wv");
        b.emit_prim(tb, PrimOp::Shr, &[wv, k], int_f(), sp())
            .expect("ws")
            .1
    } else {
        let (_, wi) = b
            .emit_prim(tb, PrimOp::Add, &[i, off], int_f(), sp())
            .expect("wi2");
        b.emit_prim(tb, PrimOp::ArrayGet, &[w, wi], int_f(), sp())
            .expect("wv2")
            .1
    };
    let masked = if spec.mask != 0 {
        let (_, mk) = b
            .emit_const(tb, ConstVal::Int(Int::from(spec.mask)), int_f(), sp())
            .expect("mk");
        let ins = if spec.swap_acc {
            [mk, shifted]
        } else {
            [shifted, mk]
        };
        b.emit_prim(tb, PrimOp::BitAnd, &ins, int_f(), sp())
            .expect("ba")
            .1
    } else {
        shifted
    };
    let code = if spec.zp != 0 {
        let (_, zp) = b
            .emit_const(tb, ConstVal::Int(Int::from(spec.zp)), int_f(), sp())
            .expect("zp");
        b.emit_prim(tb, PrimOp::Sub, &[masked, zp], int_f(), sp())
            .expect("sub")
            .1
    } else {
        masked
    };
    if spec.lut {
        b.emit_prim(tb, PrimOp::ArrayGet, &[lut, code], f64_f(), sp())
            .expect("lut")
            .1
    } else {
        b.emit_prim(tb, PrimOp::CastToF64, &[code], f64_f(), sp())
            .expect("f64")
            .1
    }
}

fn emit_scale(
    b: &mut ModuleBuilder,
    tb: RegionId,
    i: ValueId,
    p: &[ValueId],
    shifts: &[i64],
) -> ValueId {
    let (s1, s2, scalar_s) = (p[1], p[2], p[7]);
    let read_sh = |b: &mut ModuleBuilder, arr: ValueId, sh: i64| -> ValueId {
        let (_, k) = b
            .emit_const(tb, ConstVal::Int(Int::from(sh)), int_f(), sp())
            .expect("sk");
        let (_, si) = b
            .emit_prim(tb, PrimOp::Shr, &[i, k], int_f(), sp())
            .expect("si");
        b.emit_prim(tb, PrimOp::ArrayGet, &[arr, si], f64_f(), sp())
            .expect("sv")
            .1
    };
    match shifts {
        [] => scalar_s,
        [sh] => read_sh(b, s1, *sh),
        [sh1, sh2] => {
            let v1 = read_sh(b, s1, *sh1);
            let v2 = read_sh(b, s2, *sh2);
            b.emit_prim(tb, PrimOp::Mul, &[v1, v2], f64_f(), sp())
                .expect("sm")
                .1
        }
        _ => scalar_s,
    }
}

fn build_quant_theta(
    b: &mut ModuleBuilder,
    parent: RegionId,
    p: &[ValueId],
    spec: &QuantSpec,
) -> ValueId {
    let (x, n, off) = (p[3], p[5], p[6]);
    let (_, z0) = b
        .emit_const(parent, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("z0");
    let (_, f0) = b
        .emit_const(parent, ConstVal::F64(CanonF64::new(0.0)), f64_f(), sp())
        .expect("f0");
    let (tb, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(int_f()),
                ParamSpec::new(f64_f()),
                ParamSpec::new(f64_f()),
            ],
        )
        .expect("tb");
    let (i, acc) = (tp[0], tp[1]);
    let (_, one) = b
        .emit_const(tb, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("one");
    let (_, ni) = b
        .emit_prim(tb, PrimOp::Add, &[i, one], int_f(), sp())
        .expect("ni");
    let (_, cond) = b
        .emit_prim(tb, PrimOp::Lt, &[ni, n], bool_f(), sp())
        .expect("lt");
    let (_, xi_idx) = b
        .emit_prim(tb, PrimOp::Add, &[off, i], int_f(), sp())
        .expect("off");
    let xv = if spec.guarded_read {
        emit_guarded_get(b, tb, x, xi_idx, f64_f())
    } else {
        b.emit_prim(tb, PrimOp::ArrayGet, &[x, xi_idx], f64_f(), sp())
            .expect("xv")
            .1
    };
    let leaf = emit_code_leaf(b, tb, i, p, spec);
    let scale = emit_scale(b, tb, i, p, spec.scale_shifts);
    let (_, sd) = b
        .emit_prim(tb, PrimOp::Mul, &[scale, leaf], f64_f(), sp())
        .expect("sd");
    let (_, term) = b
        .emit_prim(tb, PrimOp::Mul, &[sd, xv], f64_f(), sp())
        .expect("term");
    let add_ins = if spec.swap_acc {
        [term, acc]
    } else {
        [acc, term]
    };
    let (_, next_acc) = b
        .emit_prim(tb, PrimOp::Add, &add_ins, f64_f(), sp())
        .expect("nacc");
    let (_, next_dummy) = b
        .emit_prim(tb, PrimOp::Add, &[xv, xv], f64_f(), sp())
        .expect("ndum");
    b.set_region_results(tb, &[cond, ni, next_acc, next_dummy])
        .expect("tbr");
    b.emit_theta(
        parent,
        tb,
        &[z0, f0, f0],
        &[int_f(), f64_f(), f64_f()],
        sp(),
    )
    .expect("th")
    .1[1]
}

fn wrap_in_outer_thetas(
    b: &mut ModuleBuilder,
    root: RegionId,
    p: &[ValueId],
    depth: usize,
    spec: &QuantSpec,
) -> ValueId {
    if depth == 0 {
        return build_quant_theta(b, root, p, spec);
    }
    let (_, z0) = b
        .emit_const(root, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("oz");
    let (_, f0) = b
        .emit_const(root, ConstVal::F64(CanonF64::new(0.0)), f64_f(), sp())
        .expect("of");
    let (ob, op) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(f64_f())],
        )
        .expect("ob");
    let (_, one) = b
        .emit_const(ob, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("o1");
    let (_, ni) = b
        .emit_prim(ob, PrimOp::Add, &[op[0], one], int_f(), sp())
        .expect("oni");
    let (_, cond) = b
        .emit_prim(ob, PrimOp::Lt, &[ni, p[5]], bool_f(), sp())
        .expect("olt");
    let inner_res = wrap_in_outer_thetas(b, ob, p, depth - 1, spec);
    b.set_region_results(ob, &[cond, ni, inner_res])
        .expect("obr");
    b.emit_theta(root, ob, &[z0, f0], &[int_f(), f64_f()], sp())
        .expect("oth")
        .1[1]
}

#[test]
fn quant_gemm_fuse_covers_all_formats_shapes_and_bounds() {
    let specs: [(QuantSpec, QuantFormat, KernelShape); 8] = [
        (
            QuantSpec {
                mask: 15,
                zp: 8,
                shift_word: Some(1),
                lut: false,
                scale_shifts: &[5],
                nest_depth: 0,
                swap_acc: false,
                guarded_read: true,
            },
            QuantFormat::I4,
            KernelShape::Dot,
        ),
        (
            QuantSpec {
                mask: 15,
                zp: 8,
                shift_word: Some(1),
                lut: false,
                scale_shifts: &[5, 8],
                nest_depth: 1,
                swap_acc: true,
                guarded_read: false,
            },
            QuantFormat::Q4K,
            KernelShape::Gemv,
        ),
        (
            QuantSpec {
                mask: 0,
                zp: 0,
                shift_word: None,
                lut: false,
                scale_shifts: &[5],
                nest_depth: 2,
                swap_acc: false,
                guarded_read: false,
            },
            QuantFormat::Q80,
            KernelShape::Gemm,
        ),
        (
            QuantSpec {
                mask: 0,
                zp: 0,
                shift_word: None,
                lut: false,
                scale_shifts: &[],
                nest_depth: 0,
                swap_acc: false,
                guarded_read: false,
            },
            QuantFormat::I8,
            KernelShape::Dot,
        ),
        (
            QuantSpec {
                mask: 3,
                zp: 0,
                shift_word: Some(2),
                lut: false,
                scale_shifts: &[5],
                nest_depth: 0,
                swap_acc: false,
                guarded_read: false,
            },
            QuantFormat::I2,
            KernelShape::Dot,
        ),
        (
            QuantSpec {
                mask: 255,
                zp: 0,
                shift_word: None,
                lut: true,
                scale_shifts: &[5],
                nest_depth: 0,
                swap_acc: false,
                guarded_read: false,
            },
            QuantFormat::Fp8E4M3,
            KernelShape::Dot,
        ),
        (
            QuantSpec {
                mask: 15,
                zp: 0,
                shift_word: Some(1),
                lut: true,
                scale_shifts: &[4],
                nest_depth: 0,
                swap_acc: false,
                guarded_read: false,
            },
            QuantFormat::NvFp4,
            KernelShape::Dot,
        ),
        (
            QuantSpec {
                mask: 15,
                zp: 0,
                shift_word: Some(1),
                lut: true,
                scale_shifts: &[5],
                nest_depth: 0,
                swap_acc: false,
                guarded_read: false,
            },
            QuantFormat::MxFp4,
            KernelShape::Dot,
        ),
    ];
    let mut b = ModuleBuilder::new();
    let ps = [
        ParamSpec::new(arr_i_f()),
        ParamSpec::new(arr_f_f()),
        ParamSpec::new(arr_f_f()),
        ParamSpec::new(arr_f_f()),
        ParamSpec::new(arr_f_f()),
        ParamSpec::new(int_f()),
        ParamSpec::new(int_f()),
        ParamSpec::new(f64_f()),
    ];
    for (idx, (spec, _, _)) in specs.iter().enumerate() {
        let (fid, rid, p) = b
            .begin_function(SymId(100 + idx as u32), &ps, true, sp())
            .expect("fn");
        let res = wrap_in_outer_thetas(&mut b, rid, &p, spec.nest_depth, spec);
        b.set_region_results(rid, &[res]).expect("fr");
        if idx == 0 {
            b.set_entry(fid);
        }
    }
    let m = b.finish();
    let cfg = QuantFuseConfig {
        lanes: 8,
        approx_abs_budget: Some(Rat::new(Int::from(1_i64), Int::from(1000_i64)).expect("rat")),
        ..QuantFuseConfig::default()
    };
    let rep = plan_quant_kernels(&m, &cfg).expect("plan");
    assert_eq!(rep.kernels.len(), specs.len());
    for (k, (_, exp_fmt, exp_shape)) in rep.kernels.iter().zip(specs.iter()) {
        assert_eq!(k.plan.format, *exp_fmt);
        assert_eq!(k.plan.shape, *exp_shape);
        assert!(k.bound.is_some());
    }
}
