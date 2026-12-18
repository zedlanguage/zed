//! Unit tests for [`super::detect_simd_theta_loops`] covering all 5 canonical
//! SIMD patterns, fail-closed rejections, and direct bridge validation into
//! `zed_codegen::simd::SimdKernelPlan`.

#![forbid(unsafe_code)]

use zed_codegen::simd::{SimdElem, SimdKernelOp, SimdKernelPlan, SimdTailMode};
use zed_codegen::strategy::TargetKind;
use zed_intern::SymId;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ValueId, ZirModule, ZirType,
};

use super::{
    DetectedSimdElem, DetectedSimdLoop, DetectedSimdPattern, SimdRejectReason,
    detect_simd_theta_loops,
};

fn sp() -> Span {
    Span::synthetic()
}

fn fact(ty: ZirType) -> EdgeFact {
    EdgeFact {
        ty,
        ..EdgeFact::default()
    }
}

fn to_simd_elem(e: DetectedSimdElem) -> SimdElem {
    match e {
        DetectedSimdElem::F64 => SimdElem::F64,
        DetectedSimdElem::F32 => SimdElem::F32,
        DetectedSimdElem::I64 => SimdElem::I64,
        DetectedSimdElem::I32 => SimdElem::I32,
    }
}

fn bridge_to_plan(lp: &DetectedSimdLoop, sym: &str) -> Result<SimdKernelPlan, String> {
    let op = match lp.pattern {
        DetectedSimdPattern::DotProduct { elem, .. } => SimdKernelOp::DotProduct {
            elem: to_simd_elem(elem),
        },
        DetectedSimdPattern::ReduceSumFast { elem, .. } => SimdKernelOp::ReduceSumFast {
            elem: to_simd_elem(elem),
        },
        DetectedSimdPattern::ReduceXorInt { elem_is_i64, .. } => {
            SimdKernelOp::ReduceXorInt { elem_is_i64 }
        }
        DetectedSimdPattern::MapAffine {
            elem,
            scale_bits,
            bias_bits,
            ..
        } => SimdKernelOp::MapAffine {
            elem: to_simd_elem(elem),
            scale_bits,
            bias_bits,
            tail: SimdTailMode::ScalarEpilogue,
        },
        DetectedSimdPattern::Axpy { elem, .. } => SimdKernelOp::Axpy {
            elem: to_simd_elem(elem),
            tail: SimdTailMode::ScalarEpilogue,
        },
    };
    SimdKernelPlan::new(
        sym,
        TargetKind::X86_64Avx2,
        op,
        lp.is_cryptosafe,
        lp.is_affine_layout,
    )
    .map_err(|e| e.to_string())
}

fn build_dot_module(cryptosafe: bool, stride: i64) -> ZirModule {
    let mut b = ModuleBuilder::new();
    let arr_f64 = ZirType::Array(Box::new(ZirType::F64));
    let (fid, fbody, params) = b
        .begin_function(
            SymId(1),
            &[
                ParamSpec::new(fact(arr_f64.clone())),
                ParamSpec::new(fact(arr_f64)),
                ParamSpec::new(fact(ZirType::Int)),
            ],
            true,
            sp(),
        )
        .expect("begin_function");
    let (xs, ys, n) = (params[0], params[1], params[2]);
    let (_, z_int) = b
        .emit_const(
            fbody,
            ConstVal::Int(Int::from(0i64)),
            fact(ZirType::Int),
            sp(),
        )
        .expect("z_int");
    let (_, z_f64) = b
        .emit_const(
            fbody,
            ConstVal::F64(CanonF64::new(0.0)),
            fact(ZirType::F64),
            sp(),
        )
        .expect("z_f64");
    let (tbody, tparams) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(fact(ZirType::Int)),
                ParamSpec::new(fact(ZirType::F64)),
            ],
        )
        .expect("tbody");
    let (i_p, acc_p) = (tparams[0], tparams[1]);
    let (_, step) = b
        .emit_const(
            tbody,
            ConstVal::Int(Int::from(stride)),
            fact(ZirType::Int),
            sp(),
        )
        .expect("step");
    let (_, xi) = b
        .emit_prim(
            tbody,
            PrimOp::ArrayGet,
            &[xs, i_p],
            fact(ZirType::F64),
            sp(),
        )
        .expect("xi");
    let (_, yi) = b
        .emit_prim(
            tbody,
            PrimOp::ArrayGet,
            &[ys, i_p],
            fact(ZirType::F64),
            sp(),
        )
        .expect("yi");
    let (_, prod) = b
        .emit_prim(tbody, PrimOp::Mul, &[xi, yi], fact(ZirType::F64), sp())
        .expect("prod");
    let (_, next_acc) = b
        .emit_prim(tbody, PrimOp::Add, &[acc_p, prod], fact(ZirType::F64), sp())
        .expect("next_acc");
    let (_, next_i) = b
        .emit_prim(tbody, PrimOp::Add, &[i_p, step], fact(ZirType::Int), sp())
        .expect("next_i");
    let (_, cond) = b
        .emit_prim(tbody, PrimOp::Lt, &[next_i, n], fact(ZirType::Bool), sp())
        .expect("cond");
    b.set_region_results(tbody, &[cond, next_i, next_acc])
        .expect("tret");
    let (_, outs) = b
        .emit_theta(
            fbody,
            tbody,
            &[z_int, z_f64],
            &[fact(ZirType::Int), fact(ZirType::F64)],
            sp(),
        )
        .expect("theta");
    b.set_region_results(fbody, &[outs[1]]).expect("fret");
    let mut m = b.finish();
    if cryptosafe {
        m.cryptosafe_funcs.push(fid);
    }
    m
}

fn build_int_reduce_module(op: PrimOp, bad_index: bool) -> ZirModule {
    let mut b = ModuleBuilder::new();
    let arr_int = ZirType::Array(Box::new(ZirType::Int));
    let (_, fbody, params) = b
        .begin_function(
            SymId(2),
            &[
                ParamSpec::new(fact(arr_int)),
                ParamSpec::new(fact(ZirType::Int)),
            ],
            true,
            sp(),
        )
        .expect("begin_function");
    let (xs, n) = (params[0], params[1]);
    let (_, z_int) = b
        .emit_const(
            fbody,
            ConstVal::Int(Int::from(0i64)),
            fact(ZirType::Int),
            sp(),
        )
        .expect("z_int");
    let (tbody, tparams) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(fact(ZirType::Int)),
                ParamSpec::new(fact(ZirType::Int)),
            ],
        )
        .expect("tbody");
    let (i_p, acc_p) = (tparams[0], tparams[1]);
    let (_, one) = b
        .emit_const(
            tbody,
            ConstVal::Int(Int::from(1i64)),
            fact(ZirType::Int),
            sp(),
        )
        .expect("one");
    let idx = if bad_index {
        let (_, two) = b
            .emit_const(
                tbody,
                ConstVal::Int(Int::from(2i64)),
                fact(ZirType::Int),
                sp(),
            )
            .expect("two");
        b.emit_prim(tbody, PrimOp::Mul, &[i_p, two], fact(ZirType::Int), sp())
            .expect("mul")
            .1
    } else {
        i_p
    };
    let (_, xi) = b
        .emit_prim(
            tbody,
            PrimOp::ArrayGet,
            &[xs, idx],
            fact(ZirType::Int),
            sp(),
        )
        .expect("xi");
    let (_, next_acc) = b
        .emit_prim(tbody, op, &[acc_p, xi], fact(ZirType::Int), sp())
        .expect("next_acc");
    let (_, next_i) = b
        .emit_prim(tbody, PrimOp::Add, &[i_p, one], fact(ZirType::Int), sp())
        .expect("next_i");
    let (_, cond) = b
        .emit_prim(tbody, PrimOp::Lt, &[next_i, n], fact(ZirType::Bool), sp())
        .expect("cond");
    b.set_region_results(tbody, &[cond, next_i, next_acc])
        .expect("tret");
    let (_, outs) = b
        .emit_theta(
            fbody,
            tbody,
            &[z_int, z_int],
            &[fact(ZirType::Int), fact(ZirType::Int)],
            sp(),
        )
        .expect("theta");
    b.set_region_results(fbody, &[outs[1]]).expect("fret");
    b.finish()
}

fn build_map_or_axpy_module(is_axpy: bool, alias_write: bool) -> ZirModule {
    let mut b = ModuleBuilder::new();
    let arr_f64 = ZirType::Array(Box::new(ZirType::F64));
    let (_, fbody, params) = b
        .begin_function(
            SymId(3),
            &[
                ParamSpec::new(fact(ZirType::F64)),
                ParamSpec::new(fact(arr_f64.clone())),
                ParamSpec::new(fact(arr_f64.clone())),
                ParamSpec::new(fact(ZirType::Int)),
            ],
            true,
            sp(),
        )
        .expect("begin_function");
    let (alpha, xs, ys, n) = (params[0], params[1], params[2], params[3]);
    let (_, z_int) = b
        .emit_const(
            fbody,
            ConstVal::Int(Int::from(0i64)),
            fact(ZirType::Int),
            sp(),
        )
        .expect("z_int");
    let (tbody, tparams) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(fact(ZirType::Int)),
                ParamSpec::new(fact(arr_f64.clone())),
            ],
        )
        .expect("tbody");
    let (i_p, out_p) = (tparams[0], tparams[1]);
    let (_, one) = b
        .emit_const(
            tbody,
            ConstVal::Int(Int::from(1i64)),
            fact(ZirType::Int),
            sp(),
        )
        .expect("one");
    let x_src: ValueId = if alias_write { out_p } else { xs };
    let (_, xi) = b
        .emit_prim(
            tbody,
            PrimOp::ArrayGet,
            &[x_src, i_p],
            fact(ZirType::F64),
            sp(),
        )
        .expect("xi");
    let val = if is_axpy {
        let (_, yi) = b
            .emit_prim(
                tbody,
                PrimOp::ArrayGet,
                &[out_p, i_p],
                fact(ZirType::F64),
                sp(),
            )
            .expect("yi");
        let (_, prod) = b
            .emit_prim(tbody, PrimOp::Mul, &[alpha, xi], fact(ZirType::F64), sp())
            .expect("prod");
        b.emit_prim(tbody, PrimOp::Add, &[prod, yi], fact(ZirType::F64), sp())
            .expect("add")
            .1
    } else {
        let (_, sc) = b
            .emit_const(
                tbody,
                ConstVal::F64(CanonF64::new(2.5)),
                fact(ZirType::F64),
                sp(),
            )
            .expect("sc");
        let (_, bi) = b
            .emit_const(
                tbody,
                ConstVal::F64(CanonF64::new(-1.0)),
                fact(ZirType::F64),
                sp(),
            )
            .expect("bi");
        let (_, prod) = b
            .emit_prim(tbody, PrimOp::Mul, &[sc, xi], fact(ZirType::F64), sp())
            .expect("prod");
        b.emit_prim(tbody, PrimOp::Add, &[prod, bi], fact(ZirType::F64), sp())
            .expect("add")
            .1
    };
    let (_, next_out) = b
        .emit_prim(
            tbody,
            PrimOp::ArraySet,
            &[out_p, i_p, val],
            fact(arr_f64.clone()),
            sp(),
        )
        .expect("set");
    let (_, next_i) = b
        .emit_prim(tbody, PrimOp::Add, &[i_p, one], fact(ZirType::Int), sp())
        .expect("next_i");
    let (_, cond) = b
        .emit_prim(tbody, PrimOp::Lt, &[next_i, n], fact(ZirType::Bool), sp())
        .expect("cond");
    b.set_region_results(tbody, &[cond, next_i, next_out])
        .expect("tret");
    let (_, outs) = b
        .emit_theta(
            fbody,
            tbody,
            &[z_int, ys],
            &[fact(ZirType::Int), fact(arr_f64)],
            sp(),
        )
        .expect("theta");
    b.set_region_results(fbody, &[outs[1]]).expect("fret");
    b.finish()
}

#[test]
fn detects_all_five_patterns_and_validates_into_simd_kernel_plan() {
    let dot_rep = detect_simd_theta_loops(&build_dot_module(false, 1)).expect("dot");
    assert_eq!(dot_rep.loops.len(), 1);
    assert!(matches!(
        dot_rep.loops[0].pattern,
        DetectedSimdPattern::DotProduct {
            elem: DetectedSimdElem::F64,
            ..
        }
    ));
    assert!(bridge_to_plan(&dot_rep.loops[0], "dot_f64").is_ok());

    let sum_rep =
        detect_simd_theta_loops(&build_int_reduce_module(PrimOp::Add, false)).expect("sum");
    assert_eq!(sum_rep.loops.len(), 1);
    assert!(matches!(
        sum_rep.loops[0].pattern,
        DetectedSimdPattern::ReduceSumFast {
            elem: DetectedSimdElem::I64,
            ..
        }
    ));
    assert!(bridge_to_plan(&sum_rep.loops[0], "sum_i64").is_ok());

    let xor_rep =
        detect_simd_theta_loops(&build_int_reduce_module(PrimOp::BitXor, false)).expect("xor");
    assert_eq!(xor_rep.loops.len(), 1);
    assert!(matches!(
        xor_rep.loops[0].pattern,
        DetectedSimdPattern::ReduceXorInt {
            elem_is_i64: true,
            ..
        }
    ));
    assert!(bridge_to_plan(&xor_rep.loops[0], "xor_i64").is_ok());

    let map_rep = detect_simd_theta_loops(&build_map_or_axpy_module(false, false)).expect("map");
    assert_eq!(map_rep.loops.len(), 1);
    assert!(matches!(
        map_rep.loops[0].pattern,
        DetectedSimdPattern::MapAffine {
            elem: DetectedSimdElem::F64,
            ..
        }
    ));
    assert!(bridge_to_plan(&map_rep.loops[0], "map_affine_f64").is_ok());

    let axpy_rep = detect_simd_theta_loops(&build_map_or_axpy_module(true, false)).expect("axpy");
    assert_eq!(axpy_rep.loops.len(), 1);
    assert!(matches!(
        axpy_rep.loops[0].pattern,
        DetectedSimdPattern::Axpy {
            elem: DetectedSimdElem::F64,
            ..
        }
    ));
    assert!(bridge_to_plan(&axpy_rep.loops[0], "axpy_f64").is_ok());
}

#[test]
fn rejects_cryptosafe_float_aliasing_non_contiguous_and_non_unit_stride() {
    let cs = detect_simd_theta_loops(&build_dot_module(true, 1)).expect("cs");
    assert!(cs.loops.is_empty());
    assert_eq!(
        cs.rejected[0].reason,
        SimdRejectReason::CryptosafeFloatForbidden
    );

    let stride = detect_simd_theta_loops(&build_dot_module(false, 2)).expect("stride");
    assert!(stride.loops.is_empty());
    assert_eq!(stride.rejected[0].reason, SimdRejectReason::NonUnitStride);

    let bad_idx =
        detect_simd_theta_loops(&build_int_reduce_module(PrimOp::Add, true)).expect("idx");
    assert!(bad_idx.loops.is_empty());
    assert_eq!(
        bad_idx.rejected[0].reason,
        SimdRejectReason::NonContiguousIndex
    );

    let alias = detect_simd_theta_loops(&build_map_or_axpy_module(true, true)).expect("alias");
    assert!(alias.loops.is_empty());
    assert_eq!(
        alias.rejected[0].reason,
        SimdRejectReason::AliasingWriteForbidden
    );
}
