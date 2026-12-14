//! Adversarial soundness regression tests & coverage closure for `zed-opt`.

#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration test fixtures"
)]

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_opt::online_reduce_fuse::{ReduceFuseConfig, plan_reduce_fusion};
use zed_opt::quant_gemm_fuse::{
    QuantFuseConfig, QuantOperand, plan_quant_kernels, quant_gemv_fused, quant_gemv_reference,
};
use zed_opt::theta_iv_refine::refine_theta_iv_domains;
use zed_opt::vmap_batch_lift::{
    BatchLiftConfig, ScanUnits, plan_batch_lifts, plan_scan_checkpoints,
};
use zed_span::Span;
use zed_zir::ml_kernel::{
    KernelShape, PhysDim, QuantCodec, QuantFormat, QuantKernelPlan, ReductionOrder,
};
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeId, ParamSpec, PrimOp, RegionKind, ValueId,
    ZirAdKind, ZirAdSite, ZirModule, ZirType,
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

fn build_shrinking_theta(use_shr: bool) -> (ZirModule, ValueId, ValueId) {
    let mut b = ModuleBuilder::new();
    let mut intern = Interner::new();
    let (_, fbody, _) = b
        .begin_function(intern.intern("shrink"), &[], true, sp())
        .expect("fn");
    let (_, init) = b
        .emit_const(fbody, ConstVal::Int(Int::from(10_i64)), int_f(), sp())
        .expect("init");
    let (tbody, tp) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f())])
        .expect("tb");
    let step_val = if use_shr { 1_i64 } else { 20_i64 };
    let (_, step) = b
        .emit_const(tbody, ConstVal::Int(Int::from(step_val)), int_f(), sp())
        .expect("step");
    let (_, zero) = b
        .emit_const(tbody, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("zero");
    let op = if use_shr { PrimOp::Shr } else { PrimOp::Sub };
    let (_, next) = b
        .emit_prim(tbody, op, &[tp[0], step], int_f(), sp())
        .expect("next");
    let (_, cond) = b
        .emit_prim(tbody, PrimOp::Ge, &[next, zero], bool_f(), sp())
        .expect("cond");
    b.set_region_results(tbody, &[cond, next]).expect("tbr");
    let (_, tout) = b
        .emit_theta(fbody, tbody, &[init], &[int_f()], sp())
        .expect("th");
    b.set_region_results(fbody, &[tout[0]]).expect("fbr");
    (b.finish(), tp[0], tout[0])
}

#[test]
fn theta_iv_sub_shrinking_does_not_clamp_negative_exit_output() {
    let (mut sub_mod, sub_param, sub_out) = build_shrinking_theta(false);
    let rep = refine_theta_iv_domains(&mut sub_mod).expect("refine sub");
    assert!(rep.facts_refined >= 1);
    let lo_hi = |m: &ZirModule, v: ValueId| {
        m.edge_facts
            .get(v.0 as usize)
            .and_then(|f| f.domain.as_ref())
            .and_then(|d| d.interval.as_ref())
            .map(|iv| {
                (
                    iv.lo.as_ref().and_then(Int::to_i64),
                    iv.hi.as_ref().and_then(Int::to_i64),
                )
            })
    };
    assert_eq!(lo_hi(&sub_mod, sub_param), Some((Some(0), Some(10))));
    if let Some((lo, _)) = lo_hi(&sub_mod, sub_out) {
        assert!(
            lo.is_none_or(|l| l <= -10),
            "unsound exit domain on Sub-shrinking Theta: {lo:?}"
        );
    }

    let (mut shr_mod, shr_param, shr_out) = build_shrinking_theta(true);
    refine_theta_iv_domains(&mut shr_mod).expect("refine shr");
    assert_eq!(lo_hi(&shr_mod, shr_param), Some((Some(0), Some(10))));
    assert_eq!(lo_hi(&shr_mod, shr_out), Some((Some(0), Some(10))));
}

#[test]
fn quant_gemv_fused_non_multiple_cols_block_lanes_matches_reference_bit_for_bit() {
    for &(cols, block, lanes) in &[(13_usize, 8_u32, 3_u32), (10, 6, 4), (1, 8, 4), (0, 8, 4)] {
        let rows = 5_usize;
        let total = rows * cols;
        let words: Vec<i64> = (0..total.div_ceil(2))
            .map(|w| (((w * 3 + 1) % 15) as i64) | ((((w * 5 + 2) % 15) as i64) << 4))
            .collect();
        let scales: Vec<f64> = (0..total.div_ceil(block as usize).max(1))
            .map(|i| 0.25 + (i % 7) as f64 * 0.125)
            .collect();
        let x: Vec<f64> = (0..cols).map(|c| ((c as f64) * 0.5) - 1.25).collect();
        let op = QuantOperand {
            words: &words,
            scales: &scales,
            super_scales: &[],
            lut: &[],
            rows,
            cols,
        };
        for order in [
            ReductionOrder::SequentialLeftToRight,
            ReductionOrder::CanonicalBlockTree,
        ] {
            let plan = QuantKernelPlan {
                theta: NodeId(0),
                update: NodeId(0),
                format: QuantFormat::I4,
                shape: KernelShape::Gemv,
                codec: QuantCodec {
                    mask: 0x0f,
                    codes_per_word: 2,
                    zero_point: 8,
                    lut: false,
                },
                block,
                super_block: 0,
                lanes,
                order,
                row_parallel: true,
            };
            let expected = quant_gemv_reference(&plan, &op, &x);
            let p1 = quant_gemv_fused(&plan, &op, &x, 1);
            let p4 = quant_gemv_fused(&plan, &op, &x, 4);
            assert_eq!(p1.len(), expected.len());
            assert_eq!(p4.len(), expected.len());
            for (r, ((&a1, &a4), &e)) in p1.iter().zip(&p4).zip(&expected).enumerate() {
                assert_eq!(a1.to_bits(), a4.to_bits(), "partition parity r={r}");
                if order == ReductionOrder::SequentialLeftToRight {
                    assert_eq!(
                        a1.to_bits(),
                        e.to_bits(),
                        "cols={cols} block={block} lanes={lanes} r={r}"
                    );
                } else {
                    assert!(
                        (a1 - e).abs() <= 1e-12,
                        "tree approx cols={cols} r={r}: {a1} vs {e}"
                    );
                }
            }
        }
    }
}

fn build_ml_quant_module(cryptosafe: bool) -> ZirModule {
    let mut b = ModuleBuilder::new();
    let mut intern = Interner::new();
    let (fid, fbody, fp) = b
        .begin_function(
            intern.intern("qdot"),
            &[
                ParamSpec::new(arr_i_f()),
                ParamSpec::new(arr_f_f()),
                ParamSpec::new(arr_f_f()),
                ParamSpec::new(int_f()),
            ],
            true,
            sp(),
        )
        .expect("fn");
    let (_, z0) = b
        .emit_const(fbody, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("z0");
    let (_, f0) = b
        .emit_const(fbody, ConstVal::F64(CanonF64::new(0.0)), f64_f(), sp())
        .expect("f0");
    let (tb, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(f64_f())],
        )
        .expect("tb");
    let (_, c1) = b
        .emit_const(tb, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("c1");
    let (_, c3) = b
        .emit_const(tb, ConstVal::Int(Int::from(3_i64)), int_f(), sp())
        .expect("c3");
    let (_, c5) = b
        .emit_const(tb, ConstVal::Int(Int::from(5_i64)), int_f(), sp())
        .expect("c5");
    let (_, cmask) = b
        .emit_const(tb, ConstVal::Int(Int::from(15_i64)), int_f(), sp())
        .expect("cmask");
    let (_, czp) = b
        .emit_const(tb, ConstVal::Int(Int::from(8_i64)), int_f(), sp())
        .expect("czp");
    let (_, widx) = b
        .emit_prim(tb, PrimOp::Shr, &[tp[0], c3], int_f(), sp())
        .expect("wi");
    let (_, w) = b
        .emit_prim(tb, PrimOp::ArrayGet, &[fp[0], widx], int_f(), sp())
        .expect("w");
    let (_, ws) = b
        .emit_prim(tb, PrimOp::Shr, &[w, c3], int_f(), sp())
        .expect("ws");
    let (_, code) = b
        .emit_prim(tb, PrimOp::BitAnd, &[ws, cmask], int_f(), sp())
        .expect("code");
    let (_, centered) = b
        .emit_prim(tb, PrimOp::Sub, &[code, czp], int_f(), sp())
        .expect("cent");
    let (_, cf) = b
        .emit_prim(tb, PrimOp::CastToF64, &[centered], f64_f(), sp())
        .expect("cf");
    let (_, sidx) = b
        .emit_prim(tb, PrimOp::Shr, &[tp[0], c5], int_f(), sp())
        .expect("si");
    let (_, sc) = b
        .emit_prim(tb, PrimOp::ArrayGet, &[fp[1], sidx], f64_f(), sp())
        .expect("sc");
    let (_, deq) = b
        .emit_prim(tb, PrimOp::Mul, &[cf, sc], f64_f(), sp())
        .expect("deq");
    let (_, xv) = b
        .emit_prim(tb, PrimOp::ArrayGet, &[fp[2], tp[0]], f64_f(), sp())
        .expect("xv");
    let (_, prod) = b
        .emit_prim(tb, PrimOp::Mul, &[deq, xv], f64_f(), sp())
        .expect("prod");
    let (_, nacc) = b
        .emit_prim(tb, PrimOp::Add, &[tp[1], prod], f64_f(), sp())
        .expect("nacc");
    let (_, ni) = b
        .emit_prim(tb, PrimOp::Add, &[tp[0], c1], int_f(), sp())
        .expect("ni");
    let (_, cond) = b
        .emit_prim(tb, PrimOp::Lt, &[ni, fp[3]], bool_f(), sp())
        .expect("cond");
    b.set_region_results(tb, &[cond, ni, nacc]).expect("tbr");
    let (_, tout) = b
        .emit_theta(fbody, tb, &[z0, f0], &[int_f(), f64_f()], sp())
        .expect("th");
    b.set_region_results(fbody, &[tout[1]]).expect("fbr");
    let mut m = b.finish();
    if cryptosafe {
        m.cryptosafe_funcs.push(fid);
    }
    m
}

fn build_ml_reduce_and_vmap_module(cryptosafe: bool) -> (ZirModule, FuncId) {
    let mut b = ModuleBuilder::new();
    let mut intern = Interner::new();
    let (fid, fbody, fp) = b
        .begin_function(
            intern.intern("ml_mix"),
            &[ParamSpec::new(arr_f_f()), ParamSpec::new(int_f())],
            true,
            sp(),
        )
        .expect("fn");
    let (_, z0) = b
        .emit_const(fbody, ConstVal::Int(Int::from(0_i64)), int_f(), sp())
        .expect("z0");
    let (_, f0) = b
        .emit_const(fbody, ConstVal::F64(CanonF64::new(0.0)), f64_f(), sp())
        .expect("f0");
    let (_, ea) = b
        .emit_prim(fbody, PrimOp::ArrayMake, &[], arr_f_f(), sp())
        .expect("ea");
    let mut sums = Vec::new();
    for _ in 0..2 {
        let (tb, tp) = b
            .create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(int_f()), ParamSpec::new(f64_f())],
            )
            .expect("tb");
        let (_, c1) = b
            .emit_const(tb, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
            .expect("c1");
        let (_, ni) = b
            .emit_prim(tb, PrimOp::Add, &[tp[0], c1], int_f(), sp())
            .expect("ni");
        let (_, cond) = b
            .emit_prim(tb, PrimOp::Lt, &[ni, fp[1]], bool_f(), sp())
            .expect("cond");
        let (_, xv) = b
            .emit_prim(tb, PrimOp::ArrayGet, &[fp[0], tp[0]], f64_f(), sp())
            .expect("xv");
        let (_, na) = b
            .emit_prim(tb, PrimOp::Add, &[tp[1], xv], f64_f(), sp())
            .expect("na");
        b.set_region_results(tb, &[cond, ni, na]).expect("tbr");
        sums.push(
            b.emit_theta(fbody, tb, &[z0, f0], &[int_f(), f64_f()], sp())
                .expect("th")
                .1[1],
        );
    }
    let (ob, op) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(arr_f_f())],
        )
        .expect("ob");
    let (_, o1) = b
        .emit_const(ob, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("o1");
    let (_, oni) = b
        .emit_prim(ob, PrimOp::Add, &[op[0], o1], int_f(), sp())
        .expect("oni");
    let (_, ocond) = b
        .emit_prim(ob, PrimOp::Lt, &[oni, fp[1]], bool_f(), sp())
        .expect("oc");
    let (ib, ip) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(f64_f())],
        )
        .expect("ib");
    let (_, i1) = b
        .emit_const(ib, ConstVal::Int(Int::from(1_i64)), int_f(), sp())
        .expect("i1");
    let (_, ini) = b
        .emit_prim(ib, PrimOp::Add, &[ip[0], i1], int_f(), sp())
        .expect("ini");
    let (_, icond) = b
        .emit_prim(ib, PrimOp::Lt, &[ini, fp[1]], bool_f(), sp())
        .expect("ic");
    let (_, csh) = b
        .emit_const(ib, ConstVal::Int(Int::from(2_i64)), int_f(), sp())
        .expect("csh");
    let (_, scaled) = b
        .emit_prim(ib, PrimOp::Shl, &[op[0], csh], int_f(), sp())
        .expect("shl");
    let (_, idx) = b
        .emit_prim(ib, PrimOp::Add, &[scaled, ip[0]], int_f(), sp())
        .expect("idx");
    let (_, iv) = b
        .emit_prim(ib, PrimOp::ArrayGet, &[fp[0], idx], f64_f(), sp())
        .expect("iv");
    let (_, ina) = b
        .emit_prim(ib, PrimOp::Add, &[ip[1], iv], f64_f(), sp())
        .expect("ina");
    b.set_region_results(ib, &[icond, ini, ina]).expect("ibr");
    let (_, iout) = b
        .emit_theta(ob, ib, &[z0, f0], &[int_f(), f64_f()], sp())
        .expect("ith");
    let (_, opush) = b
        .emit_prim(ob, PrimOp::ArrayPush, &[op[1], iout[1]], arr_f_f(), sp())
        .expect("opush");
    b.set_region_results(ob, &[ocond, oni, opush]).expect("obr");
    let (_, oout) = b
        .emit_theta(fbody, ob, &[z0, ea], &[int_f(), arr_f_f()], sp())
        .expect("oth");
    let (_, ssum) = b
        .emit_prim(fbody, PrimOp::Add, &[sums[0], sums[1]], f64_f(), sp())
        .expect("ssum");
    let (_, res) = b
        .emit_prim(
            fbody,
            PrimOp::TupleMake,
            &[ssum, oout[1]],
            EdgeFact::unknown(),
            sp(),
        )
        .expect("tup");
    b.set_region_results(fbody, &[res]).expect("fbr");
    let mut m = b.finish();
    m.ad_sites.push(ZirAdSite {
        kind: ZirAdKind::Vjp,
        func: fid,
        primal_func: fid,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: Some(16),
        lowered: false,
    });
    if cryptosafe {
        m.cryptosafe_funcs.push(fid);
    }
    (m, fid)
}

#[test]
fn ml_passes_fail_closed_on_cryptosafe_and_plan_on_normal() {
    let q_normal = build_ml_quant_module(false);
    let q_crypto = build_ml_quant_module(true);
    let qcfg = QuantFuseConfig::default();
    assert!(
        !plan_quant_kernels(&q_normal, &qcfg)
            .expect("qn")
            .kernels
            .is_empty()
    );
    assert!(
        plan_quant_kernels(&q_crypto, &qcfg)
            .expect("qc")
            .kernels
            .is_empty()
    );

    let (m_normal, fid) = build_ml_reduce_and_vmap_module(false);
    let (m_crypto, _) = build_ml_reduce_and_vmap_module(true);
    let rcfg = ReduceFuseConfig {
        allow_online_rescale: true,
        ..ReduceFuseConfig::default()
    };
    assert!(
        !plan_reduce_fusion(&m_normal, None, &rcfg)
            .expect("rn")
            .plans
            .is_empty()
    );
    assert!(
        plan_reduce_fusion(&m_crypto, None, &rcfg)
            .expect("rc")
            .plans
            .is_empty()
    );

    let bcfg = BatchLiftConfig::default();
    assert!(
        !plan_batch_lifts(&m_normal, &bcfg)
            .expect("bn")
            .plans
            .is_empty()
    );
    assert!(
        plan_batch_lifts(&m_crypto, &bcfg)
            .expect("bc")
            .plans
            .is_empty()
    );

    let units = [ScanUnits {
        func: fid,
        state_in: PhysDim::default(),
        state_out: PhysDim::default(),
        objective: PhysDim::default(),
        param: PhysDim::default(),
    }];
    assert!(
        !plan_scan_checkpoints(&m_normal, &bcfg, &units)
            .expect("sn")
            .plans
            .is_empty()
    );
    assert!(
        plan_scan_checkpoints(&m_crypto, &bcfg, &units)
            .expect("sc")
            .plans
            .is_empty()
    );
}
