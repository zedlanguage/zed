//! Pre-`v0.0.1` Slice O2 audit, soundness, `>= 95.00%` coverage closure, and
//! Core-0 Hardware-PMU `1x -> 8x` scaling + negative-control suite.

#![forbid(unsafe_code)]

use std::cmp::Ordering::{Equal, Greater, Less};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating,
};
use zed_ds::Id;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::newton_fix::poly::{
    NewtonConfig, NewtonError, PolyExpr, PolySystem, PolyTerm, PolyVar,
};
use zed_opt::newton_fix::semiring::{
    BitsetSemiring as BS, BoolSemiring as Bool, IdempotentSemiring, MinMaxBottleneck as MM,
    SelectiveSuperiorSemiring, TropicalI64 as TI, TropicalU64 as TU, TropicalWeighted as TW,
};
use zed_opt::newton_fix::solver::{solve_kleene_naive, solve_newton, solve_selective_superior};
use zed_opt::online_reduce_fuse::{EpilogueOperands, epilogue_norm_fused, epilogue_norm_reference};
use zed_opt::quant_gemm_fuse::{QuantOperand, quant_gemv_fused, quant_gemv_reference};
use zed_opt::{ConvergeConfig, converge_module};
use zed_span::Span;
use zed_zir::ml_kernel::{KernelShape, QuantFormat, QuantKernelPlan, ReductionOrder};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, NodeId, ParamSpec, PrimOp,
    RegionKind, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn q8_plan() -> QuantKernelPlan {
    QuantKernelPlan {
        theta: NodeId(0),
        update: NodeId(1),
        format: QuantFormat::Q80,
        codec: QuantFormat::Q80.canonical_codec(),
        shape: KernelShape::Gemv,
        block: QuantFormat::Q80.canonical_block(),
        super_block: 0,
        lanes: 4,
        order: ReductionOrder::SequentialLeftToRight,
        row_parallel: false,
    }
}

#[inline(always)]
fn ok<T, E: std::fmt::Debug>(r: Result<T, E>) -> T {
    match r {
        Ok(v) => v,
        Err(e) => unreachable!("unexpected error: {e:?}"),
    }
}
fn ifact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn afact() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn p(f: EdgeFact) -> ParamSpec {
    ParamSpec::new(f)
}

/// Verifies semiring axioms, `leq`, and `PolyVar`/`NewtonConfig`/`PolySystem` edges.
#[test]
fn slice_o2_newton_fix_semiring_laws_and_poly_validation() {
    // 1. BoolSemiring & TropicalU64
    let (bt, bf) = (Bool::one(), Bool::zero());
    assert!(bf.leq(&bt) && bt.leq(&bt) && !bt.leq(&bf));
    assert_eq!((bf.star(), bt.star()), (bt, bt));
    assert_eq!(
        [bt.cmp_better(&bf), bf.cmp_better(&bt), bt.cmp_better(&bt)],
        [Less, Greater, Equal]
    );
    let (tz, to, t5) = (TU::zero(), TU::one(), TU::Finite(5));
    assert_eq!((t5.add(&tz), tz.add(&t5), t5.star()), (t5, t5, to));
    assert!(tz.leq(&t5) && t5.leq(&to));
    assert_eq!((tz.cmp_better(&t5), tz.cmp_better(&tz)), (Greater, Equal));
    assert_eq!(t5.cmp_better(&tz), Less);
    // 2. TropicalI64 (add/mul/star/overflow/NegInf/i128 edges)
    let (iz, io) = (TI::zero(), TI::one());
    let (ineg, ipos, imax) = (TI::Finite(-3), TI::Finite(4), TI::Finite(i64::MAX));
    assert_eq!(io, TI::Finite(0));
    assert_eq!(
        (iz.add(&ipos), ipos.add(&iz), ipos.add(&ineg)),
        (ipos, ipos, ineg)
    );
    assert_eq!(
        (TI::NegInf.add(&ipos), ipos.add(&TI::NegInf)),
        (TI::NegInf, TI::NegInf)
    );
    assert_eq!(
        (TI::Overflow.add(&ipos), ipos.add(&TI::Overflow)),
        (TI::Overflow, TI::Overflow)
    );
    assert_eq!((iz.mul(&ipos), TI::Overflow.mul(&ipos)), (iz, TI::Overflow));
    assert_eq!(
        (ipos.mul(&TI::Overflow), TI::NegInf.mul(&ipos)),
        (TI::Overflow, TI::NegInf)
    );
    assert_eq!(
        (ipos.mul(&ineg), imax.mul(&ipos)),
        (TI::Finite(1), TI::Overflow)
    );
    assert_eq!(
        (TI::Overflow.star(), TI::NegInf.star(), ineg.star()),
        (TI::Overflow, TI::NegInf, TI::NegInf)
    );
    assert_eq!((ipos.star(), iz.star()), (io, io));
    assert_eq!(
        [
            TI::NegInf.tropical_signed_i128(),
            ipos.tropical_signed_i128(),
            iz.tropical_signed_i128()
        ],
        [Some(None), Some(Some(4)), None]
    );
    assert_eq!(
        [
            TI::from_tropical_signed_i128(None),
            TI::from_tropical_signed_i128(Some(i128::MAX))
        ],
        [Some(TI::NegInf), Some(TI::Overflow)]
    );
    assert!(iz.leq(&ipos));
    // 3. MinMaxBottleneck
    let (mz, mo, m10, m20) = (MM::zero(), MM::one(), MM(10), MM(20));
    assert_eq!((m10.add(&m20), m10.mul(&m20), m10.star()), (m20, m10, mo));
    assert!(mz.leq(&m10) && m10.leq(&m20) && m20.cmp_better(&m10) == Less);
    let mut sys_mm = PolySystem::<MM>::with_vars(2);
    ok(sys_mm.push_term(PolyVar(0), PolyTerm::constant(MM(50))));
    ok(sys_mm.push_term(PolyVar(1), PolyTerm::new(MM(30), vec![PolyVar(0)])));
    let (n_mm, _) = ok(solve_newton(&sys_mm, NewtonConfig::default()));
    let d_mm = ok(solve_selective_superior(&sys_mm));
    assert_eq!(n_mm, d_mm);
    assert_eq!(n_mm[1], MM(30));
    // 4. TropicalWeighted
    let (wz, wo) = (TW::zero(), TW::one());
    let (wa, wb, wmax) = (TW::Finite(3, 10), TW::Finite(3, 5), TW::Finite(u64::MAX, 1));
    assert_eq!(
        (wz.add(&wa), wa.add(&wz), wa.add(&wb), wb.add(&wa)),
        (wa, wa, wb, wb)
    );
    assert_eq!(
        (wa.mul(&wb), wmax.mul(&wa), wz.mul(&wa), wa.star()),
        (TW::Finite(6, 15), wz, wz, wo)
    );
    assert_eq!((wb.cmp_better(&wa), wa.cmp_better(&wz)), (Less, Less));
    assert_eq!((wz.cmp_better(&wa), wz.cmp_better(&wz)), (Greater, Equal));
    let mut sys_tw = PolySystem::<TW>::new();
    let v0 = sys_tw.add_equation(PolyExpr::new().with_term(PolyTerm::constant(wb)));
    let v1 = sys_tw.add_equation(PolyExpr::new().with_term(PolyTerm::new(wa, vec![v0])));
    let (n_tw, _) = ok(solve_newton(&sys_tw, NewtonConfig::default()));
    let d_tw = ok(solve_selective_superior(&sys_tw));
    assert_eq!(n_tw, d_tw);
    assert_eq!(n_tw[v1.0 as usize], TW::Finite(6, 15));
    // 5. BitsetSemiring
    let (bz, bo, ba, bb) = (BS::zero(), BS::one(), BS(0b1010), BS(0b1100));
    assert_eq!(
        (ba.add(&bb), ba.mul(&bb), ba.star()),
        (BS(0b1110), BS(0b1000), bo)
    );
    assert!(bz.leq(&ba));
    let mut sys_bs = PolySystem::<BS>::with_vars(2);
    ok(sys_bs.push_term(PolyVar(0), PolyTerm::constant(ba)));
    ok(sys_bs.push_term(PolyVar(1), PolyTerm::new(bb, vec![PolyVar(0)])));
    let (n_bs, _) = ok(solve_newton(&sys_bs, NewtonConfig::default()));
    let (k_bs, _) = ok(solve_kleene_naive(&sys_bs, 64));
    assert_eq!(n_bs, k_bs);
    assert_eq!(n_bs[1], BS(0b1000));
    // 6. PolyVar Id/Display, NewtonConfig::validate, PolySystem::validate InvalidVar
    let pv = PolyVar::from_u32(7);
    assert_eq!((pv.to_u32(), format!("{pv}")), (7, "x7".to_owned()));
    let bad_cfg = NewtonConfig {
        max_rounds: 1,
        max_scc_dim: 0,
    };
    assert_eq!(
        bad_cfg.validate(),
        Err(NewtonError::InvalidConfig {
            field: "max_scc_dim"
        })
    );
    let mut bad_sys = PolySystem::<Bool>::with_vars(1);
    ok(bad_sys.push_term(PolyVar(0), PolyTerm::new(bt, vec![PolyVar(9)])));
    assert_eq!(
        bad_sys.validate(),
        Err(NewtonError::InvalidVar {
            var: PolyVar(9),
            num_vars: 1
        })
    );
    assert_eq!(bad_sys.eval_at(&[bt])[0], bf);
}

fn add_guarded_step(b: &mut ModuleBuilder, interner: &mut Interner) -> FuncId {
    let sp = Span::synthetic();
    let (int_f, arr_f) = (ifact(), afact());
    let (oob, up) = (interner.intern("outOfBounds"), interner.intern("step_up"));
    let (fid, body, ps) = ok(b.begin_function(up, &[p(arr_f.clone()), p(int_f.clone())], true, sp));
    let (eb, ebp) =
        ok(b.create_region(RegionKind::ElseBody, &[p(arr_f.clone()), p(int_f.clone())]));
    let get = ok(b.emit_prim(eb, PrimOp::ArrayGet, &[ebp[0], ebp[1]], int_f.clone(), sp)).1;
    ok(b.set_region_results(eb, &[get]));
    let (eh, ehp) = ok(b.create_region(
        RegionKind::ElseHandler,
        &[
            p(EdgeFact::typed(ZirType::Atom(Some(oob)))),
            p(arr_f),
            p(int_f.clone()),
        ],
    ));
    ok(b.set_region_results(eh, &[ehp[2]]));
    let arm = ElseArm {
        atom: oob,
        handler: eh,
    };
    let out = ok(b.emit_else_handle(body, eb, &[arm], None, &[ps[0], ps[1]], &[int_f], sp)).1[0];
    ok(b.set_region_results(body, &[out]));
    fid
}

fn build_scalar_not_eq_loop(interner: &mut Interner, cryptosafe: bool) -> ZirModule {
    let sp = Span::synthetic();
    let (int_f, bool_f, arr_f) = (ifact(), EdgeFact::typed(ZirType::Bool), afact());
    let mut b = ModuleBuilder::new();
    let step_fid = add_guarded_step(&mut b, interner);
    let walk = interner.intern("walk_scalar_not_eq");
    let (wfid, body, ps) = ok(b.begin_function(walk, &[p(arr_f), p(int_f.clone())], true, sp));
    let (tbody, tps) = ok(b.create_region(RegionKind::ThetaBody, &[p(int_f.clone())]));
    let next = ok(b.emit_apply(
        tbody,
        ApplyTarget::Direct(step_fid),
        &[ps[0], tps[0]],
        std::slice::from_ref(&int_f),
        sp,
    ))
    .1[0];
    let eq = ok(b.emit_prim(tbody, PrimOp::Eq, &[tps[0], next], bool_f.clone(), sp)).1;
    let cont = ok(b.emit_prim(tbody, PrimOp::Not, &[eq], bool_f, sp)).1;
    ok(b.set_region_results(tbody, &[cont, next]));
    let out = ok(b.emit_theta(body, tbody, &[ps[1]], &[int_f], sp)).1[0];
    ok(b.set_region_results(body, &[out]));
    b.set_entry(wfid);
    let mut module = b.finish();
    if cryptosafe {
        module.cryptosafe_funcs.push(wfid);
    }
    module
}

fn build_analyze_loop_rejections(interner: &mut Interner) -> ZirModule {
    let sp = Span::synthetic();
    let (int_f, bool_f, arr_f) = (ifact(), EdgeFact::typed(ZirType::Bool), afact());
    let mut b = ModuleBuilder::new();
    let step_fid = add_guarded_step(&mut b, interner);

    // A: Gamma with non-Theta brs[1] (L189) wrapped in RecordGet over non-atom RecordMake (L447/449).
    let f_a = interner.intern("reject_non_theta_and_record_key");
    let (_, body_a, ps_a) =
        ok(b.begin_function(f_a, &[p(arr_f.clone()), p(int_f.clone())], true, sp));
    let n = ok(b.emit_prim(body_a, PrimOp::ArrayLen, &[ps_a[0]], int_f.clone(), sp)).1;
    let c0 = ok(b.emit_const(body_a, ConstVal::Int(Int::from(0)), int_f.clone(), sp)).1;
    let cond = ok(b.emit_prim(body_a, PrimOp::Lt, &[c0, n], bool_f.clone(), sp)).1;
    let (b0, _) = ok(b.create_region(RegionKind::GammaBranch, &[]));
    ok(b.set_region_results(b0, &[ps_a[1]]));
    let (b1, _) = ok(b.create_region(RegionKind::GammaBranch, &[]));
    let add1 = ok(b.emit_prim(b1, PrimOp::Add, &[ps_a[1], c0], int_f.clone(), sp)).1;
    ok(b.set_region_results(b1, &[add1]));
    let g_out = ok(b.emit_gamma(
        body_a,
        cond,
        &[],
        &[b0, b1],
        std::slice::from_ref(&int_f),
        sp,
    ))
    .1[0];
    let rec_sym = interner.intern("fld");
    let unk = EdgeFact::typed(ZirType::Unknown);
    let rec = ok(b.emit_prim(body_a, PrimOp::RecordMake, &[c0, g_out, n, g_out], unk, sp)).1;
    let rg = ok(b.emit_prim(
        body_a,
        PrimOp::RecordGet(rec_sym),
        &[rec],
        int_f.clone(),
        sp,
    ))
    .1;
    ok(b.set_region_results(body_a, &[rg]));

    // B: Array-slot theta whose next_v is neither ArraySet nor ArrayMake (L260).
    let f_b = interner.intern("reject_array_slot_non_set");
    let (_, body_b, ps_b) =
        ok(b.begin_function(f_b, &[p(arr_f.clone()), p(int_f.clone())], true, sp));
    let c0b = ok(b.emit_const(body_b, ConstVal::Int(Int::from(0)), int_f.clone(), sp)).1;
    let init = ok(b.emit_prim(body_b, PrimOp::ArrayMake, &[ps_b[1]], arr_f.clone(), sp)).1;
    let (tb, tps) = ok(b.create_region(RegionKind::ThetaBody, &[p(arr_f.clone())]));
    let cur = ok(b.emit_prim(tb, PrimOp::ArrayGet, &[tps[0], c0b], int_f.clone(), sp)).1;
    let nxt = ok(b.emit_apply(
        tb,
        ApplyTarget::Direct(step_fid),
        &[ps_b[0], cur],
        std::slice::from_ref(&int_f),
        sp,
    ))
    .1[0];
    let ne = ok(b.emit_prim(tb, PrimOp::Ne, &[cur, nxt], bool_f, sp)).1;
    let push = ok(b.emit_prim(tb, PrimOp::ArrayPush, &[tps[0], nxt], arr_f.clone(), sp)).1;
    ok(b.set_region_results(tb, &[ne, push]));
    let th = ok(b.emit_theta(body_b, tb, &[init], &[arr_f], sp)).1[0];
    let res = ok(b.emit_prim(body_b, PrimOp::ArrayGet, &[th, c0b], int_f, sp)).1;
    ok(b.set_region_results(body_b, &[res]));
    b.finish()
}

/// Covers `converge/analyze_loop.rs` edges and `@cryptosafe` isolation.
#[test]
fn slice_o2_converge_scalar_not_eq_cryptosafe_and_rejections() {
    let mut interner = Interner::new();
    let cfg = ConvergeConfig::release();
    let m_ok = build_scalar_not_eq_loop(&mut interner, false);
    assert_eq!(
        ok(converge_module(&m_ok, &interner, &cfg))
            .stats
            .converged_funcs,
        1
    );

    let m_crypto = build_scalar_not_eq_loop(&mut interner, true);
    assert_eq!(
        ok(converge_module(&m_crypto, &interner, &cfg))
            .stats
            .converged_funcs,
        0
    );

    let m_rej = build_analyze_loop_rejections(&mut interner);
    assert_eq!(
        ok(converge_module(&m_rej, &interner, &cfg))
            .stats
            .converged_funcs,
        0
    );
}

/// Core-0 PMU `1x -> 8x` scaling + negative controls for Slice O2.
#[test]
fn slice_o2_pmu_scaling_and_negative_controls() {
    // 1. newton_fix: O(n) DAG chain scales linearly 1x -> 8x (<= 9.0x).
    let rep_newton = ok(check_scaling_allocating(
        "slice_o2_newton_fix_dag_linear",
        256,
        3,
        |n| {
            let mut sys = PolySystem::<TU>::with_vars(n);
            ok(sys.push_term(PolyVar(0), PolyTerm::constant(TU::Finite(1))));
            for i in 1..n {
                ok(sys.push_term(
                    PolyVar(i as u32),
                    PolyTerm::new(TU::Finite(1), vec![PolyVar((i - 1) as u32)]),
                ));
            }
            sys
        },
        |sys| {
            let (vals, rep) = ok(solve_newton(sys, NewtonConfig::default()));
            assert!(rep.converged);
            black_box(vals)
        },
    ));
    assert!(rep_newton.work_ratio <= PREFERRED_RATIO);
    ok(rep_newton.assert_work(WorkExpectation::Linear { min_ratio: 5.0 }));
    ok(rep_newton.assert_bytes(BytesExpectation::MustAllocate));

    // 2. quant_gemm_fuse: fused Q80 GEMV matches reference bit-for-bit and scales linearly.
    let rep_quant = ok(check_scaling_allocating(
        "slice_o2_quant_gemv_q80_linear",
        64,
        3,
        |rows| {
            let cols = 64usize;
            let plan = q8_plan();
            let cpw = (plan.codec.codes_per_word as usize).max(1);
            let blk = (plan.block as usize).max(1);
            let words = vec![0x0303_0303_0303_0303i64; (rows * cols).div_ceil(cpw)];
            let scales = vec![0.25f64; (rows * cols).div_ceil(blk)];
            (plan, words, scales, vec![0.5f64; cols], rows, cols)
        },
        |(plan, words, scales, x, rows, cols)| {
            let op = QuantOperand {
                words,
                scales,
                super_scales: &[],
                lut: &[],
                rows: *rows,
                cols: *cols,
            };
            black_box(quant_gemv_fused(plan, &op, x, 1))
        },
    ));
    assert!(rep_quant.work_ratio <= PREFERRED_RATIO);
    ok(rep_quant.assert_work(WorkExpectation::Linear { min_ratio: 5.0 }));
    let (sw, ss, sx) = ([0x0505_0505_0505_0505i64; 64], [0.125f64; 16], [1.5f64; 64]);
    let sop = QuantOperand {
        words: &sw,
        scales: &ss,
        super_scales: &[],
        lut: &[],
        rows: 4,
        cols: 64,
    };
    let sp_plan = q8_plan();
    assert_eq!(
        quant_gemv_fused(&sp_plan, &sop, &sx, 1),
        quant_gemv_reference(&sp_plan, &sop, &sx)
    );

    // 3. online_reduce_fuse: epilogue_norm_fused matches reference and scales linearly.
    let rep_ep = ok(check_scaling_allocating(
        "slice_o2_online_reduce_epilogue_linear",
        64,
        3,
        |rows| {
            let cols = 16usize;
            let w: Vec<f64> = (0..rows * cols)
                .map(|i| ((i % 13) as f64) * 0.125 - 0.5)
                .collect();
            (w, vec![0.1f64; rows], vec![0.5f64; cols], rows, cols)
        },
        |(w, b, x, rows, cols)| {
            let op = EpilogueOperands {
                w,
                b,
                x,
                rows: *rows,
                cols: *cols,
                eps: 1e-5,
            };
            black_box(epilogue_norm_fused(&op, &|v| v.max(0.0)))
        },
    ));
    assert!(rep_ep.work_ratio <= PREFERRED_RATIO);
    ok(rep_ep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 }));
    let (ew, eb, ex) = (
        vec![0.5f64; 16],
        vec![0.25f64; 4],
        vec![1.0, -2.0, 3.0, 0.5],
    );
    let ep_op = EpilogueOperands {
        w: &ew,
        b: &eb,
        x: &ex,
        rows: 4,
        cols: 4,
        eps: 1e-5,
    };
    let (f_out, r_out) = (
        epilogue_norm_fused(&ep_op, &|v| v.max(0.0)),
        epilogue_norm_reference(&ep_op, &|v| v.max(0.0)),
    );
    for (a, b) in f_out.iter().zip(r_out.iter()) {
        assert!((a - b).abs() < 1e-12);
    }

    // 4. Negative controls: O(n^2) rejected fail-closed; ExpectZero rejects allocating workload.
    let quad = check_scaling(
        "slice_o2_neg_quadratic",
        128,
        2,
        |n| (0..n).map(|i| i as u64).collect::<Vec<u64>>(),
        |xs| {
            black_box(xs.iter().fold(0u64, |acc, &a| {
                xs.iter().fold(acc, |acc, &b| acc.wrapping_add(a ^ b))
            }))
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    assert!(matches!(
        rep_newton.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
}
