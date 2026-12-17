//! Strict-IEEE Horizontal SLP & `FlatF64`/`FlatI64` Vector Load/Store tests and
//! Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls for `zed-opt::slp_vec`.
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 taskset -c 0 cargo test --profile bench-test -p zed-opt --test slp_vec_strict_ieee_pmu --all-features -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport,
    assert_bytes_ratio, black_box, check_scaling, check_scaling_allocating,
};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_opt::{SimdElemKind, SimdTargetSpec, SlpConfig, SlpOp, plan_strict_ieee_slp};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, IntrinsicId, ModuleBuilder,
    ParamSpec, PrimOp, Purity, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const RUNS: usize = 5;

fn sp() -> Span {
    Span::synthetic()
}

fn bounded_int(lo: i64, hi: i64) -> EdgeFact {
    let mut f = EdgeFact::typed(ZirType::Int);
    f.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )));
    f
}

fn build_flat_f64_pipeline(pairs: usize, crypto: bool) -> Result<ZirModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let f_f64 = EdgeFact::typed(ZirType::F64);
    let f_int = bounded_int(0, 10_000);
    let (fid, rid, params) = b.begin_function(
        interner.intern("slp_flat_f64"),
        &[
            ParamSpec::new(f_arr.clone()),
            ParamSpec::new(f_arr.clone()),
            ParamSpec::new(f_int.clone()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    if crypto {
        b.record_cryptosafe(fid);
    }
    let arr_in = params[0];
    let mut arr_out = params[1];
    let base = params[2];
    let (_, c_one) = b.emit_const(rid, ConstVal::Int(Int::from(1)), bounded_int(1, 1), sp())?;
    let (_, c_half) = b.emit_const(rid, ConstVal::F64(CanonF64::new(0.5)), f_f64.clone(), sp())?;
    for p in 0..pairs {
        let k0 = (p * 2) as i64;
        let (idx0, idx1) = if p == 0 {
            let (_, i0) =
                b.emit_const(rid, ConstVal::Int(Int::from(0)), bounded_int(0, 0), sp())?;
            let (_, i1) =
                b.emit_const(rid, ConstVal::Int(Int::from(1)), bounded_int(1, 1), sp())?;
            (i0, i1)
        } else if p % 2 == 1 {
            let (_, ck0) =
                b.emit_const(rid, ConstVal::Int(Int::from(k0)), bounded_int(k0, k0), sp())?;
            let (_, ck1) = b.emit_const(
                rid,
                ConstVal::Int(Int::from(k0 + 1)),
                bounded_int(k0 + 1, k0 + 1),
                sp(),
            )?;
            let (_, i0) = b.emit_prim(rid, PrimOp::Add, &[base, ck0], f_int.clone(), sp())?;
            let (_, i1) = b.emit_prim(rid, PrimOp::Add, &[ck1, base], f_int.clone(), sp())?;
            (i0, i1)
        } else {
            let (_, i0) = b.emit_prim(rid, PrimOp::Sub, &[base, c_one], f_int.clone(), sp())?;
            (i0, base)
        };
        let (_, x0) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr_in, idx0], f_f64.clone(), sp())?;
        let (_, x1) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr_in, idx1], f_f64.clone(), sp())?;
        let (_, m0) = b.emit_prim(rid, PrimOp::Mul, &[x0, c_half], f_f64.clone(), sp())?;
        let (_, m1) = b.emit_prim(rid, PrimOp::Mul, &[x1, c_half], f_f64.clone(), sp())?;
        let (_, a0) = b.emit_prim(rid, PrimOp::Add, &[m0, x0], f_f64.clone(), sp())?;
        let (_, a1) = b.emit_prim(rid, PrimOp::Add, &[m1, x1], f_f64.clone(), sp())?;
        let (_, s0) = b.emit_prim(
            rid,
            PrimOp::ArraySet,
            &[arr_out, idx0, a0],
            f_arr.clone(),
            sp(),
        )?;
        let (_, s1) = b.emit_prim(rid, PrimOp::ArraySet, &[s0, idx1, a1], f_arr.clone(), sp())?;
        arr_out = s1;
    }
    b.set_region_results(rid, &[arr_out])?;
    Ok(b.finish())
}

#[test]
fn slp_op_memory_metadata_and_flat_f64_i64_pack_discovery() -> TestRes {
    assert_eq!(SlpOp::VecLoad.arity(), 2);
    assert_eq!(SlpOp::VecStore.arity(), 3);
    assert!(SlpOp::VecLoad.is_memory() && SlpOp::VecStore.is_memory());
    assert!(!SlpOp::Add.is_memory());
    assert!(!SlpOp::VecLoad.is_var_latency() && !SlpOp::VecStore.is_var_latency());
    assert!(!SlpOp::VecLoad.needs_i64_overflow_proof());
    assert!(!SlpOp::VecStore.needs_i64_overflow_proof());
    assert_eq!(SlpOp::VecLoad.scalar_unit_cost(), 5);
    assert_eq!(SlpOp::VecStore.scalar_unit_cost(), 6);
    assert_ne!(SlpOp::VecLoad.tag(), SlpOp::VecStore.tag());

    let m = build_flat_f64_pipeline(4, false)?;
    let cfg = SlpConfig::for_target(SimdTargetSpec::avx2());
    let plan = plan_strict_ieee_slp(&m, &cfg)?;
    let loads = plan.packs.iter().filter(|p| p.op == SlpOp::VecLoad).count();
    let stores = plan
        .packs
        .iter()
        .filter(|p| p.op == SlpOp::VecStore)
        .count();
    let muls = plan.packs.iter().filter(|p| p.op == SlpOp::Mul).count();
    let adds = plan.packs.iter().filter(|p| p.op == SlpOp::Add).count();
    assert!(loads >= 4, "expected >= 4 VecLoad packs, got {loads}");
    assert!(stores >= 4, "expected >= 4 VecStore packs, got {stores}");
    assert!(
        muls >= 2 && adds >= 2,
        "expected Mul+Add packs (no FMA), got muls={muls} adds={adds}"
    );
    for p in &plan.packs {
        if p.op == SlpOp::VecLoad {
            assert_eq!(p.cost.insert_cost, 0);
            assert_eq!(p.elem, SimdElemKind::F64);
        }
        if p.op == SlpOp::VecStore {
            assert_eq!(p.cost.extract_cost, 0);
            assert_eq!(p.elem, SimdElemKind::F64);
        }
    }

    // @cryptosafe must strictly skip all float & memory vector packs
    let m_crypto = build_flat_f64_pipeline(2, true)?;
    let plan_c = plan_strict_ieee_slp(&m_crypto, &cfg)?;
    assert!(plan_c.has_cryptosafe);
    assert!(plan_c.packs.is_empty());
    assert!(plan_c.rejected_cryptosafe > 0);
    Ok(())
}

#[test]
fn slp_flat_i64_and_edge_cases_cover_all_mem_guards() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let f_bool_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bool)));
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let f_int = bounded_int(-1000, 1000);
    let (fid, rid, params) = b.begin_function(
        interner.intern("slp_flat_i64_edges"),
        &[
            ParamSpec::new(f_arr.clone()),
            ParamSpec::new(f_arr.clone()),
            ParamSpec::new(f_bool_arr),
            ParamSpec::new(f_int.clone()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (arr_in, arr_out, bool_arr, sec_idx) = (params[0], params[1], params[2], params[3]);

    // Consecutive I64 loads (0, 1) -> BitXor -> consecutive I64 stores (0, 1)
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), bounded_int(0, 0), sp())?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), bounded_int(1, 1), sp())?;
    let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), bounded_int(2, 2), sp())?;
    let (_, c_neg) = b.emit_const(rid, ConstVal::Int(Int::from(-1)), bounded_int(-1, -1), sp())?;
    let (_, c_mask) = b.emit_const(
        rid,
        ConstVal::Int(Int::from(0xff)),
        bounded_int(0, 255),
        sp(),
    )?;

    let (_, x0) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr_in, c0], f_int.clone(), sp())?;
    let (_, x1) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr_in, c1], f_int.clone(), sp())?;
    let (_, y0) = b.emit_prim(rid, PrimOp::BitXor, &[x0, c_mask], f_int.clone(), sp())?;
    let (_, y1) = b.emit_prim(rid, PrimOp::BitXor, &[x1, c_mask], f_int.clone(), sp())?;
    let (_, s0) = b.emit_prim(
        rid,
        PrimOp::ArraySet,
        &[arr_out, c0, y0],
        f_arr.clone(),
        sp(),
    )?;
    let (_, s1) = b.emit_prim(rid, PrimOp::ArraySet, &[s0, c1, y1], f_arr.clone(), sp())?;

    // Non-consecutive (0, 2), negative (-1), non-flat (Bool), impure, and shared intermediate arr
    let (_, _nc) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr_in, c2], f_int.clone(), sp())?;
    let (_, _neg) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr_in, c_neg], f_int.clone(), sp())?;
    let (_, _bg) = b.emit_prim(rid, PrimOp::ArrayGet, &[bool_arr, c0], f_bool, sp())?;
    let mut imp_f = f_int.clone();
    imp_f.purity = Purity::Impure;
    let (_, _imp) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr_in, c0], imp_f, sp())?;

    // Secret-tainted load + store
    let (_, sx0) = b.emit_prim(
        rid,
        PrimOp::ArrayGet,
        &[arr_in, sec_idx],
        f_int.clone(),
        sp(),
    )?;
    let (_, si1) = b.emit_prim(rid, PrimOp::Add, &[sec_idx, c1], f_int.clone(), sp())?;
    let (_, sx1) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr_in, si1], f_int.clone(), sp())?;
    let (_, ss0) = b.emit_prim(
        rid,
        PrimOp::ArraySet,
        &[s1, sec_idx, sx0],
        f_arr.clone(),
        sp(),
    )?;
    let (_, ss1) = b.emit_prim(rid, PrimOp::ArraySet, &[ss0, si1, sx1], f_arr.clone(), sp())?;

    // Shared intermediate array (ss2 used twice -> cannot fuse into VecStore)
    let (_, ss2) = b.emit_prim(rid, PrimOp::ArraySet, &[ss1, c0, x0], f_arr.clone(), sp())?;
    let (_, ss3) = b.emit_prim(rid, PrimOp::ArraySet, &[ss2, c1, x1], f_arr.clone(), sp())?;
    let (_, _len_use) = b.emit_prim(rid, PrimOp::ArrayLen, &[ss2], f_int, sp())?;

    // Intrinsic MathSqrt on F64 pair
    let f_f64 = EdgeFact::typed(ZirType::F64);
    let (sqrt_fid, sqrt_rid, sq_params) = b.begin_function(
        interner.intern("sqrt"),
        &[ParamSpec::new(f_f64.clone())],
        true,
        sp(),
    )?;
    let sq_arg = sq_params[0];
    b.set_region_results(sqrt_rid, &[sq_arg])?;
    b.record_intrinsic(sqrt_fid, IntrinsicId::MathSqrt);
    let (_, f0) = b.emit_const(rid, ConstVal::F64(CanonF64::new(4.0)), f_f64.clone(), sp())?;
    let (_, f1) = b.emit_const(rid, ConstVal::F64(CanonF64::new(9.0)), f_f64.clone(), sp())?;
    let (_, _sq0) = b.emit_apply(
        rid,
        ApplyTarget::Direct(sqrt_fid),
        &[f0],
        std::slice::from_ref(&f_f64),
        sp(),
    )?;
    let (_, _sq1) = b.emit_apply(rid, ApplyTarget::Direct(sqrt_fid), &[f1], &[f_f64], sp())?;

    b.set_region_results(rid, &[ss3])?;
    let m = b.finish();

    let mut cfg = SlpConfig::for_target(SimdTargetSpec::avx2());
    cfg.secret_values.insert(sec_idx);
    let plan = plan_strict_ieee_slp(&m, &cfg)?;
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpOp::VecLoad && p.elem == SimdElemKind::I64)
    );
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpOp::VecStore && p.elem == SimdElemKind::I64)
    );
    assert!(plan.packs.iter().any(|p| p.op == SlpOp::Sqrt));
    assert!(plan.rejected_cryptosafe >= 2);

    // Target without f64 support skips f64 memory packs
    let mut no_f64 = SimdTargetSpec::avx2();
    no_f64.supports_f64 = false;
    let m_f64 = build_flat_f64_pipeline(2, false)?;
    let plan_nf = plan_strict_ieee_slp(&m_f64, &SlpConfig::for_target(no_f64))?;
    assert!(plan_nf.packs.is_empty());
    Ok(())
}

fn log_and_check_linear(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    if !rep.work_ratio.is_finite() || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!(
            "{label}: work_ratio {:.2}x >= {HARD_LIMIT_RATIO:.2}x",
            rep.work_ratio
        )
        .into());
    }
    Ok(())
}

#[test]
fn slp_vec_flat_mem_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let cfg = SlpConfig::for_target(SimdTargetSpec::avx2());
    let rep = check_scaling_allocating(
        "slp_vec_flat_f64_pipeline_1x_8x",
        16,
        RUNS,
        |n| build_flat_f64_pipeline(n, false).unwrap_or_else(|_| ZirModule::default()),
        |m| {
            let p = plan_strict_ieee_slp(black_box(m), black_box(&cfg));
            black_box(p.map(|x| x.packs.len()).unwrap_or(0))
        },
    )?;
    log_and_check_linear("slp_vec_flat_f64_pipeline_1x_8x", &rep)?;

    // Fail-closed negative control 1: O(N^2) workload must fail WorkLimitExceeded (>= 10.5x)
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        RUNS,
        |n| n as u64,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i).wrapping_mul(j));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "negative control O(N^2) must fail WorkLimitExceeded, got {neg_quad:?}"
    );

    // Fail-closed negative control 2: unexpected allocation under ExpectZero must fail
    let alloc_rep = check_scaling(
        "neg_ctrl_alloc",
        64,
        3,
        |n| n,
        |&n| black_box(vec![1u64; n].len()),
    )?;
    let neg_alloc = assert_bytes_ratio(&alloc_rep, BytesExpectation::ExpectZero);
    assert!(
        matches!(neg_alloc, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {neg_alloc:?}"
    );
    Ok(())
}

#[test]
fn slp_mem_and_secret_edge_coverage() -> TestRes {
    let ops = [
        SlpOp::Add,
        SlpOp::Sub,
        SlpOp::Mul,
        SlpOp::Div,
        SlpOp::Sqrt,
        SlpOp::Neg,
        SlpOp::Abs,
        SlpOp::BitAnd,
        SlpOp::BitOr,
        SlpOp::BitXor,
        SlpOp::VecLoad,
        SlpOp::VecStore,
    ];
    for op in ops {
        assert_eq!(
            op.is_memory(),
            matches!(op, SlpOp::VecLoad | SlpOp::VecStore)
        );
    }

    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let arr_s = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Str)));
    let i_f = bounded_int(0, 100);
    let f_f64 = EdgeFact::typed(ZirType::F64);
    let s_f = EdgeFact::typed(ZirType::Str);

    // 1. Index classification variants: k + i (const on LHS), i - 1 (Sub), i * 2 (Mul), non-int const
    //    plus non-adjacent store, double-used intermediate array, boxed store, secret Gamma propagation.
    let sec_f = f_f64.clone();
    let (_fid, r, ps) = b.begin_function(
        interner.intern("mem_edges"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_s.clone()),
            ParamSpec::new(i_f.clone()),
            ParamSpec::new(sec_f.clone()),
            ParamSpec::new(s_f.clone()),
            ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ],
        true,
        sp,
    )?;
    let (af, as_, idx, sec, sval, cond, unb) = (ps[0], ps[1], ps[2], ps[3], ps[4], ps[5], ps[6]);
    let (_, c1) = b.emit_const(r, ConstVal::Int(Int::from(1)), i_f.clone(), sp)?;
    let (_, c0) = b.emit_const(r, ConstVal::Int(Int::from(0)), i_f.clone(), sp)?;
    let (_, c3) = b.emit_const(r, ConstVal::Int(Int::from(3)), i_f.clone(), sp)?;
    let (_, cf) = b.emit_const(
        r,
        ConstVal::F64(zed_num::CanonF64::new(1.0)),
        f_f64.clone(),
        sp,
    )?;
    let (_, c1_plus_i) = b.emit_prim(r, PrimOp::Add, &[c1, idx], i_f.clone(), sp)?;
    let (_, i_minus_1) = b.emit_prim(r, PrimOp::Sub, &[idx, c1], i_f.clone(), sp)?;
    let (_, i_mul_2) = b.emit_prim(r, PrimOp::Mul, &[idx, c3], i_f.clone(), sp)?;
    // Loads with Rel(idx) + 0, 1 + idx, idx - 1, idx * 3, and non-int const index
    let (_, g_m1) = b.emit_prim(r, PrimOp::ArrayGet, &[af, i_minus_1], f_f64.clone(), sp)?;
    let (_, g_0) = b.emit_prim(r, PrimOp::ArrayGet, &[af, idx], f_f64.clone(), sp)?;
    let (_, g_p1) = b.emit_prim(r, PrimOp::ArrayGet, &[af, c1_plus_i], f_f64.clone(), sp)?;
    let (_, _g_mul) = b.emit_prim(r, PrimOp::ArrayGet, &[af, i_mul_2], f_f64.clone(), sp)?;
    let (_, _g_bad) = b.emit_prim(r, PrimOp::ArrayGet, &[af, cf], f_f64.clone(), sp)?;
    let (_, _g_str) = b.emit_prim(r, PrimOp::ArrayGet, &[as_, c0], s_f.clone(), sp)?;

    // Secret propagation through nested Gamma
    let (tb, _) = b.create_region(zed_zir::RegionKind::GammaBranch, &[])?;
    let (_, t_add) = b.emit_prim(tb, PrimOp::Add, &[sec, g_0], f_f64.clone(), sp)?;
    b.set_region_results(tb, &[t_add])?;
    let (eb, _) = b.create_region(zed_zir::RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[g_p1])?;
    let (_, g_out) = b.emit_gamma(r, cond, &[], &[tb, eb], std::slice::from_ref(&f_f64), sp)?;
    let (_, sec_use0) = b.emit_prim(r, PrimOp::Add, &[g_out[0], g_m1], f_f64.clone(), sp)?;
    let (_, sec_use1) = b.emit_prim(r, PrimOp::Add, &[g_out[0], g_p1], f_f64.clone(), sp)?;

    // Non-adjacent stores + double-used intermediate store + boxed store
    let (_, st_s0) = b.emit_prim(r, PrimOp::ArraySet, &[as_, c0, sval], arr_s.clone(), sp)?;
    let (_, _st_s1) = b.emit_prim(r, PrimOp::ArraySet, &[st_s0, c1, sval], arr_s, sp)?;
    let (_, st_gap0) = b.emit_prim(r, PrimOp::ArraySet, &[af, c0, g_0], arr_f.clone(), sp)?;
    let (_, _st_gap1) =
        b.emit_prim(r, PrimOp::ArraySet, &[st_gap0, c3, g_p1], arr_f.clone(), sp)?;
    let (_, st_dup0) = b.emit_prim(r, PrimOp::ArraySet, &[af, c0, sec_use0], arr_f.clone(), sp)?;
    let (_, st_dup1) = b.emit_prim(r, PrimOp::ArraySet, &[st_dup0, c1, sec_use1], arr_f, sp)?;
    let (_, ub0) = b.emit_prim(r, PrimOp::Add, &[unb, c1], i_f.clone(), sp)?;
    let (_, ub1) = b.emit_prim(r, PrimOp::Add, &[unb, c3], i_f.clone(), sp)?;
    b.set_region_results(r, &[st_dup0, st_dup1, ub0, ub1])?;

    let module = b.finish();
    // Add ElseHandle with default_arm inside a cryptosafe function to cover push_child_regions
    let mut b2 = ModuleBuilder::new();
    let (cfid, cr, cps) = b2.begin_function(
        interner.intern("crypto_else"),
        &[ParamSpec::new(f_f64.clone())],
        false,
        sp,
    )?;
    let (ebody, _) = b2.create_region(zed_zir::RegionKind::ElseBody, &[])?;
    b2.set_region_results(ebody, &[cps[0]])?;
    let (edef, _) = b2.create_region(
        zed_zir::RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))],
    )?;
    b2.set_region_results(edef, &[cps[0]])?;
    let (_, eh) = b2.emit_else_handle(
        cr,
        ebody,
        &[],
        Some(edef),
        &[],
        std::slice::from_ref(&f_f64),
        sp,
    )?;
    b2.set_region_results(cr, &eh)?;
    let mut mod2 = b2.finish();
    mod2.cryptosafe_funcs.push(cfid);

    let mut cfg1 = SlpConfig::for_target(SimdTargetSpec::avx2());
    cfg1.secret_values.insert(sec);
    let plan1 = plan_strict_ieee_slp(&module, &cfg1)?;
    assert!(plan1.packs.iter().any(|p| p.op == SlpOp::VecLoad));
    let plan2 = plan_strict_ieee_slp(&mod2, &SlpConfig::for_target(SimdTargetSpec::avx2()))?;
    assert!(plan2.has_cryptosafe);
    Ok(())
}
