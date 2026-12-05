//! Hardware-PMU `1x -> 8x` scaling verification suite for `R6-02b/fwd-jvp`
//! (`zed-zir::ad_jvp` and `zed-check::ad`), executed under
//! `ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`.
//!
//! Enforces:
//! - Linear `O(V + E)` work & heap-bytes scaling (`<= 9.0x` preferred, `< 10.5x` hard cap)
//!   on wide/deep arithmetic+aggregate DAGs, `Gamma`/`Theta` control-flow chains, and
//!   `check_jvp_call` typing batches (`BytesExpectation::MustAllocate`).
//! - Steady-state `O(1)` zero-allocation (`0 -> 0 B`, `<= 1.5x`) `JvpResult::tangent_type_of`
//!   queries (`BytesExpectation::ExpectZero`).
//! - Explicit negative controls proving both `BenchError::WorkLimitExceeded` and
//!   `BenchError::UnexpectedAllocation` trigger deterministically.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
    check_scaling_fresh,
};
use zed_check::{ExternalEffects, JvpCheckRequest, check_jvp_call};
use zed_intern::{Interner, SymId};
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_types::{TypeArena, TypeId};
use zed_zir::{
    ConstVal, EdgeFact, JvpConfig, JvpResult, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ValueId, ZirError, ZirModule, ZirType, jvp_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn try_build_arith_dag_module(
    n: usize,
    fn_sym: SymId,
    fx: SymId,
    fy: SymId,
) -> Result<ZirModule, ZirError> {
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, body, params) = mb.begin_function(
        fn_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let mut cur_x = params[0];
    let mut cur_y = params[1];
    let (_, kx) = mb.emit_const(
        body,
        ConstVal::Atom(fx),
        EdgeFact::typed(ZirType::Atom(Some(fx))),
        sp,
    )?;
    let (_, ky) = mb.emit_const(
        body,
        ConstVal::Atom(fy),
        EdgeFact::typed(ZirType::Atom(Some(fy))),
        sp,
    )?;
    let rec_ty = ZirType::Record(vec![(fx, ZirType::F64), (fy, ZirType::F64)]);
    let tup_ty = ZirType::Tuple(vec![ZirType::F64, ZirType::F64]);

    for i in 0..n {
        let (_, prod) = mb.emit_prim(
            body,
            PrimOp::Mul,
            &[cur_x, cur_y],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?;
        let (_, sum) = mb.emit_prim(
            body,
            PrimOp::Add,
            &[prod, cur_x],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?;
        if i % 8 == 0 {
            let (_, tup) = mb.emit_prim(
                body,
                PrimOp::TupleMake,
                &[sum, cur_y],
                EdgeFact::typed(tup_ty.clone()),
                sp,
            )?;
            let (_, t0) = mb.emit_prim(
                body,
                PrimOp::TupleGet(0),
                &[tup],
                EdgeFact::typed(ZirType::F64),
                sp,
            )?;
            let (_, rec) = mb.emit_prim(
                body,
                PrimOp::RecordMake,
                &[kx, t0, ky, cur_y],
                EdgeFact::typed(rec_ty.clone()),
                sp,
            )?;
            let (_, rx) = mb.emit_prim(
                body,
                PrimOp::RecordGet(fx),
                &[rec],
                EdgeFact::typed(ZirType::F64),
                sp,
            )?;
            cur_x = rx;
        } else {
            cur_x = sum;
        }
        cur_y = prod;
    }
    mb.set_region_results(body, &[cur_x])?;
    mb.set_entry(fid);
    Ok(mb.finish())
}

fn try_build_ctrl_chain_module(n: usize, fn_sym: SymId) -> Result<ZirModule, ZirError> {
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, body, params) = mb.begin_function(
        fn_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Bool),
        ],
        true,
        sp,
    )?;
    let mut cur = params[0];
    let cond = params[1];

    for i in 0..n {
        if i % 2 == 0 {
            let specs = [ParamSpec::typed(None, ZirType::F64)];
            let (b0, p0) = mb.create_region(RegionKind::GammaBranch, &specs)?;
            let (_, v0) = mb.emit_prim(
                b0,
                PrimOp::Mul,
                &[p0[0], p0[0]],
                EdgeFact::typed(ZirType::F64),
                sp,
            )?;
            mb.set_region_results(b0, &[v0])?;

            let (b1, p1) = mb.create_region(RegionKind::GammaBranch, &specs)?;
            let (_, v1) = mb.emit_prim(
                b1,
                PrimOp::Add,
                &[p1[0], p1[0]],
                EdgeFact::typed(ZirType::F64),
                sp,
            )?;
            mb.set_region_results(b1, &[v1])?;

            let (_, outs) = mb.emit_gamma(
                body,
                cond,
                &[cur],
                &[b0, b1],
                &[EdgeFact::typed(ZirType::F64)],
                sp,
            )?;
            cur = outs[0];
        } else {
            let (tb, tp) = mb.create_region(
                RegionKind::ThetaBody,
                &[
                    ParamSpec::typed(None, ZirType::F64),
                    ParamSpec::typed(None, ZirType::Int),
                ],
            )?;
            let (_, k1) = mb.emit_const(
                tb,
                ConstVal::Int(Int::one()),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?;
            let (_, k0) = mb.emit_const(
                tb,
                ConstVal::Int(Int::zero()),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?;
            let (_, half) = mb.emit_const(
                tb,
                ConstVal::F64(CanonF64::new(0.5)),
                EdgeFact::typed(ZirType::F64),
                sp,
            )?;
            let (_, nx) = mb.emit_prim(
                tb,
                PrimOp::Mul,
                &[tp[0], half],
                EdgeFact::typed(ZirType::F64),
                sp,
            )?;
            let (_, ni) = mb.emit_prim(
                tb,
                PrimOp::Sub,
                &[tp[1], k1],
                EdgeFact::typed(ZirType::Int),
                sp,
            )?;
            let (_, go) = mb.emit_prim(
                tb,
                PrimOp::Gt,
                &[ni, k0],
                EdgeFact::typed(ZirType::Bool),
                sp,
            )?;
            mb.set_region_results(tb, &[go, nx, ni])?;
            let (_, init_i) = mb.emit_const(
                body,
                ConstVal::Int(Int::from(2)),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?;
            let (_, outs) = mb.emit_theta(
                body,
                tb,
                &[cur, init_i],
                &[EdgeFact::typed(ZirType::F64), EdgeFact::typed(ZirType::Int)],
                sp,
            )?;
            cur = outs[0];
        }
    }
    mb.set_region_results(body, &[cur])?;
    mb.set_entry(fid);
    Ok(mb.finish())
}

#[test]
fn scale_jvp_module_wide_deep_arithmetic_dag() -> TestRes {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let fn_sym = interner.intern("dag");
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let cfg = JvpConfig::strict_ieee(nd);

    // Pre-verify build succeeds outside measurement.
    assert!(try_build_arith_dag_module(16, fn_sym, fx, fy).is_ok());

    let rep = check_scaling_allocating(
        "r6_jvp_arith_dag",
        128,
        5,
        |size| try_build_arith_dag_module(size, fn_sym, fx, fy).unwrap_or_default(),
        |module| black_box(jvp_module(module, &cfg)),
    )?;
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "expected <= {PREFERRED_RATIO}x work ratio, got {:.3}x",
        rep.work_ratio
    );
    eprintln!(
        "[PMU] {}: metric={:?} work={:.3}x ({} -> {}) bytes={:?} ({} -> {} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    Ok(())
}

#[test]
fn scale_jvp_module_gamma_theta_control_flow_chain() -> TestRes {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let fn_sym = interner.intern("ctrl_chain");
    let cfg = JvpConfig::strict_ieee(nd);

    assert!(try_build_ctrl_chain_module(8, fn_sym).is_ok());

    let rep = check_scaling_allocating(
        "r6_jvp_ctrl_chain",
        64,
        5,
        |size| try_build_ctrl_chain_module(size, fn_sym).unwrap_or_default(),
        |module| black_box(jvp_module(module, &cfg)),
    )?;
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "expected <= {PREFERRED_RATIO}x work ratio, got {:.3}x",
        rep.work_ratio
    );
    eprintln!(
        "[PMU] {}: metric={:?} work={:.3}x ({} -> {}) bytes={:?} ({} -> {} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    Ok(())
}

struct CheckBatchInput {
    interner: Interner,
    nd: SymId,
    fn_tys: Vec<TypeId>,
    p_args: Vec<[TypeId; 2]>,
    t_args: Vec<[TypeId; 2]>,
    arena: TypeArena,
}

#[test]
fn scale_check_jvp_call_batch() -> TestRes {
    let rep = check_scaling_fresh(
        "r6_check_jvp_call_batch",
        128,
        5,
        |size| {
            let mut interner = Interner::new();
            let nd = interner.intern("notDifferentiable");
            let fy = interner.intern("y");
            let mut arena = TypeArena::new();
            let mut fn_tys = Vec::with_capacity(size);
            let mut p_args = Vec::with_capacity(size);
            let mut t_args = Vec::with_capacity(size);
            for i in 0..size {
                let fx = interner.intern(&format!("f{i}"));
                let rec_ty = arena.record([(fx, arena.f64_ty), (fy, arena.int_ty)]);
                let rec_tan = arena.record([(fx, arena.f64_ty), (fy, arena.unit)]);
                fn_tys.push(arena.func([rec_ty, arena.rat_ty], arena.f64_ty));
                p_args.push([rec_ty, arena.rat_ty]);
                t_args.push([rec_tan, arena.rat_ty]);
            }
            CheckBatchInput {
                interner,
                nd,
                fn_tys,
                p_args,
                t_args,
                arena,
            }
        },
        |mut input| {
            let mut count = 0usize;
            for i in 0..input.fn_tys.len() {
                let mut req = JvpCheckRequest::applied(
                    input.fn_tys[i],
                    ExternalEffects::PURE,
                    &input.p_args[i],
                    &input.t_args[i],
                    Span::synthetic(),
                );
                req.not_diff_atom = Some(input.nd);
                if let Ok(checked) = check_jvp_call(&mut input.arena, &req, &input.interner) {
                    count += checked.param_tangent_tys.len();
                }
            }
            black_box((count, input))
        },
    )?;
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "expected <= {PREFERRED_RATIO}x work ratio, got {:.3}x",
        rep.work_ratio
    );
    eprintln!(
        "[PMU] {}: metric={:?} work={:.3}x ({} -> {}) bytes={:?} ({} -> {} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    Ok(())
}

struct QueryInput {
    result: Option<JvpResult>,
    queries: Vec<ValueId>,
}

#[test]
fn scale_jvp_result_tangent_query_expect_zero_o1() -> TestRes {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let fn_sym = interner.intern("qdag");
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let cfg = JvpConfig::strict_ieee(nd);

    const LOOKUPS: usize = 4096;
    let rep = check_scaling(
        "r6_jvp_result_tangent_query_o1",
        512,
        7,
        |size| {
            let m = try_build_arith_dag_module(size, fn_sym, fx, fy).unwrap_or_default();
            let val_count = m.values.len().max(1);
            let res = jvp_module(&m, &cfg).ok();
            let mut queries = Vec::with_capacity(LOOKUPS);
            for i in 0..LOOKUPS {
                let raw = ((i * 2654435761) % val_count) as u32;
                queries.push(ValueId(raw));
            }
            QueryInput {
                result: res,
                queries,
            }
        },
        |input| {
            let mut hits = 0usize;
            if let Some(res) = input.result.as_ref() {
                for &vid in &input.queries {
                    if let Some(ty) = res.tangent_type_of(vid)
                        && matches!(ty, ZirType::F64)
                    {
                        hits += 1;
                    }
                }
            }
            black_box(hits)
        },
    )?;
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    eprintln!(
        "[PMU] {}: metric={:?} work={:.3}x ({} -> {}) bytes={} -> {} B (O(1) ExpectZero)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_small,
        rep.bytes_large
    );
    Ok(())
}

#[test]
fn negative_controls_quadratic_work_and_expect_zero_allocation_must_fail() -> TestRes {
    // Negative control 1: deliberate O(n^2) work must fail with WorkLimitExceeded (>= 10.5x).
    let quad_err = check_scaling(
        "r6_jvp_neg_quadratic",
        64,
        3,
        |size| (0..size as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    match quad_err {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            assert!(
                ratio >= HARD_LIMIT_RATIO,
                "expected >= {HARD_LIMIT_RATIO}x, got {ratio}"
            );
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    // Negative control 2: allocation inside ExpectZero must fail with UnexpectedAllocation.
    let rep = check_scaling(
        "r6_jvp_neg_expect_zero",
        64,
        3,
        |size| size,
        |&size| {
            let v = vec![1u64; size];
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation negative control"
    );
    Ok(())
}
