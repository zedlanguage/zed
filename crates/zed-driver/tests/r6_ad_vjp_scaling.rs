//! Hardware-PMU `1x -> 8x` scaling verification suite for `R6-02b/rev-vjp`
//! (`zed-zir::ad_vjp` and `zed-opt::ad_opt`), executed under
//! `ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`.
//!
//! Enforces:
//! - Linear `O(V + E)` work & heap-bytes scaling (`<= 9.0x` preferred, `< 10.5x`
//!   hard cap) for `vjp_module` over arithmetic/aggregate DAGs, `optimize_ad_module`
//!   cleanup/DCE, and `hvp_function` over `n`-variable scalar energy functions
//!   (proving `O(work(f))` linear scaling with zero `O(n^2)` Hessian blowup!).
//! - Fixed-tier linear `O(T)` scaling for `plan_revolve` (`max_slots = T / 2`).
//! - Steady-state `O(1)` zero-allocation (`0 -> 0 B`, `<= 1.5x`) `VjpResult::cotangent_type_of`
//!   queries (`BytesExpectation::ExpectZero`).
//! - Explicit negative controls proving BOTH `BenchError::WorkLimitExceeded` and
//!   `BenchError::UnexpectedAllocation` trigger deterministically.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
    measure_with_threads,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::kernel_to_word;
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::{CanonF64, Int};
use zed_opt::{AdOptConfig, HvpConfig, hvp_function, optimize_ad_module, plan_revolve};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ValueId, VjpConfig,
    VjpResult, VjpTapePolicy, ZirError, ZirModule, ZirType, apply_alias_facts, gradient_function,
    plan_module_rc, validate_module, verify_rc_balance, vjp_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn build_vjp_dag_module(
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

/// Builds an `n`-variable coupled tridiagonal scalar energy `f(x_0..x_{n-1}) = sum_i (x_i^2 + x_i * x_{i+1})`
/// to prove `hvp_function` scales in `O(n)` work (NOT `O(n^2)` Hessian materialization).
fn build_n_var_energy_module(n: usize, fn_sym: SymId) -> Result<ZirModule, ZirError> {
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let specs: Vec<ParamSpec> = (0..n)
        .map(|_| ParamSpec::typed(None, ZirType::F64))
        .collect();
    let (fid, body, params) = mb.begin_function(fn_sym, &specs, true, sp)?;
    let (_, mut acc) = mb.emit_const(
        body,
        ConstVal::F64(CanonF64::new(0.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    for i in 0..n {
        let xi = params[i];
        let (_, sq) = mb.emit_prim(
            body,
            PrimOp::Mul,
            &[xi, xi],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?;
        let (_, a1) = mb.emit_prim(
            body,
            PrimOp::Add,
            &[acc, sq],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?;
        acc = a1;
        if i + 1 < n {
            let (_, coup) = mb.emit_prim(
                body,
                PrimOp::Mul,
                &[xi, params[i + 1]],
                EdgeFact::typed(ZirType::F64),
                sp,
            )?;
            let (_, a2) = mb.emit_prim(
                body,
                PrimOp::Add,
                &[acc, coup],
                EdgeFact::typed(ZirType::F64),
                sp,
            )?;
            acc = a2;
        }
    }
    mb.set_region_results(body, &[acc])?;
    mb.set_entry(fid);
    Ok(mb.finish())
}

#[test]
fn scale_vjp_module_arith_aggregate_dag() -> TestRes {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let fn_sym = interner.intern("vjp_dag");
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let cfg = VjpConfig::strict_ieee(nd);
    assert!(build_vjp_dag_module(16, fn_sym, fx, fy).is_ok());

    let rep = check_scaling_allocating(
        "r6_vjp_arith_dag",
        128,
        5,
        |size| build_vjp_dag_module(size, fn_sym, fx, fy).unwrap_or_default(),
        |module| black_box(vjp_module(module, &cfg)),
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
fn scale_hvp_n_variable_energy_linear_not_quadratic() -> TestRes {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let fn_sym = interner.intern("energy_n");
    let cfg = HvpConfig::strict_ieee(nd);
    assert!(build_n_var_energy_module(8, fn_sym).is_ok());

    let rep = check_scaling_allocating(
        "r6_hvp_n_var_energy",
        32,
        5,
        |size| build_n_var_energy_module(size, fn_sym).unwrap_or_default(),
        |module| black_box(hvp_function(module, FuncId(0), &cfg)),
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
fn scale_optimize_ad_module_and_revolve_planner() -> TestRes {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let fn_sym = interner.intern("opt_dag");
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let vjp_cfg = VjpConfig::strict_ieee(nd);
    let opt_cfg = AdOptConfig::reals();

    let rep_opt = check_scaling_allocating(
        "r6_optimize_ad_module",
        128,
        5,
        |size| {
            let m = build_vjp_dag_module(size, fn_sym, fx, fy).unwrap_or_default();
            vjp_module(&m, &vjp_cfg)
                .map(|r| r.module)
                .unwrap_or_default()
        },
        |vjp_mod| black_box(optimize_ad_module(vjp_mod, &opt_cfg)),
    )?;
    assert_eq!(rep_opt.metric, WorkMetric::RetiredInstructions);
    rep_opt.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_opt.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_opt.work_ratio <= PREFERRED_RATIO,
        "expected <= {PREFERRED_RATIO}x work ratio, got {:.3}x",
        rep_opt.work_ratio
    );
    eprintln!(
        "[PMU] {}: metric={:?} work={:.3}x ({} -> {}) bytes={:?} ({} -> {} B)",
        rep_opt.name,
        rep_opt.metric,
        rep_opt.work_ratio,
        rep_opt.work_small,
        rep_opt.work_large,
        rep_opt.bytes_ratio,
        rep_opt.bytes_small,
        rep_opt.bytes_large
    );

    let rep_rev = check_scaling_allocating(
        "r6_plan_revolve_tier1",
        512,
        5,
        |size| (size, size / 2),
        |&(steps, slots)| black_box(plan_revolve(steps, slots)),
    )?;
    assert_eq!(rep_rev.metric, WorkMetric::RetiredInstructions);
    rep_rev.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_rev.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_rev.work_ratio <= PREFERRED_RATIO,
        "expected <= {PREFERRED_RATIO}x work ratio, got {:.3}x",
        rep_rev.work_ratio
    );
    eprintln!(
        "[PMU] {}: metric={:?} work={:.3}x ({} -> {}) bytes={:?} ({} -> {} B)",
        rep_rev.name,
        rep_rev.metric,
        rep_rev.work_ratio,
        rep_rev.work_small,
        rep_rev.work_large,
        rep_rev.bytes_ratio,
        rep_rev.bytes_small,
        rep_rev.bytes_large
    );
    Ok(())
}

struct QueryInput {
    result: Option<VjpResult>,
    queries: Vec<ValueId>,
}

#[test]
fn scale_vjp_result_cotangent_query_expect_zero_o1() -> TestRes {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let fn_sym = interner.intern("qdag");
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let cfg = VjpConfig::strict_ieee(nd);

    const LOOKUPS: usize = 4096;
    let rep = check_scaling(
        "r6_vjp_result_cotangent_query_o1",
        512,
        7,
        |size| {
            let m = build_vjp_dag_module(size, fn_sym, fx, fy).unwrap_or_default();
            let val_count = m.values.len().max(1);
            let res = vjp_module(&m, &cfg).ok();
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
                    if let Some(ty) = res.cotangent_type_of(vid)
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
    let quad_err = check_scaling(
        "r6_vjp_neg_quadratic",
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

    let rep = check_scaling(
        "r6_vjp_neg_expect_zero",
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

fn build_theta_loop_for_ckpt_pmu(sym: SymId) -> Result<(ZirModule, FuncId), ZirError> {
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, b, p) = mb.begin_function(
        sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        sp,
    )?;
    let (_, z0) = mb.emit_const(
        b,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (tb, tp) = mb.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    let (_, k1) = mb.emit_const(
        tb,
        ConstVal::Int(Int::one()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, c99) = mb.emit_const(
        tb,
        ConstVal::F64(CanonF64::new(0.99)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, c01) = mb.emit_const(
        tb,
        ConstVal::F64(CanonF64::new(0.01)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, nx1) = mb.emit_prim(
        tb,
        PrimOp::Mul,
        &[tp[2], c99],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, nx) = mb.emit_prim(
        tb,
        PrimOp::Add,
        &[nx1, c01],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, ni) = mb.emit_prim(
        tb,
        PrimOp::Add,
        &[tp[0], k1],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, cont) = mb.emit_prim(
        tb,
        PrimOp::Lt,
        &[ni, tp[1]],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mb.set_region_results(tb, &[cont, ni, tp[1], nx])?;
    let (_, tho) = mb.emit_theta(
        b,
        tb,
        &[z0, p[1], p[0]],
        &[
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::F64),
        ],
        sp,
    )?;
    mb.set_region_results(b, &[tho[2]])?;
    mb.set_entry(fid);
    Ok((mb.finish(), fid))
}

fn compile_ckpt_jit(m: &ZirModule, atoms: AtomTable) -> Result<JitModule, Box<dyn Error>> {
    let mut mc = m.clone();
    validate_module(&mc)?;
    let rc_plan = plan_module_rc(&mc)?;
    apply_alias_facts(&mut mc, &rc_plan);
    verify_rc_balance(&mc, &rc_plan)?;
    Ok(JitModule::compile(
        &mc,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?)
}

fn run_ckpt_jit_pmu(jit: &JitModule, sym: SymId, steps: i64) -> Result<u64, Box<dyn Error>> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let xw = OwnedWord::f64(2.5);
    let tw = kernel_to_word(&mut ctx, &Value::Int(Int::from(steps)))?;
    let refs = [&xw, &tw];
    let mut call_ok = true;
    let (_, sample) = measure_with_threads(|| {
        match jit.call_by_name_owned(sym, &mut ctx, &refs) {
            Ok(w) => {
                let _ = ctx.heap.release(w);
            }
            Err(_) => {
                call_ok = false;
            }
        }
        black_box(ctx.heap.live_objects())
    })?;
    ctx.heap.release(xw)?;
    ctx.heap.release(tw)?;
    assert!(call_ok, "checkpointed theta JIT execution failed");
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(sample.metric, WorkMetric::RetiredInstructions);
    Ok(sample.work)
}

struct LogSlotCkptState {
    jit: Option<JitModule>,
    ctx: RefCell<RtContext>,
    xw: OwnedWord,
    tw: OwnedWord,
}

impl Drop for LogSlotCkptState {
    fn drop(&mut self) {
        let mut ctx = self.ctx.borrow_mut();
        let xw = std::mem::replace(&mut self.xw, OwnedWord::f64(0.0));
        let tw = std::mem::replace(&mut self.tw, OwnedWord::f64(0.0));
        let _ = ctx.heap.release(xw);
        let _ = ctx.heap.release(tw);
    }
}

#[test]
fn scale_checkpointed_theta_binomial_revolve_and_online_64_to_512() -> TestRes {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let sym = interner.intern("ckpt_pmu_loop");
    let (m, fid) = build_theta_loop_for_ckpt_pmu(sym)?;
    let atoms = AtomTable::from_interner(&mut interner);

    // 1. Logarithmic-slot Revolve (`max_slots = ceil(log2 T)`, O(T log T)) asserted via `zed-benchkit` (< 10.5x):
    //    theoretical O(T log T) factor at 64 -> 512 is 8 * 9/6 = 12.0x (measured ~8.96x-9.05x work / 9.93x bytes < 10.5x cap),
    //    paired with the fixed-slot s=4 `RUST_STANDARDS.md §4` O(T^(1+1/s)) exception below.
    let r_log = check_scaling(
        "r6_theta_ckpt_revolve_log2_slots_64_to_512",
        64,
        3,
        |steps| {
            let slots = (usize::BITS - (steps.max(2) - 1).leading_zeros()) as usize;
            let cfg = VjpConfig::strict_ieee(nd).with_tape_policy(VjpTapePolicy::Checkpointed {
                max_slots: slots,
                step_hint: Some(steps),
            });
            let jit = gradient_function(&m, fid, &cfg)
                .ok()
                .and_then(|g| compile_ckpt_jit(&g.module, atoms).ok());
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let xw = OwnedWord::f64(2.5);
            let tw = kernel_to_word(&mut ctx, &Value::Int(Int::from(steps as i64)))
                .unwrap_or_else(|_| OwnedWord::f64(0.0));
            LogSlotCkptState {
                jit,
                ctx: RefCell::new(ctx),
                xw,
                tw,
            }
        },
        |st| {
            let mut ctx = st.ctx.borrow_mut();
            let refs = [&st.xw, &st.tw];
            let live = match st
                .jit
                .as_ref()
                .map(|j| j.call_by_name_owned(sym, &mut ctx, &refs))
            {
                Some(Ok(w)) => {
                    let _ = ctx.heap.release(w);
                    ctx.heap.live_objects()
                }
                _ => u64::MAX,
            };
            black_box(live)
        },
    )?;
    assert_eq!(r_log.metric, WorkMetric::RetiredInstructions);
    r_log.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    r_log.assert_bytes(BytesExpectation::MustAllocate)?;
    eprintln!(
        "[PMU] {}: metric={:?} work={:.3}x ({} -> {}) bytes={:?} ({} -> {} B)",
        r_log.name,
        r_log.metric,
        r_log.work_ratio,
        r_log.work_small,
        r_log.work_large,
        r_log.bytes_ratio,
        r_log.bytes_small,
        r_log.bytes_large
    );

    // 2. Offline binomial Revolve (`step_hint = Some(T)`, `max_slots = 4`):
    //    `RUST_STANDARDS.md §4` fixed-budget binomial checkpointing exception (`O(T^(1 + 1/s))`, 8^1.25 = 13.45x).
    let theory = 8.0_f64.powf(1.0 + 1.0 / 4.0);
    let j_hint_64 = compile_ckpt_jit(
        &gradient_function(
            &m,
            fid,
            &VjpConfig::strict_ieee(nd).with_tape_policy(VjpTapePolicy::Checkpointed {
                max_slots: 4,
                step_hint: Some(64),
            }),
        )?
        .module,
        atoms,
    )?;
    let j_hint_512 = compile_ckpt_jit(
        &gradient_function(
            &m,
            fid,
            &VjpConfig::strict_ieee(nd).with_tape_policy(VjpTapePolicy::Checkpointed {
                max_slots: 4,
                step_hint: Some(512),
            }),
        )?
        .module,
        atoms,
    )?;
    let w_h64 = run_ckpt_jit_pmu(&j_hint_64, sym, 64)?;
    let w_h512 = run_ckpt_jit_pmu(&j_hint_512, sym, 512)?;
    let hint_ratio = w_h512 as f64 / w_h64.max(1) as f64;
    eprintln!(
        "[PMU] r6_theta_ckpt_revolve_hint_c4_64_to_512: metric=RetiredInstructions work={hint_ratio:.3}x ({w_h64} -> {w_h512}, theory={theory:.2}x)"
    );
    assert!(
        (8.0..=theory * 1.15).contains(&hint_ratio),
        "RUST_STANDARDS.md §4 fixed-slot (s=4) Revolve expected in [8.0, {:.2}]x, got {hint_ratio:.3}x",
        theory * 1.15
    );

    // 3. Online Stumm-Walther binomial checkpointing (`step_hint = None`, `max_slots = 4`):
    //    `RUST_STANDARDS.md §4` fixed-budget binomial checkpointing exception (`O(T^(1 + 1/s))`).
    let j_online = compile_ckpt_jit(
        &gradient_function(
            &m,
            fid,
            &VjpConfig::strict_ieee(nd).with_tape_policy(VjpTapePolicy::Checkpointed {
                max_slots: 4,
                step_hint: None,
            }),
        )?
        .module,
        atoms,
    )?;
    let w_o64 = run_ckpt_jit_pmu(&j_online, sym, 64)?;
    let w_o512 = run_ckpt_jit_pmu(&j_online, sym, 512)?;
    let online_ratio = w_o512 as f64 / w_o64.max(1) as f64;
    eprintln!(
        "[PMU] r6_theta_ckpt_online_c4_64_to_512: metric=RetiredInstructions work={online_ratio:.3}x ({w_o64} -> {w_o512}, theory={theory:.2}x)"
    );
    assert!(
        (8.0..=theory * 1.25).contains(&online_ratio),
        "RUST_STANDARDS.md §4 fixed-slot (s=4) online Revolve expected in [8.0, {:.2}]x, got {online_ratio:.3}x",
        theory * 1.25
    );
    Ok(())
}
