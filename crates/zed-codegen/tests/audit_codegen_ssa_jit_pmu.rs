//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `crates/zed-codegen` Slice C2 (`ssa_*.rs` & `jit_*.rs`).
//!
//! Run on Core 0 with:
//! `ZED_BENCH_REQUIRE_PMU=1 taskset -c 0 cargo test --profile bench-test -p zed-codegen --test audit_codegen_ssa_jit_pmu --all-features -- --test-threads=1 --nocapture`

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_allocating,
};
use zed_codegen::{AtomTable, JitArg, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ModuleRcPlan, ParamSpec, PrimOp,
    RegionKind, ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn bounded_i64(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[expect(
    unsafe_code,
    reason = "benchmark helper wrapping a freshly allocated FlatI64 array into OwnedWord"
)]
fn alloc_flat_i64(ctx: &mut RtContext, vals: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
    let w = ctx.heap.alloc_flat_i64(vals, vals.len())?;
    // SAFETY: `w` was freshly allocated on `ctx.heap` with `rc == 1`.
    Ok(unsafe { OwnedWord::from_raw_word(&ctx.heap, w)? })
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[slice-c2-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

/// Builds a ZIR module with `n_funcs` independent arithmetic/branch functions to
/// measure `1x -> 8x` SSA lowering + Cranelift JIT compilation scaling.
fn build_multi_func_module(
    n_funcs: usize,
) -> Result<(ZirModule, ModuleRcPlan, AtomTable), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let int_f = bounded_i64(0, 1_000_000);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    for i in 0..n_funcs {
        let sym = interner.intern(&format!("f_{i}"));
        let (fid, reg, ps) = b.begin_function(
            sym,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
            i == 0,
            sp,
        )?;
        if i == 0 {
            b.set_entry(fid);
        }
        let (_, k) = b.emit_const(
            reg,
            ConstVal::Int(Int::from((i as i64) + 3)),
            int_f.clone(),
            sp,
        )?;
        let (_, sum) = b.emit_prim(reg, PrimOp::Add, &[ps[0], ps[1]], int_f.clone(), sp)?;
        let (_, cmp) = b.emit_prim(reg, PrimOp::Lt, &[sum, k], bool_f.clone(), sp)?;
        let (br_f, pf_v) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let (br_t, pt_v) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let (_, one) = b.emit_const(br_t, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
        let (_, inc) = b.emit_prim(br_t, PrimOp::Add, &[pt_v[0], one], int_f.clone(), sp)?;
        b.set_region_results(br_f, &[pf_v[0]])?;
        b.set_region_results(br_t, &[inc])?;
        let (_, g_outs) = b.emit_gamma(
            reg,
            cmp,
            &[sum],
            &[br_f, br_t],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(reg, &[g_outs[0]])?;
    }
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc, atoms))
}

/// Builds a native JIT `Theta` loop computing `n` iterations of `acc = acc + ((i * 3 + 7) % 97)`
/// with zero heap allocation.
fn compile_theta_arith_loop() -> Result<(JitModule, zed_zir::FuncId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let n_f = bounded_i64(0, 1_000_000);
    let i_f = bounded_i64(0, 1_000_001);
    let acc_f = bounded_i64(0, 1_000_000_000);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let sym = interner.intern("theta_arith");
    let (fid, reg, ps) = b.begin_function(sym, &[ParamSpec::new(n_f.clone())], true, sp)?;
    b.set_entry(fid);
    let (_, z0) = b.emit_const(reg, ConstVal::Int(Int::from(0)), i_f.clone(), sp)?;
    let (_, a0) = b.emit_const(reg, ConstVal::Int(Int::from(0)), acc_f.clone(), sp)?;

    let (body, bp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(i_f.clone()),
            ParamSpec::new(acc_f.clone()),
            ParamSpec::new(n_f.clone()),
        ],
    )?;
    let (iv, acc, lim) = (bp[0], bp[1], bp[2]);
    let (_, c1) = b.emit_const(body, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
    let (_, c3) = b.emit_const(body, ConstVal::Int(Int::from(3)), bounded_i64(3, 3), sp)?;
    let (_, c7) = b.emit_const(body, ConstVal::Int(Int::from(7)), bounded_i64(7, 7), sp)?;
    let (_, c97) = b.emit_const(body, ConstVal::Int(Int::from(97)), bounded_i64(97, 97), sp)?;
    let (_, prod) = b.emit_prim(body, PrimOp::Mul, &[iv, c3], bounded_i64(0, 3_000_003), sp)?;
    let (_, shifted) = b.emit_prim(
        body,
        PrimOp::Add,
        &[prod, c7],
        bounded_i64(7, 3_000_010),
        sp,
    )?;
    let (_, rem) = b.emit_prim(body, PrimOp::Mod, &[shifted, c97], bounded_i64(0, 96), sp)?;
    let (_, acc_next) = b.emit_prim(body, PrimOp::Add, &[acc, rem], acc_f.clone(), sp)?;
    let (_, iv_next) = b.emit_prim(body, PrimOp::Add, &[iv, c1], i_f.clone(), sp)?;
    let (_, cont) = b.emit_prim(body, PrimOp::Lt, &[iv_next, lim], bool_f, sp)?;
    b.set_region_results(body, &[cont, iv_next, acc_next, lim])?;

    let (_, touts) = b.emit_theta(reg, body, &[z0, a0, ps[0]], &[i_f, acc_f, n_f], sp)?;
    b.set_region_results(reg, &[touts[1]])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    Ok((jit, fid))
}

/// Builds a linear-ownership `ArraySet` entrypoint taking an `Owned` array so
/// `JitArg::Move` mutates in place in `O(1)` time with zero heap allocations.
fn compile_inplace_array_set() -> Result<(JitModule, zed_zir::FuncId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let idx_f = bounded_i64(0, 1_000_000);
    let val_f = EdgeFact::typed(ZirType::Int);

    let sym = interner.intern("set_inplace");
    let (fid, reg, ps) = b.begin_function(
        sym,
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(idx_f),
            ParamSpec::new(val_f),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, out) = b.emit_prim(reg, PrimOp::ArraySet, &[ps[0], ps[1], ps[2]], arr_f, sp)?;
    b.set_region_results(reg, &[out])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    Ok((jit, fid))
}

#[test]
fn slice_c2_ssa_jit_compile_linear_1x_to_8x() -> Result<(), Box<dyn Error>> {
    let rep = check_scaling_allocating(
        "ssa_jit_compile_64_to_512",
        64,
        3,
        |n| build_multi_func_module(n).expect("build multi-func"),
        |(m, rc, at)| {
            let cfg = JitConfig {
                opt_level: OptLevel::Fast,
                enable_proof_opts: true,
                atoms: *at,
            };
            let jit = JitModule::compile(m, rc, cfg).expect("compile");
            black_box(jit)
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "work_ratio {:.2}x > {:.1}x",
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "bytes_ratio {:.2}x > {:.1}x",
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

#[test]
fn slice_c2_theta_jit_exec_linear_zero_alloc_1x_to_8x() -> Result<(), Box<dyn Error>> {
    let (jit, fid) = compile_theta_arith_loop()?;
    let ctx = RefCell::new(RtContext::default());

    let rep = check_scaling(
        "theta_arith_exec_4096_to_32768",
        4_096,
        5,
        |n| OwnedWord::int(n as i64),
        |n_w| {
            let mut c = ctx.borrow_mut();
            let out = jit.call_func_owned(fid, &mut c, &[n_w]).expect("exec");
            black_box(out.as_raw_word())
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "work_ratio {:.2}x > {:.1}x",
        rep.work_ratio,
        PREFERRED_RATIO
    );
    Ok(())
}

struct InplaceState {
    ctx: RtContext,
    arr: Option<OwnedWord>,
}

impl Drop for InplaceState {
    fn drop(&mut self) {
        if let Some(a) = self.arr.take() {
            let _ = self.ctx.heap.release(a);
        }
        assert_eq!(self.ctx.heap.live_objects(), 0);
    }
}

#[test]
fn slice_c2_jit_move_inplace_o1_zero_alloc() -> Result<(), Box<dyn Error>> {
    let (jit, fid) = compile_inplace_array_set()?;
    let idx_w = OwnedWord::int(17);
    let val_w = OwnedWord::int(99);

    let rep = check_scaling(
        "jit_move_inplace_set_512_to_4096",
        512,
        5,
        |n| {
            let mut ctx = RtContext::default();
            let arr = alloc_flat_i64(&mut ctx, &vec![1i64; n]).expect("alloc");
            RefCell::new(InplaceState {
                ctx,
                arr: Some(arr),
            })
        },
        |state| {
            let mut st = state.borrow_mut();
            let a = st.arr.take().expect("arr");
            let mut args = [
                JitArg::Move(a),
                JitArg::Borrow(&idx_w),
                JitArg::Borrow(&val_w),
            ];
            let out = jit
                .call_func_move(fid, &mut st.ctx, &mut args)
                .expect("move");
            let raw = out.as_raw_word();
            st.arr = Some(out);
            black_box(raw)
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= 1.5,
        "O(1) JitArg::Move in-place mutation work_ratio {:.2}x > 1.5x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn slice_c2_pmu_negative_controls_reject_quadratic_and_alloc() -> Result<(), Box<dyn Error>> {
    // 1. Quadratic O(n^2) must fail with WorkLimitExceeded.
    let quad = check_scaling(
        "neg_ctrl_quadratic_128_to_1024",
        128,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                for &y in xs {
                    acc = acc.wrapping_add(black_box(x ^ y));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    // 2. Unexpected heap allocation inside ExpectZero must fail with UnexpectedAllocation.
    let alloc_err = check_scaling(
        "neg_ctrl_unexpected_alloc_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v)
        },
    )?
    .assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {alloc_err:?}"
    );
    Ok(())
}
