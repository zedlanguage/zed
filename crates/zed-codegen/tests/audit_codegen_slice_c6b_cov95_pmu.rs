//! Coverage closure and Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks for
//! `crates/zed-codegen/src/` Slice C6B (remaining 41 `ssa_*.rs` files).
//!
//! Run on Core 0 with:
//! `ZED_RT_ASSERT_UNIQUE=1 ZED_BENCH_REQUIRE_PMU=1 taskset -c 0 cargo test --profile bench-test
//! -p zed-codegen --test audit_codegen_slice_c6b_cov95_pmu --all-features -- --test-threads=1
//! --nocapture`

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_allocating,
};
use zed_codegen::strategy::TargetSpec;
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::par_fold_flags::{self, ParFoldFlags};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ModuleRcPlan, ParamSpec, PrimOp,
    RegionKind, ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn bounded_i64(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[slice-c6b-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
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

#[test]
fn cov_par_fold_all_policies_bigint_fallback_and_serial_cooperative() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let emit_fold = |b: &mut ModuleBuilder,
                     interner: &mut Interner,
                     name: &str,
                     elems: &[ConstVal],
                     elem_f: EdgeFact,
                     flags: ParFoldFlags|
     -> Result<zed_zir::FuncId, Box<dyn Error>> {
        let (fid, reg, _) = b.begin_function(interner.intern(name), &[], true, sp)?;
        let mut evs = Vec::with_capacity(elems.len());
        for c in elems {
            evs.push(b.emit_const(reg, c.clone(), elem_f.clone(), sp)?.1);
        }
        let (_, seq) = b.emit_prim(reg, PrimOp::ArrayMake, &evs, EdgeFact::unknown(), sp)?;
        let (_, flv) = b.emit_const(
            reg,
            ConstVal::Int(Int::from(flags.encode())),
            int_f.clone(),
            sp,
        )?;
        let (_, out) = b.emit_prim(reg, PrimOp::ParFold, &[seq, flv], EdgeFact::unknown(), sp)?;
        b.set_region_results(reg, &[out])?;
        Ok(fid)
    };

    let f_comp = emit_fold(
        &mut b,
        &mut interner,
        "pf_comp",
        &[
            ConstVal::F64(CanonF64::new(1.5)),
            ConstVal::F64(CanonF64::new(2.5)),
        ],
        f64_f.clone(),
        ParFoldFlags {
            op: par_fold_flags::op::ADD,
            policy: par_fold_flags::policy::COMPENSATED_F64,
            carrier: par_fold_flags::carrier::F64,
            empty_returns_atom: true,
        },
    )?;
    let f_exact = emit_fold(
        &mut b,
        &mut interner,
        "pf_exact",
        &[
            ConstVal::F64(CanonF64::new(1.5)),
            ConstVal::F64(CanonF64::new(2.5)),
        ],
        f64_f.clone(),
        ParFoldFlags {
            op: par_fold_flags::op::ADD,
            policy: par_fold_flags::policy::EXACT_F64,
            carrier: par_fold_flags::carrier::F64,
            empty_returns_atom: true,
        },
    )?;
    let f_f64_can = emit_fold(
        &mut b,
        &mut interner,
        "pf_f64_can",
        &[
            ConstVal::F64(CanonF64::new(1.5)),
            ConstVal::F64(CanonF64::new(2.5)),
        ],
        f64_f,
        ParFoldFlags {
            op: par_fold_flags::op::ADD,
            policy: par_fold_flags::policy::CANONICAL_TREE,
            carrier: par_fold_flags::carrier::F64,
            empty_returns_atom: true,
        },
    )?;
    let f_auto_ok = emit_fold(
        &mut b,
        &mut interner,
        "pf_auto_ok",
        &[ConstVal::Int(Int::from(10)), ConstVal::Int(Int::from(32))],
        int_f.clone(),
        ParFoldFlags {
            op: par_fold_flags::op::ADD,
            policy: par_fold_flags::policy::CANONICAL_TREE,
            carrier: par_fold_flags::carrier::AUTO,
            empty_returns_atom: true,
        },
    )?;
    let f_auto_big = emit_fold(
        &mut b,
        &mut interner,
        "pf_auto_big",
        &[
            ConstVal::Int(Int::from(i64::MAX)),
            ConstVal::Int(Int::from(1)),
        ],
        int_f.clone(),
        ParFoldFlags {
            op: par_fold_flags::op::ADD,
            policy: par_fold_flags::policy::CANONICAL_TREE,
            carrier: par_fold_flags::carrier::AUTO,
            empty_returns_atom: true,
        },
    )?;
    let f_bool = emit_fold(
        &mut b,
        &mut interner,
        "pf_bool",
        &[ConstVal::Bool(true), ConstVal::Bool(false)],
        bool_f,
        ParFoldFlags {
            op: par_fold_flags::op::AND,
            policy: par_fold_flags::policy::CANONICAL_TREE,
            carrier: par_fold_flags::carrier::BOOL,
            empty_returns_atom: false,
        },
    )?;
    b.set_entry(f_auto_ok);

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let cfg = JitConfig {
        atoms,
        ..JitConfig::default()
    };
    let all_fids = [f_comp, f_exact, f_f64_can, f_auto_ok, f_auto_big, f_bool];

    let jit = JitModule::compile(&m, &rc, cfg)?;
    let mut ctx = RtContext::new(1024);
    for fid in all_fids {
        let w = jit.call_func_owned(fid, &mut ctx, &[])?;
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    let serial_spec = TargetSpec::default().single_core();
    let jit_ser = JitModule::compile_for_target(&m, &rc, cfg, None, &serial_spec)?;
    for fid in all_fids {
        let w = jit_ser.call_func_owned(fid, &mut ctx, &[])?;
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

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
        let (fid, reg, ps) = b.begin_function(
            interner.intern(&format!("f_{i}")),
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
            i == 0,
            sp,
        )?;
        if i == 0 {
            b.set_entry(fid);
        }
        let (_, k) = b.emit_const(
            reg,
            ConstVal::Int(Int::from((i as i64) + 5)),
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

#[test]
fn pmu_ssa_codegen_compile_1x_to_8x_linear_scaling() -> TestRes {
    let rep = check_scaling_allocating(
        "c6b_ssa_compile_64_to_512_funcs",
        64,
        3,
        |n| build_multi_func_module(n).expect("build multi-func"),
        |(m, rc, at)| {
            let cfg = JitConfig {
                opt_level: OptLevel::Fast,
                enable_proof_opts: true,
                atoms: *at,
            };
            black_box(JitModule::compile(m, rc, cfg).expect("compile"))
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    Ok(())
}

#[test]
fn pmu_jit_theta_zero_alloc_1x_to_8x_and_negative_controls() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let n_f = bounded_i64(0, 1_000_000);
    let i_f = bounded_i64(0, 1_000_001);
    let acc_f = bounded_i64(0, 1_000_000_000);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (fid, reg, ps) = b.begin_function(
        interner.intern("loop_pmu"),
        &[ParamSpec::new(n_f.clone())],
        true,
        sp,
    )?;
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
    let (_, c1) = b.emit_const(body, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
    let (_, c7) = b.emit_const(body, ConstVal::Int(Int::from(7)), bounded_i64(7, 7), sp)?;
    let (_, sum) = b.emit_prim(body, PrimOp::Add, &[bp[1], c7], acc_f.clone(), sp)?;
    let (_, next_i) = b.emit_prim(body, PrimOp::Add, &[bp[0], c1], i_f.clone(), sp)?;
    let (_, cont) = b.emit_prim(body, PrimOp::Lt, &[next_i, bp[2]], bool_f, sp)?;
    b.set_region_results(body, &[cont, next_i, sum, bp[2]])?;
    let (_, touts) = b.emit_theta(reg, body, &[z0, a0, ps[0]], &[i_f, acc_f, n_f], sp)?;
    b.set_region_results(reg, &[touts[1]])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            atoms,
            ..JitConfig::default()
        },
    )?;
    let ctx = RefCell::new(RtContext::new(1024));
    let rep = check_scaling(
        "c6b_jit_theta_exec_2048_to_16384",
        2_048,
        5,
        |n| OwnedWord::int(n as i64),
        |n_w| {
            let mut c = ctx.borrow_mut();
            let w = jit.call_func_owned(fid, &mut c, &[n_w]).expect("call");
            black_box(w.as_int())
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    assert_eq!(ctx.borrow().heap.live_objects(), 0);

    // Negative control 1: quadratic O(n^2) workload must fail closed with WorkLimitExceeded.
    let neg_work_err = check_scaling(
        "c6b_neg_quadratic_work",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(
        matches!(neg_work_err, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {neg_work_err:?}"
    );

    // Negative control 2: heap allocation under ExpectZero must fail closed with UnexpectedAllocation.
    let neg_alloc_rep = check_scaling(
        "c6b_neg_unexpected_alloc",
        128,
        3,
        |n| n,
        |&n| black_box(vec![black_box(1u64); n].len()),
    )?;
    let neg_alloc_err = neg_alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(neg_alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {neg_alloc_err:?}"
    );
    Ok(())
}
