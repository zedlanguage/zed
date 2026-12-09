//! Hardware-PMU `1x -> 8x` scaling benchmarks for `A3` (`inspect_module_codegen`
//! across `1x -> 8x` functions) and `A2` (`summarize_func_opt_stats`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_allocating,
};
use zed_codegen::{
    AtomTable, EmitKind, InspectConfig, OptLevel, inspect_module_codegen, summarize_func_opt_stats,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ModuleRcPlan,
    ParamSpec, PrimOp, RegionKind, ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn build_n_tail_funcs_module(
    count: usize,
) -> Result<(ZirModule, ModuleRcPlan, AtomTable, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let int_f = bounded(0, 100_000);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();

    for i in 0..count {
        let name = interner.intern(&format!("f_{i}"));
        let (fid, root, params) = b.begin_function(
            name,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
            true, // Each independent tail-recursive function is an inspection root.
            sp,
        )?;
        if i == 0 {
            b.set_entry(fid);
        }
        let (_, z) = b.emit_const(root, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
        let (_, one) = b.emit_const(root, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
        let (_, done) = b.emit_prim(root, PrimOp::Le, &[params[0], z], bool_f.clone(), sp)?;

        let (br_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, n_next) = b.emit_prim(br_rec, PrimOp::Sub, &[params[0], one], int_f.clone(), sp)?;
        let (_, a_next) = b.emit_prim(
            br_rec,
            PrimOp::Add,
            &[params[1], params[0]],
            int_f.clone(),
            sp,
        )?;
        let (_, call) = b.emit_apply(
            br_rec,
            ApplyTarget::Direct(fid),
            &[n_next, a_next],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(br_rec, &[call[0]])?;

        let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(br_base, &[params[1]])?;

        let (_, g) = b.emit_gamma(
            root,
            done,
            &[],
            &[br_rec, br_base],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(root, &[g[0]])?;
    }
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    Ok((zir, rc, atoms, interner))
}

fn assert_linear_alloc(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} exceeded {:.1}x preferred work target: {rep:?}",
        rep.name,
        PREFERRED_RATIO
    );
    assert!(
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} fell outside linear work bounds: {rep:?}",
        rep.name
    );
    assert!(
        rep.assert_bytes(BytesExpectation::MustAllocate).is_ok()
            && rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "{} bytes scaling violated <= 9.0x: {rep:?}",
        rep.name
    );
}

#[test]
fn zed_codegen_code_inspect_and_opt_summary_scaling_suite() -> TestRes {
    // 1. `inspect_module_codegen` with `EmitKind::VCode` across `8 -> 64` functions.
    let vcode_cfg = InspectConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        emit: EmitKind::VCode,
    };
    let inspect_rep = check_scaling_allocating(
        "zed_codegen_inspect_module_vcode",
        8,
        3,
        |n| build_n_tail_funcs_module(n).expect("valid ZIR module fixture"),
        |(zir, rc, atoms, interner)| {
            let items = inspect_module_codegen(zir, rc, *atoms, Some(interner), vcode_cfg)
                .expect("inspect_module_codegen");
            assert_eq!(items.len(), zir.funcs.len());
            black_box(items)
        },
    )?;
    assert_linear_alloc(&inspect_rep);

    // 2. `summarize_func_opt_stats` across `16 -> 128` functions (pure O(V + E)).
    let summary_rep = check_scaling_allocating(
        "zed_codegen_summarize_func_opt_stats",
        16,
        3,
        |n| build_n_tail_funcs_module(n).expect("valid ZIR module fixture"),
        |(zir, rc, _, _)| {
            let (mod_stats, funcs) =
                summarize_func_opt_stats(zir, rc, true).expect("summarize_func_opt_stats");
            assert_eq!(funcs.len(), zir.funcs.len());
            black_box((mod_stats, funcs))
        },
    )?;
    assert_linear_alloc(&summary_rep);

    // 3. Negative control: quadratic O(n^2) work MUST fail the 10.5x hard cap.
    let quad = check_scaling(
        "neg_control_quadratic_rejected",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio >= HARD_LIMIT_RATIO),
        "quadratic negative control must exceed {HARD_LIMIT_RATIO}x hard cap"
    );
    Ok(())
}
