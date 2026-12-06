//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for `zed-opt::par_fork_plan`
//! (`R7-02b/par-fork-plan`).

#![forbid(unsafe_code)]

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling,
};
use zed_intern::Interner;
use zed_opt::{
    DagTaskGraph, DagTaskNode, ForkPlanConfig, MIN_TAU_FORK_US, classify_fork_mode,
    coarsen_and_schedule_dag, plan_module_par_forks,
};
use zed_span::Span;
use zed_zir::{
    ConstVal, CostHint, EdgeFact, ModuleBuilder, ParBoolOp, ParamSpec, PrimOp, RegionKind,
    WorkQuantum, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const O1_CAP: f64 = 1.5;

fn assert_report(report: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[r7_par_fork_plan_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
    );
    assert!(
        report.assert_bytes(bytes).is_ok(),
        "bytes expectation {:?} failed for `{}`: {report:?}",
        bytes,
        report.name
    );
    assert!(
        report.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x in `{}`",
        report.work_ratio,
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x in `{}`",
            br,
            report.name
        );
    }
}

fn build_layered_task_graph(n: usize) -> DagTaskGraph {
    let mut tasks = Vec::with_capacity(n);
    let mut edges = Vec::with_capacity(n * 2);
    let width = 8usize;
    for i in 0..n {
        tasks.push(DagTaskNode {
            id: i as u32,
            quantum: WorkQuantum::constant(12, 16, 0),
            comm_cost_us: 2,
        });
        if i >= width {
            edges.push((i - width, i));
            if (i % width) > 0 {
                edges.push((i - width - 1, i));
            }
        }
    }
    DagTaskGraph { tasks, edges }
}

fn build_par_fork_site_module(sites: usize) -> Result<ZirModule, zed_zir::ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, body, pvals) = b.begin_function(
        interner.intern("bench_fn"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let mut last = pvals[0];
    for s in 0..sites {
        let mut brs = Vec::with_capacity(2);
        for k in 0..2 {
            let (br, bp) = b.create_region(
                RegionKind::ParBoolBranch,
                &[ParamSpec::typed(None, ZirType::Int)],
            )?;
            let (_, c) = b.emit_const(
                br,
                ConstVal::Int(((s * 2 + k) as i64).into()),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?;
            let mut f = EdgeFact::typed(ZirType::Bool);
            f.cost = CostHint::Bounded {
                work: 40,
                alloc_bytes: 0,
            };
            let (_, cmp) = b.emit_prim(br, PrimOp::Gt, &[bp[0], c], f, sp)?;
            b.set_region_results(br, &[cmp])?;
            brs.push(br);
        }
        let (_, pb) = b.emit_par_bool(
            body,
            ParBoolOp::And,
            false,
            &[pvals[0]],
            &brs,
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        last = pb;
    }
    b.set_region_results(body, &[last])?;
    Ok(b.finish())
}

#[test]
fn r7_par_fork_plan_pmu_scaling_and_negative_controls() {
    let r_coarsen = check_scaling(
        "coarsen_and_schedule_dag_nlogn",
        1_000,
        3,
        build_layered_task_graph,
        |graph| {
            let sched = coarsen_and_schedule_dag(graph, MIN_TAU_FORK_US, 4, 256)
                .expect("coarsen_and_schedule_dag");
            std::hint::black_box(sched)
        },
    )
    .expect("coarsen_and_schedule_dag_nlogn");
    assert_report(
        &r_coarsen,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    let cfg = ForkPlanConfig::default();
    let r_plan = check_scaling(
        "plan_module_par_forks_on",
        128,
        3,
        |n| build_par_fork_site_module(n).expect("module"),
        |module| {
            let rep = plan_module_par_forks(module, &cfg).expect("plan_module_par_forks");
            std::hint::black_box(rep)
        },
    )
    .expect("plan_module_par_forks_on");
    assert_report(
        &r_plan,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    let r_cls = check_scaling(
        "classify_fork_mode_o1",
        512,
        3,
        |n| {
            (
                n,
                [
                    WorkQuantum::constant(45, 60, 0),
                    WorkQuantum::constant(40, 50, 0),
                ],
            )
        },
        |(_n, qs)| {
            let mut acc = 0u64;
            for _ in 0..4_096 {
                acc = acc.wrapping_add(u64::from(
                    classify_fork_mode(qs, MIN_TAU_FORK_US, false).to_tag(),
                ));
            }
            std::hint::black_box(acc)
        },
    )
    .expect("classify_fork_mode_o1");
    assert_report(&r_cls, BytesExpectation::ExpectZero, O1_CAP, O1_CAP);

    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            std::hint::black_box(s)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail WorkLimitExceeded, got {neg_quad:?}"
    );

    let neg_alloc = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            std::hint::black_box(v.len())
        },
    )
    .expect("neg_alloc run");
    assert!(
        matches!(
            neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocation negative control must fail ExpectZero"
    );
}
