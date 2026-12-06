//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for `zed-rt::dag_exec`
//! (`R7-02b/par-fork-plan`).

#![forbid(unsafe_code)]

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling,
};
use zed_rt::dag_exec::{
    DagChunkOutcome, DagExecPlan, DagExecScratch, SpecPolicyRuntime,
    execute_dag_serial_with_scratch,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const O1_CAP: f64 = 1.5;

fn assert_report(report: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[r7_dag_exec_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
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

fn build_layered_dag_spec(n: usize) -> (Vec<u64>, Vec<(u32, u32)>, Vec<usize>) {
    let width = 8usize;
    let mut ranks = Vec::with_capacity(n);
    let mut edges = Vec::with_capacity(n * 2);
    for i in 0..n {
        ranks.push((n - i) as u64 * 10);
        if i >= width {
            edges.push(((i - width) as u32, i as u32));
            if (i % width) > 0 {
                edges.push(((i - width - 1) as u32, i as u32));
            }
        }
    }
    let outputs: Vec<usize> = (n.saturating_sub(width)..n).collect();
    (ranks, edges, outputs)
}

#[test]
fn r7_dag_exec_pmu_scaling_and_negative_controls() {
    // 1. O(V + E) zero-allocation `execute_dag_serial_with_scratch` (64 -> 512 chunks, 0 -> 0 B!).
    let r_exec = check_scaling(
        "execute_dag_serial_with_scratch_zero_alloc",
        64,
        3,
        |n| {
            let (ranks, edges, outputs) = build_layered_dag_spec(n);
            let plan = DagExecPlan::new(n, ranks, &edges, outputs).expect("plan");
            let scratch = DagExecScratch::for_plan(&plan);
            std::cell::RefCell::new((plan, scratch))
        },
        |cell| {
            let mut guard = cell.borrow_mut();
            let (plan, scratch) = &mut *guard;
            let mut sum = 0u64;
            let mut reclaimed = 0usize;
            for _ in 0..16 {
                let res = execute_dag_serial_with_scratch(
                    plan,
                    scratch,
                    |cid| {
                        sum = sum.wrapping_add(cid as u64);
                        DagChunkOutcome::<u8>::Ok
                    },
                    |_| reclaimed += 1,
                );
                debug_assert!(res.is_ok());
            }
            std::hint::black_box((sum, reclaimed))
        },
    )
    .expect("execute_dag_serial_with_scratch_zero_alloc");
    assert_report(
        &r_exec,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        O1_CAP,
    );

    // 2. O(V + E) `DagExecPlan::from_slices` CSR compilation (64 -> 512 chunks, <= 9.0x).
    let r_plan = check_scaling(
        "dag_exec_plan_new_on",
        64,
        3,
        |n| (n, build_layered_dag_spec(n)),
        |(n, (ranks, edges, outputs))| {
            let plan = DagExecPlan::from_slices(*n, ranks, edges, outputs).expect("plan");
            std::hint::black_box(plan)
        },
    )
    .expect("dag_exec_plan_new_on");
    assert_report(
        &r_plan,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 3. O(1) zero-allocation `SpecPolicyRuntime::allows_speculation` (<= 1.5x, 0 -> 0 B).
    let r_pol = check_scaling(
        "spec_policy_runtime_allows_o1",
        512,
        3,
        |n| {
            (
                n,
                SpecPolicyRuntime {
                    no_speculate: false,
                    spec_mem_headroom_pct: 25,
                    spec_arm_mask: 0b11,
                    remaining_mem_bytes: Some(1_000_000),
                    spec_alloc_estimate_bytes: 50_000,
                },
            )
        },
        |(_n, pol)| {
            let mut acc = 0u64;
            for w in 0..4_096usize {
                acc = acc.wrapping_add(u64::from(pol.allows_speculation((w & 3) + 1)));
            }
            std::hint::black_box(acc)
        },
    )
    .expect("spec_policy_runtime_allows_o1");
    assert_report(&r_pol, BytesExpectation::ExpectZero, O1_CAP, O1_CAP);

    // 4. Negative control A: O(N^2) loop must fail WorkLimitExceeded.
    let neg_quad = check_scaling(
        "neg_ctrl_dag_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * j) as u64);
                }
            }
            std::hint::black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail WorkLimitExceeded, got {neg_quad:?}"
    );

    // 5. Negative control B: unexpected allocation must fail ExpectZero.
    let neg_alloc = check_scaling(
        "neg_ctrl_dag_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let buf = vec![0u64; n];
            std::hint::black_box(buf.len())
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
