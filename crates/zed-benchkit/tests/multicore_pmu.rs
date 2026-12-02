//! Integration test proving `zed-benchkit` multi-thread PMU aggregation
//! (`check_scaling_with_threads` and `measure_with_threads`) accurately sums
//! hardware `RetiredInstructions` executed on ALREADY-RUNNING background
//! worker threads, catching worker-only `O(n^2)` blowups while keeping zero
//! allocation noise on `ExpectZero` workloads.

use std::sync::mpsc;
use std::thread;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, WorkMetric,
    black_box, check_scaling_with_threads, measure_with_threads,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

enum WorkerJob {
    Linear(usize),
    Quadratic(usize),
    Stop,
}

#[test]
fn multicore_pmu_aggregates_prespawned_worker_instructions_and_catches_worker_quadratic() {
    let (tx_job, rx_job) = mpsc::channel::<WorkerJob>();
    let (tx_done, rx_done) = mpsc::channel::<u64>();

    // Spawn worker thread BEFORE any scaling measurement begins.
    let worker = thread::spawn(move || {
        while let Ok(job) = rx_job.recv() {
            match job {
                WorkerJob::Linear(n) => {
                    let mut acc = 0u64;
                    for i in 0..n as u64 {
                        acc = acc.wrapping_add(black_box(i).wrapping_mul(3) ^ 7);
                    }
                    let _ = tx_done.send(black_box(acc));
                }
                WorkerJob::Quadratic(n) => {
                    let mut acc = 0u64;
                    for i in 0..n as u64 {
                        for j in 0..n as u64 {
                            acc = acc.wrapping_add(black_box(i ^ j));
                        }
                    }
                    let _ = tx_done.send(black_box(acc));
                }
                WorkerJob::Stop => break,
            }
        }
    });

    // Warm up channel & verify worker is live.
    assert!(tx_job.send(WorkerJob::Linear(16)).is_ok());
    assert!(rx_done.recv().is_ok());

    // 1. Direct `measure_with_threads`: worker runs 100k linear steps while main sleeps.
    let (val, sample) = measure_with_threads(|| {
        let _ = tx_job.send(WorkerJob::Linear(100_000));
        rx_done.recv().unwrap_or(0)
    })
    .expect("measure_with_threads must succeed");
    assert_ne!(val, 0);
    assert!(sample.work > 0);
    #[cfg(target_os = "linux")]
    assert_eq!(sample.metric, WorkMetric::RetiredInstructions);

    // 2. Positive control: worker-only linear work (main thread only blocks on recv)
    //    must scale cleanly ~8x on RetiredInstructions!
    let linear_rep = check_scaling_with_threads(
        "worker_only_linear_1x_to_8x",
        50_000,
        3,
        |n| n,
        |&n| {
            let _ = tx_job.send(WorkerJob::Linear(n));
            rx_done.recv().unwrap_or(0)
        },
    )
    .expect("worker-only linear workload must pass scaling");
    assert!(
        linear_rep
            .assert_work(WorkExpectation::Linear { min_ratio: 5.0 })
            .is_ok()
    );
    assert!(
        linear_rep.work_ratio <= PREFERRED_RATIO,
        "worker linear ratio {:.2}x > {:.1}x",
        linear_rep.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        linear_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_ok()
    );
    #[cfg(target_os = "linux")]
    assert_eq!(linear_rep.metric, WorkMetric::RetiredInstructions);

    // 3. Negative control: quadratic O(n^2) work running EXCLUSIVELY on the
    //    pre-spawned worker thread while main sleeps MUST fail `WorkLimitExceeded`!
    let quad_res = check_scaling_with_threads(
        "worker_only_quadratic_negative_control",
        250,
        2,
        |n| n,
        |&n| {
            let _ = tx_job.send(WorkerJob::Quadratic(n));
            rx_done.recv().unwrap_or(0)
        },
    );
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on worker-only quadratic workload, got {quad_res:?}"
    );

    let _ = tx_job.send(WorkerJob::Stop);
    let _ = worker.join();
}
