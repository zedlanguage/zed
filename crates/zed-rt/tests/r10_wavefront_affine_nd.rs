//! `Wave O22B` verification suite for the general `d`-D tiled integer-affine hyperplane
//! wavefront engine (`zed_rt::AffineTilePlan`):
//! - `1 == 2 == 4 == 8` workers and scalar == SIMD-strip == `O(frontier)` ring parity
//!   against the independent point-level `HyperplanePlan` on 2D Levenshtein (`320^2`),
//!   2D skewed `f(i, j) = f(i-1, j) + f(i-1, j+1)` (`256^2`), 3D LCS (`48^3`), 3D skewed
//!   (`32^3`), and 4D hypergrid DP (`10^4`),
//! - exact unimodular shear / SIMD step / ring width certificates,
//! - negative controls (cyclic deps, `n . d <= 0`, non-unimodular `U`, `n . v != 0`,
//!   dimension mismatch, zero extent, `no_threads` S0 PE serial fallback),
//! - hardware-PMU `1x -> 8x` scaling (2D skewed serial SIMD, 3D SIMD + parallel, 3D ring
//!   `O(N^2)` bytes) with negative controls. Single-test binary so the process-global
//!   [`CountingAllocator`] is never perturbed by concurrently running tests.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, WorkMetric,
    assert_bytes_ratio, assert_work_expectation, check_scaling, check_scaling_with_threads,
};
use zed_rt::{
    AffineCellKernel, AffineDispatchMode, AffineExecMode, AffineGridView, AffineRunOutput,
    AffineStrip, AffineTilePlan, AffineTilePolicy, AffineWavefrontSpec, CellOutcome,
    HeartbeatConfig, HeartbeatScheduler, HyperplanePlan, HyperplaneSchedule, HyperplaneWorkspace,
    UnimodularSkew, WavefrontError, WavefrontSimdStripPlan, plan_affine_wavefront,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;
type ReadFn<'a> = dyn Fn(&[usize]) -> i64 + 'a;
type CellFn<'a> = dyn Fn(&[usize], &ReadFn<'_>) -> i64 + Sync + 'a;

/// Adapter running a coordinate cell function through the engine (default strips).
struct FnKernel<'a>(&'a CellFn<'a>);

impl AffineCellKernel for FnKernel<'_> {
    fn eval_cell(&self, c: &[usize], _flat: usize, view: &AffineGridView<'_>) -> CellOutcome<i64> {
        CellOutcome::Ok((self.0)(c, &|q| view.get(q).unwrap_or(0)))
    }
}

fn bytes(len: usize, seed: u64) -> Vec<u8> {
    let mut s = seed;
    (0..len)
        .map(|_| {
            s = s
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            b"ACGT"[(s >> 62) as usize]
        })
        .collect()
}

/// Levenshtein with a lane-array SIMD-strip entrypoint (auto-vectorizable min).
struct Lev(Vec<u8>, Vec<u8>);

impl Lev {
    fn value(&self, r: usize, c: usize, read: &dyn Fn(&[usize]) -> i64) -> i64 {
        if r == 0 || c == 0 {
            return (r + c) as i64;
        }
        let cost = i64::from(self.0[r - 1] != self.1[c - 1]);
        let best = read(&[r - 1, c]).min(read(&[r, c - 1])) + 1;
        best.min(read(&[r - 1, c - 1]) + cost)
    }
}

impl AffineCellKernel for Lev {
    fn eval_cell(&self, c: &[usize], _flat: usize, view: &AffineGridView<'_>) -> CellOutcome<i64> {
        CellOutcome::Ok(self.value(c[0], c[1], &|q| view.get(q).unwrap_or(0)))
    }

    fn eval_strip(
        &self,
        s: &AffineStrip<'_>,
        view: &AffineGridView<'_>,
        out: &mut [CellOutcome<i64>],
    ) {
        let cols = self.1.len() + 1;
        let get = |f: usize| view.get_flat(f).unwrap_or(0);
        // Branch-free lanes `[up, left, diag, cost]`; boundary lanes encode `r + c`.
        let mut lane = [[0i64; 4]; 8];
        for (j, l) in lane.iter_mut().enumerate().take(s.lanes) {
            let flat = s.lane_flat(j);
            let (r, c) = (flat / cols, flat % cols);
            *l = if r == 0 || c == 0 {
                [(r + c) as i64 - 1, i64::MAX - 1, i64::MAX, 0]
            } else {
                let cost = i64::from(self.0[r - 1] != self.1[c - 1]);
                [get(flat - cols), get(flat - 1), get(flat - cols - 1), cost]
            };
        }
        for (o, l) in out.iter_mut().zip(&lane) {
            *o = CellOutcome::Ok((l[0] + 1).min(l[1] + 1).min(l[2] + l[3]));
        }
    }
}

fn reference(
    dims: &[usize],
    normal: &[i64],
    deps: &[&[i32]],
    f: &CellFn<'_>,
) -> Result<Vec<i64>, WavefrontError> {
    let spec = AffineWavefrontSpec::new(dims, normal, deps)?;
    let plan = HyperplanePlan::build(dims, &HyperplaneSchedule::plan(normal, deps)?)?;
    let mut grid = vec![0i64; plan.volume()];
    let mut ws = HyperplaneWorkspace::for_plan(&plan);
    plan.execute_coords_with_workspace(None, &mut grid, &mut ws, &|c, _flat, g| {
        CellOutcome::Ok(f(c, &|q| spec.flat_index(q).map_or(0, |i| g[i])))
    })?;
    Ok(grid)
}

fn back(c: &[usize], d: &[i32], out: &mut [usize; 4]) -> Option<usize> {
    let n = c.len();
    for i in 0..n {
        out[i] = usize::try_from(c[i] as i64 - i64::from(d[i])).ok()?;
    }
    Some(n)
}

/// `f(p) = 1 + mix_k f(p - d_k)` (wrapping; out-of-domain reads `0`).
fn mix_cell<'a>(deps: &'a [&'a [i32]]) -> impl Fn(&[usize], &ReadFn<'_>) -> i64 + Sync + 'a {
    move |c, read| {
        let mut buf = [0usize; 4];
        deps.iter().enumerate().fold(1i64, |acc, (k, d)| {
            let v = back(c, d, &mut buf).map_or(0, |n| read(&buf[..n]));
            acc.wrapping_mul(31 + k as i64)
                .wrapping_add(v ^ (k as i64 + 1))
        })
    }
}

/// `(name, dims, normal, deps, parallel work quantum)` of one parity workload.
type Shape = (
    &'static str,
    &'static [usize],
    &'static [i64],
    &'static [&'static [i32]],
    usize,
);

const LEV: [&[i32]; 3] = [&[1, 0], &[0, 1], &[1, 1]];
const SKEW2: [&[i32]; 2] = [&[1, 0], &[1, -1]];
const LCS3: [&[i32]; 4] = [&[1, 0, 0], &[0, 1, 0], &[0, 0, 1], &[1, 1, 1]];
const SKEW3: [&[i32]; 3] = [&[1, 0, -1], &[0, 1, 0], &[0, 0, 1]];
const GRID4: [&[i32]; 4] = [&[1, 0, 0, 0], &[0, 1, 0, 0], &[0, 0, 1, 0], &[0, 0, 0, 1]];
const LEV2D: Shape = ("lev2d", &[320, 320], &[1, 1], &LEV, 65_536);
const SKEW2D: Shape = ("skew2d", &[256, 256], &[2, 1], &SKEW2, 65_536);
const LCS3D: Shape = ("lcs3d", &[48, 48, 48], &[1, 1, 1], &LCS3, 65_536);
const SKEW3D: Shape = ("skew3d", &[32, 32, 32], &[2, 1, 1], &SKEW3, 4_096);
const GRID4D: Shape = ("grid4d", &[10; 4], &[1; 4], &GRID4, 4_096);

fn check_parity(shape: Shape, kernel: &dyn AffineCellKernel, f: &CellFn<'_>) -> TestResult {
    let (name, dims, normal, deps, quantum) = shape;
    let want = reference(dims, normal, deps, f)?;
    for workers in [1usize, 2, 4, 8] {
        let sched = HeartbeatScheduler::new(HeartbeatConfig::with_workers(workers))?;
        for exec in [AffineExecMode::Scalar, AffineExecMode::SimdStrip] {
            let policy = AffineTilePolicy::for_threads(workers)
                .with_exec(exec)
                .with_min_work_quantum(quantum);
            let plan = plan_affine_wavefront(dims, normal, deps, &policy)?;
            let out = plan.run(Some(&sched), kernel)?;
            assert_eq!(out.grid, want, "{name}: workers={workers} exec={exec:?}");
            assert_eq!(out.used_parallel, workers > 1, "{name}: workers={workers}");
            if workers == 4 {
                let ring = plan.run_ring(Some(&sched), kernel)?;
                assert_eq!(ring.corner, want[want.len() - 1], "{name}: ring corner");
                assert!(
                    ring.ring_cells * 4 <= want.len(),
                    "{name}: ring must be O(frontier)"
                );
            }
        }
        sched.shutdown();
    }
    Ok(())
}

fn certificates() -> TestResult {
    let cert = |s: Shape| -> Result<(Vec<i64>, Vec<i64>, usize), WavefrontError> {
        let plan = plan_affine_wavefront(s.1, s.2, s.3, &AffineTilePolicy::for_threads(8))?;
        let step = plan.strip_plan().map(|p| p.step().to_vec());
        let u = plan.skew().matrix().to_vec();
        let ring = plan.spec().frontier_ring_width();
        Ok((u, step.unwrap_or_default(), ring))
    };
    let id3 = vec![1, 0, 0, 0, 1, 0, 0, 0, 1];
    assert_eq!(cert(LEV2D)?, (vec![1, 0, 0, 1], vec![1, -1], 3));
    assert_eq!(cert(SKEW2D)?, (vec![1, 0, 1, 1], vec![1, -2], 3));
    assert_eq!(cert(LCS3D)?, (id3, vec![0, 1, -1], 4));
    let sk3 = vec![1, 0, 0, 0, 1, 0, 1, 0, 1];
    assert_eq!(cert(SKEW3D)?, (sk3, vec![0, 1, -1], 2));
    let g4 = cert(GRID4D)?;
    assert_eq!((g4.1, g4.2), (vec![0, 0, 1, -1], 2));
    Ok(())
}

fn parity() -> TestResult {
    let lev = Lev(bytes(319, 1), bytes(319, 2));
    let lev_f = |c: &[usize], read: &ReadFn<'_>| lev.value(c[0], c[1], read);
    check_parity(LEV2D, &lev, &lev_f)?;
    let skew2 = |c: &[usize], read: &ReadFn<'_>| {
        if c[0] == 0 {
            return c[1] as i64 + 1;
        }
        read(&[c[0] - 1, c[1]]).wrapping_add(read(&[c[0] - 1, c[1] + 1]))
    };
    check_parity(SKEW2D, &FnKernel(&skew2), &skew2)?;
    let (x, y, z) = (bytes(47, 3), bytes(47, 4), bytes(47, 5));
    let lcs = |c: &[usize], read: &ReadFn<'_>| {
        let [i, j, k] = [c[0], c[1], c[2]];
        if i == 0 || j == 0 || k == 0 {
            0
        } else if x[i - 1] == y[j - 1] && y[j - 1] == z[k - 1] {
            read(&[i - 1, j - 1, k - 1]) + 1
        } else {
            read(&[i - 1, j, k])
                .max(read(&[i, j - 1, k]))
                .max(read(&[i, j, k - 1]))
        }
    };
    check_parity(LCS3D, &FnKernel(&lcs), &lcs)?;
    let skew3 = mix_cell(&SKEW3);
    check_parity(SKEW3D, &FnKernel(&skew3), &skew3)?;
    let grid4 = mix_cell(&GRID4);
    check_parity(GRID4D, &FnKernel(&grid4), &grid4)
}

fn negative_controls() -> TestResult {
    let p = AffineTilePolicy::for_threads(4);
    let rejected = [
        plan_affine_wavefront(&[8, 8], &[1, 0], &[&[1, 0], &[-1, 0]], &p).is_err(),
        matches!(
            plan_affine_wavefront(&[8, 8], &[1, 1], &[&[1, -1]], &p),
            Err(WavefrontError::NonPositiveHyperplaneStep { .. })
        ),
        UnimodularSkew::from_parts(2, &[2, 0, 0, 1], &[1, 0, 0, 1]).is_err(),
        WavefrontSimdStripPlan::new(&[1, 1], &[8, 1], &[1, 0], 4).is_err(),
        matches!(
            plan_affine_wavefront(&[8, 8, 8], &[1, 1], &LEV, &p),
            Err(WavefrontError::DimensionMismatch { .. })
        ),
        plan_affine_wavefront(&[8, 0], &[1, 1], &LEV, &p).is_err(),
    ];
    let why = "cyclic deps, n . d <= 0, non-unimodular U, n . v != 0, dim mismatch, zero extent";
    assert_eq!(rejected, [true; 6], "{why}");
    let s0 = plan_affine_wavefront(&[320, 320], &[1, 1], &LEV, &AffineTilePolicy::single_core())?;
    assert_eq!((s0.mode(), s0.workers()), (AffineDispatchMode::Serial, 1));
    let sched = HeartbeatScheduler::new(HeartbeatConfig::with_workers(8))?;
    let lev = Lev(bytes(319, 7), bytes(319, 8));
    let out = s0.run(Some(&sched), &lev)?;
    sched.shutdown();
    assert_eq!((out.used_parallel, out.workers_used), (false, 1), "S0 PE");
    Ok(())
}

#[expect(clippy::panic, reason = "benchmark setup fails fast on invalid plan")]
fn skew2_setup(n: usize) -> AffineTilePlan {
    let dims = [n / 256, 256];
    let policy = AffineTilePolicy::single_core();
    plan_affine_wavefront(&dims, &[2, 1], &SKEW2, &policy)
        .unwrap_or_else(|e| panic!("skew2 plan: {e}"))
}

#[expect(clippy::panic, reason = "benchmark setup fails fast on invalid plan")]
fn cube_setup(n: usize) -> AffineTilePlan {
    let side = (1..=n).find(|s| s * s * s >= n).unwrap_or(1);
    let policy = AffineTilePolicy::for_threads(4).with_min_work_quantum(4_096);
    plan_affine_wavefront(&[side; 3], &[1, 1, 1], &LCS3, &policy)
        .unwrap_or_else(|e| panic!("3D plan: {e}"))
}

fn last(out: Result<AffineRunOutput, WavefrontError>) -> i64 {
    out.map_or(-1, |o| black_box(o.grid[o.grid.len() - 1]))
}

fn quadratic(xs: &[i64]) -> i64 {
    let row = |a: i64| {
        xs.iter()
            .fold(0i64, |s, &b| s.wrapping_add(black_box(a ^ b)))
    };
    xs.iter().map(|&a| row(a)).sum()
}

fn report(r: &zed_benchkit::ScalingReport, bytes: BytesExpectation) -> TestResult {
    println!(
        "[wave_o22b] {}: {:?} work={:.2}x ({}->{}) bytes={}->{}",
        r.name, r.metric, r.work_ratio, r.work_small, r.work_large, r.bytes_small, r.bytes_large
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(r.metric, WorkMetric::RetiredInstructions);
    }
    assert_bytes_ratio(r, bytes)?;
    assert_work_expectation(r, WorkExpectation::Linear { min_ratio: 5.0 })?;
    Ok(())
}

fn pmu_scaling() -> TestResult {
    let skew2 = |c: &[usize], read: &ReadFn<'_>| {
        if c[0] == 0 {
            return c[1] as i64;
        }
        read(&[c[0] - 1, c[1]]) ^ read(&[c[0] - 1, c[1] + 1])
    };
    let k2 = FnKernel(&skew2);
    let run2 = |p: &AffineTilePlan| last(p.run(None, &k2));
    let n2 = "affine_skew2d_serial_simd_16k_to_128k";
    let r2 = check_scaling(n2, 16_384, 3, skew2_setup, run2)?;
    report(&r2, BytesExpectation::MustAllocate)?;
    let sched = HeartbeatScheduler::new(HeartbeatConfig::with_workers(4))?;
    let cell3 = mix_cell(&LCS3);
    let k3 = FnKernel(&cell3);
    let run3 = |p: &AffineTilePlan| last(p.run(Some(&sched), &k3));
    let n3 = "affine_3d_simd_par4_13k_to_110k";
    let r3 = check_scaling_with_threads(n3, 13_824, 3, cube_setup, run3)?;
    report(&r3, BytesExpectation::MustAllocate)?;
    let ring_run = |p: &AffineTilePlan| p.run_ring(Some(&sched), &k3).map_or(-1, |o| o.corner);
    let nr = "affine_3d_ring_13k_to_110k";
    let ring = check_scaling_with_threads(nr, 13_824, 3, cube_setup, ring_run)?;
    report(&ring, BytesExpectation::MustAllocate)?;
    sched.shutdown();
    let ratio = ring.bytes_ratio.unwrap_or(f64::MAX);
    assert!(ratio <= 5.0, "ring bytes must be O(N^2): {ratio:.2}x");
    let ones = |n: usize| vec![1i64; n];
    let neg = check_scaling("affine_quadratic_negative_control", 512, 2, ones, |x| {
        quadratic(x)
    });
    assert!(matches!(neg, Err(BenchError::WorkLimitExceeded { .. })));
    let zero = check_scaling("affine_zero_alloc_negative_control", 4_096, 2, ones, |x| {
        x.len()
    })?;
    assert!(assert_bytes_ratio(&zero, BytesExpectation::MustAllocate).is_err());
    Ok(())
}

#[test]
fn wave_o22b_affine_nd_suite() -> TestResult {
    certificates()?;
    parity()?;
    negative_controls()?;
    pmu_scaling()
}
