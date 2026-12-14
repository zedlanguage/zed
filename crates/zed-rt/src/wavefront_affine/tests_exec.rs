//! Unit tests for the affine engine's execution paths: scalar / SIMD-strip / ring
//! parity across `1..=8` workers on 1D-4D shapes (identity, greedy-shear, and
//! normal-row skews), deterministic failure ordering, and grid-view accessors.

use super::tests::{LEV_DEPS, TestResult, lev_plan};
use super::*;
use crate::heartbeat::HeartbeatConfig;
use crate::wavefront::CellOutcome;

fn sched(workers: usize) -> HeartbeatScheduler {
    HeartbeatScheduler::new(HeartbeatConfig::with_workers(workers)).expect("scheduler")
}

fn gen_bytes(len: usize, seed: u64) -> Vec<u8> {
    let mut s = seed;
    (0..len)
        .map(|_| {
            s = s.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            b"ACGT"[(s >> 60) as usize & 3]
        })
        .collect()
}

#[derive(Clone, Copy, Default)]
struct LaneIn {
    r: usize,
    c: usize,
    flat: usize,
}

/// Levenshtein over `(m + 1) x (n + 1)` with an explicit SIMD-strip entrypoint.
struct Lev {
    a: Vec<u8>,
    b: Vec<u8>,
    fail_at: Vec<(usize, usize)>,
}

impl Lev {
    fn cell(&self, li: LaneIn, view: &AffineGridView<'_>) -> CellOutcome<i64> {
        if self.fail_at.contains(&(li.r, li.c)) {
            return CellOutcome::FailAtom(7);
        }
        if li.r == 0 || li.c == 0 {
            return CellOutcome::Ok((li.r + li.c) as i64);
        }
        let n1 = self.b.len() + 1;
        let up = view.get_flat(li.flat - n1).unwrap_or(0);
        let left = view.get_flat(li.flat - 1).unwrap_or(0);
        let diag = view.get_flat(li.flat - n1 - 1).unwrap_or(0);
        let cost = i64::from(self.a[li.r - 1] != self.b[li.c - 1]);
        CellOutcome::Ok((up + 1).min(left + 1).min(diag + cost))
    }
}

impl AffineCellKernel for Lev {
    fn eval_cell(
        &self,
        coords: &[usize],
        flat: usize,
        view: &AffineGridView<'_>,
    ) -> CellOutcome<i64> {
        let li = LaneIn {
            r: coords[0],
            c: coords[1],
            flat,
        };
        self.cell(li, view)
    }

    fn eval_strip(
        &self,
        strip: &AffineStrip<'_>,
        view: &AffineGridView<'_>,
        out: &mut [CellOutcome<i64>],
    ) {
        let mut lanes = [LaneIn::default(); AFFINE_MAX_SIMD_LANES];
        for (j, li) in lanes.iter_mut().enumerate().take(strip.lanes) {
            let jj = j as i64;
            li.r = (strip.base[0] as i64 + jj * strip.step[0]) as usize;
            li.c = (strip.base[1] as i64 + jj * strip.step[1]) as usize;
            li.flat = strip.lane_flat(j);
        }
        for (o, &li) in out.iter_mut().zip(&lanes) {
            *o = self.cell(li, view);
        }
    }
}

fn lev_reference(a: &[u8], b: &[u8]) -> Vec<i64> {
    let n1 = b.len() + 1;
    let mut g = vec![0i64; (a.len() + 1) * n1];
    for r in 0..=a.len() {
        for c in 0..=b.len() {
            g[r * n1 + c] = if r == 0 || c == 0 {
                (r + c) as i64
            } else {
                let cost = i64::from(a[r - 1] != b[c - 1]);
                let best = g[(r - 1) * n1 + c].min(g[r * n1 + c - 1]) + 1;
                best.min(g[(r - 1) * n1 + c - 1] + cost)
            };
        }
    }
    g
}

#[test]
fn levenshtein_parity_scalar_strip_ring_and_workers() -> TestResult {
    let lev = Lev {
        a: gen_bytes(70, 3),
        b: gen_bytes(61, 9),
        fail_at: Vec::new(),
    };
    let want = lev_reference(&lev.a, &lev.b);
    for exec in [AffineExecMode::Scalar, AffineExecMode::SimdStrip] {
        for simd in [
            AffineSimdTarget::I64X2,
            AffineSimdTarget::I32X4,
            AffineSimdTarget::AVX2_I32X8,
        ] {
            for workers in [1usize, 2, 4, 8] {
                let policy = AffineTilePolicy::for_threads(workers)
                    .with_exec(exec)
                    .with_simd(simd)
                    .with_min_work_quantum(64);
                let plan = lev_plan(70, 61, &policy);
                let s = sched(workers);
                let out = plan.run(Some(&s), &lev)?;
                assert_eq!(out.grid, want, "workers={workers} exec={exec:?}");
                assert_eq!(out.used_parallel, workers > 1);
                assert_eq!(out.tiles, plan.tile_count());
                let ring = plan.run_ring(Some(&s), &lev)?;
                assert_eq!(ring.corner, want[want.len() - 1]);
                assert_eq!(ring.ring_cells, 3 * 62);
                s.shutdown();
            }
        }
    }
    Ok(())
}

#[test]
fn failure_ordering_matches_point_level_engine() -> TestResult {
    let lev = Lev {
        a: gen_bytes(40, 1),
        b: gen_bytes(40, 2),
        fail_at: vec![(30, 2), (2, 30), (1, 40)],
    };
    let deps: Vec<&[i32]> = LEV_DEPS.to_vec();
    let schedule = HyperplaneSchedule::plan(&[1, 1], &deps)?;
    let hp = crate::wavefront::HyperplanePlan::build(&[41, 41], &schedule)?;
    let mut ws = crate::wavefront::HyperplaneWorkspace::for_plan(&hp);
    let mut grid = vec![0i64; 41 * 41];
    let point_level = hp.execute_coords_with_workspace(None, &mut grid, &mut ws, &|c, _f, _g| {
        if lev.fail_at.contains(&(c[0], c[1])) {
            CellOutcome::FailAtom(7)
        } else {
            CellOutcome::Ok(0)
        }
    });
    let want = Err(WavefrontError::FailureAtom {
        wave: 32,
        cell_idx: 2 * 41 + 30,
        atom_id: 7,
    });
    assert_eq!(point_level, want);
    for workers in [1usize, 2, 8] {
        for exec in [AffineExecMode::Scalar, AffineExecMode::SimdStrip] {
            let policy = AffineTilePolicy::for_threads(workers)
                .with_exec(exec)
                .with_min_work_quantum(16);
            let plan = lev_plan(40, 40, &policy);
            let s = sched(workers);
            assert_eq!(plan.run(Some(&s), &lev).map(|_| ()), want);
            assert_eq!(plan.run_ring(Some(&s), &lev).map(|_| ()), want);
            s.shutdown();
        }
    }
    Ok(())
}

fn hyperplane_reference(
    dims: &[usize],
    normal: &[i64],
    deps: &[&[i32]],
    f: &AffineFn<'_>,
) -> Vec<i64> {
    let schedule = HyperplaneSchedule::plan(normal, deps).expect("schedule");
    let hp = crate::wavefront::HyperplanePlan::build(dims, &schedule).expect("plan");
    let spec = AffineWavefrontSpec::new(dims, normal, deps).expect("spec");
    let mut ws = crate::wavefront::HyperplaneWorkspace::for_plan(&hp);
    let mut grid = vec![0i64; hp.volume()];
    hp.execute_coords_with_workspace(None, &mut grid, &mut ws, &|c, flat, g| {
        let view = RefView {
            spec: &spec,
            grid: g,
        };
        CellOutcome::Ok(f(c, flat, &|q| view.read(q)))
    })
    .expect("reference run");
    grid
}

type AffineFn<'a> = dyn Fn(&[usize], usize, &dyn Fn(&[usize]) -> i64) -> i64 + Sync + 'a;

struct RefView<'a> {
    spec: &'a AffineWavefrontSpec,
    grid: &'a [i64],
}

impl RefView<'_> {
    fn read(&self, q: &[usize]) -> i64 {
        self.spec.flat_index(q).map_or(0, |i| self.grid[i])
    }
}

type CellReader<'a> = &'a dyn Fn(&[usize]) -> i64;
type ParityCase<'a> = (&'a [usize], &'a [i64], Vec<Vec<i32>>);

/// `f(p) = 1 + sum_k f(p - d_k)` (wrapping, out-of-domain reads `0`).
fn sum_cell(deps: &[Vec<i32>]) -> impl Fn(&[usize], usize, CellReader<'_>) -> i64 + Sync + '_ {
    move |c, _flat, read| {
        let mut acc = 1i64;
        let mut q = vec![0usize; c.len()];
        for dep in deps {
            let inside = c.iter().zip(dep).zip(q.iter_mut()).all(|((&x, &d), o)| {
                let v = x as i64 - i64::from(d);
                *o = v.max(0) as usize;
                v >= 0
            });
            if inside {
                acc = acc.wrapping_add(read(&q));
            }
        }
        acc
    }
}

#[test]
fn general_d_parity_skewed_fallback_and_high_dim() -> TestResult {
    let cases: [ParityCase<'_>; 6] = [
        (&[24, 24], &[2, 1], vec![vec![1, 0], vec![1, -1]]),
        (
            &[12, 12, 12],
            &[1, 1, 1],
            vec![vec![1, 0, 0], vec![0, 1, 0], vec![0, 0, 1]],
        ),
        (
            &[10, 10, 10],
            &[2, 1, 1],
            vec![vec![1, 0, -1], vec![0, 1, 0], vec![0, 0, 1]],
        ),
        (
            &[6, 6, 6, 6],
            &[1, 1, 1, 1],
            (0..4)
                .map(|r| (0..4).map(|c| i32::from(r == c)).collect())
                .collect(),
        ),
        (&[16, 16], &[1, 2], vec![vec![-1, 1], vec![0, 1]]),
        (&[50], &[1], vec![vec![1], vec![2]]),
    ];
    for (dims, normal, deps) in &cases {
        let refs: Vec<&[i32]> = deps.iter().map(Vec::as_slice).collect();
        let cell = sum_cell(deps);
        let want = hyperplane_reference(dims, normal, &refs, &cell);
        let kernel = |c: &[usize], flat: usize, v: &AffineGridView<'_>| {
            CellOutcome::Ok(cell(c, flat, &|q| v.get(q).unwrap_or(0)))
        };
        for (workers, exec) in [
            (1, AffineExecMode::Scalar),
            (4, AffineExecMode::SimdStrip),
            (8, AffineExecMode::SimdStrip),
        ] {
            let policy = AffineTilePolicy::for_threads(workers)
                .with_exec(exec)
                .with_min_work_quantum(8);
            let plan = plan_affine_wavefront(dims, normal, &refs, &policy)?;
            let s = sched(workers);
            assert_eq!(
                plan.run(Some(&s), &kernel)?.grid,
                want,
                "dims={dims:?} workers={workers}"
            );
            assert_eq!(plan.run_ring(None, &kernel)?.corner, want[want.len() - 1]);
            s.shutdown();
        }
    }
    Ok(())
}

#[test]
fn ring_parallel_waves_views_and_unit_stride_lanes() -> TestResult {
    let dims = [16usize, 16, 512];
    let deps: [&[i32]; 2] = [&[1, 0, 0], &[0, 1, 0]];
    let kernel = |c: &[usize], flat: usize, v: &AffineGridView<'_>| {
        let up = if c[0] > 0 {
            v.get(&[c[0] - 1, c[1], c[2]]).unwrap_or(0)
        } else {
            0
        };
        let left = if c[1] > 0 {
            v.get_flat(flat - 512).unwrap_or(0)
        } else {
            0
        };
        assert!(v.get_flat(usize::MAX).is_none() && v.get(&[16, 0, 0]).is_none());
        assert!(!v.cells_ptr().is_null() && v.spec().volume() == 16 * 16 * 512);
        CellOutcome::Ok(up.wrapping_add(left).wrapping_add(c[2] as i64 + 1))
    };
    let policy = AffineTilePolicy::for_threads(4).with_min_work_quantum(1 << 20);
    let plan = plan_affine_wavefront(&dims, &[1, 1, 0], &deps, &policy)?;
    assert_eq!(
        plan.strip_plan().map(WavefrontSimdStripPlan::linear_stride),
        Some(1)
    );
    let s = sched(4);
    let full = plan.run(Some(&s), &kernel)?;
    let ring = plan.run_ring(Some(&s), &kernel)?;
    assert!(ring.used_parallel && !full.used_parallel);
    assert_eq!(ring.corner, full.grid[full.grid.len() - 1]);
    assert_eq!((ring.waves, ring.ring_cells), (31, 2 * 16 * 512));
    let ring_kernel = |c: &[usize], _f: usize, v: &AffineGridView<'_>| {
        assert!(v.is_ring());
        CellOutcome::Ok(c.iter().sum::<usize>() as i64)
    };
    assert_eq!(plan.run_ring(None, &ring_kernel)?.corner, 15 + 15 + 511);
    s.shutdown();
    Ok(())
}
