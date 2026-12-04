//! Comprehensive unit, parity, and fail-closed negative tests for `R5-03/ddg-rt-wave`:
//! - Generalized `d`-D hyperplane wavefront scheduling (`wavefront::HyperplaneSchedule`,
//!   `HyperplanePlan`, `HyperplaneWorkspace`, `wavefront_hyperplane_step`,
//!   `wavefront_grid_step_general`),
//! - Scoped `EnterScope`/`LeaveScope`/`Advance` Naiad [`ScopedPathGraph`] and exact
//!   `Delta(C) > 0` cycle rejection,
//! - Static [`FixTerminationWitness`] binding for [`NestedFixRunner`].

#![forbid(unsafe_code)]

use std::collections::{BTreeSet, VecDeque};
use std::error::Error;
use std::hash::{DefaultHasher, Hash, Hasher};

use zed_rt::dbsp::{
    DbspError, FixConfig, FixTerminationWitness, NestedFixRunner, PathGraph, PathSummary,
    ScopedEdgeSummary, ScopedPathGraph, ScopedPathSummary, WaveStamp,
};
use zed_rt::wavefront::{
    CellOutcome, DpDep2D, HyperplanePlan, HyperplaneSchedule, HyperplaneWorkspace, SkewSchedule2D,
    Stencil2DConfig, WavefrontError, edit_distance_memo_pull, plan_wavefront_hyperplane,
    plan_wavefront_skew_2d, wavefront_grid_step, wavefront_grid_step_general,
    wavefront_hyperplane_step, wavefront_stencil_2d_step,
};
use zed_rt::{HeartbeatConfig, HeartbeatScheduler, ZBatch, ZEntry, ZSetError};

type TestResult = Result<(), Box<dyn Error>>;

const VALID_DIGEST: [u8; 32] = [0xA5; 32];

fn entry(k: i64, w: i64) -> ZEntry<i64, ()> {
    ZEntry::new(k, (), w)
}

fn nodes_batch(nodes: &[i64], weight: i64) -> Result<ZBatch<i64, ()>, ZSetError> {
    ZBatch::from_unsorted(nodes.iter().map(|&n| entry(n, weight)))
}

fn batch_lfp(
    seed_batch: &ZBatch<i64, ()>,
    edges: &[(i64, i64)],
) -> Result<ZBatch<i64, ()>, ZSetError> {
    let mut visited: BTreeSet<i64> = BTreeSet::new();
    let mut queue: VecDeque<i64> = VecDeque::new();
    for e in seed_batch.entries() {
        if e.weight > 0 && visited.insert(e.key) {
            queue.push_back(e.key);
        }
    }
    while let Some(u) = queue.pop_front() {
        for &(src, dst) in edges {
            if src == u && visited.insert(dst) {
                queue.push_back(dst);
            }
        }
    }
    ZBatch::from_unsorted(visited.into_iter().map(|k| entry(k, 1)))
}

fn propagate_edges(
    edges: &[(i64, i64)],
    delta: &ZBatch<i64, ()>,
) -> Result<ZBatch<i64, ()>, DbspError> {
    let mut next = Vec::new();
    for e in delta.entries() {
        for &(src, dst) in edges {
            if src == e.key {
                next.push(entry(dst, e.weight));
            }
        }
    }
    Ok(ZBatch::from_unsorted(next)?)
}

#[test]
fn hyperplane_validation_rejects_invalid_and_overflow_cases_fail_closed() -> TestResult {
    assert!(matches!(
        plan_wavefront_hyperplane(&[], &[&[1]]),
        Err(WavefrontError::InvalidHyperplane { .. })
    ));
    assert!(matches!(
        plan_wavefront_hyperplane(&[1, 1], &[]),
        Err(WavefrontError::EmptyDependenceSet)
    ));
    assert!(matches!(
        plan_wavefront_hyperplane(&[1, 1], &[&[1, 0, 0]]),
        Err(WavefrontError::DimensionMismatch {
            expected: 2,
            got: 3
        })
    ));
    assert!(matches!(
        plan_wavefront_hyperplane(&[1, 1], &[&[0, 0]]),
        Err(WavefrontError::NonPositiveHyperplaneStep {
            dep_index: 0,
            dot: 0
        })
    ));
    assert!(matches!(
        plan_wavefront_hyperplane(&[1, 1], &[&[1, 0], &[-2, 1]]),
        Err(WavefrontError::NonPositiveHyperplaneStep {
            dep_index: 1,
            dot: -1
        })
    ));
    assert!(matches!(
        plan_wavefront_hyperplane(&[i64::MAX, 1], &[&[i32::MAX, 0]]),
        Err(WavefrontError::HyperplaneOverflow)
    ));

    let sched = HyperplaneSchedule::plan(&[1, -1], &[&[1, 0], &[0, -1]])?;
    assert_eq!(sched.dims(), 2);
    assert_eq!(sched.normal(), &[1, -1]);
    assert_eq!(sched.min_wave_step(), 1);
    assert_eq!(sched.checked_wave_of(&[3, 5])?, -2);
    assert!(matches!(
        sched.checked_wave_of(&[1]),
        Err(WavefrontError::DimensionMismatch {
            expected: 2,
            got: 1
        })
    ));
    assert!(matches!(
        sched.checked_wave_bounds(&[4]),
        Err(WavefrontError::DimensionMismatch {
            expected: 2,
            got: 1
        })
    ));
    assert!(matches!(
        sched.checked_wave_bounds(&[4, 0]),
        Err(WavefrontError::InvalidHyperplane { .. })
    ));

    let huge_sched = plan_wavefront_hyperplane(&[i64::MAX, i64::MAX], &[&[1, 0]])?;
    assert!(matches!(
        huge_sched.checked_wave_of(&[4, 4]),
        Err(WavefrontError::HyperplaneOverflow)
    ));
    assert!(matches!(
        huge_sched.checked_wave_of(&[usize::MAX, usize::MAX]),
        Err(WavefrontError::HyperplaneOverflow)
    ));
    assert!(matches!(
        huge_sched.checked_wave_bounds(&[4, 4]),
        Err(WavefrontError::HyperplaneOverflow)
    ));
    assert!(matches!(
        huge_sched.checked_wave_bounds(&[usize::MAX, usize::MAX]),
        Err(WavefrontError::HyperplaneOverflow)
    ));
    let neg_huge = plan_wavefront_hyperplane(&[-i64::MAX, -i64::MAX], &[&[-1, 0]])?;
    assert!(matches!(
        neg_huge.checked_wave_bounds(&[4, 4]),
        Err(WavefrontError::HyperplaneOverflow)
    ));
    assert!(matches!(
        neg_huge.checked_wave_bounds(&[usize::MAX, usize::MAX]),
        Err(WavefrontError::HyperplaneOverflow)
    ));
    assert!(matches!(
        HyperplanePlan::build(&[4], &sched),
        Err(WavefrontError::DimensionMismatch {
            expected: 2,
            got: 1
        })
    ));
    let vol_sched = plan_wavefront_hyperplane(&[1, 0], &[&[1, 0]])?;
    assert!(matches!(
        HyperplanePlan::build(&[4, usize::MAX], &vol_sched),
        Err(WavefrontError::HyperplaneOverflow)
    ));
    assert!(matches!(
        wavefront_hyperplane_step(None, &[0, 2], &sched, &mut [0i64; 0], &|_, _, _| {
            CellOutcome::Ok(0)
        }),
        Err(WavefrontError::InvalidHyperplane { .. })
    ));

    // SkewSchedule2D backward compatibility + lift to HyperplaneSchedule.
    let skew = plan_wavefront_skew_2d(&[DpDep2D { di: 1, dj: 0 }, DpDep2D { di: 0, dj: 1 }], 4, 4)?;
    let lifted = skew.to_hyperplane()?;
    assert_eq!(lifted.normal(), &[1, 1]);
    assert_eq!(lifted.min_wave_step(), 1);
    let bad_skew = SkewSchedule2D {
        a: 0,
        b: 1,
        min_wave_step: 1,
        tile_rows: 1,
        tile_cols: 1,
    };
    assert!(matches!(
        bad_skew.to_hyperplane(),
        Err(WavefrontError::InvalidSchedule { .. })
    ));
    Ok(())
}

#[test]
fn hyperplane_2d_cyk_and_skewed_negative_offsets_match_oracle() -> TestResult {
    // Interval / CYK DP: dp[i][j] depends on dp[i + 1][j] (d = [-1, 0]) and
    // dp[i][j - 1] (d = [0, 1]), certified by n = [-1, 1] (w = j - i).
    let n = 10usize;
    let cyk_sched = plan_wavefront_hyperplane(&[-1, 1], &[&[-1, 0], &[0, 1]])?;
    let mut grid = vec![0i64; n * n];
    wavefront_grid_step_general(None, n, n, &cyk_sched, &mut grid, &|i, j, g| {
        if i > j {
            CellOutcome::Ok(0)
        } else if i == j {
            CellOutcome::Ok((i as i64) + 1)
        } else {
            let down = g[(i + 1) * n + j];
            let left = g[i * n + (j - 1)];
            CellOutcome::Ok(down + left)
        }
    })?;
    // Verify against bottom-up interval-length oracle.
    let mut oracle = vec![0i64; n * n];
    for len in 0..n {
        for i in 0..(n - len) {
            let j = i + len;
            oracle[i * n + j] = if len == 0 {
                (i as i64) + 1
            } else {
                oracle[(i + 1) * n + j] + oracle[i * n + (j - 1)]
            };
        }
    }
    assert_eq!(grid, oracle);

    // Skewed 2D dependence d = [-1, 2] (rejected by positive-cone SkewSchedule2D)
    // is validly certified by n = [1, 1] (n . [-1, 2] = 1 >= 1).
    let skew_neg = plan_wavefront_hyperplane(&[1, 1], &[&[-1, 2], &[0, 1]])?;
    let (rows, cols) = (8usize, 12usize);
    let mut g2 = vec![0i64; rows * cols];
    wavefront_grid_step_general(None, rows, cols, &skew_neg, &mut g2, &|r, c, g| {
        let mut v = (r as i64) * 3 + (c as i64) + 1;
        if c >= 1 {
            v += g[r * cols + (c - 1)];
        }
        if r + 1 < rows && c >= 2 {
            v += g[(r + 1) * cols + (c - 2)];
        }
        CellOutcome::Ok(v)
    })?;
    // Verify every cell strictly matches recurrence against final committed grid.
    for r in 0..rows {
        for c in 0..cols {
            let mut exp = (r as i64) * 3 + (c as i64) + 1;
            if c >= 1 {
                exp += g2[r * cols + (c - 1)];
            }
            if r + 1 < rows && c >= 2 {
                exp += g2[(r + 1) * cols + (c - 2)];
            }
            assert_eq!(g2[r * cols + c], exp);
        }
    }

    // Error paths on wavefront_grid_step_general.
    let sched_3d = plan_wavefront_hyperplane(&[1, 1, 1], &[&[1, 0, 0]])?;
    assert!(matches!(
        wavefront_grid_step_general(None, 2, 2, &sched_3d, &mut [0i64; 4], &|_, _, _| {
            CellOutcome::Ok(0)
        }),
        Err(WavefrontError::DimensionMismatch {
            expected: 2,
            got: 3
        })
    ));
    assert!(matches!(
        wavefront_grid_step_general(None, 0, 2, &cyk_sched, &mut [0i64; 0], &|_, _, _| {
            CellOutcome::Ok(0)
        }),
        Err(WavefrontError::InvalidGridDims { rows: 0, cols: 2 })
    ));
    assert!(matches!(
        wavefront_grid_step_general(None, 2, 2, &cyk_sched, &mut [0i64; 3], &|_, _, _| {
            CellOutcome::Ok(0)
        }),
        Err(WavefrontError::InvalidGridDims { rows: 2, cols: 2 })
    ));
    assert!(matches!(
        wavefront_grid_step_general(
            None,
            usize::MAX,
            2,
            &cyk_sched,
            &mut [0i64; 0],
            &|_, _, _| { CellOutcome::Ok(0) }
        ),
        Err(WavefrontError::InvalidGridDims { .. })
    ));
    let ovf_2d = plan_wavefront_hyperplane(&[i64::MAX, i64::MAX], &[&[1, 0]])?;
    assert!(matches!(
        wavefront_grid_step_general(None, 2, 2, &ovf_2d, &mut [0i64; 4], &|_, _, _| {
            CellOutcome::Ok(0)
        }),
        Err(WavefrontError::HyperplaneOverflow)
    ));

    // Exercise parallel wavefront_grid_step (`coords.len() >= 64`) + failure atom + 2D stencil fails.
    let hb = HeartbeatScheduler::new(HeartbeatConfig::deterministic(2, 16))?;
    let skew_par =
        plan_wavefront_skew_2d(&[DpDep2D { di: 1, dj: 0 }, DpDep2D { di: 0, dj: 1 }], 8, 8)?;
    let mut big_grid = vec![0i64; 68 * 68];
    wavefront_grid_step(Some(&hb), 68, 68, skew_par, &mut big_grid, &|r, c, g| {
        if r == 0 || c == 0 {
            CellOutcome::Ok((r + c) as i64)
        } else {
            CellOutcome::Ok(g[(r - 1) * 68 + c].min(g[r * 68 + (c - 1)]) + 1)
        }
    })?;
    assert_eq!(big_grid[67 * 68 + 67], 134);
    let par_fail = wavefront_grid_step(Some(&hb), 68, 68, skew_par, &mut big_grid, &|r, c, _| {
        if r == 30 && c == 34 {
            CellOutcome::FailAtom(404)
        } else {
            CellOutcome::Ok(1)
        }
    });
    assert!(matches!(
        par_fail,
        Err(WavefrontError::FailureAtom { atom_id: 404, .. })
    ));
    let st_cfg = Stencil2DConfig {
        rows: 5,
        cols: 5,
        top_halo: 1,
        bottom_halo: 1,
        left_halo: 1,
        right_halo: 1,
    };
    let prev = vec![1i64; 25];
    let mut next = vec![0i64; 25];
    assert!(matches!(
        wavefront_stencil_2d_step(
            None,
            st_cfg,
            0,
            &prev,
            &mut next,
            &|r, c, _| if r == 0 && c == 2 {
                CellOutcome::FailAtom(7)
            } else {
                CellOutcome::Ok(1)
            },
            &|r, c, _| if r == 2 && c == 2 {
                CellOutcome::FailAtom(9)
            } else {
                CellOutcome::Ok(1)
            },
        ),
        Err(WavefrontError::FailureAtom {
            wave: 0,
            cell_idx: 2,
            atom_id: 7
        })
    ));
    assert!(matches!(
        wavefront_stencil_2d_step(
            None,
            st_cfg,
            1,
            &prev,
            &mut next,
            &|_, _, _| CellOutcome::Ok(1),
            &|r, c, _| if r == 2 && c == 3 {
                CellOutcome::FailAtom(11)
            } else {
                CellOutcome::Ok(1)
            },
        ),
        Err(WavefrontError::FailureAtom {
            wave: 1,
            cell_idx: 13,
            atom_id: 11
        })
    ));
    assert_eq!(edit_distance_memo_pull(b"kitten", b"sitting"), 3);
    // Exercise derived Clone/Debug/PartialEq/Hash traits on Stencil2DConfig, HyperplaneSchedule,
    // HyperplanePlan, and HyperplaneWorkspace so trait impls are verified end-to-end.
    let st_diff = Stencil2DConfig { rows: 6, ..st_cfg };
    assert_eq!(st_cfg, st_cfg);
    assert_ne!(st_cfg, st_diff);
    assert!(!format!("{st_cfg:?}").is_empty());
    let mut h1 = DefaultHasher::new();
    let mut h2 = DefaultHasher::new();
    st_cfg.hash(&mut h1);
    st_cfg.hash(&mut h2);
    assert_eq!(h1.finish(), h2.finish());

    let sched_clone = cyk_sched.clone();
    assert_eq!(cyk_sched, sched_clone);
    assert!(!format!("{cyk_sched:?}").is_empty());
    let mut h3 = DefaultHasher::new();
    cyk_sched.hash(&mut h3);
    assert_ne!(h3.finish(), 0);
    let plan_dbg = HyperplanePlan::build(&[3, 3], &cyk_sched)?;
    assert_eq!(plan_dbg, plan_dbg.clone());
    assert!(!format!("{plan_dbg:?}").is_empty());
    let ws_dbg = HyperplaneWorkspace::<i64>::for_plan(&plan_dbg);
    assert_eq!(ws_dbg.capacity_cells(), ws_dbg.clone().capacity_cells());
    assert!(!format!("{ws_dbg:?}").is_empty());
    hb.shutdown();
    Ok(())
}

#[test]
fn hyperplane_3d_sparse_radix_parallel_parity_and_first_fail() -> TestResult {
    // 3D skewed stencil with negative middle normal weight n = [2, -1, 1]:
    // deps: [1, 1, 0] (dot=1), [0, -1, 0] (dot=1), [0, 0, 1] (dot=1).
    let dims = [6usize, 7, 8];
    let sched_3d = plan_wavefront_hyperplane(&[2, -1, 1], &[&[1, 1, 0], &[0, -1, 0], &[0, 0, 1]])?;
    let plan = HyperplanePlan::build(&dims, &sched_3d)?;
    assert_eq!(plan.dims(), &dims);
    assert_eq!(plan.strides(), &[56, 8, 1]);
    assert_eq!(plan.normal(), &[2, -1, 1]);
    assert_eq!(plan.min_wave_step(), 1);
    assert_eq!(plan.volume(), 336);
    assert!(plan.wave_count() > 0 && plan.max_wave_len() > 0);
    assert!(plan.wave_slice(plan.wave_count()).is_none());
    let (w0, first_cells) = plan.wave_slice(0).ok_or("missing wave 0")?;
    assert_eq!(w0, -6); // min wave at (0, 6, 0): 2*0 - 6 + 0 = -6
    assert_eq!(first_cells, &[plan.flat_index(&[0, 6, 0]).ok_or("idx")?]);
    assert_eq!(plan.flat_index(&[0, 0]), None);
    assert_eq!(plan.flat_index(&[6, 0, 0]), None);
    let mut dec = [0usize; 3];
    plan.decode_coords(first_cells[0], &mut dec)?;
    assert_eq!(dec, [0, 6, 0]);
    assert!(matches!(
        plan.decode_coords(0, &mut [0usize; 2]),
        Err(WavefrontError::DimensionMismatch {
            expected: 3,
            got: 2
        })
    ));
    assert!(matches!(
        plan.decode_coords(plan.volume(), &mut dec),
        Err(WavefrontError::InvalidHyperplane { .. })
    ));

    let eval_3d = |coords: &[usize], _flat: usize, g: &[i64]| -> CellOutcome<i64> {
        let (x, y, z) = (coords[0], coords[1], coords[2]);
        let mut acc = (x as i64) * 11 + (y as i64) * 5 + (z as i64) + 1;
        if x >= 1 && y >= 1 {
            acc = acc.wrapping_add(g[(x - 1) * 56 + (y - 1) * 8 + z]);
        }
        if y + 1 < dims[1] {
            acc = acc.wrapping_add(g[x * 56 + (y + 1) * 8 + z]);
        }
        if z >= 1 {
            acc = acc.wrapping_add(g[x * 56 + y * 8 + (z - 1)]);
        }
        CellOutcome::Ok(acc)
    };

    let mut seq_grid = vec![0i64; plan.volume()];
    wavefront_hyperplane_step(None, &dims, &sched_3d, &mut seq_grid, &eval_3d)?;

    // Parallel multi-worker parity across 4 workers with pre-allocated workspace.
    let hb = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 16))?;
    let mut par_grid = vec![0i64; plan.volume()];
    let mut ws = HyperplaneWorkspace::<i64>::new(0);
    assert_eq!(ws.capacity_cells(), 0);
    plan.execute_coords_with_workspace(Some(&hb), &mut par_grid, &mut ws, &eval_3d)?;
    assert!(ws.capacity_cells() >= plan.max_wave_len());
    assert_eq!(seq_grid, par_grid);

    // Deterministic lexicographically first failure precedence across workers.
    let mut fail_seq = vec![0i64; plan.volume()];
    let mut fail_par = vec![0i64; plan.volume()];
    let eval_fail = |flat: usize, _g: &[i64]| -> CellOutcome<i64> {
        if flat % 17 == 5 {
            CellOutcome::FailAtom(900 + (flat as u32 % 13))
        } else {
            CellOutcome::Ok(flat as i64)
        }
    };
    let e_seq = plan.execute_with_workspace(None, &mut fail_seq, &mut ws, &eval_fail);
    let e_par = plan.execute_with_workspace(Some(&hb), &mut fail_par, &mut ws, &eval_fail);
    assert!(matches!(e_seq, Err(WavefrontError::FailureAtom { .. })));
    assert_eq!(e_seq, e_par);
    hb.shutdown();

    // Buffer length mismatch fails closed.
    assert!(matches!(
        plan.execute_with_workspace(None, &mut [0i64; 3], &mut ws, &eval_fail),
        Err(WavefrontError::InvalidHyperplane { .. })
    ));

    // Sparse huge normal triggers LSD radix path (w_span >> 2 * volume, zero empty waves!).
    let sparse_sched = plan_wavefront_hyperplane(&[1_000_003, -7, 13], &[&[1, 0, 0], &[0, 0, 1]])?;
    let sparse_plan = HyperplanePlan::build(&[4, 5, 6], &sparse_sched)?;
    assert_eq!(sparse_plan.volume(), 120);
    let mut total_cells = 0usize;
    let mut prev_w = i64::MIN;
    for idx in 0..sparse_plan.wave_count() {
        let (w, cells) = sparse_plan.wave_slice(idx).ok_or("sparse slice")?;
        assert!(!cells.is_empty());
        assert!(w > prev_w);
        prev_w = w;
        total_cells += cells.len();
    }
    assert_eq!(total_cells, 120);

    // >8D coordinate fallback path (9D unit cube of volume 2^9 = 512? Use 2x2x2x1x1x1x1x1x2 = 16).
    let d9_dims = [2, 2, 2, 1, 1, 1, 1, 1, 2];
    let d9_sched = plan_wavefront_hyperplane(
        &[1, 1, 1, 1, 1, 1, 1, 1, 1],
        &[&[1, 0, 0, 0, 0, 0, 0, 0, 0]],
    )?;
    let mut d9_grid = vec![0i64; 16];
    wavefront_hyperplane_step(None, &d9_dims, &d9_sched, &mut d9_grid, &|coords, _, _| {
        CellOutcome::Ok(coords.iter().sum::<usize>() as i64)
    })?;
    assert_eq!(d9_grid[15], 4);
    Ok(())
}

#[test]
fn scoped_naiad_path_graph_accepts_valid_nested_and_rejects_zero_progress_cycles() -> TestResult {
    // 1. Single-edge and composed summary homomorphism: apply(p2, apply(p1, s)) == apply(p1;p2, s).
    let s0 = WaveStamp::root(5);
    let e_enter = ScopedEdgeSummary::EnterScope;
    let e_adv1 = ScopedEdgeSummary::Advance {
        scope_level: 1,
        delta: 3,
    };
    let e_leave = ScopedEdgeSummary::LeaveScope;
    let e_adv0 = ScopedEdgeSummary::Advance {
        scope_level: 0,
        delta: 2,
    };
    let s1 = e_enter.apply(&s0)?;
    assert_eq!(s1, WaveStamp::new(5, vec![0]));
    let s2 = e_adv1.apply(&s1)?;
    assert_eq!(s2, WaveStamp::new(5, vec![3]));
    let s3 = e_leave.apply(&s2)?;
    assert_eq!(s3, WaveStamp::root(5));
    let s4 = e_adv0.apply(&s3)?;
    assert_eq!(s4, WaveStamp::root(7));
    assert_eq!(ScopedEdgeSummary::Zero.apply(&s0)?, s0);

    let p_enter = ScopedPathSummary::from_edge(0, e_enter)?;
    let p_adv1 = ScopedPathSummary::from_edge(1, e_adv1)?;
    let p_leave = ScopedPathSummary::from_edge(1, e_leave)?;
    let p_adv0 = ScopedPathSummary::from_edge(0, e_adv0)?;
    let p_zero = ScopedPathSummary::from_edge(0, ScopedEdgeSummary::Zero)?;
    assert!(!p_zero.is_strictly_positive_cycle());

    let p_in = p_enter.compose(&p_adv1)?;
    assert_eq!(p_in.in_depth(), 0);
    assert_eq!(p_in.out_depth(), 1);
    assert_eq!(p_in.min_depth(), 0);
    assert_eq!(p_in.prefix_deltas(), &[0]);
    assert_eq!(p_in.suffix_values(), &[3]);
    assert_eq!(p_in.apply(&s0)?, s2);
    let p_roundtrip = p_in.compose(&p_leave)?;
    assert_eq!(p_roundtrip.apply(&s0)?, s0);
    assert!(!p_roundtrip.is_strictly_positive_cycle());
    let p_pos_cycle = p_roundtrip.compose(&p_adv0)?;
    assert_eq!(p_pos_cycle.apply(&s0)?, s4);
    assert!(p_pos_cycle.is_strictly_positive_cycle());

    // Dominance across mixed min_depth (reset suffix 0 dominates additive delta >= 0).
    let id1 = ScopedPathSummary::identity(1);
    let reset1 = ScopedPathSummary::leave_scope(1)?.compose(&ScopedPathSummary::enter_scope(0))?;
    assert!(reset1.dominates(&id1));
    assert!(!id1.dominates(&reset1));
    let reset1_hi = reset1.compose(&ScopedPathSummary::advance(1, 1, 2)?)?;
    assert!(reset1.dominates(&reset1_hi));
    assert!(!reset1_hi.dominates(&reset1));
    assert!(!reset1_hi.dominates(&id1));
    let adv0_1 = ScopedPathSummary::advance(1, 0, 1)?;
    assert!(id1.dominates(&adv0_1));
    assert!(!adv0_1.dominates(&id1));
    assert!(!p_enter.dominates(&id1));

    // Error checks on summaries and edges.
    assert!(ScopedEdgeSummary::LeaveScope.apply(&s0).is_err());
    assert!(
        ScopedEdgeSummary::Advance {
            scope_level: 1,
            delta: 1
        }
        .apply(&s0)
        .is_err()
    );
    assert!(
        ScopedEdgeSummary::Advance {
            scope_level: 0,
            delta: 1
        }
        .apply(&WaveStamp::root(u64::MAX))
        .is_err()
    );
    assert!(
        ScopedEdgeSummary::Advance {
            scope_level: 1,
            delta: 1
        }
        .apply(&WaveStamp::new(0, vec![u64::MAX]))
        .is_err()
    );
    assert!(ScopedPathSummary::advance(0, 1, 1).is_err());
    assert!(ScopedPathSummary::leave_scope(0).is_err());
    assert!(p_enter.compose(&p_adv0).is_err());
    assert!(p_adv1.apply(&s0).is_err());
    assert!(
        ScopedPathSummary::advance(0, 0, u64::MAX)?
            .compose(&p_adv0)
            .is_err()
    );
    assert!(
        ScopedPathSummary::enter_scope(0)
            .compose(&ScopedPathSummary::advance(1, 1, u64::MAX)?)?
            .compose(&ScopedPathSummary::advance(1, 1, 1)?)
            .is_err()
    );
    assert!(p_adv0.apply(&WaveStamp::root(u64::MAX)).is_err());
    assert!(p_adv1.apply(&WaveStamp::new(0, vec![u64::MAX])).is_err());

    // 2. CRITICAL NAIAD COUNTEREXAMPLE: depth-0 cycle entering depth 1, advancing ONLY
    //    depth 1, and leaving back to depth 0 has Delta(C) == 0 -> MUST BE REJECTED!
    let mut bad_outer = ScopedPathGraph::new(vec![0, 1, 1]);
    assert_eq!(bad_outer.node_count(), 3);
    assert_eq!(bad_outer.node_depth(1), Some(1));
    assert_eq!(bad_outer.node_depth(9), None);
    bad_outer.add_edge(0, 1, ScopedEdgeSummary::EnterScope)?;
    bad_outer.add_edge(
        1,
        2,
        ScopedEdgeSummary::Advance {
            scope_level: 1,
            delta: 1,
        },
    )?;
    bad_outer.add_edge(2, 0, ScopedEdgeSummary::LeaveScope)?;
    assert!(matches!(
        bad_outer.validate_cycles(),
        Err(DbspError::InvalidWaveOrder { .. })
    ));
    assert!(bad_outer.compute_all_pairs().is_err());

    // 3. Depth-1 cycle entering depth 2, advancing only depth 2, leaving to depth 1 -> REJECTED!
    let mut bad_nested = ScopedPathGraph::new(vec![0, 1, 2, 2]);
    bad_nested.add_edge(0, 1, ScopedEdgeSummary::EnterScope)?;
    bad_nested.add_edge(1, 2, ScopedEdgeSummary::EnterScope)?;
    bad_nested.add_edge(
        2,
        3,
        ScopedEdgeSummary::Advance {
            scope_level: 2,
            delta: 1,
        },
    )?;
    bad_nested.add_edge(3, 1, ScopedEdgeSummary::LeaveScope)?;
    assert!(bad_nested.validate_cycles().is_err());

    // 4. Zero self-loop -> REJECTED!
    let mut self_loop = ScopedPathGraph::new(vec![0]);
    self_loop.add_edge(0, 0, ScopedEdgeSummary::Zero)?;
    assert!(self_loop.validate_cycles().is_err());

    // 5. VALID nested graph: depth 0 outer z^-1 cycle + depth 1 inner fix cycle + depth 2 sub-fix!
    let mut valid = ScopedPathGraph::new(vec![0, 1, 2, 2, 1, 0]);
    valid.add_edge(0, 1, ScopedEdgeSummary::EnterScope)?;
    valid.add_edge(1, 2, ScopedEdgeSummary::EnterScope)?;
    valid.add_edge(
        2,
        3,
        ScopedEdgeSummary::Advance {
            scope_level: 2,
            delta: 1,
        },
    )?;
    valid.add_edge(3, 2, ScopedEdgeSummary::Zero)?; // depth-2 inner fix cycle (valid!)
    valid.add_edge(3, 4, ScopedEdgeSummary::LeaveScope)?;
    valid.add_edge(
        4,
        1,
        ScopedEdgeSummary::Advance {
            scope_level: 1,
            delta: 1,
        },
    )?; // depth-1 fix cycle (valid!)
    valid.add_edge(4, 5, ScopedEdgeSummary::LeaveScope)?;
    valid.add_edge(
        5,
        0,
        ScopedEdgeSummary::Advance {
            scope_level: 0,
            delta: 1,
        },
    )?; // depth-0 delay cycle (valid!)
    valid.validate_cycles()?;
    let pairs = valid.compute_all_pairs()?;
    assert!(!pairs[0][5].is_empty());
    assert_eq!(
        pairs[0][5][0].apply(&WaveStamp::root(10))?,
        WaveStamp::root(10)
    );
    assert_eq!(
        pairs[0][2][0].apply(&WaveStamp::root(10))?,
        WaveStamp::new(10, vec![0, 0])
    );

    // Empty graph and edge-insertion validation errors.
    ScopedPathGraph::new(Vec::new()).validate_cycles()?;
    let mut err_g = ScopedPathGraph::new(vec![0, 1]);
    assert!(err_g.add_edge(5, 0, ScopedEdgeSummary::Zero).is_err());
    assert!(err_g.add_edge(0, 5, ScopedEdgeSummary::Zero).is_err());
    assert!(err_g.add_edge(0, 1, ScopedEdgeSummary::Zero).is_err());
    assert!(err_g.add_edge(0, 0, ScopedEdgeSummary::EnterScope).is_err());
    assert!(err_g.add_edge(0, 0, ScopedEdgeSummary::LeaveScope).is_err());

    // Fixed-depth PathGraph::validate_cycles / to_scoped integration.
    let mut pg = PathGraph::new(3, 1);
    pg.add_edge(0, 1, PathSummary::epoch_step(1, 1))?;
    pg.add_edge(1, 2, PathSummary::inner_step(1, 0, 1)?)?;
    pg.add_edge(2, 0, PathSummary::zero(1))?;
    pg.validate_cycles()?;
    let mut pg_bad = PathGraph::new(2, 0);
    pg_bad.add_edge(0, 1, PathSummary::zero(0))?;
    pg_bad.add_edge(1, 0, PathSummary::zero(0))?;
    assert!(pg_bad.validate_cycles().is_err());

    // Multi-axis PathSummary parity across PathGraph::to_scoped() (preserves EVERY non-zero axis!).
    let mut pg_multi = PathGraph::new(3, 2);
    pg_multi.add_edge(
        0,
        1,
        PathSummary {
            epoch_delta: 1,
            coord_deltas: vec![2, 3],
        },
    )?;
    pg_multi.add_edge(
        1,
        2,
        PathSummary {
            epoch_delta: 0,
            coord_deltas: vec![1, 2],
        },
    )?;
    pg_multi.add_edge(2, 0, PathSummary::zero(2))?;
    pg_multi.validate_cycles()?;
    let orig_pairs = pg_multi.compute_all_pairs()?;
    let scoped_multi = pg_multi.to_scoped()?;
    scoped_multi.validate_cycles()?;
    let scoped_pairs = scoped_multi.compute_all_pairs()?;
    let sample = WaveStamp::new(10, vec![5, 7]);
    for u in 0..3 {
        for v in 0..3 {
            let orig_out: Vec<WaveStamp> = orig_pairs[u][v]
                .iter()
                .map(|p| p.apply(&sample))
                .collect::<Result<_, _>>()?;
            let scoped_out: Vec<WaveStamp> = scoped_pairs[u][v]
                .iter()
                .map(|p| p.apply(&sample))
                .collect::<Result<_, _>>()?;
            assert_eq!(
                orig_out, scoped_out,
                "multi-axis parity mismatch ({u}->{v})"
            );
        }
    }
    assert_eq!(
        scoped_pairs[0][1][0].apply(&sample)?,
        WaveStamp::new(11, vec![7, 10])
    );
    assert_eq!(
        scoped_pairs[0][2][0].apply(&sample)?,
        WaveStamp::new(11, vec![8, 12])
    );
    Ok(())
}

#[test]
fn nested_fix_static_witness_verification_and_cyclic_retraction_parity() -> TestResult {
    // 1. All invalid witnesses MUST fail closed!
    let zero_digest = [0u8; 32];
    let bad_witnesses = [
        FixTerminationWitness::Unverified,
        FixTerminationWitness::FiniteLattice {
            max_height: 0,
            monotone_proved: true,
            cert_digest: VALID_DIGEST,
        },
        FixTerminationWitness::FiniteLattice {
            max_height: 8,
            monotone_proved: false,
            cert_digest: VALID_DIGEST,
        },
        FixTerminationWitness::FiniteLattice {
            max_height: 8,
            monotone_proved: true,
            cert_digest: zero_digest,
        },
        FixTerminationWitness::WellFoundedRank {
            max_rank: 0,
            min_decrease: 1,
            monotone_proved: true,
            cert_digest: VALID_DIGEST,
        },
        FixTerminationWitness::WellFoundedRank {
            max_rank: 10,
            min_decrease: 0,
            monotone_proved: true,
            cert_digest: VALID_DIGEST,
        },
        FixTerminationWitness::WellFoundedRank {
            max_rank: 10,
            min_decrease: 2,
            monotone_proved: false,
            cert_digest: VALID_DIGEST,
        },
        FixTerminationWitness::WellFoundedRank {
            max_rank: 10,
            min_decrease: 2,
            monotone_proved: true,
            cert_digest: zero_digest,
        },
        FixTerminationWitness::StrictContraction {
            initial_diameter: 0,
            min_step: 1,
            cert_digest: VALID_DIGEST,
        },
        FixTerminationWitness::StrictContraction {
            initial_diameter: 8,
            min_step: 0,
            cert_digest: VALID_DIGEST,
        },
        FixTerminationWitness::StrictContraction {
            initial_diameter: 8,
            min_step: 2,
            cert_digest: zero_digest,
        },
        FixTerminationWitness::ExplicitFuel { fuel: 0 },
    ];
    for w in bad_witnesses {
        assert_eq!(w.step_bound(), None);
        assert!(FixConfig::with_witness(16, w).is_err());
    }
    assert!(
        FixConfig::with_witness(
            0,
            FixTerminationWitness::FiniteLattice {
                max_height: 4,
                monotone_proved: true,
                cert_digest: VALID_DIGEST,
            }
        )
        .is_err()
    );

    // Direct struct literal bypass with Unverified MUST fail closed on new_verified AND step_wave!
    let forged = FixConfig {
        max_steps: 16,
        witness: FixTerminationWitness::Unverified,
    };
    assert!(NestedFixRunner::<i64, ()>::new_verified(forged).is_err());
    let mut bypassed = NestedFixRunner::<i64, ()>::new(forged);
    assert!(
        bypassed
            .step_wave(WaveStamp::root(0), &ZBatch::empty(), |_, _, _| {
                Ok(ZBatch::empty())
            })
            .is_err()
    );
    assert_eq!(bypassed.last_outer_stamp(), None);

    // 2. Valid WellFoundedRank and StrictContraction step bounds + effective capping.
    let w_rank = FixTerminationWitness::WellFoundedRank {
        max_rank: 7,
        min_decrease: 2,
        monotone_proved: true,
        cert_digest: VALID_DIGEST,
    };
    assert_eq!(w_rank.step_bound(), Some(4)); // ceil(7 / 2) = 4
    let cfg_rank = FixConfig::with_witness(100, w_rank)?;
    assert_eq!(cfg_rank.validate_witness()?, 4);

    let w_contract = FixTerminationWitness::StrictContraction {
        initial_diameter: 9,
        min_step: 4,
        cert_digest: VALID_DIGEST,
    };
    assert_eq!(w_contract.step_bound(), Some(3)); // ceil(9 / 4) = 3
    let cfg_contract = FixConfig::with_witness(10, w_contract)?;
    let mut runner_c = NestedFixRunner::<i64, ()>::new_verified(cfg_contract)?;
    assert_eq!(runner_c.witness(), w_contract);
    // Witness bound (3) is enforced even though max_steps = 10; strong exception safety holds!
    let err = runner_c.step_wave(
        WaveStamp::root(0),
        &ZBatch::singleton(0, (), 1),
        |_, _, d| {
            let next = d.entries().iter().map(|e| entry(e.key + 1, e.weight));
            Ok(ZBatch::from_unsorted(next)?)
        },
    );
    assert_eq!(err, Err(DbspError::FixFuelExhausted { max_steps: 3 }));
    assert!(runner_c.is_empty());
    assert_eq!(runner_c.last_outer_stamp(), None);

    // 3. Exact cyclic retraction parity I(Q^Δ(D(s))) == batch_lfp(s) under FiniteLattice witness!
    let edges: &[(i64, i64)] = &[(1, 2), (2, 3), (3, 1), (2, 4), (4, 5)];
    let w_lat = FixTerminationWitness::FiniteLattice {
        max_height: 16,
        monotone_proved: true,
        cert_digest: VALID_DIGEST,
    };
    let mut runner = NestedFixRunner::<i64, ()>::new_verified(FixConfig::with_witness(32, w_lat)?)?;
    let mut cur_seeds = ZBatch::<i64, ()>::empty();
    let mut integrated = ZBatch::<i64, ()>::empty();
    let deltas = [
        nodes_batch(&[1], 1)?,
        nodes_batch(&[4], 1)?,
        nodes_batch(&[1], -1)?,
        nodes_batch(&[4], -1)?,
    ];
    for (wave, delta) in deltas.into_iter().enumerate() {
        cur_seeds = cur_seeds.add(&delta)?;
        let out = runner.step_wave(WaveStamp::root(wave as u64), &delta, |_, _, d| {
            propagate_edges(edges, d)
        })?;
        integrated = integrated.add(&out.delta_out)?;
        let oracle = batch_lfp(&cur_seeds, edges)?;
        assert_eq!(integrated, oracle);
        assert_eq!(runner.distinct_snapshot(), oracle);
    }
    assert!(runner.is_empty());
    Ok(())
}
