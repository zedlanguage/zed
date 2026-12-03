//! Parity, dependence-vector validation, boundary-unswitched tiling, deterministic
//! multi-worker failure-atom precedence, and RC zero-leak tests for
//! `zed-rt::wavefront` (`R4-01b/par-seq-upd`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::time::Duration;

use zed_rt::{
    CellOutcome, DpDep2D, HeartbeatConfig, HeartbeatScheduler, OwnedWord, RankPatchOutcome, RtHeap,
    Stencil2DConfig, StencilDep1D, StencilRing1D, WavefrontError, Word, edit_distance_memo_pull,
    edit_distance_wavefront, par_patch_pvec_owned, par_seq_update, par_stencil_1d_step_unswitched,
    plan_wavefront_skew_2d, tile_middle_unswitch_boundaries, tile_middle_unswitch_boundaries_2d,
    validate_stencil_deps_1d, wavefront_grid_step, wavefront_stencil_2d_step,
};

type TestResult = Result<(), Box<dyn Error>>;

fn make_sched(workers: usize) -> Result<HeartbeatScheduler, Box<dyn Error>> {
    Ok(HeartbeatScheduler::new(HeartbeatConfig::deterministic(
        workers, 1,
    ))?)
}

#[test]
fn dependence_validation_skewing_and_unswitched_tiling() -> TestResult {
    // 1. Valid 1D temporal stencil dependences (including multi-frame dt=2 lookback).
    let heat_deps = [
        StencilDep1D { dt: 1, dx: -1 },
        StencilDep1D { dt: 1, dx: 0 },
        StencilDep1D { dt: 1, dx: 1 },
    ];
    let halo = validate_stencil_deps_1d(&heat_deps)?;
    assert_eq!(halo.max_lookback, 1);
    assert_eq!(halo.left_halo, 1);
    assert_eq!(halo.right_halo, 1);

    let wide_deps = [
        StencilDep1D { dt: 2, dx: -2 },
        StencilDep1D { dt: 1, dx: 3 },
    ];
    let wide_halo = validate_stencil_deps_1d(&wide_deps)?;
    assert_eq!(wide_halo.max_lookback, 2);
    assert_eq!(wide_halo.left_halo, 2);
    assert_eq!(wide_halo.right_halo, 3);

    // 2. Fail-closed 1D negative controls: empty, cyclic dt=0, forward dt=-1.
    assert!(matches!(
        validate_stencil_deps_1d(&[]),
        Err(WavefrontError::EmptyDependenceSet)
    ));
    assert!(matches!(
        validate_stencil_deps_1d(&[StencilDep1D { dt: 0, dx: -1 }]),
        Err(WavefrontError::NonPositiveTimeDependence { dt: 0, dx: -1 })
    ));
    assert!(matches!(
        validate_stencil_deps_1d(&[StencilDep1D { dt: -1, dx: 0 }]),
        Err(WavefrontError::NonPositiveTimeDependence { dt: -1, dx: 0 })
    ));

    // 3. 2D DP skew hyperplane proofs: classic edit distance & skewed negative-dj stencil.
    let edit_deps = [
        DpDep2D { di: 1, dj: 0 },
        DpDep2D { di: 0, dj: 1 },
        DpDep2D { di: 1, dj: 1 },
    ];
    let edit_sched = plan_wavefront_skew_2d(&edit_deps, 8, 8)?;
    assert_eq!(
        (edit_sched.a, edit_sched.b, edit_sched.min_wave_step),
        (1, 1, 1)
    );
    assert_eq!(edit_sched.total_waves(0, 5), 0);
    assert_eq!(edit_sched.total_waves(4, 5), 8);

    // Skewed dependence (1, -2) requires a >= ceil((1 - (-2)) / 1) = 3 so 3*1 + 1*(-2) = 1 >= 1!
    let skewed_deps = [
        DpDep2D { di: 1, dj: -2 },
        DpDep2D { di: 1, dj: 0 },
        DpDep2D { di: 0, dj: 1 },
    ];
    let skewed = plan_wavefront_skew_2d(&skewed_deps, 4, 4)?;
    assert_eq!((skewed.a, skewed.b, skewed.min_wave_step), (3, 1, 1));
    for d in skewed_deps {
        assert!(skewed.a * i64::from(d.di) + skewed.b * i64::from(d.dj) >= 1);
    }

    // 4. Fail-closed 2D negative controls: empty, zero tile, cyclic (0,0), backward (-1,0), (0,-1).
    assert!(matches!(
        plan_wavefront_skew_2d(&[], 4, 4),
        Err(WavefrontError::EmptyDependenceSet)
    ));
    assert!(matches!(
        plan_wavefront_skew_2d(&edit_deps, 0, 4),
        Err(WavefrontError::InvalidTileSize { tile_size: 0 })
    ));
    assert!(matches!(
        plan_wavefront_skew_2d(&edit_deps, 4, 0),
        Err(WavefrontError::InvalidTileSize { tile_size: 0 })
    ));
    for bad in [
        DpDep2D { di: 0, dj: 0 },
        DpDep2D { di: -1, dj: 1 },
        DpDep2D { di: 0, dj: -1 },
    ] {
        assert!(matches!(
            plan_wavefront_skew_2d(&[bad], 4, 4),
            Err(WavefrontError::IllegalDpDependence { .. })
        ));
    }

    // 5. Three-region boundary-unswitched tiling exact partition invariants.
    for len in [0usize, 1, 2, 3, 5, 16, 128] {
        let r = tile_middle_unswitch_boundaries(len, 2, 1);
        assert_eq!(r.left.start, 0);
        assert_eq!(r.left.end, r.middle.start);
        assert_eq!(r.middle.end, r.right.start);
        assert_eq!(r.right.end, len);
        for i in r.middle.clone() {
            assert!(i >= 2 && i + 1 < len);
        }
    }
    let r2 = tile_middle_unswitch_boundaries_2d(10, 12, 1, 1, 2, 2);
    assert_eq!(r2.rows.middle, 1..9);
    assert_eq!(r2.cols.middle, 2..10);
    Ok(())
}

#[test]
fn multiworker_par_seq_update_and_stencil_ring_parity_and_failures() -> TestResult {
    let n = 192usize;
    let mut seq_out = vec![0i64; n];
    par_seq_update(None, &mut seq_out, 0, &|i| {
        CellOutcome::Ok((i as i64) * 3 + 7)
    })?;

    // Small slice (< PAR_CELL_THRESHOLD) also runs cleanly with a scheduler.
    let s2 = make_sched(2)?;
    let mut small_out = vec![0i64; 16];
    par_seq_update(Some(&s2), &mut small_out, 0, &|i| {
        CellOutcome::Ok((i as i64) * 5)
    })?;
    assert_eq!(small_out[15], 75);
    s2.shutdown();

    // Multi-worker parity across 1, 2, 4, 8 workers for both success AND multi-cell failures!
    for workers in [1usize, 2, 4, 8] {
        let sched = make_sched(workers)?;
        let mut out = vec![0i64; n];
        par_seq_update(Some(&sched), &mut out, 0, &|i| {
            CellOutcome::Ok((i as i64) * 3 + 7)
        })?;
        assert_eq!(out, seq_out, "par_seq_update diverged at workers={workers}");

        // Multiple simultaneous failing cells (73, 120, 180): MUST always report cell 73!
        let fail = par_seq_update(Some(&sched), &mut out, 4, &|i| {
            if i == 73 {
                CellOutcome::FailAtom(0x2001)
            } else if i == 120 {
                CellOutcome::FailAtom(0x2002)
            } else if i == 180 {
                CellOutcome::FailAtom(0x2003)
            } else {
                CellOutcome::Ok(i as i64)
            }
        });
        assert_eq!(
            fail,
            Err(WavefrontError::FailureAtom {
                wave: 4,
                cell_idx: 73,
                atom_id: 0x2001,
            }),
            "failure precedence diverged at workers={workers}"
        );
        sched.shutdown();
    }

    // StencilRing1D with negative boundary sentinels + 3-region unswitched heat diffusion!
    let halo = validate_stencil_deps_1d(&[
        StencilDep1D { dt: 2, dx: -1 },
        StencilDep1D { dt: 1, dx: 0 },
        StencilDep1D { dt: 1, dx: 1 },
    ])?;
    assert!(matches!(
        StencilRing1D::new(0, 2, halo),
        Err(WavefrontError::InvalidGridDims { rows: 1, cols: 0 })
    ));
    assert!(matches!(
        StencilRing1D::new(16, 1, halo),
        Err(WavefrontError::InsufficientLookback {
            max_lookback: 2,
            retained: 1
        })
    ));

    let width = 140usize;
    let init_row: Vec<Word> = (0..width)
        .map(|i| Word::int(if i == width / 2 { 10_000 } else { 100 }))
        .collect();
    let sent_row: Vec<Word> = vec![Word::int(50); width];

    let run_ring =
        |workers: Option<usize>, fail_cell: Option<usize>| -> Result<Vec<i64>, WavefrontError> {
            let mut heap = RtHeap::new();
            let sched = workers
                .and_then(|w| HeartbeatScheduler::new(HeartbeatConfig::deterministic(w, 1)).ok());
            let mut ring = StencilRing1D::new(width, 2, halo)?;
            assert_eq!(ring.width(), width);
            assert_eq!(ring.halo(), halo);
            ring.push_sentinel_scalars(&mut heap, &sent_row)?;
            ring.push_initial_scalars(&mut heap, &init_row)?;
            for step in 0..5usize {
                let res = ring.step_unswitched(
                    &mut heap,
                    sched.as_ref(),
                    &|i, r| {
                        let prev = r.get_lookback_with_sentinels(1).ok();
                        let cur = prev
                            .and_then(|s| s.get(i).and_then(|w| w.as_int()))
                            .unwrap_or(0);
                        if fail_cell == Some(i) && step == 2 {
                            return CellOutcome::FailAtom(0x3001);
                        }
                        CellOutcome::Ok(Word::int(cur))
                    },
                    &|i, r| {
                        let p1 = r.get_lookback_with_sentinels(1).ok();
                        let p2 = r.get_lookback_with_sentinels(2).ok();
                        let (l, c, rt) = p1.map_or((0, 0, 0), |s| {
                            (
                                s[i - 1].as_int().unwrap_or(0),
                                s[i].as_int().unwrap_or(0),
                                s[i + 1].as_int().unwrap_or(0),
                            )
                        });
                        let old2 = p2.and_then(|s| s[i].as_int()).unwrap_or(0);
                        if fail_cell == Some(i) && step == 2 {
                            return CellOutcome::FailAtom(0x3002);
                        }
                        CellOutcome::Ok(Word::int((l + 2 * c + rt + old2) / 5))
                    },
                );
                if let Err(e) = res {
                    // Failed wave must NOT advance total_committed!
                    assert_eq!(ring.ring().total_committed(), (step + 1) as u64);
                    ring.release_into(&mut heap)?;
                    assert_eq!(heap.live_objects(), 0);
                    if let Some(s) = sched {
                        s.shutdown();
                    }
                    return Err(e);
                }
            }
            let out: Vec<i64> = ring
                .ring()
                .latest_frame()?
                .iter()
                .map(|w| w.as_int().unwrap_or(0))
                .collect();
            ring.release_into(&mut heap)?;
            assert_eq!(heap.live_objects(), 0);
            if let Some(s) = sched {
                s.shutdown();
            }
            Ok(out)
        };

    let ref_row = run_ring(None, None)?;
    for w in [1usize, 2, 4, 8] {
        assert_eq!(run_ring(Some(w), None)?, ref_row);
        // Boundary left failure (cell 0), interior failure (cell 70), boundary right failure (cell 139).
        assert_eq!(
            run_ring(Some(w), Some(0)),
            Err(WavefrontError::FailureAtom {
                wave: 3,
                cell_idx: 0,
                atom_id: 0x3001
            })
        );
        assert_eq!(
            run_ring(Some(w), Some(70)),
            Err(WavefrontError::FailureAtom {
                wave: 3,
                cell_idx: 70,
                atom_id: 0x3002
            })
        );
        assert_eq!(
            run_ring(Some(w), Some(width - 1)),
            Err(WavefrontError::FailureAtom {
                wave: 3,
                cell_idx: width - 1,
                atom_id: 0x3001
            })
        );
    }

    // Direct par_stencil_1d_step_unswitched boundary failure precedence check.
    let mut tmp = vec![0i64; 10];
    assert_eq!(
        par_stencil_1d_step_unswitched(
            None,
            &mut tmp,
            halo,
            0,
            &|i| {
                if i == 0 || i == 9 {
                    CellOutcome::FailAtom(0x4000 + i as u32)
                } else {
                    CellOutcome::Ok(1)
                }
            },
            &|i| {
                if i == 5 {
                    CellOutcome::FailAtom(0x4005)
                } else {
                    CellOutcome::Ok(2)
                }
            },
        ),
        Err(WavefrontError::FailureAtom {
            wave: 0,
            cell_idx: 0,
            atom_id: 0x4000
        })
    );
    Ok(())
}

#[test]
fn wavefront_2d_edit_distance_stencil_and_par_patch_pvec() -> TestResult {
    // 1. Corpus #3 Levenshtein edit distance: memoized pull == wavefront across 1, 2, 4, 8 workers!
    let pairs: &[(&[u8], &[u8])] = &[
        (b"", b""),
        (b"kitten", b"sitting"),
        (b"intention", b"execution"),
        (
            b"the quick brown fox jumps over the lazy dog 0123456789 alpha beta gamma delta",
            b"the fast brown fox leaps across a sleepy dog 0123456789 alpha gamma beta delta!",
        ),
    ];
    for &(a, b) in pairs {
        let memo = edit_distance_memo_pull(a, b);
        assert_eq!(edit_distance_wavefront(a, b, None)?, memo);
        for workers in [1usize, 2, 4, 8] {
            let sched = make_sched(workers)?;
            assert_eq!(edit_distance_wavefront(a, b, Some(&sched))?, memo);
            sched.shutdown();
        }
    }

    // 2. Skewed 2D DP grid (`a = 2, b = 1`) + mid-wave failure precedence + invalid dims.
    let skewed = plan_wavefront_skew_2d(
        &[
            DpDep2D { di: 1, dj: -1 },
            DpDep2D { di: 1, dj: 0 },
            DpDep2D { di: 0, dj: 1 },
        ],
        8,
        8,
    )?;
    let mut bad_grid = vec![0i64; 3];
    assert!(matches!(
        wavefront_grid_step(None, 2, 2, skewed, &mut bad_grid, &|_, _, _| {
            CellOutcome::Ok(0)
        }),
        Err(WavefrontError::InvalidGridDims { rows: 2, cols: 2 })
    ));

    let rows = 8usize;
    let cols = 12usize;
    let mut ref_g = vec![0i64; rows * cols];
    wavefront_grid_step(None, rows, cols, skewed, &mut ref_g, &|r, c, g| {
        if r == 0 || c == 0 {
            CellOutcome::Ok((r + c) as i64)
        } else {
            let v1 = g[(r - 1) * cols + c];
            let v2 = g[r * cols + (c - 1)];
            let v3 = if c + 1 < cols {
                g[(r - 1) * cols + (c + 1)]
            } else {
                0
            };
            CellOutcome::Ok(v1 + v2 + v3 + 1)
        }
    })?;
    let sched4 = make_sched(4)?;
    let mut par_g = vec![0i64; rows * cols];
    wavefront_grid_step(Some(&sched4), rows, cols, skewed, &mut par_g, &|r, c, g| {
        if r == 0 || c == 0 {
            CellOutcome::Ok((r + c) as i64)
        } else {
            let v1 = g[(r - 1) * cols + c];
            let v2 = g[r * cols + (c - 1)];
            let v3 = if c + 1 < cols {
                g[(r - 1) * cols + (c + 1)]
            } else {
                0
            };
            CellOutcome::Ok(v1 + v2 + v3 + 1)
        }
    })?;
    assert_eq!(par_g, ref_g);

    // Mid-wave failure in wavefront_grid_step: cell (1, 2) and (2, 0) share wave w = 2*r + c = 4.
    // Smallest r is (1, 2) -> cell_idx = 1 * 12 + 2 = 14!
    let mut fail_g = vec![0i64; rows * cols];
    let fail_res = wavefront_grid_step(
        Some(&sched4),
        rows,
        cols,
        skewed,
        &mut fail_g,
        &|r, c, _| {
            if (r, c) == (1, 2) {
                CellOutcome::FailAtom(0x5001)
            } else if (r, c) == (2, 0) {
                CellOutcome::FailAtom(0x5002)
            } else {
                CellOutcome::Ok(1)
            }
        },
    );
    assert_eq!(
        fail_res,
        Err(WavefrontError::FailureAtom {
            wave: 4,
            cell_idx: 14,
            atom_id: 0x5001
        })
    );

    // 3. 2D boundary-unswitched stencil parity + failure paths + invalid dims.
    let cfg = Stencil2DConfig {
        rows: 10,
        cols: 80,
        top_halo: 1,
        bottom_halo: 1,
        left_halo: 1,
        right_halo: 1,
    };
    let prev: Vec<i64> = (0..(cfg.rows * cfg.cols) as i64).collect();
    let mut seq_2d = vec![0i64; prev.len()];
    let mut par_2d = vec![0i64; prev.len()];
    let bnd = |r: usize, c: usize, g: &[i64]| CellOutcome::Ok(g[r * cfg.cols + c]);
    let intr = |r: usize, c: usize, g: &[i64]| {
        let s = g[r * cfg.cols + c] * 4
            + g[(r - 1) * cfg.cols + c]
            + g[(r + 1) * cfg.cols + c]
            + g[r * cfg.cols + (c - 1)]
            + g[r * cfg.cols + (c + 1)];
        CellOutcome::Ok(s / 8)
    };
    wavefront_stencil_2d_step(None, cfg, 0, &prev, &mut seq_2d, &bnd, &intr)?;
    wavefront_stencil_2d_step(Some(&sched4), cfg, 0, &prev, &mut par_2d, &bnd, &intr)?;
    assert_eq!(par_2d, seq_2d);

    // Boundary & interior failures in 2D stencil + invalid dims.
    assert!(matches!(
        wavefront_stencil_2d_step(None, cfg, 0, &prev[..10], &mut par_2d, &bnd, &intr),
        Err(WavefrontError::InvalidGridDims { rows: 10, cols: 80 })
    ));
    // Boundary (left-col, right-col, bottom-row) & interior failures in 2D stencil.
    let mut tmp2d = vec![0i64; prev.len()];
    assert_eq!(
        wavefront_stencil_2d_step(
            Some(&sched4),
            cfg,
            7,
            &prev,
            &mut tmp2d,
            &|r, c, _| {
                if (r, c) == (0, 3) || (r, c) == (2, 0) || (r, c) == (2, 79) || (r, c) == (9, 5) {
                    CellOutcome::FailAtom(0x6000 + (r * 100 + c) as u32)
                } else {
                    CellOutcome::Ok(0)
                }
            },
            &|r, c, _| {
                if (r, c) == (2, 40) {
                    CellOutcome::FailAtom(0x6240)
                } else {
                    CellOutcome::Ok(0)
                }
            },
        ),
        Err(WavefrontError::FailureAtom {
            wave: 7,
            cell_idx: 3,
            atom_id: 0x6003
        })
    );
    assert_eq!(
        wavefront_stencil_2d_step(
            Some(&sched4),
            cfg,
            8,
            &prev,
            &mut tmp2d,
            &|r, c, _| {
                if (r, c) == (2, 0) || (r, c) == (2, 79) || (r, c) == (9, 5) {
                    CellOutcome::FailAtom(0x6100 + (r * 100 + c) as u32)
                } else {
                    CellOutcome::Ok(0)
                }
            },
            &|r, c, _| {
                if (r, c) == (2, 40) {
                    CellOutcome::FailAtom(0x6240)
                } else {
                    CellOutcome::Ok(0)
                }
            },
        ),
        Err(WavefrontError::FailureAtom {
            wave: 8,
            cell_idx: 2 * 80,
            atom_id: 0x6100 + 200
        })
    );

    // 4. par_patch_pvec_owned with RtHeap RC zero-leak check on BOTH Ok and FailureAtom!
    let mut heap = RtHeap::new();
    let elems: Vec<OwnedWord> = (0..128i64).map(OwnedWord::int).collect();
    let elem_refs: Vec<&OwnedWord> = elems.iter().collect();
    let base_vec = heap.alloc_pvec_owned(&elem_refs)?;
    let indices: Vec<i64> = (0..128i64).collect();

    let patched = par_patch_pvec_owned(
        &mut heap,
        Some(&sched4),
        &base_vec,
        &indices,
        0,
        &|_, idx| CellOutcome::Ok(idx * 2 + 1),
    )?;
    let RankPatchOutcome::Applied(out_vec) = patched else {
        return Err("expected Applied RankPatchOutcome".into());
    };
    let items: Vec<i64> = heap
        .inspect_pvec_items(out_vec.as_ref(&heap)?)?
        .into_iter()
        .filter_map(|w| w.as_int())
        .collect();
    assert_eq!(items.len(), 128);
    assert_eq!(items[0], 1);
    assert_eq!(items[127], 255);
    heap.release(out_vec)?;

    // Failure-atom abort in par_patch_pvec_owned leaves heap clean once base_vec is released!
    let fail_patch = par_patch_pvec_owned(
        &mut heap,
        Some(&sched4),
        &base_vec,
        &indices,
        1,
        &|_, idx| {
            if idx == 90 || idx == 110 {
                CellOutcome::FailAtom(0x7000 + idx as u32)
            } else {
                CellOutcome::Ok(idx)
            }
        },
    );
    assert!(matches!(
        fail_patch,
        Err(WavefrontError::FailureAtom {
            wave: 1,
            cell_idx: 90,
            atom_id: 0x705A
        })
    ));
    heap.release(base_vec)?;
    assert_eq!(heap.live_objects(), 0);
    sched4.shutdown();

    // Also exercise Manual scheduler mode briefly to verify Scheduler compatibility.
    let sched_m = HeartbeatScheduler::new(HeartbeatConfig::manual(2, Duration::from_micros(100)))?;
    assert_eq!(
        edit_distance_wavefront(b"abcd", b"acbd", Some(&sched_m))?,
        2
    );
    sched_m.shutdown();
    Ok(())
}

#[test]
fn wavefront_schedule_validation_and_i128_overflow_safety() {
    use zed_rt::SkewSchedule2D;

    // 1. Extreme DpDep2D inputs compute exact positive skew without i64 overflow.
    let extreme_deps = [
        DpDep2D {
            di: 1,
            dj: i32::MIN,
        },
        DpDep2D {
            di: i32::MAX,
            dj: i32::MAX,
        },
    ];
    let extreme = plan_wavefront_skew_2d(&extreme_deps, 8, 8).expect("valid extreme skew");
    assert_eq!(extreme.a, i64::from(i32::MAX) + 2);
    assert_eq!(extreme.b, 1);
    assert_eq!(extreme.min_wave_step, 1);

    // 2. wave_of and total_waves clamp cleanly without overflow panic.
    let huge = SkewSchedule2D {
        a: i64::MAX,
        b: 1,
        min_wave_step: 1,
        tile_rows: 1,
        tile_cols: 1,
    };
    assert_eq!(huge.wave_of(10, 1), i64::MAX);
    assert_eq!(huge.total_waves(usize::MAX, usize::MAX), usize::MAX);
    let neg_a = SkewSchedule2D {
        a: -1,
        b: 1,
        min_wave_step: 1,
        tile_rows: 1,
        tile_cols: 1,
    };
    assert_eq!(neg_a.wave_of(usize::MAX, 0), i64::MIN);
    assert_eq!(neg_a.total_waves(4, 4), 0);
    assert_eq!(extreme.checked_total_waves(0, 4), Ok(0));

    // 3. Invalid public SkewSchedule2D variants fail closed in wavefront_grid_step (zero panic/div0).
    let mut g4 = [0i64; 4];
    for bad in [
        SkewSchedule2D {
            a: 0,
            b: 1,
            min_wave_step: 1,
            tile_rows: 2,
            tile_cols: 2,
        },
        SkewSchedule2D {
            a: 1,
            b: 0,
            min_wave_step: 1,
            tile_rows: 2,
            tile_cols: 2,
        },
        SkewSchedule2D {
            a: 1,
            b: 1,
            min_wave_step: 0,
            tile_rows: 2,
            tile_cols: 2,
        },
    ] {
        assert!(matches!(
            wavefront_grid_step(None, 2, 2, bad, &mut g4, &|_, _, _| CellOutcome::Ok(1)),
            Err(WavefrontError::InvalidSchedule { .. })
        ));
    }
    let zero_tile = SkewSchedule2D {
        a: 1,
        b: 1,
        min_wave_step: 1,
        tile_rows: 0,
        tile_cols: 2,
    };
    assert!(matches!(
        wavefront_grid_step(None, 2, 2, zero_tile, &mut g4, &|_, _, _| CellOutcome::Ok(
            1
        )),
        Err(WavefrontError::InvalidTileSize { tile_size: 0 })
    ));

    // 4. Overflowing rows * cols and overflowing total_waves fail closed.
    assert!(matches!(
        huge.checked_total_waves(10, 1),
        Err(WavefrontError::InvalidGridDims { rows: 10, cols: 1 })
    ));
    assert!(matches!(
        wavefront_grid_step(None, usize::MAX / 2, 4, extreme, &mut g4, &|_, _, _| {
            CellOutcome::Ok(0)
        }),
        Err(WavefrontError::InvalidGridDims { .. })
    ));
    let mut g4_out = [0i64; 4];
    let ovf_cfg = Stencil2DConfig {
        rows: usize::MAX / 2,
        cols: 4,
        top_halo: 1,
        bottom_halo: 1,
        left_halo: 1,
        right_halo: 1,
    };
    assert!(matches!(
        wavefront_stencil_2d_step(
            None,
            ovf_cfg,
            0,
            &g4,
            &mut g4_out,
            &|_, _, _| CellOutcome::Ok(0),
            &|_, _, _| CellOutcome::Ok(0),
        ),
        Err(WavefrontError::InvalidGridDims { .. })
    ));
}
