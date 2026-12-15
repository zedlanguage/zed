//! Adversarial `1-core == 2-core == 4-core == 8-core` bit-identical determinism
//! tests for tiled 2D wavefront failure precedence, wavefront DP outputs,
//! and IEEE-754 / fallible parallel folds and scans.

#![forbid(unsafe_code)]

use std::error::Error;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

use zed_rt::{
    F64ReduceOp, HeartbeatConfig, HeartbeatMode, HeartbeatScheduler, ScanKind, TileBounds,
    TileSpec, WavefrontError, par_fold_f64_canonical, par_fold_f64_compensated, par_fold_f64_exact,
    par_scan_canonical, try_par_fold_canonical_tree, try_par_scan_canonical,
    wavefront_tiled_2d_run,
};

type TestRes = Result<(), Box<dyn Error>>;
type TileRes = Result<(), (usize, u32)>;
type FailCase<'a> = (
    usize,
    usize,
    (usize, usize),
    &'a [(usize, usize, u32)],
    usize,
    usize,
    u32,
);

const TIMED: HeartbeatMode = HeartbeatMode::Timed {
    interval: Duration::from_micros(50),
    check_stride: 1,
};
const DET_TICKS: HeartbeatMode = HeartbeatMode::DeterministicTicks { ticks_per_pulse: 1 };

fn make_sched(workers: usize, mode: HeartbeatMode) -> Result<HeartbeatScheduler, Box<dyn Error>> {
    let mut cfg = HeartbeatConfig::with_workers(workers);
    cfg.mode = mode;
    Ok(HeartbeatScheduler::new(cfg)?)
}

fn eval_failing_grid(
    n: usize,
    failures: &[(usize, usize, u32)],
) -> impl Fn(TileBounds, &mut [i64], &[i64], &mut [i64]) -> TileRes + Sync + '_ {
    let cols = n + 1;
    move |b: TileBounds, row_buf: &mut [i64], left_in: &[i64], right_out: &mut [i64]| {
        let w = b.cols();
        for (ri, &lv) in left_in.iter().enumerate() {
            let r = b.r0 + ri + 1;
            let mut diag_prev = row_buf[0];
            row_buf[0] = lv;
            for ci in 0..w {
                let c = b.c0 + ci + 1;
                if let Some(&(_, _, atom_id)) =
                    failures.iter().find(|&&(fr, fc, _)| fr == r && fc == c)
                {
                    return Err((r * cols + c, atom_id));
                }
                let up = row_buf[ci + 1];
                let left = row_buf[ci];
                row_buf[ci + 1] = up
                    .wrapping_add(left)
                    .wrapping_sub(diag_prev)
                    .wrapping_add((r ^ c) as i64);
                diag_prev = up;
            }
            right_out[ri] = row_buf[w];
        }
        Ok(())
    }
}

#[test]
fn wavefront_tiled_failure_precedence_1_core_matches_n_core_multi_diag() -> TestRes {
    let cases: &[FailCase<'_>] = &[
        (
            256,
            256,
            (64, 64),
            &[(1, 193, 101), (65, 1, 202)],
            1,
            65 * 257 + 1,
            202,
        ),
        (
            256,
            256,
            (64, 64),
            &[(1, 65, 301), (2, 1, 302)],
            0,
            2 * 257 + 1,
            302,
        ),
        (
            256,
            256,
            (64, 64),
            &[(129, 1, 403), (65, 65, 402), (1, 129, 401)],
            2,
            257 + 129,
            401,
        ),
        (
            256,
            300,
            (64, 64),
            &[(1, 260, 501), (193, 1, 502)],
            3,
            193 * 301 + 1,
            502,
        ),
        (32, 32, (64, 64), &[(3, 5, 601)], 0, 3 * 33 + 5, 601),
    ];

    for &(m, n, (tr, tc), failures, exp_wave, exp_cell, exp_atom) in cases {
        let tile = TileSpec::new(tr, tc)?;
        let top_row: Vec<i64> = (0..=n).map(|c| c as i64 * 3 + 1).collect();
        let left_col: Vec<i64> = (0..=m).map(|r| r as i64 * 5 + 1).collect();
        let eval = eval_failing_grid(n, failures);
        let expected = Err(WavefrontError::FailureAtom {
            wave: exp_wave,
            cell_idx: exp_cell,
            atom_id: exp_atom,
        });

        let mut lr = vec![0i64; n + 1];
        let mut lc = vec![0i64; m + 1];
        assert_eq!(
            wavefront_tiled_2d_run(
                None,
                m,
                n,
                tile,
                &top_row,
                &left_col,
                Some(&mut lr),
                Some(&mut lc),
                &eval,
            ),
            expected,
            "sched=None diverged for ({m}x{n})"
        );
        for &workers in &[1usize, 2, 4, 8] {
            let sched = make_sched(workers, TIMED)?;
            assert_eq!(
                wavefront_tiled_2d_run(
                    Some(&sched),
                    m,
                    n,
                    tile,
                    &top_row,
                    &left_col,
                    None,
                    None,
                    &eval,
                ),
                expected,
                "workers={workers} diverged for ({m}x{n})"
            );
        }
    }

    let fired = AtomicBool::new(false);
    let top = vec![1i64; 129];
    let left = vec![1i64; 129];
    let tile = TileSpec::new(64, 64)?;
    let one_shot = |_: TileBounds, _: &mut [i64], _: &[i64], _: &mut [i64]| {
        if !fired.swap(true, Ordering::Relaxed) {
            Err((77, 888))
        } else {
            Ok(())
        }
    };
    assert_eq!(
        wavefront_tiled_2d_run(None, 128, 128, tile, &top, &left, None, None, &one_shot),
        Err(WavefrontError::FailureAtom {
            wave: 0,
            cell_idx: 77,
            atom_id: 888,
        })
    );
    Ok(())
}

#[test]
fn wavefront_tiled_ok_bit_identical_1_2_4_8_workers() -> TestRes {
    let (m, n) = (256usize, 260usize);
    let tile = TileSpec::new(64, 64)?;
    let top_row: Vec<i64> = (0..=n).map(|c| (c as i64).wrapping_mul(7) - 13).collect();
    let left_col: Vec<i64> = (0..=m).map(|r| (r as i64).wrapping_mul(11) - 13).collect();
    let eval = eval_failing_grid(n, &[]);
    let (mut ref_row, mut ref_col) = (vec![0i64; n + 1], vec![0i64; m + 1]);
    let ref_corner = wavefront_tiled_2d_run(
        None,
        m,
        n,
        tile,
        &top_row,
        &left_col,
        Some(&mut ref_row),
        Some(&mut ref_col),
        &eval,
    )?;
    for &workers in &[1usize, 2, 4, 8] {
        let sched = make_sched(workers, TIMED)?;
        let (mut row, mut col) = (vec![0i64; n + 1], vec![0i64; m + 1]);
        let corner = wavefront_tiled_2d_run(
            Some(&sched),
            m,
            n,
            tile,
            &top_row,
            &left_col,
            Some(&mut row),
            Some(&mut col),
            &eval,
        )?;
        assert_eq!(
            (corner, row, col),
            (ref_corner, ref_row.clone(), ref_col.clone())
        );
    }
    Ok(())
}

#[test]
fn par_fold_and_scan_ieee754_adversarial_1_2_4_8_workers() -> TestRes {
    let finite_vals: Vec<f64> = (0..4097usize)
        .map(|i| match i % 11 {
            0 => -0.0_f64,
            1 => 0.0_f64,
            2 => f64::from_bits(1),
            3 => -f64::from_bits(1),
            4 => 1.0e16,
            5 => 1.0,
            6 => -1.0e16,
            7 => f64::MIN_POSITIVE / 1024.0,
            8 => -f64::MIN_POSITIVE / 1024.0,
            9 => (i as f64) * 1.0e-7,
            _ => -((i as f64) * 1.0e-7),
        })
        .collect();
    let mut special_vals = finite_vals.clone();
    special_vals[17] = f64::from_bits(0x7ff8_0000_0000_0001);
    special_vals[1025] = f64::from_bits(0xfff8_0000_0000_0042);
    special_vals[3000] = f64::INFINITY;
    special_vals[3001] = f64::NEG_INFINITY;

    let int_vals: Vec<i64> = (0..4097usize)
        .map(|i| match i % 5 {
            0 => i64::MIN,
            1 => i64::MAX,
            2 => -1,
            3 => 1,
            _ => (i as i64).wrapping_mul(31),
        })
        .collect();
    let mix = |a: i64, b: i64| a.rotate_left(7).wrapping_add(b.wrapping_mul(17));
    let id_fn = || 0i64;
    let map_id = |x: &i64| *x;
    let try_comb = |a: i64, b: i64| {
        if a == i64::MIN || b == i64::MAX {
            Err(77u32)
        } else {
            Ok(mix(a, b))
        }
    };
    let try_map = |x: &i64| Ok::<i64, u32>(*x);

    let r1 = make_sched(1, TIMED)?;
    let r_add = par_fold_f64_canonical(&r1, &finite_vals, F64ReduceOp::Add)
        .ok_or("e")?
        .to_bits();
    let r_min = par_fold_f64_canonical(&r1, &finite_vals, F64ReduceOp::Min)
        .ok_or("e")?
        .to_bits();
    let r_max = par_fold_f64_canonical(&r1, &finite_vals, F64ReduceOp::Max)
        .ok_or("e")?
        .to_bits();
    let r_nan = par_fold_f64_canonical(&r1, &special_vals, F64ReduceOp::Add)
        .ok_or("e")?
        .to_bits();
    let r_cmp = par_fold_f64_compensated(&r1, &finite_vals).to_bits();
    let r_exa = par_fold_f64_exact(&r1, &finite_vals).to_bits();
    let r_scn = par_scan_canonical(&r1, &int_vals, ScanKind::Inclusive, &id_fn, &map_id, &mix);
    let r_tf = try_par_fold_canonical_tree(&r1, &int_vals, 0i64, &try_comb);
    let r_ts = try_par_scan_canonical(
        &r1,
        &int_vals,
        ScanKind::Exclusive,
        &id_fn,
        &try_map,
        &try_comb,
    );

    for &mode in &[TIMED, DET_TICKS] {
        for &workers in &[1usize, 2, 4, 8] {
            let s = make_sched(workers, mode)?;
            assert_eq!(
                par_fold_f64_canonical(&s, &finite_vals, F64ReduceOp::Add)
                    .ok_or("e")?
                    .to_bits(),
                r_add
            );
            assert_eq!(
                par_fold_f64_canonical(&s, &finite_vals, F64ReduceOp::Min)
                    .ok_or("e")?
                    .to_bits(),
                r_min
            );
            assert_eq!(
                par_fold_f64_canonical(&s, &finite_vals, F64ReduceOp::Max)
                    .ok_or("e")?
                    .to_bits(),
                r_max
            );
            assert_eq!(
                par_fold_f64_canonical(&s, &special_vals, F64ReduceOp::Add)
                    .ok_or("e")?
                    .to_bits(),
                r_nan
            );
            assert_eq!(par_fold_f64_compensated(&s, &finite_vals).to_bits(), r_cmp);
            assert_eq!(par_fold_f64_exact(&s, &finite_vals).to_bits(), r_exa);
            assert_eq!(
                par_scan_canonical(&s, &int_vals, ScanKind::Inclusive, &id_fn, &map_id, &mix),
                r_scn
            );
            assert_eq!(
                try_par_fold_canonical_tree(&s, &int_vals, 0i64, &try_comb),
                r_tf
            );
            assert_eq!(
                try_par_scan_canonical(
                    &s,
                    &int_vals,
                    ScanKind::Exclusive,
                    &id_fn,
                    &try_map,
                    &try_comb,
                ),
                r_ts
            );
        }
    }
    Ok(())
}
