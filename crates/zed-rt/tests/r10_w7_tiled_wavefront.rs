//! Comprehensive W7 verification suite for `zed-rt`:
//! - Unified `ZED_THREADS` > `ZED_RT_WORKERS` > host parallelism control across
//!   `par_fold`, `wavefront`, `par_fork`, and `par_bool` (zero pool spawn when `1`),
//! - `O(m + n)` active-frontier (`<= O((m/R)n + (n/C)m)`) `R x C` anti-diagonal
//!   tiled 2D wavefront executor (`wavefront_tiled_2d_run`, `edit_distance_tiled`,
//!   `zed_rt_wavefront_tiled_2d_run`, `zed_rt_wavefront_tiled_edit_distance`),
//! - Bit-identical outputs across `1, 2, 4, 8, 16` workers and tile sizes
//!   `17 x 19`, `37 x 37`, `64 x 128`, `256 x 256`, `1000 x 1000` plus degenerate
//!   (`0 x n`, `m x 0`, `0 x 0`, `1 x 1`) and non-square grids,
//! - Sub-quadratic boundary memory bound (`N = 256 -> 2048` scales ~`8x`, NOT `64x`)
//!   and sub-quantum `O(min(m, n))` zero-scheduler / zero-heap-allocation fast path,
//! - Multi-core wall-time speedup verification (`4` workers vs `1` worker on `4096 x 4096`),
//! - `live_objects() == 0` across all `RtContext`-using C-ABI calls.

use std::error::Error;
use std::ptr;
use std::sync::Mutex;
use std::time::Instant;

use zed_benchkit::{CountingAllocator, allocated_bytes};
use zed_rt::{
    DEFAULT_TILE_COLS, DEFAULT_TILE_ROWS, HeartbeatConfig, HeartbeatScheduler,
    MAX_HEARTBEAT_WORKERS, PAR_FOLD_MIN_PARALLEL_ELEMS, RtContext, TileGridLayout, TileSpec,
    WAVEFRONT_MIN_WORK_QUANTUM, WavefrontError, Word, ZED_RT_WORKERS_ENV, ZED_THREADS_ENV, abi,
    edit_distance_memo_pull, edit_distance_serial_omin, edit_distance_tiled,
    edit_distance_tiled_boundaries, edit_distance_tiled_with_sched, parse_worker_count_str,
    resolve_env_workers, resolve_env_workers_from, resolve_executor_workers_from,
    resolve_par_fold_workers, resolve_wavefront_workers, wavefront_tiled_2d_run,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

static ENV_LOCK: Mutex<()> = Mutex::new(());

struct EnvGuard {
    prev_threads: Option<String>,
    prev_rt_workers: Option<String>,
}

impl EnvGuard {
    fn set(threads: Option<&str>, rt_workers: Option<&str>) -> Self {
        let prev_threads = std::env::var(ZED_THREADS_ENV).ok();
        let prev_rt_workers = std::env::var(ZED_RT_WORKERS_ENV).ok();
        apply_env(ZED_THREADS_ENV, threads);
        apply_env(ZED_RT_WORKERS_ENV, rt_workers);
        Self {
            prev_threads,
            prev_rt_workers,
        }
    }
}

impl Drop for EnvGuard {
    fn drop(&mut self) {
        apply_env(ZED_THREADS_ENV, self.prev_threads.as_deref());
        apply_env(ZED_RT_WORKERS_ENV, self.prev_rt_workers.as_deref());
    }
}

fn apply_env(key: &str, val: Option<&str>) {
    #[expect(
        unsafe_code,
        reason = "serialized test env guard mutating ZED_THREADS/ZED_RT_WORKERS under ENV_LOCK"
    )]
    // SAFETY: All env mutations in this test binary are serialized under `ENV_LOCK`.
    unsafe {
        match val {
            Some(v) => std::env::set_var(key, v),
            None => std::env::remove_var(key),
        }
    }
}

fn gen_bytes(len: usize, seed: u64) -> Vec<u8> {
    let mut state = seed;
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        state = (state.wrapping_mul(1_103_515_245).wrapping_add(12_345)) & 0x7FFF_FFFF;
        out.push(((state >> 16) & 3) as u8);
    }
    out
}

#[repr(C)]
struct EditEnv {
    a_ptr: *const u8,
    b_ptr: *const u8,
    fail_row: usize,
    fail_col: usize,
    fail_atom: i64,
    cols_stride: usize,
}

#[expect(
    unsafe_code,
    reason = "C-ABI WavefrontTile2DCb test kernel for zed_rt_wavefront_tiled_2d_run"
)]
unsafe extern "C" fn cabi_edit_tile_cb(
    r0: usize,
    r1: usize,
    c0: usize,
    c1: usize,
    row_buf: *mut i64,
    left_in: *const i64,
    right_out: *mut i64,
    env_ptr: *const u8,
    fail_cell_out: *mut usize,
) -> i64 {
    // SAFETY: Caller supplies valid read-only `EditEnv` and disjoint tile boundary buffers.
    unsafe {
        let env = &*env_ptr.cast::<EditEnv>();
        let w = c1 - c0;
        let h = r1 - r0;
        let a = std::slice::from_raw_parts(env.a_ptr, r1);
        let b = std::slice::from_raw_parts(env.b_ptr, c1);
        let buf = std::slice::from_raw_parts_mut(row_buf, w + 1);
        let lefts = std::slice::from_raw_parts(left_in, h);
        let rights = std::slice::from_raw_parts_mut(right_out, h);
        for k in 0..h {
            let r = r0 + 1 + k;
            let ai = a[r - 1];
            let mut diag = buf[0];
            let mut left = lefts[k];
            buf[0] = left;
            for (x_off, cell) in buf[1..=w].iter_mut().enumerate() {
                let c = c0 + 1 + x_off;
                if env.fail_atom >= 0 && r == env.fail_row && c == env.fail_col {
                    *fail_cell_out = r * env.cols_stride + c;
                    return env.fail_atom;
                }
                let up = *cell;
                let sub = diag + i64::from(ai != b[c - 1]);
                let v = sub.min(up.min(left) + 1);
                *cell = v;
                diag = up;
                left = v;
            }
            rights[k] = left;
        }
        -1
    }
}

#[expect(
    unsafe_code,
    reason = "test ParBool/ParFork lane thunk returning thread-independent deterministic scalar"
)]
unsafe extern "C" fn lane_true_thunk(
    _ctx: *mut RtContext,
    env_ptr: *const Word,
    _cancel: *const u8,
) -> Word {
    // SAFETY: Caller passes valid 1-word `env_ptr`.
    let base = unsafe { (*env_ptr).as_int().unwrap_or(0) };
    Word::bool(base >= 0)
}

#[expect(
    unsafe_code,
    reason = "test ParFork::All lane thunk returning scalar int"
)]
unsafe extern "C" fn lane_int_thunk(
    _ctx: *mut RtContext,
    env_ptr: *const Word,
    _cancel: *const u8,
) -> Word {
    // SAFETY: Caller passes valid 1-word `env_ptr`.
    let base = unsafe { (*env_ptr).as_int().unwrap_or(0) };
    Word::int(base + 7)
}

#[test]
fn zed_threads_precedence_clamping_and_zero_pool_single_thread_execution() -> TestResult {
    // 1. Pure deterministic precedence and clamping checks (zero global env mutation).
    assert_eq!(parse_worker_count_str(" 8 "), Some(8));
    assert_eq!(parse_worker_count_str("1"), Some(1));
    assert_eq!(parse_worker_count_str("0"), None);
    assert_eq!(parse_worker_count_str("-3"), None);
    assert_eq!(parse_worker_count_str("invalid"), None);
    assert_eq!(parse_worker_count_str("9999"), Some(MAX_HEARTBEAT_WORKERS));

    assert_eq!(resolve_env_workers_from(Some("1"), Some("8")), Some(1));
    assert_eq!(resolve_env_workers_from(Some("6"), Some("2")), Some(6));
    assert_eq!(resolve_env_workers_from(Some("0"), Some("4")), Some(4));
    assert_eq!(resolve_env_workers_from(Some("abc"), Some("3")), Some(3));
    assert_eq!(resolve_env_workers_from(None, Some("5")), Some(5));
    assert_eq!(resolve_env_workers_from(Some("0"), Some("0")), None);
    assert_eq!(resolve_env_workers_from(None, None), None);

    assert_eq!(
        resolve_executor_workers_from(0, None, Some("1"), Some("8"), 16, 100_000, 16_384, 2, 4),
        1
    );
    assert_eq!(
        resolve_executor_workers_from(0, None, Some("0"), Some("6"), 16, 100_000, 16_384, 2, 4),
        6
    );
    assert_eq!(
        resolve_executor_workers_from(0, None, None, None, 16, 100_000, 16_384, 2, 4),
        4
    );
    assert_eq!(
        resolve_executor_workers_from(0, None, None, None, 16, 100, 16_384, 2, 4),
        1
    );
    assert_eq!(
        resolve_executor_workers_from(4, Some(2), Some("1"), Some("8"), 16, 1, 16_384, 2, 4),
        1
    );

    // 2. Live env precedence across par_fold, wavefront, par_fork, and par_bool.
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    {
        let _g = EnvGuard::set(Some("1"), Some("8"));
        assert_eq!(resolve_env_workers(), Some(1));
        assert_eq!(
            resolve_par_fold_workers(None, 0, PAR_FOLD_MIN_PARALLEL_ELEMS * 2),
            1
        );
        assert_eq!(resolve_wavefront_workers(0)?, 1);

        // Single-thread zero-pool execution for tiled wavefront when ZED_THREADS=1:
        // even for 260 x 260 >= 65_536, only one O(min(m, n)) row buffer is allocated (<= 4 KiB).
        let a = gen_bytes(260, 11);
        let b = gen_bytes(260, 29);
        let expected = edit_distance_serial_omin(&a, &b);
        let before = allocated_bytes();
        let got = edit_distance_tiled(&a, &b, TileSpec::DEFAULT, 0)?;
        let bytes = allocated_bytes().saturating_sub(before);
        assert_eq!(got, expected);
        assert!(
            bytes <= 4096,
            "ZED_THREADS=1 must avoid HeartbeatScheduler allocation, allocated {bytes} B"
        );

        // C-ABI par_fork_all, par_fork_spec_select, and par_bool_run execute serially with 0 leaks.
        let mut ctx = RtContext::default();
        let env = [Word::int(5)];
        let all_lanes = [lane_int_thunk as abi::ParBoolLaneFn; 3];
        let mut outs = [Word::unit(); 3];
        let bool_lanes = [lane_true_thunk as abi::ParBoolLaneFn; 3];
        #[expect(
            unsafe_code,
            reason = "verifying ZED_THREADS=1 serial execution across par_fork and par_bool C-ABI"
        )]
        // SAFETY: `ctx`, lanes, env, and output buffers are valid and exclusively owned.
        unsafe {
            let st = abi::zed_rt_par_fork_all(
                &mut ctx,
                all_lanes.as_ptr(),
                all_lanes.len(),
                env.as_ptr(),
                env.len(),
                outs.as_mut_ptr(),
            );
            assert!(st.is_unit());
            assert_eq!(outs, [Word::int(12); 3]);

            let spec_lanes = [
                lane_true_thunk as abi::ParBoolLaneFn,
                lane_int_thunk,
                lane_int_thunk,
            ];
            let sel = abi::zed_rt_par_fork_spec_select(
                &mut ctx,
                spec_lanes.as_ptr(),
                spec_lanes.len(),
                0b11,
                25,
                env.as_ptr(),
                env.len(),
            );
            assert_eq!(sel, Word::int(12));

            let pb = abi::zed_rt_par_bool_run(
                &mut ctx,
                0,
                bool_lanes.as_ptr(),
                bool_lanes.len(),
                env.as_ptr(),
                env.len(),
            );
            assert_eq!(pb, Word::bool(true));
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    {
        let _g = EnvGuard::set(Some("0"), Some("6"));
        assert_eq!(resolve_env_workers(), Some(6));
        assert_eq!(
            resolve_par_fold_workers(None, 0, PAR_FOLD_MIN_PARALLEL_ELEMS),
            6
        );
        assert_eq!(resolve_wavefront_workers(0)?, 6);
    }

    {
        let _g = EnvGuard::set(Some("bad"), Some("3"));
        assert_eq!(resolve_env_workers(), Some(3));
        assert_eq!(resolve_wavefront_workers(0)?, 3);
    }

    {
        let _g = EnvGuard::set(None, None);
        assert_eq!(resolve_env_workers(), None);
        let auto_w = resolve_wavefront_workers(0)?;
        assert!((1..=16).contains(&auto_w));
    }
    Ok(())
}

#[test]
fn tiled_wavefront_bit_identity_across_workers_tiles_and_degenerate_dims() -> TestResult {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    // 1. Degenerate & tiny dimensions: 0x0, 0x17, 17x0, 1x1, 1x300, 300x1, 40x60, 255x255.
    let small_cases: &[(usize, usize)] = &[
        (0, 0),
        (0, 17),
        (17, 0),
        (1, 1),
        (1, 300),
        (300, 1),
        (40, 60),
        (120, 90),
        (255, 255),
    ];
    for &(m, n) in small_cases {
        let a = gen_bytes(m, 101 + m as u64);
        let b = gen_bytes(n, 211 + n as u64);
        let serial = edit_distance_serial_omin(&a, &b);
        if m <= 120 && n <= 120 {
            assert_eq!(serial, edit_distance_memo_pull(&a, &b));
        }
        for tile in [
            TileSpec::new(17, 19)?,
            TileSpec::DEFAULT,
            TileSpec::new(1000, 1000)?,
        ] {
            assert_eq!(edit_distance_tiled(&a, &b, tile, 4)?, serial);
            let bnd = edit_distance_tiled_boundaries(&a, &b, tile, None)?;
            assert_eq!(bnd.corner, serial);
            assert!(!bnd.used_parallel);
            assert_eq!(bnd.last_row[n], serial);
            assert_eq!(bnd.last_col[m], serial);
        }
    }

    // 2. Super-quantum square & non-square grids across 1, 2, 4, 8, 16 workers and
    //    tile sizes 17x19, 37x37, 64x128, 256x256, 1000x1000.
    let grids: &[(usize, usize)] = &[(260, 260), (300, 257), (520, 380)];
    let tiles = [
        TileSpec::new(17, 19)?,
        TileSpec::new(37, 37)?,
        TileSpec::new(64, 128)?,
        TileSpec::DEFAULT,
        TileSpec::new(1000, 1000)?,
    ];
    let scheds: Vec<HeartbeatScheduler> = [1usize, 2, 4, 8, 16]
        .into_iter()
        .map(|w| HeartbeatScheduler::new(HeartbeatConfig::with_workers(w)))
        .collect::<Result<_, _>>()?;

    for &(m, n) in grids {
        let a = gen_bytes(m, 42 + (m as u64) * 7);
        let b = gen_bytes(n, 99 + (n as u64) * 13);
        let ref_dist = edit_distance_serial_omin(&a, &b);
        let ref_bnd = edit_distance_tiled_boundaries(&a, &b, TileSpec::DEFAULT, None)?;
        assert_eq!(ref_bnd.corner, ref_dist);
        assert!(!ref_bnd.used_parallel);

        for &tile in &tiles {
            for sched in &scheds {
                let res = edit_distance_tiled_boundaries(&a, &b, tile, Some(sched))?;
                assert_eq!(
                    res.corner,
                    ref_dist,
                    "corner mismatch m={m} n={n} tile={tile:?} w={}",
                    sched.worker_count()
                );
                assert_eq!(
                    res.last_row,
                    ref_bnd.last_row,
                    "last_row mismatch m={m} n={n} tile={tile:?} w={}",
                    sched.worker_count()
                );
                assert_eq!(
                    res.last_col,
                    ref_bnd.last_col,
                    "last_col mismatch m={m} n={n} tile={tile:?} w={}",
                    sched.worker_count()
                );
                assert_eq!(res.used_parallel, sched.worker_count() > 1);
                let direct = edit_distance_tiled_with_sched(&a, &b, tile, Some(sched))?;
                assert_eq!(direct, ref_dist);
            }
        }
    }
    for s in scheds {
        s.shutdown();
    }
    Ok(())
}

#[test]
fn tiled_wavefront_cabi_parity_failure_precedence_and_negative_controls() -> TestResult {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    // 1. TileSpec / TileGridLayout negative controls & boundary cell accounting.
    assert!(matches!(
        TileSpec::new(0, 16),
        Err(WavefrontError::InvalidTileSize { tile_size: 0 })
    ));
    assert!(matches!(
        TileSpec::new(16, 0),
        Err(WavefrontError::InvalidTileSize { tile_size: 0 })
    ));
    assert_eq!(TileSpec::default(), TileSpec::DEFAULT);
    assert_eq!(TileSpec::or_default(0, 0), TileSpec::DEFAULT);
    assert_eq!(TileSpec::or_default(32, 0), TileSpec::new(32, 256)?);
    assert_eq!(TileSpec::or_default(32, 48), TileSpec::new(32, 48)?);
    assert!(
        TileGridLayout::plan(
            10,
            10,
            TileSpec {
                tile_r: 0,
                tile_c: 4
            }
        )
        .is_err()
    );
    assert!(matches!(
        TileGridLayout::plan(usize::MAX, 4, TileSpec::DEFAULT),
        Err(WavefrontError::InvalidGridDims { .. })
    ));
    assert!(matches!(
        TileGridLayout::plan(4, usize::MAX, TileSpec::DEFAULT),
        Err(WavefrontError::InvalidGridDims { .. })
    ));
    let huge_lay = TileGridLayout::plan(usize::MAX - 1, usize::MAX - 1, TileSpec::DEFAULT)?;
    assert!(huge_lay.should_parallelize(2));
    assert!(huge_lay.full_boundary_cells().is_none());
    assert!(huge_lay.frontier_boundary_cells().is_none());
    let wide_lay = TileGridLayout::plan(1, usize::MAX - 1, TileSpec::DEFAULT)?;
    assert!(wide_lay.full_boundary_cells().is_none());
    assert!(wide_lay.frontier_boundary_cells().is_none());
    let tall_lay = TileGridLayout::plan(usize::MAX - 1, 1, TileSpec::DEFAULT)?;
    assert!(tall_lay.full_boundary_cells().is_none());
    assert!(tall_lay.frontier_boundary_cells().is_none());
    assert!(resolve_wavefront_workers(MAX_HEARTBEAT_WORKERS + 1).is_err());
    // Degenerate & tiny serial paths with None out-buffers (covers stack_row and m==0/n==0 None paths).
    assert_eq!(
        wavefront_tiled_2d_run(
            None,
            0,
            3,
            TileSpec::DEFAULT,
            &[0, 1, 2, 3],
            &[0],
            None,
            None,
            &|b, _, _, _| {
                assert!(b.rows() > 0);
                Ok(())
            },
        )?,
        3
    );
    assert_eq!(
        wavefront_tiled_2d_run(
            None,
            3,
            0,
            TileSpec::DEFAULT,
            &[0],
            &[0, 1, 2, 3],
            None,
            None,
            &|_, _, _, _| Ok(()),
        )?,
        3
    );
    assert_eq!(
        wavefront_tiled_2d_run(
            None,
            4,
            4,
            TileSpec::DEFAULT,
            &[0, 1, 2, 3, 4],
            &[0, 1, 2, 3, 4],
            None,
            None,
            &|b, row_buf, left_in, right_out| {
                assert_eq!(b.rows(), 4);
                assert_eq!(b.cols(), 4);
                for k in 0..b.rows() {
                    row_buf[0] = left_in[k];
                    right_out[k] = row_buf[b.cols()];
                }
                Ok(())
            },
        )?,
        4
    );

    let lay = TileGridLayout::plan(4096, 4096, TileSpec::DEFAULT)?;
    assert_eq!((lay.ti_count, lay.tj_count, lay.diagonals), (16, 16, 31));
    let frontier = lay.frontier_boundary_cells().ok_or("frontier")?;
    let full = lay.full_boundary_cells().ok_or("full")?;
    let dense = lay.dense_grid_cells().ok_or("dense")?;
    assert!(frontier < full && full * 10 < dense);

    // 2. C-ABI tiled 2D run parity (including default 0 tile -> 256 in edit distance) & failures.
    let (m, n) = (260usize, 260usize);
    let a = gen_bytes(m, 777);
    let b = gen_bytes(n, 888);
    let ref_dist = edit_distance_serial_omin(&a, &b);
    let top_row: Vec<i64> = (0..=n).map(|j| j as i64).collect();
    let left_col: Vec<i64> = (0..=m).map(|i| i as i64).collect();
    let env_ok = EditEnv {
        a_ptr: a.as_ptr(),
        b_ptr: b.as_ptr(),
        fail_row: 0,
        fail_col: 0,
        fail_atom: -1,
        cols_stride: n + 1,
    };

    #[expect(
        unsafe_code,
        reason = "verifying zed_rt_wavefront_tiled_2d_run and zed_rt_wavefront_tiled_edit_distance C-ABI"
    )]
    // SAFETY: All input/output slices and `EditEnv` remain valid for each synchronous C-ABI call.
    unsafe {
        assert_eq!(
            abi::zed_rt_wavefront_tiled_edit_distance(a.as_ptr(), m, b.as_ptr(), n, 0, 0, 4),
            ref_dist
        );
        assert_eq!(
            abi::zed_rt_wavefront_tiled_edit_distance(ptr::null(), 5, b.as_ptr(), n, 0, 0, 1),
            -2
        );
        assert_eq!(
            abi::zed_rt_wavefront_tiled_edit_distance(a.as_ptr(), m, b.as_ptr(), n, 0, 0, 10_000),
            -2
        );

        let mut lr1 = vec![0i64; n + 1];
        let mut lc1 = vec![0i64; m + 1];
        let mut corner1 = -1i64;
        assert_eq!(
            abi::zed_rt_wavefront_tiled_2d_run(
                m,
                n,
                64,
                64,
                top_row.as_ptr(),
                left_col.as_ptr(),
                lr1.as_mut_ptr(),
                lc1.as_mut_ptr(),
                1,
                cabi_edit_tile_cb,
                (&raw const env_ok).cast::<u8>(),
                &raw mut corner1,
                ptr::null_mut(),
                ptr::null_mut(),
            ),
            -1
        );
        assert_eq!(corner1, ref_dist);

        for workers in [2usize, 4, 8, 16] {
            let mut lr = vec![0i64; n + 1];
            let mut lc = vec![0i64; m + 1];
            let mut corner = -1i64;
            assert_eq!(
                abi::zed_rt_wavefront_tiled_2d_run(
                    m,
                    n,
                    64,
                    64,
                    top_row.as_ptr(),
                    left_col.as_ptr(),
                    lr.as_mut_ptr(),
                    lc.as_mut_ptr(),
                    workers,
                    cabi_edit_tile_cb,
                    (&raw const env_ok).cast::<u8>(),
                    &raw mut corner,
                    ptr::null_mut(),
                    ptr::null_mut(),
                ),
                -1
            );
            assert_eq!(corner, ref_dist);
            assert_eq!(lr, lr1);
            assert_eq!(lc, lc1);
        }

        // Failure atom determinism via C-ABI across 1, 2, 4, 8 workers (single cell failure).
        let env_fail = EditEnv {
            fail_row: 70,
            fail_col: 130,
            fail_atom: 0x333,
            ..env_ok
        };
        for workers in [1usize, 2, 4, 8] {
            let (mut fw, mut fc) = (usize::MAX, usize::MAX);
            let rc = abi::zed_rt_wavefront_tiled_2d_run(
                m,
                n,
                64,
                64,
                top_row.as_ptr(),
                left_col.as_ptr(),
                ptr::null_mut(),
                ptr::null_mut(),
                workers,
                cabi_edit_tile_cb,
                (&raw const env_fail).cast::<u8>(),
                ptr::null_mut(),
                &raw mut fw,
                &raw mut fc,
            );
            assert_eq!(rc, 0x333);
            assert_eq!(fw, 3); // ti=1 (rows 65..=128), tj=2 (cols 129..=192) => diag = 3
            assert_eq!(fc, 70 * (n + 1) + 130);
        }

        // Invalid C-ABI arguments fail closed with -2.
        assert_eq!(
            abi::zed_rt_wavefront_tiled_2d_run(
                m,
                n,
                0,
                64,
                top_row.as_ptr(),
                left_col.as_ptr(),
                ptr::null_mut(),
                ptr::null_mut(),
                1,
                cabi_edit_tile_cb,
                (&raw const env_ok).cast::<u8>(),
                ptr::null_mut(),
                ptr::null_mut(),
                ptr::null_mut(),
            ),
            -2
        );
        assert_eq!(
            abi::zed_rt_wavefront_tiled_2d_run(
                m,
                n,
                64,
                64,
                ptr::null(),
                left_col.as_ptr(),
                ptr::null_mut(),
                ptr::null_mut(),
                1,
                cabi_edit_tile_cb,
                (&raw const env_ok).cast::<u8>(),
                ptr::null_mut(),
                ptr::null_mut(),
                ptr::null_mut(),
            ),
            -2
        );
        assert_eq!(
            abi::zed_rt_wavefront_tiled_2d_run(
                m,
                n,
                64,
                64,
                top_row.as_ptr(),
                left_col.as_ptr(),
                ptr::null_mut(),
                ptr::null_mut(),
                10_000,
                cabi_edit_tile_cb,
                (&raw const env_ok).cast::<u8>(),
                ptr::null_mut(),
                ptr::null_mut(),
                ptr::null_mut(),
            ),
            -2
        );
        let unaligned = top_row
            .as_ptr()
            .cast::<u8>()
            .add(1)
            .cast::<i64>()
            .cast_mut();
        assert_eq!(
            abi::zed_rt_wavefront_tiled_2d_run(
                m,
                n,
                64,
                64,
                top_row.as_ptr(),
                left_col.as_ptr(),
                unaligned,
                ptr::null_mut(),
                1,
                cabi_edit_tile_cb,
                (&raw const env_ok).cast::<u8>(),
                ptr::null_mut(),
                ptr::null_mut(),
                ptr::null_mut(),
            ),
            -2
        );
    }

    // 3. Simultaneous multi-tile failures on the SAME diagonal `d = 2` (tiles (0, 2), (1, 1), (2, 0)):
    //    tile (0, 2) has strictly smallest row `r`, so it MUST win across 2, 4, 8, 16 workers!
    let tile64 = TileSpec::new(64, 64)?;
    for workers in [2usize, 4, 8, 16] {
        let sched = HeartbeatScheduler::new(HeartbeatConfig::with_workers(workers))?;
        let res = wavefront_tiled_2d_run(
            Some(&sched),
            m,
            n,
            tile64,
            &top_row,
            &left_col,
            None,
            None,
            &|bounds, _, _, _| {
                if bounds.ti + bounds.tj == 2 {
                    let r = bounds.r0 + 1;
                    let c = bounds.c0 + 1;
                    return Err((r * (n + 1) + c, 0x5000 + bounds.ti as u32));
                }
                Ok(())
            },
        );
        sched.shutdown();
        assert_eq!(
            res,
            Err(WavefrontError::FailureAtom {
                wave: 2,
                cell_idx: (n + 1) + 129,
                atom_id: 0x5000,
            }),
            "multi-tile diagonal failure precedence diverged at workers={workers}"
        );
    }

    // Validate mismatched boundary slice lengths fail closed.
    assert!(matches!(
        wavefront_tiled_2d_run(
            None,
            4,
            4,
            TileSpec::DEFAULT,
            &[0i64; 3],
            &[0i64; 5],
            None,
            None,
            &|_, _, _, _| Ok(()),
        ),
        Err(WavefrontError::InvalidGridDims { rows: 5, cols: 5 })
    ));
    let mut bad_lr = [0i64; 2];
    assert!(matches!(
        wavefront_tiled_2d_run(
            None,
            4,
            4,
            TileSpec::DEFAULT,
            &[0i64; 5],
            &[0i64; 5],
            Some(&mut bad_lr),
            None,
            &|_, _, _, _| Ok(()),
        ),
        Err(WavefrontError::InvalidGridDims { rows: 5, cols: 5 })
    ));
    let mut bad_lc = [0i64; 2];
    assert!(matches!(
        wavefront_tiled_2d_run(
            None,
            4,
            4,
            TileSpec::DEFAULT,
            &[0i64; 5],
            &[0i64; 5],
            None,
            Some(&mut bad_lc),
            &|_, _, _, _| Ok(()),
        ),
        Err(WavefrontError::InvalidGridDims { rows: 5, cols: 5 })
    ));
    Ok(())
}

#[test]
fn tiled_wavefront_subquadratic_boundary_memory_and_zero_alloc_subquantum() -> TestResult {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    // 1. Sub-quantum 255 x 255 = 65_025 < 65_536 allocates 0 bytes (zero scheduler, zero heap)!
    let a_sub = gen_bytes(255, 17);
    let b_sub = gen_bytes(255, 31);
    let expected_sub = edit_distance_serial_omin(&a_sub, &b_sub);
    let b0 = allocated_bytes();
    let got_sub = edit_distance_tiled(&a_sub, &b_sub, TileSpec::DEFAULT, 4)?;
    let sub_bytes = allocated_bytes().saturating_sub(b0);
    assert_eq!(got_sub, expected_sub);
    assert_eq!(
        sub_bytes, 0,
        "sub-quantum 255x255 (< {WAVEFRONT_MIN_WORK_QUANTUM}) must allocate 0 heap bytes, got {sub_bytes}"
    );

    // 2. Boundary memory growth from N = 256 -> N = 2048 (8x grid side, 64x cells!) on a
    //    live 4-worker scheduler with R = C = 256 must be linear O(N) (<= 9.5x, NOT 64x!).
    let sched = HeartbeatScheduler::new(HeartbeatConfig::with_workers(4))?;
    let a_s = gen_bytes(256, 5);
    let b_s = gen_bytes(256, 7);
    let a_l = gen_bytes(2048, 5);
    let b_l = gen_bytes(2048, 7);
    let top_s: Vec<i64> = (0..=256).map(|j| j as i64).collect();
    let left_s: Vec<i64> = (0..=256).map(|i| i as i64).collect();
    let top_l: Vec<i64> = (0..=2048).map(|j| j as i64).collect();
    let left_l: Vec<i64> = (0..=2048).map(|i| i as i64).collect();

    // Warm up scheduler worker threads outside measurement.
    let _ = edit_distance_tiled_with_sched(&a_s, &b_s, TileSpec::DEFAULT, Some(&sched))?;

    let b_s0 = allocated_bytes();
    let d_s = wavefront_tiled_2d_run(
        Some(&sched),
        256,
        256,
        TileSpec::DEFAULT,
        &top_s,
        &left_s,
        None,
        None,
        &|bounds, row_buf, left_in, right_out| {
            let w = bounds.cols();
            let bt = &b_s[bounds.c0..bounds.c1];
            for (&ai, (&li, rs)) in a_s[bounds.r0..bounds.r1]
                .iter()
                .zip(left_in.iter().zip(right_out.iter_mut()))
            {
                let mut diag = row_buf[0];
                let mut left = li;
                row_buf[0] = left;
                for (cell, &bj) in row_buf[1..=w].iter_mut().zip(bt.iter()) {
                    let up = *cell;
                    let v = (diag + i64::from(ai != bj)).min(up.min(left) + 1);
                    *cell = v;
                    diag = up;
                    left = v;
                }
                *rs = left;
            }
            Ok(())
        },
    )?;
    let bytes_s = allocated_bytes().saturating_sub(b_s0);

    let b_l0 = allocated_bytes();
    let d_l = wavefront_tiled_2d_run(
        Some(&sched),
        2048,
        2048,
        TileSpec::DEFAULT,
        &top_l,
        &left_l,
        None,
        None,
        &|bounds, row_buf, left_in, right_out| {
            let w = bounds.cols();
            let bt = &b_l[bounds.c0..bounds.c1];
            for (&ai, (&li, rs)) in a_l[bounds.r0..bounds.r1]
                .iter()
                .zip(left_in.iter().zip(right_out.iter_mut()))
            {
                let mut diag = row_buf[0];
                let mut left = li;
                row_buf[0] = left;
                for (cell, &bj) in row_buf[1..=w].iter_mut().zip(bt.iter()) {
                    let up = *cell;
                    let v = (diag + i64::from(ai != bj)).min(up.min(left) + 1);
                    *cell = v;
                    diag = up;
                    left = v;
                }
                *rs = left;
            }
            Ok(())
        },
    )?;
    let bytes_l = allocated_bytes().saturating_sub(b_l0);
    sched.shutdown();

    assert_eq!(d_s, edit_distance_serial_omin(&a_s, &b_s));
    assert_eq!(d_l, edit_distance_serial_omin(&a_l, &b_l));
    assert!(bytes_s > 0 && bytes_l > 0);
    let ratio = (bytes_l as f64) / (bytes_s as f64);
    let dense_bytes_l = (2049u64) * 2049 * (std::mem::size_of::<i64>() as u64);
    eprintln!(
        "[r10_w7_tiled_wavefront] boundary alloc N=256->2048 (64x cells): {bytes_s} B -> {bytes_l} B ({ratio:.2}x; dense O(N^2) would be {dense_bytes_l} B)"
    );
    assert!(
        ratio <= 9.5,
        "boundary storage must scale linearly O(N), not quadratically (64x): got {ratio:.2}x ({bytes_s} -> {bytes_l} B)"
    );
    assert!(bytes_l * 256 < dense_bytes_l);
    Ok(())
}

#[test]
fn tiled_wavefront_multicore_4_vs_1_worker_wall_time_speedup_4096x4096() -> TestResult {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let n = 4096usize;
    let a = gen_bytes(n, 42);
    let b = gen_bytes(n, 1337);
    let tile = TileSpec::new(DEFAULT_TILE_ROWS, DEFAULT_TILE_COLS)?;

    let sched4 = HeartbeatScheduler::new(HeartbeatConfig::with_workers(4))?;
    // Warm up threads and caches before timing.
    let warm1 = edit_distance_tiled_boundaries(&a[..512], &b[..512], tile, None)?;
    let warm4 = edit_distance_tiled_boundaries(&a[..512], &b[..512], tile, Some(&sched4))?;
    assert_eq!(warm1.corner, warm4.corner);
    assert_eq!(warm1.last_row, warm4.last_row);
    assert_eq!(warm1.last_col, warm4.last_col);

    // Best-of-3 median timing for 1 worker vs 4 workers on 4096 x 4096 = 16.78M cells.
    let mut t1_ns = Vec::with_capacity(3);
    let mut t4_ns = Vec::with_capacity(3);
    let mut res1 = None;
    let mut res4 = None;
    for _ in 0..3 {
        let s1 = Instant::now();
        let r1 = edit_distance_tiled_boundaries(&a, &b, tile, None)?;
        t1_ns.push(s1.elapsed().as_nanos());
        res1 = Some(r1);

        let s4 = Instant::now();
        let r4 = edit_distance_tiled_boundaries(&a, &b, tile, Some(&sched4))?;
        t4_ns.push(s4.elapsed().as_nanos());
        res4 = Some(r4);
    }
    let stats4 = sched4.stats();
    sched4.shutdown();

    let (r1, r4) = (res1.ok_or("missing r1")?, res4.ok_or("missing r4")?);
    assert_eq!(r1.corner, r4.corner);
    assert_eq!(r1.last_row, r4.last_row);
    assert_eq!(r1.last_col, r4.last_col);
    assert!(r4.used_parallel && r4.workers_used == 4 && r4.diagonals_executed == 31);
    assert!(
        stats4.stolen_tasks > 0,
        "4-worker 4096x4096 tiled wavefront must actively steal tasks across workers"
    );

    t1_ns.sort_unstable();
    t4_ns.sort_unstable();
    let med1 = t1_ns[1] as f64;
    let med4 = t4_ns[1] as f64;
    let speedup = med1 / med4.max(1.0);
    let avail = std::thread::available_parallelism()
        .map(std::num::NonZeroUsize::get)
        .unwrap_or(1);
    eprintln!(
        "[r10_w7_tiled_wavefront] 4096x4096 (16.78M cells, tile=256x256, avail_cpus={avail}): 1-thr={:.2} ms, 4-thr={:.2} ms, speedup={:.2}x, stolen_tasks={}, dist={}",
        med1 / 1e6,
        med4 / 1e6,
        speedup,
        stats4.stolen_tasks,
        r4.corner
    );
    let under_llvm_cov = std::env::var_os("LLVM_PROFILE_FILE").is_some();
    if avail >= 4 && !under_llvm_cov {
        assert!(
            speedup >= 1.8,
            "expected >= 1.8x multi-core wall-time speedup on 4096x4096 with 4 workers (avail={avail}), got {speedup:.2}x (1-thr={:.2}ms vs 4-thr={:.2}ms)",
            med1 / 1e6,
            med4 / 1e6
        );
    }
    Ok(())
}
