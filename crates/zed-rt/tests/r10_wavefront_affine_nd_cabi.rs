//! `Wave O22B` C-ABI verification for `zed_rt_wf_affine_nd_run`: a raw `extern "C"`
//! Levenshtein SIMD-strip callback driven through scalar / `W = 2, 4, 8` strips,
//! `1..=8` workers, `--no-threads`, and work-quantum overrides (bit-identical to the
//! serial DP), deterministic minimum-`(w, flat)` failure atoms with exact failure
//! coordinates, and fail-closed `-2` rejection of malformed inputs (grid length
//! mismatch, `n . d <= 0`, zero extent, null pointers, dependence-count overflow, and
//! unimodular-skew overflow).

use std::error::Error;

use zed_rt::abi::zed_rt_wf_affine_nd_run;

type TestResult = Result<(), Box<dyn Error>>;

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

/// Serial row-major Levenshtein DP over `(|a| + 1) x (|b| + 1)`.
fn lev_reference(a: &[u8], b: &[u8]) -> Vec<i64> {
    let cols = b.len() + 1;
    let mut g = vec![0i64; (a.len() + 1) * cols];
    for flat in 0..g.len() {
        let (r, c) = (flat / cols, flat % cols);
        g[flat] = if r == 0 || c == 0 {
            (r + c) as i64
        } else {
            let cost = i64::from(a[r - 1] != b[c - 1]);
            let best = g[flat - cols].min(g[flat - 1]) + 1;
            best.min(g[flat - cols - 1] + cost)
        };
    }
    g
}

struct CabiEnv(Vec<u8>, Vec<u8>, usize);

#[expect(
    unsafe_code,
    reason = "C-ABI strip callback reading caller-validated raw buffers"
)]
unsafe extern "C" fn lev_strip_cb(
    _base: *const usize,
    _step: *const i64,
    _dims: usize,
    base_flat: usize,
    lane_stride: i64,
    lanes: usize,
    grid: *const i64,
    env: *const u8,
    out: *mut i64,
    fail: *mut i64,
) -> i64 {
    // SAFETY: `env` points to a live `CabiEnv`; `grid` covers the full row-major volume and
    // `out`/`fail` hold `>= lanes` slots, per the `zed_rt_wf_affine_nd_run` contract.
    unsafe {
        let env = &*env.cast::<CabiEnv>();
        let cols = env.1.len() + 1;
        for j in 0..lanes {
            let flat = (base_flat as i64 + j as i64 * lane_stride) as usize;
            let (r, c) = (flat / cols, flat % cols);
            if flat == env.2 {
                *fail.add(j) = 9;
                continue;
            }
            *out.add(j) = if r == 0 || c == 0 {
                (r + c) as i64
            } else {
                let cost = i64::from(env.0[r - 1] != env.1[c - 1]);
                let best = (*grid.add(flat - cols)).min(*grid.add(flat - 1)) + 1;
                best.min(*grid.add(flat - cols - 1) + cost)
            };
        }
    }
    0
}

#[expect(unsafe_code, reason = "C-ABI zed_rt_wf_affine_nd_run test wrapper")]
fn call_cabi(
    dims: &[usize],
    deps: &[i32],
    grid: &mut [i64],
    workers: usize,
    flags: u64,
    env: &CabiEnv,
) -> (i64, usize, usize) {
    let (mut fw, mut fc) = (usize::MAX, usize::MAX);
    // SAFETY: all slices are live with their exact lengths; `env` outlives the call.
    let rc = unsafe {
        zed_rt_wf_affine_nd_run(
            dims.as_ptr(),
            dims.len(),
            [1i64, 1].as_ptr(),
            deps.as_ptr(),
            deps.len() / 2,
            grid.as_mut_ptr(),
            grid.len(),
            workers,
            flags,
            lev_strip_cb,
            std::ptr::from_ref(env).cast::<u8>(),
            &raw mut fw,
            &raw mut fc,
        )
    };
    (rc, fw, fc)
}

#[expect(unsafe_code, reason = "C-ABI raw-pointer negative controls")]
fn call_raw(
    dims: (*const usize, usize),
    normal: *const i64,
    deps: (*const i32, usize),
    grid: (*mut i64, usize),
    workers: usize,
) -> i64 {
    let null = std::ptr::null_mut();
    // SAFETY: every non-null pointer covers its declared length; null pointers,
    // overflowing lengths, and invalid worker counts are rejected before dereference.
    unsafe {
        zed_rt_wf_affine_nd_run(
            dims.0,
            dims.1,
            normal,
            deps.0,
            deps.1,
            grid.0,
            grid.1,
            workers,
            1,
            lev_strip_cb,
            std::ptr::null(),
            null,
            null,
        )
    }
}

fn cabi_parity_and_errors() -> TestResult {
    let (a, b) = (bytes(150, 11), bytes(170, 12));
    let dims = [151usize, 171];
    let want = lev_reference(&a, &b);
    let (deps, quantum) = ([1, 0, 0, 1, 1, 1], 1024u64 << 16);
    let simd = |w: u64| quantum | 1 | (w << 8);
    let env = CabiEnv(a, b, usize::MAX);
    let runs = [
        (1, 0),
        (2, simd(2)),
        (4, simd(4)),
        (8, simd(8)),
        (8, 3),
        (4, quantum),
    ];
    for (workers, flags) in runs {
        let mut grid = vec![0i64; dims[0] * dims[1]];
        let (rc, _, _) = call_cabi(&dims, &deps, &mut grid, workers, flags, &env);
        assert_eq!(
            (rc, &grid),
            (-1, &want),
            "workers={workers} flags={flags:#x}"
        );
    }
    let bad = CabiEnv(env.0, env.1, 40 * 171 + 3);
    let mut g = vec![0i64; dims[0] * dims[1]];
    let fail = call_cabi(&dims, &deps, &mut g, 4, simd(4), &bad);
    assert_eq!(
        fail,
        (9, 43, 40 * 171 + 3),
        "deterministic minimum-(w, flat) failure"
    );
    let rejected = [
        call_cabi(&dims, &deps, &mut g[1..], 4, 1, &bad).0,
        call_cabi(&dims, &[1, -1], &mut g, 4, 1, &bad).0,
        call_cabi(&[0, 4], &deps, &mut [], 4, 1, &bad).0,
    ];
    assert_eq!(
        rejected, [-2; 3],
        "grid_len mismatch, n . d <= 0, zero extent"
    );
    cabi_raw_negative_controls(&dims, &deps, &mut g);
    Ok(())
}

fn cabi_raw_negative_controls(dims: &[usize; 2], deps: &[i32; 6], g: &mut [i64]) {
    let n2 = [1i64, 1];
    let (d2, dp, gp) = (
        (dims.as_ptr(), 2),
        (deps.as_ptr(), 3),
        (g.as_mut_ptr(), g.len()),
    );
    let huge: [i32; 9] = [-1, 0, 2, 0, 0, 1, i32::MAX, 0, -(i32::MAX - 1)];
    let raw = [
        call_raw((std::ptr::null(), 2), n2.as_ptr(), dp, gp, 1),
        call_raw(d2, std::ptr::null(), dp, gp, 1),
        call_raw(d2, n2.as_ptr(), (std::ptr::null(), 3), gp, 1),
        call_raw(d2, n2.as_ptr(), (deps.as_ptr(), usize::MAX), gp, 1),
        call_raw(d2, n2.as_ptr(), dp, (std::ptr::null_mut(), g.len()), 1),
        call_raw(d2, n2.as_ptr(), dp, gp, 9_999),
        call_raw(
            ([4usize; 3].as_ptr(), 3),
            [1, 1 << 33, 1].as_ptr(),
            (huge.as_ptr(), 3),
            (g.as_mut_ptr(), 64),
            1,
        ),
    ];
    assert_eq!(
        raw, [-2; 7],
        "null dims/normal/deps/grid, dep overflow, workers overflow, skew overflow"
    );
}

#[test]
fn wave_o22b_affine_cabi_suite() -> TestResult {
    cabi_parity_and_errors()
}
