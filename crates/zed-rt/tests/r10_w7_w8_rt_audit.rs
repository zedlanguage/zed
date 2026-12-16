//! Adversarial regression tests for Track 2 W7/W8 `zed-rt` audit findings.

use zed_rt::frame_ring::{FrameRetention, FrameRingReleaseError};
use zed_rt::{
    FrameRing, FrameRingError, MAX_HEARTBEAT_WORKERS, TileGridLayout, TileSpec, WavefrontError,
    parse_worker_count_str,
};

/// R2: `parse_worker_count_str` must reject `+` prefix and saturate/clamp huge digit strings
/// to `MAX_HEARTBEAT_WORKERS`, matching `zed/selfhost/rt/worker_env.zed`.
#[test]
fn r01_worker_env_rejects_plus_prefix_and_clamps_huge_digits() {
    assert_eq!(
        parse_worker_count_str("+4"),
        None,
        "leading '+' must be rejected to match selfhost ASCII digit scanner"
    );
    assert_eq!(
        parse_worker_count_str("99999999999999999999999999999"),
        Some(MAX_HEARTBEAT_WORKERS),
        "huge positive digit strings must saturate and clamp to MAX_HEARTBEAT_WORKERS"
    );
}

/// R3a: `TileGridLayout::plan` must fail closed on `ti_count + tj_count - 1` overflow.
#[test]
fn r02_wavefront_plan_rejects_diagonals_overflow() {
    let spec = TileSpec::new(1, 1).expect("1x1 spec valid");
    let res = TileGridLayout::plan(usize::MAX - 1, usize::MAX - 1, spec);
    assert_eq!(
        res,
        Err(WavefrontError::InvalidGridDims {
            rows: usize::MAX - 1,
            cols: usize::MAX - 1,
        })
    );
}

/// R3b: `TileGridLayout::diag_tile_row_range` must not underflow on empty grids (`m == 0 || n == 0`).
#[test]
fn r03_wavefront_diag_tile_row_range_empty_grid_no_panic() {
    let lay = TileGridLayout::plan(0, 4, TileSpec::DEFAULT).expect("empty grid valid");
    let (lo, hi) = lay.diag_tile_row_range(0);
    assert!(
        lo > hi,
        "empty grid diagonal range must be empty (lo > hi), got ({lo}, {hi})"
    );
}

/// R4: `From<FrameRingReleaseError> for WavefrontError` preserves the underlying ring error.
#[test]
fn r04_wavefront_error_from_frame_ring_release_error() {
    let ring = FrameRing::new(FrameRetention::FixedRing(1), 1).expect("cap=1 ring");
    let rel_err = FrameRingReleaseError {
        ring: Box::new(ring),
        error: FrameRingError::InvalidCapacity {
            mode: "FixedRing",
            cap: 0,
        },
    };
    let wf_err = WavefrontError::from(rel_err);
    assert_eq!(
        wf_err,
        WavefrontError::FrameRing(FrameRingError::InvalidCapacity {
            mode: "FixedRing",
            cap: 0,
        })
    );
}
