//! Regression tests for `RT-08` (`abi_gen_wave` 1D stencil i128 widening).

use zed_rt::abi_gen_wave::zed_rt_wavefront_stencil_1d_run;

#[test]
fn stencil_1d_large_weights_use_exact_i128_without_wrapping() {
    let weights = [1_000_000_000i64, 1_000_000_000i64, 1_000_000_000i64];
    let mut buf = [5_000_000_000i64, 5_000_000_000i64, 5_000_000_000i64];
    #[expect(unsafe_code, reason = "C-ABI stencil test with valid stack slices")]
    // SAFETY: `weights` has 3 valid i64s and `buf` has `buf.len()` valid mutable i64s.
    let rc = unsafe {
        zed_rt_wavefront_stencil_1d_run(
            buf.len(),
            1,
            weights.as_ptr(),
            3_000_000_000,
            1,
            1,
            buf.as_mut_ptr(),
            1,
        )
    };
    assert_eq!(rc, 0);
    assert_eq!(buf, [5_000_000_000, 5_000_000_000, 5_000_000_000]);
}
