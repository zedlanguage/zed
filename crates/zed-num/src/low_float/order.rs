//! Monotonic `totalOrder` key bijections and IEEE `nextUp` / `nextDown` stepping
//! for low-precision (`tf32`, FP8, FP6, FP4, `e8m0`) formats.

#![forbid(unsafe_code)]

use crate::low_float::ocp_mx::{
    canonicalize_low_bits, format_bit_mask, format_sign_bit, is_low_nan,
};
use crate::low_float::spec::FloatFormat;

/// Monotonic `totalOrder` key for any low-bit / `tf32` / `e8m0` format.
#[must_use]
pub(crate) const fn low_total_order_key(fmt: FloatFormat, raw: u32) -> u32 {
    let b = canonicalize_low_bits(fmt, raw);
    if matches!(fmt, FloatFormat::E8M0) {
        return b;
    }
    if fmt.is_fnuz() {
        return if b == 0x80 {
            255
        } else if b == 0x00 {
            127
        } else if b >= 0x81 {
            0xff - b
        } else {
            127 + b
        };
    }
    let sign_bit = format_sign_bit(fmt);
    let mask = format_bit_mask(fmt);
    if (b & sign_bit) != 0 {
        (!b) & mask
    } else {
        b | sign_bit
    }
}

/// Inverse of [`low_total_order_key`].
#[must_use]
pub(crate) const fn low_key_to_bits(fmt: FloatFormat, key: u32) -> u32 {
    if matches!(fmt, FloatFormat::E8M0) {
        return key & 0xff;
    }
    if fmt.is_fnuz() {
        let k = key & 0xff;
        return if k == 255 {
            0x80
        } else if k == 127 {
            0x00
        } else if k < 127 {
            0xff - k
        } else {
            k - 127
        };
    }
    let sign_bit = format_sign_bit(fmt);
    let mask = format_bit_mask(fmt);
    let k = key & mask;
    let raw = if (k & sign_bit) != 0 {
        k ^ sign_bit
    } else {
        (!k) & mask
    };
    canonicalize_low_bits(fmt, raw)
}

/// Returns `(min_non_nan_key, max_non_nan_key)` for a low-bit / `tf32` / `e8m0` format.
#[must_use]
pub(crate) const fn low_non_nan_key_bounds(fmt: FloatFormat) -> (u32, u32) {
    match fmt {
        FloatFormat::E8M0 | FloatFormat::F8E4M3Fnuz | FloatFormat::F8E5M2Fnuz => (0, 254),
        FloatFormat::F8E4M3 => (
            low_total_order_key(fmt, 0xf8),
            low_total_order_key(fmt, 0x78),
        ),
        FloatFormat::F8E4M3Fn => (
            low_total_order_key(fmt, 0xfe),
            low_total_order_key(fmt, 0x7e),
        ),
        FloatFormat::F8E5M2 => (
            low_total_order_key(fmt, 0xfc),
            low_total_order_key(fmt, 0x7c),
        ),
        FloatFormat::F6E2M3 | FloatFormat::F6E3M2 => (
            low_total_order_key(fmt, 0x3f),
            low_total_order_key(fmt, 0x1f),
        ),
        FloatFormat::F4E2M1 => (
            low_total_order_key(fmt, 0x0f),
            low_total_order_key(fmt, 0x07),
        ),
        _ => (
            low_total_order_key(FloatFormat::Tf32, 0x7_fc00),
            low_total_order_key(FloatFormat::Tf32, 0x3_fc00),
        ),
    }
}

/// Returns the least representable value strictly greater than `raw` in `fmt` (IEEE `nextUp`).
#[must_use]
pub(crate) const fn low_next_up(fmt: FloatFormat, raw: u32) -> u32 {
    let b = canonicalize_low_bits(fmt, raw);
    if is_low_nan(fmt, b) {
        return b;
    }
    let (_, max_k) = low_non_nan_key_bounds(fmt);
    let k = low_total_order_key(fmt, b);
    if k >= max_k {
        return b;
    }
    let sign_bit = format_sign_bit(fmt);
    if fmt.spec().has_signed_zero && b == sign_bit {
        return 1;
    }
    low_key_to_bits(fmt, k + 1)
}

/// Returns the greatest representable value strictly less than `raw` in `fmt` (IEEE `nextDown`).
#[must_use]
pub(crate) const fn low_next_down(fmt: FloatFormat, raw: u32) -> u32 {
    let b = canonicalize_low_bits(fmt, raw);
    if is_low_nan(fmt, b) {
        return b;
    }
    let (min_k, _) = low_non_nan_key_bounds(fmt);
    let k = low_total_order_key(fmt, b);
    if k <= min_k {
        return b;
    }
    let sign_bit = format_sign_bit(fmt);
    if fmt.spec().has_signed_zero && b == 0 {
        return sign_bit | 1;
    }
    low_key_to_bits(fmt, k - 1)
}
