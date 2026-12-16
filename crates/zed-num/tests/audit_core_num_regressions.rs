//! Adversarial regression tests for `zed-num` soundness audit:
//! 1. `try_quantize_mx_block` & `quantize_mx_block` fail closed on `> 8`-bit & `e8m0` formats.
//! 2. `IntWidth` `bounds()`, `layout()`, and `packed_bytes()` clamp `1..=128` consistently.
//! 3. `unpack_t1_58_2bit` and `dot_t1_58_2bit` reject reserved `0b11` trit codes.
//! 4. `FloatFormat::F128` `round_rat` / `round_int` direct single-step RNE `f64` contract.

use zed_num::{
    FloatFormat, Int, IntWidth, NumError, OverflowMode, Rat, dequantize_mx_block, dot_t1_58_2bit,
    pack_t1_58_2bit, quantize_mx_block, try_quantize_mx_block, unpack_t1_58_2bit,
};

#[test]
fn mx_block_rejects_wide_and_e8m0_formats_without_silent_truncation() {
    let invalid = [
        FloatFormat::F16,
        FloatFormat::Bf16,
        FloatFormat::Tf32,
        FloatFormat::F32,
        FloatFormat::F64,
        FloatFormat::F128,
        FloatFormat::E8M0,
    ];
    for fmt in invalid {
        assert_eq!(
            try_quantize_mx_block(fmt, &[1.0, -2.0]),
            Err(NumError::OutOfRange),
            "try_quantize_mx_block must reject {fmt:?}"
        );
        // Legacy infallible wrapper must fail closed with NaN scale, never silently truncate bits.
        let blk = quantize_mx_block(fmt, &[1.0, -2.0]);
        assert!(
            blk.scale.is_nan(),
            "quantize_mx_block must emit NaN scale for {fmt:?}"
        );
        let dec = dequantize_mx_block(&blk);
        assert_eq!(dec.len(), 2);
        assert!(dec.iter().all(|v| v.is_nan()));
    }

    // Valid OCP MX element formats succeed cleanly.
    for fmt in [
        FloatFormat::F8E4M3Fn,
        FloatFormat::F8E5M2,
        FloatFormat::F6E2M3,
        FloatFormat::F6E3M2,
        FloatFormat::F4E2M1,
    ] {
        let blk = try_quantize_mx_block(fmt, &[1.0, -1.5, 0.5]);
        assert!(blk.is_ok(), "valid MX format {fmt:?} must succeed");
    }
}

#[test]
fn int_width_out_of_range_payloads_clamp_consistently_across_bounds_layout_and_bytes() {
    for (raw, clamped) in [
        (IntWidth::Signed(0), IntWidth::Signed(1)),
        (IntWidth::Signed(200), IntWidth::Signed(128)),
        (IntWidth::Unsigned(0), IntWidth::Unsigned(1)),
        (IntWidth::Unsigned(255), IntWidth::Unsigned(128)),
    ] {
        assert_eq!(raw.bounds(), clamped.bounds());
        let l_raw = raw.layout();
        let l_clamped = clamped.layout();
        assert_eq!(l_raw.bit_width, l_clamped.bit_width);
        assert_eq!(l_raw.register_bits, l_clamped.register_bits);
        assert_eq!(l_raw.alignment_bytes, l_clamped.alignment_bytes);
        assert_eq!(l_raw.is_sub_byte, l_clamped.is_sub_byte);
        assert_eq!(l_raw.simd_kind, l_clamped.simd_kind);
        assert_eq!(l_raw.tensor_core_mma, l_clamped.tensor_core_mma);
        assert!(l_raw.bit_width <= l_raw.register_bits);
        for count in [0usize, 1, 7, 8, 64] {
            assert_eq!(raw.packed_bytes(count), clamped.packed_bytes(count));
        }
    }
}

#[test]
fn t1_58_2bit_codecs_reject_reserved_0b11_code() {
    // 0b11 in slot 0 (0x03) and slot 2 (0x30) must both fail closed.
    assert_eq!(unpack_t1_58_2bit(&[0x03], 1), Err(NumError::OutOfRange));
    assert_eq!(unpack_t1_58_2bit(&[0x30], 3), Err(NumError::OutOfRange));
    assert_eq!(dot_t1_58_2bit(&[0x03], &[10]), Err(NumError::OutOfRange));
    assert_eq!(
        dot_t1_58_2bit(&[0x30], &[1, 2, 3]),
        Err(NumError::OutOfRange)
    );
    // Unused trailing bits beyond `count` in the final byte are not read.
    let packed = pack_t1_58_2bit(&[1, -1]).unwrap_or_default();
    assert_eq!(unpack_t1_58_2bit(&packed, 2), Ok(vec![1, -1]));
    assert_eq!(dot_t1_58_2bit(&packed, &[i32::MIN, i32::MIN]), Ok(0));
}

#[test]
fn f128_round_int_and_round_rat_follow_single_step_f64_rne_contract() {
    let huge = Int::pow2(1024);
    assert_eq!(
        FloatFormat::F128.round_int(&huge, OverflowMode::NonSaturate),
        f64::INFINITY
    );
    assert_eq!(
        FloatFormat::F128.round_int(&huge, OverflowMode::Saturate),
        f64::INFINITY
    );
    let r = Rat::new(Int::from(3), Int::from(4)).unwrap_or_else(|_| Rat::zero());
    assert_eq!(
        FloatFormat::F128.round_rat(&r, OverflowMode::NonSaturate),
        0.75
    );
}
