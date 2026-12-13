//! Adversarial GPU emulation & OCP MX quantization audit for `zed-codegen`:
//! 1. `quantize_mxfp8_block32` near-power-of-2, subnormal, and `f32::MAX` regression
//!    proving exact binary exponent extraction and lossless `f64` scaling.
//! 2. Adversarial `f32` ties, subnormals, FNUZ unsigned zero, and `e8m0` boundary parity
//!    between `eval_gpu_sw_{encode,decode}_f32_bits` and `zed_num::FloatFormat`.
//! 3. `zed-benchkit` `1x -> 8x` scaling (`ExpectZero` and `MustAllocate`) + negative controls.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling, keep,
};
use zed_codegen::gpu::quant::{dequantize_mxfp8_block32, quantize_mxfp8_block32};
use zed_codegen::gpu::tiled::TiledGpuError;
use zed_codegen::low_float_emit::{
    eval_gpu_sw_decode_f32_bits, eval_gpu_sw_encode_f32_bits, eval_gpu_sw_pack_sub_byte,
    eval_gpu_sw_unpack_sub_byte,
};
use zed_num::{
    CanonE8M0, CanonF8E4M3Fn, FloatFormat, IntWidth, OverflowMode, pack_sub_byte_signed,
    unpack_sub_byte_signed,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn mxfp8_block32_near_power_of_two_and_subnormal_regression() -> TestRes {
    // Regression for Bug #1: `f32::log2()` rounds UP to integer k for values just below 2^k.
    // Exact binary exponent MUST match `CanonE8M0::from_max_abs_ocp_mx(f64::from(max_abs), 8)`.
    let adversarial_maxes: [f32; 8] = [
        f32::from_bits(0x407f_ffff), // 3.9999998 < 4.0 (floor_log2 = 1, f32::log2 = 2.0)
        f32::from_bits(0x40ff_ffff), // 7.9999995 < 8.0 (floor_log2 = 2, f32::log2 = 3.0)
        f32::from_bits(0x43ff_ffff), // 511.99997 < 512.0 (floor_log2 = 8, f32::log2 = 9.0)
        f32::from_bits(0x4100_0000), // exact 8.0 (floor_log2 = 3)
        f32::from_bits(0x0080_0000), // smallest normal f32 (2^-126)
        f32::from_bits(0x007f_ffff), // largest subnormal f32 (floor_log2 = -127)
        f32::from_bits(0x0000_0001), // smallest subnormal f32 (2^-149, clamped to -127)
        f32::MAX,                    // exp = 127 - 8 = 119; f64 scaling avoids f32 subnormal loss
    ];

    for &max_v in &adversarial_maxes {
        let mut block_vals = [0.0_f32; 32];
        block_vals[0] = max_v;
        block_vals[1] = -max_v;
        block_vals[2] = max_v * 0.5;
        block_vals[3] = -0.0;
        let q = quantize_mxfp8_block32(&block_vals)?;
        let want_scale =
            CanonE8M0::from_max_abs_ocp_mx(f64::from(max_v), FloatFormat::F8E4M3Fn).to_bits();
        assert_eq!(
            q.e8m0_scale,
            want_scale,
            "scale mismatch for max_v={max_v:e} (0x{:08x})",
            max_v.to_bits()
        );
        let exp = i32::from(q.e8m0_scale) - 127;
        let inv = 2.0_f64.powi(-exp);
        for (idx, &v) in block_vals.iter().enumerate() {
            let want_byte = CanonF8E4M3Fn::from_f64_sat(f64::from(v) * inv).to_bits();
            assert_eq!(q.payload[idx], want_byte, "payload[{idx}] mismatch");
        }
        let dq = dequantize_mxfp8_block32(&q);
        assert!(dq[0].is_finite() && dq[1].is_finite());
    }

    // All-zero block uses exp = 0 (e8m0 = 127) and zero payload.
    let zero_q = quantize_mxfp8_block32(&[0.0_f32; 32])?;
    assert_eq!(zero_q.e8m0_scale, 127);
    assert_eq!(zero_q.payload, [0u8; 32]);

    // Negative controls: NaN, +Inf, -Inf fail closed with NonFiniteInput.
    for bad in [f32::NAN, f32::INFINITY, f32::NEG_INFINITY] {
        let mut vals = [1.0_f32; 32];
        vals[17] = bad;
        assert_eq!(
            quantize_mxfp8_block32(&vals),
            Err(TiledGpuError::NonFiniteInput)
        );
    }
    Ok(())
}

const ADVERSARIAL_F32: [u32; 30] = [
    0x0000_0000, // +0.0
    0x8000_0000, // -0.0
    0x7f80_0000, // +Inf
    0xff80_0000, // -Inf
    0x7fc0_0000, // +qNaN
    0xffc0_0001, // -qNaN with payload
    0x7f80_0001, // +sNaN
    0x0000_0001, // smallest f32 subnormal
    0x0000_8000, // bf16 subnormal tie -> 0
    0x0000_8001, // bf16 subnormal >tie -> 1
    0x0001_8000, // bf16 subnormal odd tie -> 2
    0x007f_8000, // bf16 subnormal carry -> smallest normal
    0x0060_0000, // e8m0 subnormal exact tie -> 0
    0x0060_0001, // e8m0 subnormal >tie -> 1
    0x007f_ffff, // largest f32 subnormal
    0x0080_0000, // smallest normal f32
    0x3fc0_0000, // 1.5 (e8m0 odd tie -> 2.0)
    0x4040_0000, // 3.0 (e8m0 even tie -> 2.0)
    0x3fa0_0000, // 1.25 (f4e2m1 even tie -> 1.0)
    0x3fe0_0000, // 1.75 (f4e2m1 odd tie -> 2.0)
    0x3e80_0000, // 0.25 (f4e2m1 subnormal tie -> 0.0)
    0x3e80_0001, // >0.25 (f4e2m1 -> 0.5)
    0x43e0_0000, // 448.0 (f8e4m3fn max)
    0x43e8_0000, // 464.0 (f8e4m3fn tie to overflow)
    0x43f0_0000, // 480.0 (f8e4m3fn overflow)
    0x4370_0000, // 240.0 (f8e4m3fnuz max)
    0x4378_0000, // 248.0 (f8e4m3fnuz tie to overflow)
    0x4760_0000, // 57344.0 (f8e5m2 max)
    0x7f7f_ffff, // f32::MAX
    0xff7f_ffff, // -f32::MAX
];

#[test]
fn gpu_sw_codec_adversarial_f32_ties_subnormals_and_fnuz_parity() {
    let emulated = [
        FloatFormat::F16,
        FloatFormat::Bf16,
        FloatFormat::Tf32,
        FloatFormat::F8E4M3,
        FloatFormat::F8E4M3Fn,
        FloatFormat::F8E4M3Fnuz,
        FloatFormat::F8E5M2,
        FloatFormat::F8E5M2Fnuz,
        FloatFormat::F6E2M3,
        FloatFormat::F6E3M2,
        FloatFormat::F4E2M1,
        FloatFormat::E8M0,
    ];

    for fmt in emulated {
        for &bits in &ADVERSARIAL_F32 {
            let f = f32::from_bits(bits);
            for (sat, mode) in [
                (false, OverflowMode::NonSaturate),
                (true, OverflowMode::Saturate),
            ] {
                let sw = eval_gpu_sw_encode_f32_bits(fmt, bits, sat);
                let expected = fmt.encode_f64_bits(f64::from(f), mode) as u32;
                assert_eq!(
                    sw,
                    Some(expected),
                    "GPU SW encode mismatch for {fmt:?} f32=0x{bits:08x} sat={sat}"
                );
                if let Some(encoded) = sw {
                    let dec_sw = eval_gpu_sw_decode_f32_bits(fmt, encoded);
                    let fv = fmt.decode_bits_to_f64(u128::from(encoded)) as f32;
                    let dec_ref = if fv.is_nan() {
                        0x7fc0_0000
                    } else {
                        fv.to_bits()
                    };
                    assert_eq!(
                        dec_sw,
                        Some(dec_ref),
                        "GPU SW decode mismatch for {fmt:?} raw=0x{encoded:x}"
                    );
                }
            }
        }
    }

    // Sub-byte GPU pack/unpack clamping & round-trip parity.
    for (w, vals, clamped) in [
        (IntWidth::Signed(1), [-5, -1, 0, 1, 9], [-1, -1, -1, 1, 1]),
        (IntWidth::Signed(2), [-9, -2, 0, 1, 7], [-2, -2, 0, 1, 1]),
        (IntWidth::Signed(4), [-99, -8, 0, 7, 99], [-8, -8, 0, 7, 7]),
        (IntWidth::TernaryT158, [-9, -1, 0, 1, 9], [-1, -1, 0, 1, 1]),
    ] {
        for (lane, (&v, &want)) in vals.iter().zip(&clamped).enumerate() {
            let word = eval_gpu_sw_pack_sub_byte(w, v, lane as u32);
            let back = word.and_then(|wd| eval_gpu_sw_unpack_sub_byte(w, wd, lane as u32));
            assert_eq!(back, Some(want), "sub-byte {w:?} lane={lane} v={v}");
        }
    }
}

#[test]
fn mxfp8_and_subbyte_scaling_1x_to_8x_with_negative_controls() -> TestRes {
    // 1. ExpectZero 1x -> 8x linear scaling for MXFP8 block-32 quantize + dequantize.
    let rep_mx = check_scaling(
        "mxfp8_block32_quant_dequant_o_n",
        256,
        5,
        |n| {
            (0..n)
                .map(|i| {
                    let mut b = [0.0_f32; 32];
                    for (j, slot) in b.iter_mut().enumerate() {
                        *slot = (((i + j) % 63) as f32 - 31.0) * 0.25;
                    }
                    b[0] = f32::from_bits(0x40ff_ffff);
                    b
                })
                .collect::<Vec<[f32; 32]>>()
        },
        |blocks| {
            let mut acc = 0.0_f32;
            for blk in blocks.iter() {
                if let Ok(q) = quantize_mxfp8_block32(black_box(blk)) {
                    let dq = dequantize_mxfp8_block32(&q);
                    acc += dq[0] + dq[31];
                }
            }
            keep(blocks);
            black_box(acc)
        },
    )?;
    rep_mx.assert_bytes(BytesExpectation::ExpectZero)?;
    rep_mx.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    assert!(rep_mx.work_ratio <= PREFERRED_RATIO);

    // 2. MustAllocate 1x -> 8x linear scaling for sub-byte packed codecs across widths 2..=7.
    let rep_sb = check_scaling(
        "sub_byte_pack_unpack_w2_to_w7_o_n",
        1_024,
        5,
        |n| (0..n).map(|i| ((i % 3) as i16) - 1).collect::<Vec<i16>>(),
        |vals| {
            let mut acc = 0i64;
            for w in 2u8..=7u8 {
                if let Ok(p) = pack_sub_byte_signed(w, black_box(vals))
                    && let Ok(u) = unpack_sub_byte_signed(w, &p, vals.len())
                {
                    acc += i64::from(u[0]) + i64::from(u[u.len() - 1]);
                }
            }
            keep(vals);
            black_box(acc)
        },
    )?;
    rep_sb.assert_bytes(BytesExpectation::MustAllocate)?;
    rep_sb.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    assert!(rep_sb.work_ratio <= PREFERRED_RATIO);

    // 3. Negative controls: ExpectZero fails on allocating workload; MustAllocate fails on zero-alloc.
    assert!(matches!(
        rep_sb.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(rep_mx.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}
