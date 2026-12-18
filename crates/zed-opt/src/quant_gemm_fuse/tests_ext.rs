//! Extended unit tests for zero-allocation fused GEMV/GEMM (`Q4_0`/`Q8_0`/`f32`/`f64`)
//! and on-the-fly IEEE-754 `f16` micro-kernels.

#![forbid(unsafe_code)]

use super::{
    QuantOperand, f16_gemm_fused_into, f16_gemv_fused_into, f16_gemv_reference, f16_to_f32,
    f16_to_f64, f32_to_f16, quant_gemm_fused_into, quant_gemm_fused_nt_into, quant_gemm_reference,
    quant_gemv_f32_fused_into, quant_gemv_f32_reference, quant_gemv_fused, quant_gemv_fused_into,
    quant_gemv_reference,
};
use zed_zir::NodeId;
use zed_zir::ml_kernel::{KernelShape, QuantFormat, QuantKernelPlan, ReductionOrder};

fn mk_plan(format: QuantFormat, order: ReductionOrder) -> QuantKernelPlan {
    QuantKernelPlan {
        theta: NodeId(0),
        update: NodeId(1),
        format,
        codec: format.canonical_codec(),
        shape: KernelShape::Gemv,
        block: format.canonical_block(),
        super_block: if format == QuantFormat::Q4K { 64 } else { 0 },
        lanes: 8,
        order,
        row_parallel: true,
    }
}

fn lcg_f64(n: usize, seed: u64) -> Vec<f64> {
    let mut s = seed | 1;
    (0..n)
        .map(|_| {
            s = s
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            ((s >> 11) as f64 / (1u64 << 53) as f64) - 0.5
        })
        .collect()
}

fn make_words(plan: &QuantKernelPlan, rows: usize, cols: usize) -> Vec<i64> {
    let cpw = plan.codec.codes_per_word.max(1) as usize;
    let total_words = (rows * cols).div_ceil(cpw);
    (0..total_words)
        .map(|i| {
            let v = i64::try_from(i.wrapping_mul(2_654_435_761) % 65_536).unwrap_or(0);
            if plan.codec.mask == 0 {
                (v % 255) - 127
            } else {
                v
            }
        })
        .collect()
}

#[test]
fn fused_into_matches_reference_bit_for_bit_across_all_formats() {
    let (rows, cols) = (6, 128);
    let x = lcg_f64(cols, 11);
    let scales = lcg_f64(rows * cols, 17);
    let supers = lcg_f64(rows * cols, 23);
    for format in QuantFormat::ALL {
        let p = mk_plan(format, ReductionOrder::SequentialLeftToRight);
        let words = make_words(&p, rows, cols);
        let lut = format.decode_table();
        let op = QuantOperand {
            words: &words,
            scales: &scales,
            super_scales: &supers,
            lut: if p.codec.lut { &lut } else { &[] },
            rows,
            cols,
        };
        let reference = quant_gemv_reference(&p, &op, &x);
        let mut out = vec![0.0f64; rows];
        quant_gemv_fused_into(&p, &op, &x, &mut out);
        let ref_bits: Vec<u64> = reference.iter().map(|v| v.to_bits()).collect();
        let out_bits: Vec<u64> = out.iter().map(|v| v.to_bits()).collect();
        assert_eq!(ref_bits, out_bits, "bit mismatch for {format:?}");
    }
}

#[test]
fn canonical_stack_tree_matches_multi_partition_across_odd_block_counts() {
    for blocks in [1usize, 2, 3, 5, 7, 8, 9, 13] {
        let rows = 4;
        let cols = blocks * 32;
        let x = lcg_f64(cols, 31 + blocks as u64);
        let scales = lcg_f64(rows * blocks, 41);
        for format in [QuantFormat::I4, QuantFormat::Q80, QuantFormat::MxFp4] {
            let p = mk_plan(format, ReductionOrder::CanonicalBlockTree);
            let words = make_words(&p, rows, cols);
            let lut = format.decode_table();
            let op = QuantOperand {
                words: &words,
                scales: &scales,
                super_scales: &[],
                lut: if p.codec.lut { &lut } else { &[] },
                rows,
                cols,
            };
            let mut single = vec![0.0f64; rows];
            quant_gemv_fused_into(&p, &op, &x, &mut single);
            let multi = quant_gemv_fused(&p, &op, &x, 3);
            let s_bits: Vec<u64> = single.iter().map(|v| v.to_bits()).collect();
            let m_bits: Vec<u64> = multi.iter().map(|v| v.to_bits()).collect();
            assert_eq!(s_bits, m_bits, "blocks={blocks}, format={format:?}");
        }
    }
}

#[test]
fn quant_gemm_fused_and_nt_match_reference_bit_for_bit() {
    let (m, n, k) = (5, 4, 64);
    let b_row = lcg_f64(k * n, 53);
    let mut b_col = vec![0.0f64; n * k];
    for r in 0..k {
        for c in 0..n {
            b_col[c * k + r] = b_row[r * n + c];
        }
    }
    let scales = lcg_f64(m * k, 59);
    let supers = lcg_f64(m * k, 61);
    for format in [QuantFormat::I4, QuantFormat::Q80, QuantFormat::Q4K] {
        let p = mk_plan(format, ReductionOrder::SequentialLeftToRight);
        let words = make_words(&p, m, k);
        let op = QuantOperand {
            words: &words,
            scales: &scales,
            super_scales: &supers,
            lut: &[],
            rows: m,
            cols: k,
        };
        let expected = quant_gemm_reference(&p, &op, &b_row, n);
        let mut out_row = vec![0.0f64; m * n];
        let mut out_nt = vec![0.0f64; m * n];
        quant_gemm_fused_into(&p, &op, &b_row, n, &mut out_row);
        quant_gemm_fused_nt_into(&p, &op, &b_col, n, &mut out_nt);
        let exp_bits: Vec<u64> = expected.iter().map(|v| v.to_bits()).collect();
        let row_bits: Vec<u64> = out_row.iter().map(|v| v.to_bits()).collect();
        let nt_bits: Vec<u64> = out_nt.iter().map(|v| v.to_bits()).collect();
        assert_eq!(exp_bits, row_bits, "row GEMM mismatch for {format:?}");
        assert_eq!(exp_bits, nt_bits, "NT GEMM mismatch for {format:?}");
    }
}

#[test]
fn quant_gemv_f32_matches_reference_bit_for_bit() {
    let (rows, cols) = (4, 64);
    let x: Vec<f32> = lcg_f64(cols, 71).into_iter().map(|v| v as f32).collect();
    let scales = lcg_f64(rows * cols, 73);
    for format in [QuantFormat::I4, QuantFormat::Q80, QuantFormat::MxFp4] {
        let p = mk_plan(format, ReductionOrder::SequentialLeftToRight);
        let words = make_words(&p, rows, cols);
        let lut = format.decode_table();
        let op = QuantOperand {
            words: &words,
            scales: &scales,
            super_scales: &[],
            lut: if p.codec.lut { &lut } else { &[] },
            rows,
            cols,
        };
        let reference = quant_gemv_f32_reference(&p, &op, &x);
        let mut out = vec![0.0f32; rows];
        quant_gemv_f32_fused_into(&p, &op, &x, &mut out);
        let r_bits: Vec<u32> = reference.iter().map(|v| v.to_bits()).collect();
        let o_bits: Vec<u32> = out.iter().map(|v| v.to_bits()).collect();
        assert_eq!(r_bits, o_bits, "f32 GEMV mismatch for {format:?}");
    }
}

#[test]
fn f16_codec_handles_special_values_and_subnormals() {
    assert_eq!(f16_to_f32(0x0000).to_bits(), 0.0f32.to_bits());
    assert_eq!(f16_to_f32(0x8000).to_bits(), (-0.0f32).to_bits());
    assert_eq!(f16_to_f32(0x3C00), 1.0f32);
    assert_eq!(f16_to_f32(0xBC00), -1.0f32);
    assert_eq!(f16_to_f64(0x4000), 2.0f64);
    assert!(f16_to_f32(0x7C00).is_infinite() && f16_to_f32(0x7C00).is_sign_positive());
    assert!(f16_to_f32(0xFC00).is_infinite() && f16_to_f32(0xFC00).is_sign_negative());
    assert!(f16_to_f32(0x7E00).is_nan());
    // Smallest positive subnormal: 2^-24
    let sub = f16_to_f32(0x0001);
    assert!((sub - 5.960_464_5e-8_f32).abs() < 1e-12);
    assert_eq!(f32_to_f16(sub), 0x0001);
    assert_eq!(f32_to_f16(0.0), 0x0000);
    assert_eq!(f32_to_f16(-0.0), 0x8000);
    assert_eq!(f32_to_f16(1.0), 0x3C00);
    assert_eq!(f32_to_f16(f32::INFINITY), 0x7C00);
    assert_eq!(f32_to_f16(f32::NEG_INFINITY), 0xFC00);
    assert_eq!(f32_to_f16(100_000.0), 0x7C00);
    assert_eq!(f32_to_f16(1e-12), 0x0000);
    assert!(f16_to_f32(f32_to_f16(f32::NAN)).is_nan());
}

#[test]
fn f16_gemv_and_gemm_match_reference_bit_for_bit() {
    let (m, n, k) = (6, 4, 32);
    let w_f16: Vec<u16> = lcg_f64(m * k, 83)
        .into_iter()
        .map(|v| f32_to_f16((v * 4.0) as f32))
        .collect();
    let x: Vec<f32> = lcg_f64(k, 89).into_iter().map(|v| v as f32).collect();
    let expected_v = f16_gemv_reference(&w_f16, m, k, &x);
    let mut out_v = vec![0.0f32; m];
    f16_gemv_fused_into(&w_f16, m, k, &x, &mut out_v);
    assert_eq!(
        expected_v.iter().map(|v| v.to_bits()).collect::<Vec<_>>(),
        out_v.iter().map(|v| v.to_bits()).collect::<Vec<_>>()
    );

    let b: Vec<f32> = lcg_f64(k * n, 97).into_iter().map(|v| v as f32).collect();
    let mut out_m = vec![0.0f32; m * n];
    f16_gemm_fused_into(&w_f16, &b, m, n, k, &mut out_m);
    for col in 0..n {
        let col_vec: Vec<f32> = (0..k).map(|kk| b[kk * n + col]).collect();
        let ref_col = f16_gemv_reference(&w_f16, m, k, &col_vec);
        for row in 0..m {
            assert_eq!(
                out_m[row * n + col].to_bits(),
                ref_col[row].to_bits(),
                "f16 GEMM mismatch at ({row}, {col})"
            );
        }
    }
}
