//! Bit-exact JIT parity, baseline SSE2 (`has_avx = false`) odd-offset subslice
//! safety, CLIF/`vcode` audit (`pshufb`, `vpdpbusd`, `vpopcntb`, zero FPU, zero
//! `idiv`), AOT `.o` emission, and adversarial negative controls for
//! `R7-02b/quant-lut` (`crates/zed-codegen/src/quant_simd`).

#![forbid(unsafe_code)]

use std::error::Error;

use cranelift_codegen::ir::{AbiParam, types};
use cranelift_codegen::isa::{self, OwnedTargetIsa};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_codegen::quant_simd::{
    FixedBinOp, FixedFormat, FixedOverflowMode, Int8DotMode, LutQuantFormat,
    QUANT_KERNEL_PLAN_DOMAIN, QuantKernelOp, QuantKernelPlan, QuantLowerError, TernaryPack,
    build_lut_matvec_tables, compile_quant_kernel_jit, compile_quant_kernel_jit_with_isa,
    emit_quant_kernel_object, eval_fixed_i16_ref, eval_fixed_i32_ref, eval_i1_xnor_dot_ref,
    eval_i8_dot_ss_ref, eval_i8_dot_su_ref, eval_i8_dot_uu_ref, eval_lut_matvec_ref,
    eval_lut_quant_dot_ref, eval_t1_58_dot_ref, fill_lut_matvec_tables,
    inspect_quant_kernel_codegen, inspect_quant_kernel_codegen_with_isa,
    lower_quant_plan_into_module, pack_i1_bits, pack_lut_matvec_weights, pack_lut_quant_1d,
    pack_t1_58_base3, pack_t1_58_two_bit, round_shift_ties_to_even_i32,
    round_shift_ties_to_even_i64,
};
use zed_codegen::strategy::{ALL_TARGETS, TargetKind};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, OptLevel, find_disallowed_symbols, list_elf_symbols};
use zed_rt::RtHeap;

type TestRes = Result<(), Box<dyn Error>>;

const EDGE_LENS: [usize; 14] = [0, 1, 2, 3, 4, 7, 8, 15, 16, 17, 31, 32, 65, 129];

fn baseline_sse2_isa() -> Result<OwnedTargetIsa, Box<dyn Error>> {
    let mut fb = settings::builder();
    fb.set("opt_level", "speed")?;
    let isa_b = isa::lookup_by_name("x86_64")?;
    Ok(isa_b.finish(settings::Flags::new(fb))?)
}

fn baseline_ssse3_no_avx_isa() -> Result<OwnedTargetIsa, Box<dyn Error>> {
    x64_isa_with_flags(&[("has_sse3", "true"), ("has_ssse3", "true")])
}

fn x64_isa_with_flags(flags: &[(&str, &str)]) -> Result<OwnedTargetIsa, Box<dyn Error>> {
    let mut fb = settings::builder();
    fb.set("opt_level", "speed")?;
    let mut isa_b = isa::lookup_by_name("x86_64")?;
    for &(k, v) in flags {
        isa_b.set(k, v)?;
    }
    Ok(isa_b.finish(settings::Flags::new(fb))?)
}

fn gen_i8_acts(n: usize, seed: u64) -> Vec<i8> {
    (0..n)
        .map(|i| {
            let x = ((i as u64)
                .wrapping_mul(6364136223846793005)
                .wrapping_add(seed)
                >> 56) as u8;
            x as i8
        })
        .collect()
}

fn gen_format_vals(format: LutQuantFormat, n: usize, seed: u64) -> Vec<i8> {
    (0..n)
        .map(|i| {
            let h = ((i as u64)
                .wrapping_mul(11400714819323198485)
                .wrapping_add(seed)
                >> 58) as usize;
            match format {
                LutQuantFormat::T158Pair => [-1i8, 0, 1][h % 3],
                LutQuantFormat::I2Pair => [-2i8, -1, 0, 1][h % 4],
                LutQuantFormat::U2Pair => (h % 4) as i8,
                LutQuantFormat::I4 => ((h % 16) as i8) - 8,
                LutQuantFormat::U4 => (h % 16) as i8,
            }
        })
        .collect()
}

#[test]
fn jit_i1_xnor_popcnt_bit_exact_all_lengths_and_sse2_odd_subslices() -> TestRes {
    const {
        assert!(!QUANT_KERNEL_PLAN_DOMAIN.is_empty());
    }
    let plan = QuantKernelPlan::new(
        "zed_i1_xnor_dot",
        TargetKind::X86_64Avx2,
        QuantKernelOp::BinaryI1XnorDot,
        true,
        true,
    )?;
    let k_host = compile_quant_kernel_jit(&plan, OptLevel::Speed)?;
    let k_sse2 = compile_quant_kernel_jit_with_isa(&plan, baseline_sse2_isa()?)?;
    assert_eq!(k_host.symbol(), "zed_i1_xnor_dot");
    assert!(!k_host.entry_ptr().is_null());

    for &n_bits in &[0, 1, 2, 3, 4, 7, 8, 15, 16, 31, 32, 65, 127, 128, 129, 257] {
        let sa: Vec<i8> = (0..n_bits)
            .map(|i| if (i * 7 + 3) % 5 < 2 { 1 } else { -1 })
            .collect();
        let sb: Vec<i8> = (0..n_bits)
            .map(|i| if (i * 11 + 1) % 3 == 0 { 1 } else { -1 })
            .collect();
        let mut pa = pack_i1_bits(&sa)?;
        let mut pb = pack_i1_bits(&sb)?;
        // Pollute unused high bits in trailing partial byte to verify exact bitmasking!
        if n_bits % 8 != 0 {
            let last = pa.len() - 1;
            let hi_garbage = !((1u8 << (n_bits % 8)) - 1);
            pa[last] |= hi_garbage;
            pb[last] &= !hi_garbage;
        }
        let naive: i64 = sa
            .iter()
            .zip(&sb)
            .map(|(&x, &y)| i64::from(x) * i64::from(y))
            .sum();
        let expected = eval_i1_xnor_dot_ref(&pa, &pb, n_bits)?;
        assert_eq!(expected, naive, "ref oracle mismatch at n_bits={n_bits}");
        assert_eq!(k_host.exec_i1_xnor_dot(&pa, &pb, n_bits)?, expected);

        // Odd-offset subslices (&a[1..], &b[1..]) under baseline SSE2!
        let mut oa = vec![0xAAu8];
        oa.extend_from_slice(&pa);
        let mut ob = vec![0x55u8];
        ob.extend_from_slice(&pb);
        assert_eq!(
            k_sse2.exec_i1_xnor_dot(&oa[1..], &ob[1..], n_bits)?,
            expected
        );
    }
    Ok(())
}

#[test]
fn jit_t1_58_twobit_and_base3_and_lut_1d_dot_bit_exact_all_formats() -> TestRes {
    // 1. #t1_58 TwoBit (2.0b) & Base3FivePerByte (1.6b)
    for pack in [TernaryPack::TwoBit, TernaryPack::Base3FivePerByte] {
        let plan = QuantKernelPlan::new(
            format!("zed_t158_{}", pack.tag()),
            TargetKind::X86_64Avx2,
            QuantKernelOp::TernaryT158LutDot { pack },
            true,
            true,
        )?;
        let k_host = compile_quant_kernel_jit(&plan, OptLevel::Speed)?;
        let k_sse2 = compile_quant_kernel_jit_with_isa(&plan, baseline_ssse3_no_avx_isa()?)?;
        for &n in &[
            0, 1, 2, 3, 4, 5, 7, 8, 15, 16, 31, 32, 64, 65, 79, 80, 81, 165,
        ] {
            let trits = gen_format_vals(LutQuantFormat::T158Pair, n, 17);
            let acts = gen_i8_acts(n, 29);
            let packed = match pack {
                TernaryPack::TwoBit => pack_t1_58_two_bit(&trits)?,
                TernaryPack::Base3FivePerByte => pack_t1_58_base3(&trits)?,
            };
            let naive: i64 = trits
                .iter()
                .zip(&acts)
                .map(|(&w, &a)| i64::from(w) * i64::from(a))
                .sum();
            let expected = eval_t1_58_dot_ref(pack, &packed, &acts)?;
            assert_eq!(expected, naive, "t1_58 ref mismatch pack={pack:?} n={n}");
            assert_eq!(k_host.exec_t1_58_dot(&packed, &acts)?, expected);

            let mut ow = vec![0u8];
            ow.extend_from_slice(&packed);
            let mut oa = vec![0i8];
            oa.extend_from_slice(&acts);
            assert_eq!(k_sse2.exec_t1_58_dot(&ow[1..], &oa[1..])?, expected);
        }
    }

    // 2. 1D QuantLutDot across all 5 nibble formats (T158Pair, I2Pair, U2Pair, I4, U4)
    for format in [
        LutQuantFormat::T158Pair,
        LutQuantFormat::I2Pair,
        LutQuantFormat::U2Pair,
        LutQuantFormat::I4,
        LutQuantFormat::U4,
    ] {
        let plan = QuantKernelPlan::new(
            format!("zed_lut_dot_{}", format.tag()),
            TargetKind::X86_64Avx2,
            QuantKernelOp::QuantLutDot { format },
            true,
            true,
        )?;
        let k_host = compile_quant_kernel_jit(&plan, OptLevel::Speed)?;
        let k_sse2 = compile_quant_kernel_jit_with_isa(&plan, baseline_ssse3_no_avx_isa()?)?;
        for &n in &EDGE_LENS {
            let vals = gen_format_vals(format, n, 101 + u64::from(format.tag()));
            let acts = gen_i8_acts(n, 203 + u64::from(format.tag()));
            let packed = pack_lut_quant_1d(format, &vals)?;
            let naive: i64 = vals
                .iter()
                .zip(&acts)
                .map(|(&w, &a)| i64::from(w) * i64::from(a))
                .sum();
            let expected = eval_lut_quant_dot_ref(format, &packed, &acts)?;
            assert_eq!(expected, naive, "lut1d ref mismatch {format:?} n={n}");
            assert_eq!(k_host.exec_lut_quant_dot(&packed, &acts)?, expected);

            let mut ow = vec![0x77u8];
            ow.extend_from_slice(&packed);
            let mut oa = vec![-12i8];
            oa.extend_from_slice(&acts);
            assert_eq!(k_sse2.exec_lut_quant_dot(&ow[1..], &oa[1..])?, expected);
        }
    }
    Ok(())
}

#[test]
fn jit_tmac_dynamic_swizzle_lut_matvec_all_formats_rows_cols_and_sse2() -> TestRes {
    for format in [
        LutQuantFormat::T158Pair,
        LutQuantFormat::I2Pair,
        LutQuantFormat::U2Pair,
        LutQuantFormat::I4,
        LutQuantFormat::U4,
    ] {
        let plan = QuantKernelPlan::new(
            format!("zed_lut_mv_{}", format.tag()),
            TargetKind::X86_64Avx2,
            QuantKernelOp::QuantLutMatvec { format },
            true,
            true,
        )?;
        let k_host = compile_quant_kernel_jit(&plan, OptLevel::Speed)?;
        let k_sse2 = compile_quant_kernel_jit_with_isa(&plan, baseline_ssse3_no_avx_isa()?)?;
        let epn = format.elems_per_nibble();

        for &(rows, cols) in &[
            (0usize, 0usize),
            (0, 7),
            (1, 0),
            (1, 1),
            (3, 5),
            (7, 8),
            (15, 7),
            (16, 1),
            (16, 6),
            (17, 15),
            (31, 16),
            (32, 17),
            (65, 31),
        ] {
            let raw_w = gen_format_vals(format, rows * cols, (rows as u64) * 31 + cols as u64);
            let mut acts = gen_i8_acts(cols, (cols as u64) * 19 + 7);
            if cols >= 2 {
                acts[0] = i8::MIN;
                acts[1] = i8::MAX;
            }
            let packed_w = pack_lut_matvec_weights(format, rows, cols, &raw_w)?;
            let luts = build_lut_matvec_tables(format, &acts);
            let n_groups = cols.div_ceil(epn);
            let mut luts_reuse = vec![0u8; n_groups * 32];
            fill_lut_matvec_tables(format, &acts, &mut luts_reuse)?;
            assert_eq!(luts, luts_reuse);

            let mut expected = vec![0i32; rows];
            eval_lut_matvec_ref(format, rows, cols, &packed_w, &acts, &mut expected)?;
            for (r, &exp) in expected.iter().enumerate() {
                let naive: i32 = (0..cols)
                    .map(|c| i32::from(raw_w[r * cols + c]) * i32::from(acts[c]))
                    .sum();
                assert_eq!(
                    exp, naive,
                    "matvec ref mismatch {format:?} r={r} ({rows}x{cols})"
                );
            }

            let mut got = vec![-999i32; rows];
            k_host.exec_lut_matvec(rows, n_groups, &packed_w, &luts, &mut got)?;
            assert_eq!(
                got, expected,
                "host matvec mismatch {format:?} ({rows}x{cols})"
            );

            // Odd-offset subslices under baseline SSE2!
            let mut ow = vec![0xFFu8];
            ow.extend_from_slice(&packed_w);
            let mut ol = vec![0xEEu8];
            ol.extend_from_slice(&luts);
            let mut oy = vec![0x1234_5678i32; rows + 1];
            k_sse2.exec_lut_matvec(rows, n_groups, &ow[1..], &ol[1..], &mut oy[1..])?;
            assert_eq!(oy[0], 0x1234_5678);
            assert_eq!(&oy[1..], expected.as_slice());
        }
    }
    Ok(())
}

#[test]
fn jit_i8_wide_vnni_sdot_bit_exact_extremal_and_multi_chunk_no_overflow() -> TestRes {
    for mode in [
        Int8DotMode::SignedSigned,
        Int8DotMode::SignedUnsigned,
        Int8DotMode::UnsignedUnsigned,
    ] {
        let plan = QuantKernelPlan::new(
            format!("zed_i8_dot_{}", mode.tag()),
            TargetKind::X86_64Avx512,
            QuantKernelOp::Int8WideDot {
                mode,
                require_hw_vnni_sdot: true,
            },
            true,
            true,
        )?;
        let k_host = compile_quant_kernel_jit(&plan, OptLevel::Speed)?;
        let k_sse2 = compile_quant_kernel_jit_with_isa(&plan, baseline_sse2_isa()?)?;

        for &n in &EDGE_LENS {
            let a_i8 = gen_i8_acts(n, 41);
            let b_i8 = gen_i8_acts(n, 83);
            let a_u8: Vec<u8> = a_i8.iter().map(|&v| v as u8).collect();
            let b_u8: Vec<u8> = b_i8.iter().map(|&v| v as u8).collect();

            match mode {
                Int8DotMode::SignedSigned => {
                    let exp = eval_i8_dot_ss_ref(&a_i8, &b_i8)?;
                    assert_eq!(k_host.exec_i8_dot_ss(&a_i8, &b_i8)?, exp);
                    let mut oa = vec![1i8];
                    oa.extend_from_slice(&a_i8);
                    let mut ob = vec![-1i8];
                    ob.extend_from_slice(&b_i8);
                    assert_eq!(k_sse2.exec_i8_dot_ss(&oa[1..], &ob[1..])?, exp);
                }
                Int8DotMode::SignedUnsigned => {
                    let exp = eval_i8_dot_su_ref(&a_i8, &b_u8)?;
                    assert_eq!(k_host.exec_i8_dot_su(&a_i8, &b_u8)?, exp);
                    let mut oa = vec![1i8];
                    oa.extend_from_slice(&a_i8);
                    let mut ob = vec![2u8];
                    ob.extend_from_slice(&b_u8);
                    assert_eq!(k_sse2.exec_i8_dot_su(&oa[1..], &ob[1..])?, exp);
                }
                Int8DotMode::UnsignedUnsigned => {
                    let exp = eval_i8_dot_uu_ref(&a_u8, &b_u8)?;
                    assert_eq!(k_host.exec_i8_dot_uu(&a_u8, &b_u8)?, exp);
                    let mut oa = vec![3u8];
                    oa.extend_from_slice(&a_u8);
                    let mut ob = vec![4u8];
                    ob.extend_from_slice(&b_u8);
                    assert_eq!(k_sse2.exec_i8_dot_uu(&oa[1..], &ob[1..])?, exp);
                }
            }
        }

        // Multi-chunk overflow test (> 131_072 bytes = I8_DOT_CHUNK_BYTES) at extremal values!
        let big_n = 140_005usize;
        match mode {
            Int8DotMode::SignedSigned => {
                let a = vec![i8::MIN; big_n];
                let b = vec![i8::MIN; big_n];
                let exp = (big_n as i64) * 128 * 128;
                assert_eq!(k_host.exec_i8_dot_ss(&a, &b)?, exp);
            }
            Int8DotMode::SignedUnsigned => {
                let a = vec![i8::MIN; big_n];
                let b = vec![u8::MAX; big_n];
                let exp = (big_n as i64) * (-128) * 255;
                assert_eq!(k_host.exec_i8_dot_su(&a, &b)?, exp);
            }
            Int8DotMode::UnsignedUnsigned => {
                let a = vec![u8::MAX; big_n];
                let b = vec![u8::MAX; big_n];
                let exp = (big_n as i64) * 255 * 255;
                assert_eq!(k_host.exec_i8_dot_uu(&a, &b)?, exp);
            }
        }
    }
    Ok(())
}

#[test]
fn jit_fixed_q_format_exact_ties_to_even_and_zero_fpu_all_modes() -> TestRes {
    // 1. Exhaustive unbiased ties-to-even verification for s = 0, 1, 2, 15, 23 (pos & neg ties!).
    assert_eq!(round_shift_ties_to_even_i32(7, 0), 7);
    assert_eq!(round_shift_ties_to_even_i64(-9, 0), -9);
    // s = 2: 0.25 -> 0, 0.5 -> 0 (even), 0.75 -> 1, 1.25 -> 1, 1.5 -> 2 (even), -0.5 -> 0, -1.5 -> -2
    let cases_s2 = [
        (0, 0),
        (1, 0),
        (2, 0),
        (3, 1),
        (4, 1),
        (5, 1),
        (6, 2),
        (7, 2),
        (-1, 0),
        (-2, 0),
        (-3, -1),
        (-4, -1),
        (-5, -1),
        (-6, -2),
        (-7, -2),
    ];
    for &(acc, want) in &cases_s2 {
        assert_eq!(round_shift_ties_to_even_i32(acc, 2), want);
        assert_eq!(
            round_shift_ties_to_even_i64(i64::from(acc), 2),
            i64::from(want)
        );
    }
    // s = 1: 0.5 -> 0, 1.5 -> 2, -0.5 -> 0, -1.5 -> -2, plus extremal & clamped shifts
    assert_eq!(round_shift_ties_to_even_i32(1, 1), 0);
    assert_eq!(round_shift_ties_to_even_i32(3, 1), 2);
    assert_eq!(round_shift_ties_to_even_i32(-1, 1), 0);
    assert_eq!(round_shift_ties_to_even_i32(-3, 1), -2);
    assert_eq!(round_shift_ties_to_even_i32(i32::MAX, 1), 1 << 30);
    assert_eq!(round_shift_ties_to_even_i32(i32::MIN, 31), -1);
    assert_eq!(round_shift_ties_to_even_i32(i32::MAX, 35), 1);
    assert_eq!(round_shift_ties_to_even_i64(i64::MAX, 1), 1i64 << 62);
    assert_eq!(round_shift_ties_to_even_i64(i64::MIN, 63), -1);
    assert_eq!(round_shift_ties_to_even_i64(i64::MAX, 70), 1);

    // 2. 16-bit Q-formats: Q1.15, Q8.8, Q16.0 across Add/Sub/Mul and WrappingExact/Saturating
    let fmts_16 = [
        FixedFormat::Q1_15,
        FixedFormat::new(8, 8)?,
        FixedFormat::new(16, 0)?,
    ];
    for &fmt in &fmts_16 {
        for op in [FixedBinOp::Add, FixedBinOp::Sub, FixedBinOp::Mul] {
            for overflow in [
                FixedOverflowMode::WrappingExact,
                FixedOverflowMode::Saturating,
            ] {
                let plan = QuantKernelPlan::new(
                    format!(
                        "zed_fix16_{}_{}_{}",
                        fmt.frac_bits,
                        op.tag(),
                        overflow.tag()
                    ),
                    TargetKind::X86_64Avx2,
                    QuantKernelOp::FixedSimdBinOp {
                        format: fmt,
                        op,
                        overflow,
                    },
                    true,
                    true,
                )?;
                let k_host = compile_quant_kernel_jit(&plan, OptLevel::Speed)?;
                let k_sse2 = compile_quant_kernel_jit_with_isa(&plan, baseline_sse2_isa()?)?;
                for &n in &[0usize, 1, 3, 7, 8, 9, 15, 16, 17, 33] {
                    let mut a: Vec<i16> = (0..n)
                        .map(|i| ((i as i32) * 3_571 - 24_000) as i16)
                        .collect();
                    let mut b: Vec<i16> = (0..n)
                        .map(|i| ((i as i32) * -4_111 + 19_000) as i16)
                        .collect();
                    if n >= 4 {
                        a[0] = i16::MIN;
                        b[0] = i16::MIN;
                        a[1] = i16::MAX;
                        b[1] = i16::MAX;
                        a[2] = 1 << (fmt.frac_bits.saturating_sub(1));
                        b[2] = 3;
                        a[3] = -(1 << (fmt.frac_bits.saturating_sub(1)));
                        b[3] = 3;
                    }
                    let mut exp = vec![0i16; n];
                    eval_fixed_i16_ref(fmt, op, overflow, &a, &b, &mut exp)?;
                    let mut got = vec![0i16; n];
                    k_host.exec_fixed_i16(&a, &b, &mut got)?;
                    assert_eq!(
                        got, exp,
                        "Q{}.{} {op:?}/{overflow:?} n={n}",
                        fmt.int_bits, fmt.frac_bits
                    );

                    let mut oa = vec![11i16];
                    oa.extend_from_slice(&a);
                    let mut ob = vec![-7i16];
                    ob.extend_from_slice(&b);
                    let mut oo = vec![0x55AAu16 as i16; n + 1];
                    k_sse2.exec_fixed_i16(&oa[1..], &ob[1..], &mut oo[1..])?;
                    assert_eq!(oo[0], 0x55AAu16 as i16);
                    assert_eq!(&oo[1..], exp.as_slice());
                }
            }
        }
    }

    // 3. 32-bit Q-formats: Q9.23, Q16.16, Q32.0 across Add/Sub/Mul and WrappingExact/Saturating
    let fmts_32 = [
        FixedFormat::Q9_23,
        FixedFormat::Q16_16,
        FixedFormat::new(32, 0)?,
    ];
    for &fmt in &fmts_32 {
        for op in [FixedBinOp::Add, FixedBinOp::Sub, FixedBinOp::Mul] {
            for overflow in [
                FixedOverflowMode::WrappingExact,
                FixedOverflowMode::Saturating,
            ] {
                let plan = QuantKernelPlan::new(
                    format!(
                        "zed_fix32_{}_{}_{}",
                        fmt.frac_bits,
                        op.tag(),
                        overflow.tag()
                    ),
                    TargetKind::X86_64Avx2,
                    QuantKernelOp::FixedSimdBinOp {
                        format: fmt,
                        op,
                        overflow,
                    },
                    true,
                    true,
                )?;
                let k_host = compile_quant_kernel_jit(&plan, OptLevel::Speed)?;
                let k_sse2 = compile_quant_kernel_jit_with_isa(&plan, baseline_sse2_isa()?)?;
                for &n in &[0usize, 1, 2, 3, 4, 5, 7, 8, 17] {
                    let mut a: Vec<i32> = (0..n)
                        .map(|i| {
                            (i as i32)
                                .wrapping_mul(123_456_789)
                                .wrapping_sub(900_000_000)
                        })
                        .collect();
                    let mut b: Vec<i32> = (0..n)
                        .map(|i| {
                            (i as i32)
                                .wrapping_mul(-98_765_431)
                                .wrapping_add(700_000_000)
                        })
                        .collect();
                    if n >= 4 {
                        a[0] = i32::MIN;
                        b[0] = i32::MIN;
                        a[1] = i32::MAX;
                        b[1] = i32::MAX;
                        a[2] = 1 << (fmt.frac_bits.saturating_sub(1));
                        b[2] = 3;
                        a[3] = -(1 << (fmt.frac_bits.saturating_sub(1)));
                        b[3] = 5;
                    }
                    let mut exp = vec![0i32; n];
                    eval_fixed_i32_ref(fmt, op, overflow, &a, &b, &mut exp)?;
                    let mut got = vec![0i32; n];
                    k_host.exec_fixed_i32(&a, &b, &mut got)?;
                    assert_eq!(
                        got, exp,
                        "Q{}.{} {op:?}/{overflow:?} n={n}",
                        fmt.int_bits, fmt.frac_bits
                    );

                    let mut oa = vec![19i32];
                    oa.extend_from_slice(&a);
                    let mut ob = vec![-23i32];
                    ob.extend_from_slice(&b);
                    let mut oo = vec![0x3344_5566i32; n + 1];
                    k_sse2.exec_fixed_i32(&oa[1..], &ob[1..], &mut oo[1..])?;
                    assert_eq!(oo[0], 0x3344_5566);
                    assert_eq!(&oo[1..], exp.as_slice());
                }
            }
        }
    }
    Ok(())
}

fn audit_sse2_unaligned_and_pure_int(plan: &QuantKernelPlan) -> Result<(), Box<dyn Error>> {
    let insp = inspect_quant_kernel_codegen_with_isa(plan, baseline_sse2_isa()?)?;
    assert!(
        insp.uses_simd_types,
        "expected 128b SIMD in {}",
        plan.symbol
    );
    assert!(!insp.has_fpu_op, "unexpected FPU op in {}", plan.symbol);
    assert!(!insp.has_hw_div_op, "unexpected hw div in {}", plan.symbol);
    assert!(insp.code_bytes > 0);

    // Every 128-bit SIMD slice load/store in CLIF must use unaligned `notrap` (never `trusted`).
    for line in insp.clif.lines() {
        let has_vec = line.contains(".i8x16")
            || line.contains(".i16x8")
            || line.contains(".i32x4")
            || line.contains(".i64x2");
        if has_vec && (line.contains("load.") || line.contains("store ")) {
            assert!(!line.contains("trusted"), "aligned trusted SIMD op: {line}");
            assert!(line.contains("notrap"), "missing notrap SIMD op: {line}");
        }
    }

    // Baseline SSE2 vcode must not fold non-stack slice pointers into aligned-only SSE ops.
    let aligned_ops = [
        "movdqa", "movapd", "movaps", "paddb", "paddw", "paddd", "paddq", "psubb", "psubw",
        "psubd", "psubq", "pmullw", "pmulld", "pxor", "pand", "por", "packssdw", "packsswb",
    ];
    let mut saw_movdqu = false;
    for line in insp.vcode.lines() {
        let t = line.trim();
        let m = t.split_whitespace().next().unwrap_or("");
        if matches!(m, "movdqu" | "movups" | "movupd") {
            saw_movdqu = true;
        }
        if aligned_ops.contains(&m) && t.contains('(') {
            let aligned_base = t.contains("(%rsp") || t.contains("(%rbp") || t.contains("(%rip");
            assert!(
                aligned_base,
                "baseline SSE2 folded misaligned slice pointer into `{m}` in {}: {t}",
                plan.symbol
            );
        }
    }
    assert!(
        saw_movdqu,
        "expected unaligned movdqu in baseline SSE2 vcode for {}:\n{}",
        plan.symbol, insp.vcode
    );
    Ok(())
}

fn plan_avx2(sym: &str, op: QuantKernelOp) -> Result<QuantKernelPlan, QuantLowerError> {
    QuantKernelPlan::new(sym, TargetKind::X86_64Avx2, op, true, true)
}

#[test]
fn sse2_vcode_audit_hw_vnni_pshufb_vpopcntb_and_aot_elf_hygiene() -> TestRes {
    let heap = RtHeap::new();
    let audit_plans = [
        plan_avx2("audit_i1", QuantKernelOp::BinaryI1XnorDot)?,
        plan_avx2(
            "audit_t158_b3",
            QuantKernelOp::TernaryT158LutDot {
                pack: TernaryPack::Base3FivePerByte,
            },
        )?,
        plan_avx2(
            "audit_i4_dot",
            QuantKernelOp::QuantLutDot {
                format: LutQuantFormat::I4,
            },
        )?,
        plan_avx2(
            "audit_tmac_mv",
            QuantKernelOp::QuantLutMatvec {
                format: LutQuantFormat::I4,
            },
        )?,
        plan_avx2(
            "audit_i8_su",
            QuantKernelOp::Int8WideDot {
                mode: Int8DotMode::SignedUnsigned,
                require_hw_vnni_sdot: false,
            },
        )?,
        plan_avx2(
            "audit_fix16",
            QuantKernelOp::FixedSimdBinOp {
                format: FixedFormat::Q1_15,
                op: FixedBinOp::Mul,
                overflow: FixedOverflowMode::Saturating,
            },
        )?,
        plan_avx2(
            "audit_fix32",
            QuantKernelOp::FixedSimdBinOp {
                format: FixedFormat::Q9_23,
                op: FixedBinOp::Mul,
                overflow: FixedOverflowMode::WrappingExact,
            },
        )?,
    ];

    for plan in &audit_plans {
        audit_sse2_unaligned_and_pure_int(plan)?;
        let host_insp = inspect_quant_kernel_codegen(plan, OptLevel::Speed)?;
        assert!(host_insp.uses_simd_types && !host_insp.has_fpu_op && !host_insp.has_hw_div_op);
        if matches!(plan.op, QuantKernelOp::BinaryI1XnorDot) {
            assert!(host_insp.uses_popcnt);
        }
        if plan.op.requires_pshufb_tbl() {
            assert!(host_insp.uses_swizzle_lut);
        }
        let obj_bytes = emit_quant_kernel_object(plan, OptLevel::Speed)?;
        let syms = list_elf_symbols(&obj_bytes)?;
        assert!(syms.iter().any(|s| s == &plan.symbol));
        assert!(find_disallowed_symbols(&obj_bytes, COMPILER_SYMBOL_DENYLIST)?.is_empty());
    }

    let ssse3_isa = x64_isa_with_flags(&[("has_ssse3", "true")])?;
    let mv_ssse3 = inspect_quant_kernel_codegen_with_isa(&audit_plans[3], ssse3_isa)?;
    assert!(mv_ssse3.vcode.contains("pshufb"));

    let vnni_isa = x64_isa_with_flags(&[
        ("has_sse3", "true"),
        ("has_ssse3", "true"),
        ("has_sse41", "true"),
        ("has_sse42", "true"),
        ("has_avx", "true"),
        ("has_avx2", "true"),
        ("has_avx_vnni", "true"),
    ])?;
    let vnni_insp = inspect_quant_kernel_codegen_with_isa(&audit_plans[4], vnni_isa)?;
    assert!(vnni_insp.has_vnni_or_sdot_vcode && vnni_insp.vcode.contains("vpdpbusd"));

    let bitalg_isa = x64_isa_with_flags(&[
        ("has_sse3", "true"),
        ("has_ssse3", "true"),
        ("has_sse41", "true"),
        ("has_sse42", "true"),
        ("has_avx", "true"),
        ("has_avx2", "true"),
        ("has_avx512f", "true"),
        ("has_avx512vl", "true"),
        ("has_avx512bitalg", "true"),
    ])?;
    let i1_bitalg = inspect_quant_kernel_codegen_with_isa(&audit_plans[0], bitalg_isa)?;
    assert!(i1_bitalg.vcode.contains("vpopcntb"));
    assert!(matches!(
        compile_quant_kernel_jit_with_isa(&audit_plans[3], baseline_sse2_isa()?),
        Err(QuantLowerError::TargetBlocker {
            feature: "pshufb_tbl",
            ..
        })
    ));
    let mut bad_plan = audit_plans[0].clone();
    bad_plan.symbol.clear();
    assert!(compile_quant_kernel_jit(&bad_plan, OptLevel::Fast).is_err());
    assert!(emit_quant_kernel_object(&bad_plan, OptLevel::Fast).is_err());
    assert!(inspect_quant_kernel_codegen(&bad_plan, OptLevel::Fast).is_err());
    let mut dup_jit = JITModule::new(JITBuilder::with_isa(
        baseline_sse2_isa()?,
        default_libcall_names(),
    ));
    lower_quant_plan_into_module(&mut dup_jit, &audit_plans[0])?;
    assert!(lower_quant_plan_into_module(&mut dup_jit, &audit_plans[0]).is_err());
    let mut bad_sig = dup_jit.make_signature();
    bad_sig.params.push(AbiParam::new(types::I32));
    dup_jit.declare_function(&audit_plans[4].symbol, Linkage::Export, &bad_sig)?;
    assert!(lower_quant_plan_into_module(&mut dup_jit, &audit_plans[4]).is_err());
    let mut dup_obj = ObjectModule::new(ObjectBuilder::new(
        baseline_sse2_isa()?,
        "dup_obj",
        default_libcall_names(),
    )?);
    lower_quant_plan_into_module(&mut dup_obj, &audit_plans[0])?;
    assert!(lower_quant_plan_into_module(&mut dup_obj, &audit_plans[0]).is_err());
    dup_obj.declare_function(&audit_plans[4].symbol, Linkage::Export, &bad_sig)?;
    assert!(lower_quant_plan_into_module(&mut dup_obj, &audit_plans[4]).is_err());
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn adversarial_target_blockers_invalid_formats_pack_errors_and_exec_guards() -> TestRes {
    for bad_sym in ["", "9bad", "bad-sym", "bad sym"] {
        assert!(matches!(
            plan_avx2(bad_sym, QuantKernelOp::BinaryI1XnorDot),
            Err(QuantLowerError::InvalidSymbol { .. })
        ));
    }
    assert!(matches!(
        QuantKernelPlan::new(
            "na",
            TargetKind::X86_64Avx2,
            QuantKernelOp::BinaryI1XnorDot,
            true,
            false
        ),
        Err(QuantLowerError::NonAffineSwizzleBlocked)
    ));
    for (m, n) in [(0, 16), (0, 32), (8, 7), (16, 17), (1, 63)] {
        assert!(matches!(
            FixedFormat::new(m, n),
            Err(QuantLowerError::InvalidFixedFormat { .. })
        ));
        let bad_op = QuantKernelOp::FixedSimdBinOp {
            format: FixedFormat {
                int_bits: m,
                frac_bits: n,
            },
            op: FixedBinOp::Mul,
            overflow: FixedOverflowMode::WrappingExact,
        };
        assert!(matches!(
            plan_avx2("bad_fix", bad_op),
            Err(QuantLowerError::InvalidFixedFormat { .. })
        ));
    }

    let (mut blocked_simd, mut blocked_vnni) = (0usize, 0usize);
    for target in ALL_TARGETS {
        let p_lut = QuantKernelPlan::new(
            "t_lut",
            target,
            QuantKernelOp::QuantLutMatvec {
                format: LutQuantFormat::T158Pair,
            },
            true,
            true,
        );
        let p_vnni = QuantKernelPlan::new(
            "t_vnni",
            target,
            QuantKernelOp::Int8WideDot {
                mode: Int8DotMode::SignedUnsigned,
                require_hw_vnni_sdot: true,
            },
            true,
            true,
        );
        match target {
            TargetKind::WasmScalar
            | TargetKind::McuCortexM
            | TargetKind::McuRv32im
            | TargetKind::HdlVerilog => {
                assert!(matches!(
                    p_lut,
                    Err(QuantLowerError::TargetBlocker {
                        feature: "pshufb_tbl",
                        ..
                    })
                ));
                assert!(matches!(
                    p_vnni,
                    Err(QuantLowerError::TargetBlocker {
                        feature: "native_simd_128",
                        ..
                    })
                ));
                blocked_simd += 1;
            }
            TargetKind::X86_64Avx2 | TargetKind::WasmSimd128 | TargetKind::GpuMetal => {
                assert!(p_lut.is_ok());
                assert!(matches!(
                    p_vnni,
                    Err(QuantLowerError::TargetBlocker {
                        feature: "vnni_sdot",
                        ..
                    })
                ));
                blocked_vnni += 1;
            }
            _ => assert!(p_lut.is_ok() && p_vnni.is_ok()),
        }
    }
    assert_eq!((blocked_simd, blocked_vnni), (4, 3));

    let d1 = plan_avx2(
        "k",
        QuantKernelOp::QuantLutDot {
            format: LutQuantFormat::I4,
        },
    )?
    .plan_digest;
    let d2 = plan_avx2(
        "k",
        QuantKernelOp::QuantLutDot {
            format: LutQuantFormat::U4,
        },
    )?
    .plan_digest;
    assert_ne!(d1, d2);

    assert!(pack_i1_bits(&[0]).is_err());
    assert!(pack_t1_58_two_bit(&[2]).is_err());
    assert!(pack_t1_58_base3(&[-2]).is_err());
    for (fmt, bad_v) in [
        (LutQuantFormat::T158Pair, 2i8),
        (LutQuantFormat::I2Pair, 2),
        (LutQuantFormat::U2Pair, -1),
        (LutQuantFormat::I4, 8),
        (LutQuantFormat::U4, 16),
    ] {
        assert!(pack_lut_quant_1d(fmt, &[bad_v]).is_err());
    }
    assert!(pack_lut_matvec_weights(LutQuantFormat::I4, 2, 2, &[0, 0, 0]).is_err());
    assert!(fill_lut_matvec_tables(LutQuantFormat::I4, &[1, 2], &mut [0u8; 32]).is_err());
    assert!(eval_i1_xnor_dot_ref(&[], &[0], 1).is_err());
    assert!(eval_t1_58_dot_ref(TernaryPack::Base3FivePerByte, &[243], &[1]).is_err());
    assert!(eval_t1_58_dot_ref(TernaryPack::TwoBit, &[], &[1]).is_err());
    assert!(eval_lut_quant_dot_ref(LutQuantFormat::I4, &[], &[1]).is_err());
    assert!(eval_lut_matvec_ref(LutQuantFormat::I4, 2, 2, &[0], &[1, 2], &mut [0, 0]).is_err());
    assert!(eval_lut_matvec_ref(LutQuantFormat::I4, 2, 2, &[0, 0], &[1], &mut [0, 0]).is_err());
    assert!(eval_i8_dot_ss_ref(&[1], &[1, 2]).is_err());
    assert!(eval_i8_dot_su_ref(&[1], &[1, 2]).is_err());
    assert!(eval_i8_dot_uu_ref(&[1], &[1, 2]).is_err());
    let (add, wrap) = (FixedBinOp::Add, FixedOverflowMode::WrappingExact);
    assert!(eval_fixed_i16_ref(FixedFormat::Q9_23, add, wrap, &[], &[], &mut []).is_err());
    assert!(eval_fixed_i16_ref(FixedFormat::Q1_15, add, wrap, &[1], &[1, 2], &mut [0]).is_err());
    assert!(eval_fixed_i32_ref(FixedFormat::Q1_15, add, wrap, &[], &[], &mut []).is_err());
    assert!(eval_fixed_i32_ref(FixedFormat::Q9_23, add, wrap, &[1], &[1, 2], &mut [0]).is_err());

    let jit_fast = |name: &str, op: QuantKernelOp| -> Result<_, Box<dyn Error>> {
        Ok(compile_quant_kernel_jit(
            &plan_avx2(name, op)?,
            OptLevel::Fast,
        )?)
    };
    let k_i1 = jit_fast("g_i1", QuantKernelOp::BinaryI1XnorDot)?;
    assert!(k_i1.exec_i1_xnor_dot(&[], &[0], usize::MAX).is_err());
    assert!(k_i1.exec_i1_xnor_dot(&[], &[0], 1).is_err());
    assert!(k_i1.exec_t1_58_dot(&[], &[]).is_err());
    assert!(k_i1.exec_lut_quant_dot(&[], &[]).is_err());
    assert!(k_i1.exec_lut_matvec(0, 0, &[], &[], &mut []).is_err());
    assert!(k_i1.exec_i8_dot_ss(&[], &[]).is_err());
    assert!(k_i1.exec_i8_dot_su(&[], &[]).is_err());
    assert!(k_i1.exec_i8_dot_uu(&[], &[]).is_err());
    assert!(k_i1.exec_fixed_i16(&[], &[], &mut []).is_err());
    assert!(k_i1.exec_fixed_i32(&[], &[], &mut []).is_err());

    let k_b3 = jit_fast(
        "g_b3",
        QuantKernelOp::TernaryT158LutDot {
            pack: TernaryPack::Base3FivePerByte,
        },
    )?;
    assert!(k_b3.exec_i1_xnor_dot(&[], &[], 0).is_err());
    assert!(k_b3.exec_t1_58_dot(&[], &[1]).is_err());
    assert!(k_b3.exec_t1_58_dot(&[250], &[1]).is_err());

    let k_mv = jit_fast(
        "g_mv",
        QuantKernelOp::QuantLutMatvec {
            format: LutQuantFormat::I4,
        },
    )?;
    for bad in [
        k_mv.exec_lut_matvec(2, 2, &[0, 0], &[0; 64], &mut [0]),
        k_mv.exec_lut_matvec(2, 2, &[0], &[0; 64], &mut [0, 0]),
        k_mv.exec_lut_matvec(2, 2, &[0, 0], &[0; 32], &mut [0, 0]),
        k_mv.exec_lut_matvec(8, usize::MAX / 2, &[], &[], &mut [0; 8]),
        k_mv.exec_lut_matvec(0, usize::MAX, &[], &[], &mut []),
    ] {
        assert!(bad.is_err());
    }

    let k_ld = jit_fast(
        "g_ld",
        QuantKernelOp::QuantLutDot {
            format: LutQuantFormat::I4,
        },
    )?;
    assert!(k_ld.exec_lut_quant_dot(&[], &[1]).is_err());

    let k_f16 = jit_fast(
        "g_f16",
        QuantKernelOp::FixedSimdBinOp {
            format: FixedFormat::Q1_15,
            op: add,
            overflow: wrap,
        },
    )?;
    assert!(k_f16.exec_fixed_i32(&[], &[], &mut []).is_err());
    assert!(k_f16.exec_fixed_i16(&[1], &[1, 2], &mut [0]).is_err());

    let k_f32 = jit_fast(
        "g_f32",
        QuantKernelOp::FixedSimdBinOp {
            format: FixedFormat::Q9_23,
            op: add,
            overflow: wrap,
        },
    )?;
    assert!(k_f32.exec_fixed_i16(&[], &[], &mut []).is_err());
    assert!(k_f32.exec_fixed_i32(&[1], &[1, 2], &mut [0]).is_err());

    assert_eq!(LutQuantFormat::I4.decode_two_bit(1), 0);
    assert_eq!(LutQuantFormat::T158Pair.decode_nibble_scalar(1), 1);
    Ok(())
}
