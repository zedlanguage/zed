//! Unit and property tests for `zed-types::quant` (`R6-01b/fixed-quant`,
//! `design/04-05 §5–§6`): `FixedSpec(m, n)`, bit-exact ties-to-even shift
//! rounding, all 17 `QuantElem` carriers (incl. CDNA3 `#fp8_*fnuz`/`#fp8_e3m4`),
//! `storageOnly` classifier, OCP MX / NVFP4 descriptors, deterministic seeded
//! stochastic PRNG, and domain-separated BLAKE3 hashing.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;

use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_types::quant::{
    FixedSpec, FixedStorage, NanEncoding, QuantElem, QuantRounding, QuantScale, QuantSpec,
    QuantTypeError, ScaleCarrier, StochasticSeed, ZeroPointMode, fixed_add_exact,
    fixed_mul_round_ties_to_even, fixed_sub_exact, quantize_rat_ties_to_even,
    shift_round_ties_to_even, stochastic_prng_u64,
};

type TestRes = Result<(), Box<dyn Error>>;

fn rat(n: i64, d: i64) -> Result<Rat, Box<dyn Error>> {
    Ok(Rat::new(Int::from(n), Int::from(d))?)
}

fn exact_rat_round_ties_even(num: i64, shift: u16) -> i64 {
    let denom = 1i128 << shift;
    let n = i128::from(num);
    let q = n.div_euclid(denom);
    let r = n.rem_euclid(denom);
    let half = denom / 2;
    let rounded = if r > half || (r == half && q.rem_euclid(2) != 0) {
        q + 1
    } else {
        q
    };
    rounded as i64
}

#[test]
fn fixed_spec_bounds_storage_widening_and_validation() -> TestRes {
    let q1_15 = FixedSpec::signed(1, 15)?;
    assert_eq!(q1_15.total_bits(), 16);
    assert_eq!(q1_15.storage(), FixedStorage::I16);
    assert_eq!(q1_15.storage().bits(), 16);
    assert!(q1_15.storage().is_signed());
    assert_eq!(q1_15.storage().as_str(), "i16");
    assert_eq!(q1_15.min_raw(), Int::from(-32768));
    assert_eq!(q1_15.max_raw(), Int::from(32767));
    assert_eq!(q1_15.min_rat(), rat(-1, 1)?);
    assert_eq!(q1_15.max_rat(), rat(32767, 32768)?);
    assert_eq!(q1_15.ulp(), rat(1, 32768)?);
    assert!(q1_15.contains_rat(&rat(-1, 1)?));
    assert!(!q1_15.contains_rat(&rat(1, 1)?));
    assert_eq!(q1_15.to_string(), "Fixed(intBits: 1, fracBits: 15)");

    let uq0_8 = FixedSpec::unsigned(0, 8)?;
    assert_eq!(uq0_8.storage(), FixedStorage::U8);
    assert!(!uq0_8.storage().is_signed());
    assert_eq!(uq0_8.storage().bits(), 8);
    assert_eq!(uq0_8.storage().as_str(), "u8");
    assert_eq!(uq0_8.min_raw(), Int::zero());
    assert_eq!(uq0_8.max_raw(), Int::from(255));
    assert_eq!(uq0_8.min_rat(), Rat::zero());
    assert_eq!(uq0_8.max_rat(), rat(255, 256)?);
    assert_eq!(uq0_8.to_string(), "UFixed(intBits: 0, fracBits: 8)");

    // Exercise every FixedStorage width (8/16/32/64/128 signed & unsigned).
    for (spec, expected, bits, name) in [
        (FixedSpec::signed(1, 7)?, FixedStorage::I8, 8, "i8"),
        (FixedSpec::unsigned(4, 4)?, FixedStorage::U8, 8, "u8"),
        (FixedSpec::signed(1, 15)?, FixedStorage::I16, 16, "i16"),
        (FixedSpec::unsigned(8, 8)?, FixedStorage::U16, 16, "u16"),
        (FixedSpec::signed(9, 23)?, FixedStorage::I32, 32, "i32"),
        (FixedSpec::unsigned(16, 16)?, FixedStorage::U32, 32, "u32"),
        (FixedSpec::signed(16, 40)?, FixedStorage::I64, 64, "i64"),
        (FixedSpec::unsigned(20, 40)?, FixedStorage::U64, 64, "u64"),
        (FixedSpec::signed(64, 64)?, FixedStorage::I128, 128, "i128"),
        (
            FixedSpec::unsigned(64, 64)?,
            FixedStorage::U128,
            128,
            "u128",
        ),
    ] {
        assert_eq!(spec.storage(), expected);
        assert_eq!(spec.storage().bits(), bits);
        assert_eq!(spec.storage().as_str(), name);
        assert_eq!(spec.storage().is_signed(), spec.signed);
    }

    // Widening product and sum/difference rules (§5).
    let prod = q1_15.mul_widened(q1_15)?;
    assert_eq!(prod, FixedSpec::signed(2, 30)?);
    let mixed_prod = q1_15.mul_widened(uq0_8)?;
    assert_eq!(mixed_prod, FixedSpec::signed(2, 23)?);
    let sum_spec = q1_15.add_sub_widened(FixedSpec::signed(3, 12)?, false)?;
    assert_eq!(sum_spec, FixedSpec::signed(4, 15)?);
    let sub_unsigned = uq0_8.add_sub_widened(uq0_8, true)?;
    assert_eq!(sub_unsigned, FixedSpec::signed(2, 8)?);
    let mixed_add = uq0_8.add_sub_widened(q1_15, false)?;
    assert_eq!(mixed_add, FixedSpec::signed(2, 15)?);

    // Invalid FixedSpec rejections.
    assert_eq!(
        FixedSpec::signed(0, 15),
        Err(QuantTypeError::SignedMissingSignBit { int_bits: 0 })
    );
    assert_eq!(
        FixedSpec::unsigned(0, 0),
        Err(QuantTypeError::InvalidFixedWidth { total_bits: 0 })
    );
    assert_eq!(
        FixedSpec::signed(65, 64),
        Err(QuantTypeError::InvalidFixedWidth { total_bits: 129 })
    );
    Ok(())
}

#[test]
fn fixed_shift_round_ties_to_even_and_exact_arithmetic_match_rationals() -> TestRes {
    // Exhaustive check against exact rational rounding across shifts 0..=4 and signed range.
    assert_eq!(shift_round_ties_to_even(&Int::from(7), 0), Int::from(7));
    assert_eq!(shift_round_ties_to_even(&Int::from(-7), 0), Int::from(-7));
    for shift in 1u16..=4 {
        for acc in -64i64..=64 {
            let got = shift_round_ties_to_even(&Int::from(acc), shift);
            let want = Int::from(exact_rat_round_ties_even(acc, shift));
            assert_eq!(got, want, "mismatch for acc={acc}, shift={shift}");
        }
    }

    // Specific ties-to-even cases from design/04-05 §2.2 & §5.
    assert_eq!(shift_round_ties_to_even(&Int::from(1), 1), Int::from(0)); // 0.5 -> 0
    assert_eq!(shift_round_ties_to_even(&Int::from(3), 1), Int::from(2)); // 1.5 -> 2
    assert_eq!(shift_round_ties_to_even(&Int::from(5), 1), Int::from(2)); // 2.5 -> 2
    assert_eq!(shift_round_ties_to_even(&Int::from(-1), 1), Int::from(0)); // -0.5 -> 0
    assert_eq!(shift_round_ties_to_even(&Int::from(-3), 1), Int::from(-2)); // -1.5 -> -2
    assert_eq!(shift_round_ties_to_even(&Int::from(-5), 1), Int::from(-2)); // -2.5 -> -2

    // Quantize, add, sub, mul-round, and overflow rejection.
    let q4_4 = FixedSpec::signed(4, 4)?; // [-8, 7.9375]
    let q2_6 = FixedSpec::signed(2, 6)?; // [-2, 1.984375]
    let half = quantize_rat_ties_to_even(&rat(1, 2)?, q4_4)?;
    assert_eq!(half, Int::from(8));
    // Halfway tie at 1/32 for Q4.4: 0.25 -> 0, 0.5 -> 0 (even), 0.75 -> 1, 1.5 -> 2 (even).
    assert_eq!(quantize_rat_ties_to_even(&rat(1, 64)?, q4_4)?, Int::from(0));
    assert_eq!(quantize_rat_ties_to_even(&rat(1, 32)?, q4_4)?, Int::from(0));
    assert_eq!(quantize_rat_ties_to_even(&rat(3, 64)?, q4_4)?, Int::from(1));
    assert_eq!(quantize_rat_ties_to_even(&rat(3, 32)?, q4_4)?, Int::from(2));
    assert_eq!(quantize_rat_ties_to_even(&rat(5, 32)?, q4_4)?, Int::from(2));
    assert!(matches!(
        quantize_rat_ties_to_even(&rat(8, 1)?, q4_4),
        Err(QuantTypeError::FixedValueOverflow { .. })
    ));

    let a = quantize_rat_ties_to_even(&rat(3, 2)?, q4_4)?; // 1.5 -> 24
    let b = quantize_rat_ties_to_even(&rat(1, 4)?, q2_6)?; // 0.25 -> 16
    assert_eq!(fixed_add_exact(&a, q4_4, &b, q2_6, q4_4)?, Int::from(28)); // 1.75
    assert_eq!(fixed_sub_exact(&a, q4_4, &b, q2_6, q4_4)?, Int::from(20)); // 1.25
    // 1.5 * 0.25 = 0.375 -> 6/16 in Q4.4
    assert_eq!(
        fixed_mul_round_ties_to_even(&a, q4_4, &b, q2_6, q4_4)?,
        Int::from(6)
    );
    // Upscaling shift branch (dst_frac > prod_frac)
    let q4_0 = FixedSpec::signed(4, 0)?;
    assert_eq!(
        fixed_mul_round_ties_to_even(&Int::from(2), q4_0, &Int::from(1), q4_0, q4_4)?,
        Int::from(32)
    );
    // Overflow checks on add and mul.
    let big = quantize_rat_ties_to_even(&rat(7, 1)?, q4_4)?;
    assert!(matches!(
        fixed_add_exact(&big, q4_4, &big, q4_4, q4_4),
        Err(QuantTypeError::FixedValueOverflow { .. })
    ));
    assert!(matches!(
        fixed_mul_round_ties_to_even(&big, q4_4, &big, q4_4, q4_4),
        Err(QuantTypeError::FixedValueOverflow { .. })
    ));
    Ok(())
}

#[test]
fn quant_elem_catalog_storage_only_and_cdna3_fnuz_non_aliasing() -> TestRes {
    assert_eq!(QuantElem::ALL.len(), 17);
    let mut names = BTreeSet::new();
    let mut hashes = BTreeSet::new();

    for elem in QuantElem::ALL {
        let name = elem.atom_name();
        assert!(names.insert(name));
        assert_eq!(QuantElem::parse(name)?, elem);
        assert_eq!(QuantElem::parse(&format!("#{name}"))?, elem);
        assert_eq!(elem.to_string(), format!("#{name}"));
        let info = elem.info();
        assert_eq!(info.elem, elem);
        assert_eq!(info.storage_only, elem.is_storage_only());
        assert_eq!(info.is_fnuz, elem.is_cdna3_fnuz());
        assert_eq!(info.bits_per_elem, elem.bits_per_elem());
        assert!(hashes.insert(elem.content_hash()));
    }
    assert_eq!(hashes.len(), 17);

    // Normative storageOnly partition (§6.2).
    for so in [
        QuantElem::I1,
        QuantElem::T1_58,
        QuantElem::I2,
        QuantElem::U2,
        QuantElem::I4,
        QuantElem::U4,
        QuantElem::Fp4E2M1,
        QuantElem::Fp6E2M3,
        QuantElem::Fp6E3M2,
        QuantElem::E8M0,
    ] {
        assert!(so.is_storage_only(), "{so} must be storageOnly");
    }
    for comp in [
        QuantElem::I8,
        QuantElem::U8,
        QuantElem::Fp8E4M3,
        QuantElem::Fp8E5M2,
        QuantElem::Fp8E4M3Fnuz,
        QuantElem::Fp8E5M2Fnuz,
        QuantElem::Fp8E3M4,
    ] {
        assert!(!comp.is_storage_only(), "{comp} must be compute-capable");
    }

    // Exact Table 6.2 numerical ranges, biases, mantissa steps, and CDNA3 non-aliasing.
    let e4m3 = QuantElem::Fp8E4M3.info();
    let e4m3fnuz = QuantElem::Fp8E4M3Fnuz.info();
    assert_eq!(
        (e4m3.exp_bias, e4m3.has_signed_zero, e4m3.max_val),
        (7, true, rat(448, 1)?)
    );
    assert_eq!(
        (
            e4m3fnuz.exp_bias,
            e4m3fnuz.has_signed_zero,
            e4m3fnuz.max_val,
            e4m3fnuz.nan_encoding
        ),
        (8, false, rat(240, 1)?, NanEncoding::NegativeZero0x80)
    );
    assert!(!QuantElem::Fp8E4M3.is_aliasing_compatible(QuantElem::Fp8E4M3Fnuz));
    assert!(!QuantElem::Fp8E5M2.is_aliasing_compatible(QuantElem::Fp8E5M2Fnuz));
    assert!(QuantElem::Fp8E4M3Fnuz.is_aliasing_compatible(QuantElem::Fp8E4M3Fnuz));

    let e5m2 = QuantElem::Fp8E5M2.info();
    let e5m2fnuz = QuantElem::Fp8E5M2Fnuz.info();
    assert_eq!(
        (e5m2.exp_bias, e5m2.has_inf, e5m2.has_signed_zero),
        (15, true, true)
    );
    assert_eq!(
        (
            e5m2fnuz.exp_bias,
            e5m2fnuz.has_inf,
            e5m2fnuz.has_signed_zero
        ),
        (16, false, false)
    );

    let e3m4 = QuantElem::Fp8E3M4.info();
    assert_eq!(
        (e3m4.exp_bias, e3m4.max_val, e3m4.mantissa_step),
        (3, rat(31, 2)?, Some(rat(1, 16)?))
    );
    assert_eq!(QuantElem::Fp4E2M1.info().max_val, rat(6, 1)?);
    assert_eq!(QuantElem::Fp6E2M3.info().max_val, rat(15, 2)?);
    assert_eq!(QuantElem::Fp6E3M2.info().max_val, rat(28, 1)?);

    // Informal `"bf8"` alias rejected with explicit `#fp8_e5m2` guidance.
    assert_eq!(
        QuantElem::parse("bf8"),
        Err(QuantTypeError::AmbiguousFormatAlias {
            alias: "bf8".to_owned(),
            canonical: "fp8_e5m2",
        })
    );
    assert_eq!(
        QuantElem::parse("#posit8"),
        Err(QuantTypeError::UnknownQuantElem {
            name: "posit8".to_owned(),
        })
    );
    Ok(())
}

#[test]
fn quant_spec_effective_bits_packed_bytes_prng_and_blake3_hashes() -> TestRes {
    let mut interner = Interner::new();
    let seed_sym = interner.intern("seed");

    let mxfp4 = QuantSpec::new(
        QuantElem::Fp4E2M1,
        QuantScale::Mx {
            block_size: 32,
            scale_type: ScaleCarrier::E8M0,
        },
        QuantRounding::NearestEven,
    )?;
    assert!(mxfp4.is_storage_only());
    assert_eq!(mxfp4.effective_bits_per_elem(), rat(17, 4)?); // 4.25 bits
    assert_eq!(mxfp4.packed_storage_bytes(32), Some(17)); // 16 + 1
    assert_eq!(mxfp4.packed_storage_bytes(0), Some(0));

    let nvfp4 = QuantSpec::new(
        QuantElem::Fp4E2M1,
        QuantScale::NvFp4 {
            block_size: 16,
            scale_type: ScaleCarrier::Fp8E4M3,
            outer_type: ScaleCarrier::F32,
        },
        QuantRounding::Stochastic {
            seed: StochasticSeed::Dynamic(seed_sym),
        },
    )?;
    assert_eq!(nvfp4.effective_bits_per_elem(), rat(9, 2)?); // 4.50 bits
    assert_eq!(nvfp4.packed_storage_bytes(32), Some(16 + 2 + 4)); // 16 elem + 2 fp8 + 4 f32 outer
    assert_eq!(nvfp4.packed_storage_bytes(0), Some(0));
    assert!(
        nvfp4
            .to_string()
            .contains("#nvfp4(block: 16, scaleType: #fp8_e4m3, outer: f32)")
    );
    assert!(nvfp4.to_string().contains("#stochastic(seed: <param>)"));

    let mxfp6 = QuantSpec::new(
        QuantElem::Fp6E2M3,
        QuantScale::Mx {
            block_size: 32,
            scale_type: ScaleCarrier::E8M0,
        },
        QuantRounding::NearestAway,
    )?;
    assert_eq!(mxfp6.effective_bits_per_elem(), rat(25, 4)?); // 6.25 bits

    let mxfp8 = QuantSpec::new(
        QuantElem::Fp8E4M3,
        QuantScale::Mx {
            block_size: 32,
            scale_type: ScaleCarrier::E8M0,
        },
        QuantRounding::ToZero,
    )?;
    assert!(!mxfp8.is_storage_only());
    assert_eq!(mxfp8.effective_bits_per_elem(), rat(33, 4)?); // 8.25 bits

    let grp_sym = QuantSpec::new(
        QuantElem::I4,
        QuantScale::Group {
            size: 128,
            scale_type: ScaleCarrier::F16,
            zero_point: ZeroPointMode::Symmetric,
        },
        QuantRounding::Stochastic {
            seed: StochasticSeed::Const(42),
        },
    )?;
    assert_eq!(grp_sym.effective_bits_per_elem(), rat(33, 8)?); // 4.125
    assert_eq!(grp_sym.packed_storage_bytes(128), Some(64 + 2));
    assert!(grp_sym.to_string().contains("#stochastic(seed: 42)"));

    let grp_asym = QuantSpec::new(
        QuantElem::I4,
        QuantScale::Group {
            size: 128,
            scale_type: ScaleCarrier::F16,
            zero_point: ZeroPointMode::Asymmetric,
        },
        QuantRounding::NearestEven,
    )?;
    assert_eq!(grp_asym.packed_storage_bytes(128), Some(64 + 2 + 1));

    let per_tensor = QuantSpec::new(
        QuantElem::T1_58,
        QuantScale::PerTensor {
            scale_type: ScaleCarrier::F32,
            zero_point: ZeroPointMode::Symmetric,
        },
        QuantRounding::NearestEven,
    )?;
    assert_eq!(per_tensor.packed_storage_bytes(4), Some(1 + 4));
    assert!(per_tensor.to_string().contains("#perTensor"));

    let per_chan = QuantSpec::new(
        QuantElem::I8,
        QuantScale::PerChannel {
            axis: 0,
            scale_type: ScaleCarrier::F64,
            zero_point: ZeroPointMode::Symmetric,
        },
        QuantRounding::NearestEven,
    )?;
    assert_eq!(per_chan.packed_storage_bytes(8), Some(8 + 8));
    assert_eq!(per_chan.packed_storage_bytes(0), Some(0));
    assert_eq!(per_chan.packed_storage_bytes(u64::MAX), None);
    assert!(per_chan.to_string().contains("#perChannel(axis: 0"));

    let unscaled = QuantSpec::new(
        QuantElem::Fp8E3M4,
        QuantScale::None,
        QuantRounding::NearestEven,
    )?;
    assert_eq!(unscaled.effective_bits_per_elem(), rat(8, 1)?);
    assert_eq!(unscaled.packed_storage_bytes(10), Some(10));
    assert!(unscaled.to_string().contains("#none"));

    // ScaleCarrier parse/display coverage.
    for raw in [
        "f64",
        "f32",
        "f16",
        "bf16",
        "#e8m0",
        "#fp8_e4m3",
        "#fp8_e5m2",
    ] {
        let sc = ScaleCarrier::parse(raw).ok_or("parse ScaleCarrier failed")?;
        assert_eq!(sc.to_string(), raw);
    }
    assert_eq!(ScaleCarrier::parse("unknown"), None);

    // Invalid QuantSpec checks.
    assert!(matches!(
        QuantSpec::new(
            QuantElem::E8M0,
            QuantScale::PerTensor {
                scale_type: ScaleCarrier::F32,
                zero_point: ZeroPointMode::Symmetric,
            },
            QuantRounding::NearestEven
        ),
        Err(QuantTypeError::ScaleOnlyElemNestedScale)
    ));
    assert!(matches!(
        QuantSpec::new(
            QuantElem::I4,
            QuantScale::Group {
                size: 0,
                scale_type: ScaleCarrier::F16,
                zero_point: ZeroPointMode::Symmetric,
            },
            QuantRounding::NearestEven
        ),
        Err(QuantTypeError::InvalidBlockSize { size: 0 })
    ));
    assert!(matches!(
        QuantSpec::new(
            QuantElem::Fp8E4M3Fnuz,
            QuantScale::Mx {
                block_size: 32,
                scale_type: ScaleCarrier::E8M0,
            },
            QuantRounding::NearestEven
        ),
        Err(QuantTypeError::InvalidMxSpec { .. })
    ));
    assert!(matches!(
        QuantSpec::new(
            QuantElem::Fp4E2M1,
            QuantScale::Mx {
                block_size: 16,
                scale_type: ScaleCarrier::E8M0,
            },
            QuantRounding::NearestEven
        ),
        Err(QuantTypeError::InvalidMxSpec { .. })
    ));
    assert!(matches!(
        QuantSpec::new(
            QuantElem::Fp4E2M1,
            QuantScale::Mx {
                block_size: 32,
                scale_type: ScaleCarrier::F16,
            },
            QuantRounding::NearestEven
        ),
        Err(QuantTypeError::InvalidMxSpec { .. })
    ));
    assert!(matches!(
        QuantSpec::new(
            QuantElem::Fp6E2M3,
            QuantScale::NvFp4 {
                block_size: 16,
                scale_type: ScaleCarrier::Fp8E4M3,
                outer_type: ScaleCarrier::F32,
            },
            QuantRounding::NearestEven
        ),
        Err(QuantTypeError::InvalidNvFp4Spec { .. })
    ));
    assert!(matches!(
        QuantSpec::new(
            QuantElem::Fp4E2M1,
            QuantScale::NvFp4 {
                block_size: 32,
                scale_type: ScaleCarrier::Fp8E4M3,
                outer_type: ScaleCarrier::F32,
            },
            QuantRounding::NearestEven
        ),
        Err(QuantTypeError::InvalidNvFp4Spec { .. })
    ));
    assert!(matches!(
        QuantSpec::new(
            QuantElem::Fp4E2M1,
            QuantScale::NvFp4 {
                block_size: 16,
                scale_type: ScaleCarrier::E8M0,
                outer_type: ScaleCarrier::F32,
            },
            QuantRounding::NearestEven
        ),
        Err(QuantTypeError::InvalidNvFp4Spec { .. })
    ));
    assert!(matches!(
        QuantSpec::new(
            QuantElem::Fp4E2M1,
            QuantScale::NvFp4 {
                block_size: 16,
                scale_type: ScaleCarrier::Fp8E4M3,
                outer_type: ScaleCarrier::F16,
            },
            QuantRounding::NearestEven
        ),
        Err(QuantTypeError::InvalidNvFp4Spec { .. })
    ));

    // Deterministic coordinate-keyed PRNG replay.
    let p1 = stochastic_prng_u64(0xCAFE_BABE, &[3, 7, 11]);
    let p2 = stochastic_prng_u64(0xCAFE_BABE, &[3, 7, 11]);
    assert_eq!(p1, p2);
    assert_ne!(p1, stochastic_prng_u64(0xCAFE_BABF, &[3, 7, 11]));
    assert_ne!(p1, stochastic_prng_u64(0xCAFE_BABE, &[7, 3, 11]));
    assert_ne!(p1, stochastic_prng_u64(0xCAFE_BABE, &[3, 7, 11, 0]));

    // BLAKE3 hash domain separation & non-aliasing.
    let fp8_std = QuantSpec::new(
        QuantElem::Fp8E4M3,
        QuantScale::None,
        QuantRounding::NearestEven,
    )?;
    let fp8_fnuz = QuantSpec::new(
        QuantElem::Fp8E4M3Fnuz,
        QuantScale::None,
        QuantRounding::NearestEven,
    )?;
    let f_signed = FixedSpec::signed(1, 15)?;
    let f_unsigned = FixedSpec::unsigned(1, 15)?;
    let all_hashes = [
        mxfp4.content_hash(),
        nvfp4.content_hash(),
        mxfp6.content_hash(),
        mxfp8.content_hash(),
        grp_sym.content_hash(),
        grp_asym.content_hash(),
        per_tensor.content_hash(),
        per_chan.content_hash(),
        fp8_std.content_hash(),
        fp8_fnuz.content_hash(),
        f_signed.content_hash(),
        f_unsigned.content_hash(),
    ];
    let uniq: BTreeSet<_> = all_hashes.into_iter().collect();
    assert_eq!(uniq.len(), all_hashes.len());

    // Rounding Display arms + packed_storage_bytes overflow/zero edge coverage for spec.rs.
    assert_eq!(QuantRounding::NearestAway.to_string(), "#nearestAway");
    assert_eq!(QuantRounding::ToZero.to_string(), "#toZero");
    assert_eq!(mxfp4.packed_storage_bytes(0), Some(0));
    assert_eq!(nvfp4.packed_storage_bytes(0), Some(0));
    assert_eq!(per_tensor.packed_storage_bytes(u64::MAX), None);
    assert_eq!(per_chan.packed_storage_bytes(u64::MAX), None);
    assert_eq!(grp_asym.packed_storage_bytes(u64::MAX), None);
    assert_eq!(mxfp4.packed_storage_bytes(u64::MAX), None);
    assert_eq!(nvfp4.packed_storage_bytes(u64::MAX), None);
    let i1_spec = QuantSpec::new(QuantElem::I1, QuantScale::None, QuantRounding::NearestEven)?;
    assert_eq!(i1_spec.packed_storage_bytes(u64::MAX), None);
    let asym_chan = QuantSpec::new(
        QuantElem::I8,
        QuantScale::PerChannel {
            axis: 0,
            scale_type: ScaleCarrier::F32,
            zero_point: ZeroPointMode::Asymmetric,
        },
        QuantRounding::NearestEven,
    )?;
    assert_eq!(asym_chan.packed_storage_bytes(8), Some(8 + 4 + 1));
    assert_eq!(asym_chan.packed_storage_bytes(0), Some(0));
    assert_eq!(
        QuantSpec::new(
            QuantElem::I1,
            QuantScale::Group {
                size: 1,
                scale_type: ScaleCarrier::F32,
                zero_point: ZeroPointMode::Asymmetric,
            },
            QuantRounding::NearestEven,
        )?
        .packed_storage_bytes(u64::MAX - 8),
        None
    );
    assert_eq!(
        QuantSpec::new(
            QuantElem::I1,
            QuantScale::Group {
                size: 1,
                scale_type: ScaleCarrier::F16,
                zero_point: ZeroPointMode::Asymmetric,
            },
            QuantRounding::NearestEven,
        )?
        .effective_bits_per_elem(),
        rat(1 + 16 + 1, 1)?
    );

    // Direct struct-literal bypass hardening (ty-quant-intset F2, F3, F5).
    for scale in [
        QuantScale::Group {
            size: 0,
            scale_type: ScaleCarrier::F16,
            zero_point: ZeroPointMode::Symmetric,
        },
        QuantScale::Mx {
            block_size: 0,
            scale_type: ScaleCarrier::E8M0,
        },
        QuantScale::NvFp4 {
            block_size: 0,
            scale_type: ScaleCarrier::Fp8E4M3,
            outer_type: ScaleCarrier::F32,
        },
    ] {
        let bad = QuantSpec {
            elem: QuantElem::Fp4E2M1,
            scale,
            rounding: QuantRounding::NearestEven,
        };
        assert_eq!(bad.packed_storage_bytes(1), None);
        assert_eq!(bad.packed_storage_bytes(0), None);
    }
    let zero_signed = FixedSpec {
        int_bits: 0,
        frac_bits: 0,
        signed: true,
    };
    assert_eq!(zero_signed.total_bits(), 0);
    assert_eq!(zero_signed.min_raw(), Int::zero());
    assert_eq!(zero_signed.max_raw(), Int::zero());
    let wide_bypass = FixedSpec {
        int_bits: u16::MAX,
        frac_bits: 1,
        signed: false,
    };
    assert_eq!(wide_bypass.total_bits(), u16::MAX);
    Ok(())
}
