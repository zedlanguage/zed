//! Zero-trust Lean 4 (`--trust=0`) gate, executable `zed-num` conformance
//! checks for OCP-MX low-bit floats (`f8e4m3fn`, `f8e5m2`, `f6e2m3`, `f6e3m2`,
//! `f4e2m1`, `e8m0`) and packed integers (`i<N>`, `u<N>`, `t1_58`), and Core-0
//! PMU `1x -> 8x` scaling + fail-closed negative controls for
//! `verify/lean/ZedVerify/LowFloatOcpMxSound.lean`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_num::{
    CANON_E8M0_NAN_BITS, CanonBf16, CanonE8M0, CanonF4E2M1, CanonF6E2M3, CanonF6E3M2,
    CanonF8E4M3Fn, CanonF8E5M2, FloatFormat, Int, IntWidth, NumError, OverflowMode,
    decode_format_tag, dequantize_mx_block, dot_t1_58_2bit, encode_format_tag, pack_fp4_slice,
    pack_fp6_slice, pack_i4_slice, pack_sub_byte_signed, pack_sub_byte_unsigned, pack_t1_58_2bit,
    pack_t1_58_base3, try_quantize_mx_block, unpack_fp4_slice, unpack_fp6_slice,
    unpack_sub_byte_signed, unpack_sub_byte_unsigned, unpack_t1_58_2bit, unpack_t1_58_base3,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;
const CONST_HARD_LIMIT: f64 = 1.5;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/LowFloatOcpMxSound.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let home = std::env::var_os("HOME")?;
    for rel in [".elan/bin/lean", ".local/lean436/bin/lean"] {
        let cand = PathBuf::from(&home).join(rel);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

fn strip_lean_comments(src: &str) -> String {
    let b = src.as_bytes();
    let (mut out, mut i, mut depth) = (String::with_capacity(src.len()), 0usize, 0usize);
    while i < b.len() {
        let pair = (b[i], b.get(i + 1).copied().unwrap_or(0));
        match (depth, pair) {
            (_, (b'/', b'-')) => (depth, i) = (depth + 1, i + 2),
            (n, (b'-', b'/')) if n > 0 => (depth, i) = (n - 1, i + 2),
            (n, (b'\n', _)) if n > 0 => {
                out.push('\n');
                i += 1;
            }
            (n, _) if n > 0 => i += 1,
            (0, (b'-', b'-')) => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            _ => {
                out.push(b[i] as char);
                i += 1;
            }
        }
    }
    out
}

#[test]
fn lean_low_float_ocp_mx_zero_trust_gate() -> TestRes {
    let path = lean_proof_path();
    let raw = fs::read_to_string(&path)?;
    assert!(raw.lines().count() <= 500, "LowFloatOcpMxSound.lean > 500");
    let stripped = strip_lean_comments(&raw);
    for tok in [
        "sorry",
        "admit",
        "axiom ",
        "unsafe ",
        "opaque ",
        "native_decide",
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
        "debug.skipKernelTC",
        "partial def",
        "@[implemented_by",
        "@[extern",
    ] {
        assert!(!stripped.contains(tok), "forbidden token `{tok}`");
    }
    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(theorems.len() >= 25, "found {} theorems", theorems.len());
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.LowFloatOcpMxSound.{thm}");
        assert!(stripped.contains(&needle), "missing axiom print `{thm}`");
    }
    assert_eq!(stripped.matches("#guard_msgs in").count(), theorems.len());
    let lean = find_lean_binary().ok_or("lean binary not found on PATH or ~/.elan/bin")?;
    let out = Command::new(&lean)
        .args(["--trust=0", "-DwarningAsError=true"])
        .arg(&path)
        .output()?;
    assert!(
        out.status.success(),
        "lean --trust=0 failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    Ok(())
}

macro_rules! verify_ocp_elem_format {
    ($ty:ty, $count:expr) => {{
        let vals: Vec<$ty> = (0u16..$count).map(|b| <$ty>::from_bits(b as u8)).collect();
        for &a in &vals {
            assert_eq!(<$ty>::from_bits(a.to_bits()), a);
            assert_eq!(<$ty>::from_total_order_key(a.total_order_key()), a);
            assert_eq!(a.cmp(&a), std::cmp::Ordering::Equal);
            assert!(a.next_down() <= a && a <= a.next_up());
            if a.is_finite() {
                let f64_v = a.to_f64();
                let f32_v = a.to_f32();
                let bf16_v = CanonBf16::from_f64(f64_v).to_f64();
                assert_eq!(f64::from(f32_v).to_bits(), f64_v.to_bits());
                assert_eq!(bf16_v.to_bits(), f64_v.to_bits());
                assert_eq!(<$ty>::from_f64_sat(f64_v), a);
            }
        }
        let mut prev_finite: Option<($ty, f32, CanonBf16)> = None;
        let mut sorted = vals.clone();
        sorted.sort();
        for &x in &sorted {
            if x.is_finite() {
                let x32 = x.to_f32();
                let xbf = CanonBf16::from_f64(x.to_f64());
                if let Some((p, p32, pbf)) = prev_finite {
                    assert!(p <= x);
                    assert!(p32 <= x32);
                    assert!(pbf <= xbf);
                    if x <= p {
                        assert_eq!(p, x);
                    }
                }
                prev_finite = Some((x, x32, xbf));
            }
        }
        for i in (0..sorted.len()).step_by(7) {
            let lo = sorted[i];
            if !lo.is_finite() {
                continue;
            }
            for j in (i..sorted.len()).step_by(7) {
                let hi = sorted[j];
                if !hi.is_finite() {
                    continue;
                }
                let mid = sorted[(i + j) / 2];
                assert!(lo <= mid && mid <= hi);
                assert!(lo.to_f32() <= mid.to_f32() && mid.to_f32() <= hi.to_f32());
                let lo_bf = CanonBf16::from_f64(lo.to_f64());
                let mid_bf = CanonBf16::from_f64(mid.to_f64());
                let hi_bf = CanonBf16::from_f64(hi.to_f64());
                assert!(lo_bf <= mid_bf && mid_bf <= hi_bf);
            }
        }
    }};
}

#[test]
fn ocp_mx_low_float_bijection_total_order_and_widening_conformance() -> TestRes {
    for fmt in [
        FloatFormat::F8E4M3Fn,
        FloatFormat::F8E5M2,
        FloatFormat::F6E2M3,
        FloatFormat::F6E3M2,
        FloatFormat::F4E2M1,
        FloatFormat::E8M0,
    ] {
        let s = fmt.spec();
        assert_eq!(s.sign_bits + s.exp_bits + s.mant_bits, s.total_bits);
        for mode in [OverflowMode::NonSaturate, OverflowMode::Saturate] {
            assert_eq!(
                decode_format_tag(encode_format_tag(fmt, mode)),
                Some((fmt, mode))
            );
        }
    }
    verify_ocp_elem_format!(CanonF8E4M3Fn, 256);
    verify_ocp_elem_format!(CanonF8E5M2, 256);
    verify_ocp_elem_format!(CanonF6E2M3, 64);
    verify_ocp_elem_format!(CanonF6E3M2, 64);
    verify_ocp_elem_format!(CanonF4E2M1, 16);

    for e in -127i16..=127 {
        let s = CanonE8M0::from_exponent(e).ok_or("valid e8m0 exponent failed")?;
        assert!(!s.is_nan());
        assert_eq!(s.to_exponent(), Some(e));
        assert_eq!(CanonE8M0::from_total_order_key(s.total_order_key()), s);
    }
    assert_eq!(CanonE8M0::from_exponent(-128), None);
    assert_eq!(CanonE8M0::from_exponent(128), None);
    let e8m0_nan = CanonE8M0::from_bits(CANON_E8M0_NAN_BITS);
    assert!(e8m0_nan.is_nan() && e8m0_nan.to_exponent().is_none());

    let sample = [0.0, -0.5, 1.25, -3.5, 6.0, -12.0, 19.5, -27.25];
    for fmt in [
        FloatFormat::F8E4M3Fn,
        FloatFormat::F8E5M2,
        FloatFormat::F6E2M3,
        FloatFormat::F6E3M2,
        FloatFormat::F4E2M1,
    ] {
        let blk = try_quantize_mx_block(fmt, &sample)?;
        assert!(!blk.scale.is_nan());
        let scale_f64 = blk.scale.to_f64();
        let deq = dequantize_mx_block(&blk);
        assert_eq!(deq.len(), sample.len());
        for (&code, &dq) in blk.codes.iter().zip(&deq) {
            let sw = fmt.decode_bits_to_f64(u128::from(code)) * scale_f64;
            let hw = f64::from(fmt.decode_bits_to_f64(u128::from(code)) as f32) * scale_f64;
            assert_eq!(dq.to_bits(), sw.to_bits());
            assert_eq!(sw.to_bits(), hw.to_bits());
        }
    }
    let nf = try_quantize_mx_block(FloatFormat::F4E2M1, &[1.0, f64::NAN, -2.0])?;
    assert!(nf.scale.is_nan());
    assert!(dequantize_mx_block(&nf).iter().all(|v| v.is_nan()));
    assert_eq!(
        try_quantize_mx_block(FloatFormat::F32, &sample),
        Err(NumError::OutOfRange)
    );
    assert_eq!(
        try_quantize_mx_block(FloatFormat::E8M0, &sample),
        Err(NumError::OutOfRange)
    );
    Ok(())
}

#[test]
fn packed_int_and_t158_bijection_and_negative_controls() -> TestRes {
    for bits in 1u8..=8 {
        let lo = -(1i16 << (bits - 1));
        let hi = (1i16 << (bits - 1)) - 1;
        let svals: Vec<i16> = (lo..=hi).collect();
        let sp = pack_sub_byte_signed(bits, &svals)?;
        assert_eq!(sp.len(), IntWidth::Signed(bits).packed_bytes(svals.len()));
        assert_eq!(unpack_sub_byte_signed(bits, &sp, svals.len())?, svals);

        let umax = (1u16 << bits) - 1;
        let uvals: Vec<u16> = (0..=umax).collect();
        let up = pack_sub_byte_unsigned(bits, &uvals)?;
        assert_eq!(up.len(), IntWidth::Unsigned(bits).packed_bytes(uvals.len()));
        assert_eq!(unpack_sub_byte_unsigned(bits, &up, uvals.len())?, uvals);
    }
    for n in [1u8, 4, 7, 8, 16, 32, 64, 128] {
        let (slo, shi) = IntWidth::Signed(n).bounds();
        assert!(IntWidth::Signed(n).contains(&slo) && IntWidth::Signed(n).contains(&shi));
        let (ulo, uhi) = IntWidth::Unsigned(n).bounds();
        assert!(IntWidth::Unsigned(n).contains(&ulo) && IntWidth::Unsigned(n).contains(&uhi));
    }
    assert_eq!(
        IntWidth::tightest_for_bounds(&Int::from(-1), &Int::from(1)),
        Some(IntWidth::TernaryT158)
    );

    let trits: Vec<i8> = (0..37).map(|i| (i % 3) as i8 - 1).collect();
    let p2 = pack_t1_58_2bit(&trits)?;
    assert_eq!(unpack_t1_58_2bit(&p2, trits.len())?, trits);
    let act: Vec<i32> = (0..37).map(|i| i * 17 - 200).collect();
    let expected: i64 = trits
        .iter()
        .zip(&act)
        .map(|(&w, &x)| i64::from(w) * i64::from(x))
        .sum();
    assert_eq!(dot_t1_58_2bit(&p2, &act)?, expected);

    let pb3 = pack_t1_58_base3(&trits)?;
    assert_eq!(unpack_t1_58_base3(&pb3, trits.len())?, trits);

    let fp4: Vec<u8> = (0u8..16).collect();
    assert_eq!(unpack_fp4_slice(&pack_fp4_slice(&fp4)?, fp4.len())?, fp4);
    let fp6: Vec<u8> = (0u8..64).collect();
    assert_eq!(unpack_fp6_slice(&pack_fp6_slice(&fp6)?, fp6.len())?, fp6);

    // Fail-closed negative codec controls
    assert_eq!(unpack_t1_58_2bit(&[0x03], 1), Err(NumError::OutOfRange));
    assert_eq!(dot_t1_58_2bit(&[0x03], &[42]), Err(NumError::OutOfRange));
    assert_eq!(unpack_t1_58_base3(&[243], 5), Err(NumError::OutOfRange));
    assert_eq!(pack_t1_58_2bit(&[2]), Err(NumError::OutOfRange));
    assert_eq!(pack_t1_58_base3(&[-2]), Err(NumError::OutOfRange));
    assert_eq!(pack_i4_slice(&[8]), Err(NumError::OutOfRange));
    assert_eq!(pack_fp4_slice(&[16]), Err(NumError::OutOfRange));
    assert_eq!(pack_fp6_slice(&[64]), Err(NumError::OutOfRange));
    assert_eq!(
        pack_sub_byte_signed(0, &[0]),
        Err(NumError::InvalidBitWidth { bits: 0 })
    );
    assert_eq!(
        pack_sub_byte_unsigned(9, &[0]),
        Err(NumError::InvalidBitWidth { bits: 9 })
    );
    Ok(())
}

fn assert_linear_report(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    if !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!(
            "{label}: work {:.2}x >= {HARD_LIMIT_RATIO:.2}x",
            rep.work_ratio
        )
        .into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[bench] note: {label} work {:.2}x > preferred",
            rep.work_ratio
        );
    }
    if let Some(br) = rep.bytes_ratio
        && (!br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!("{label}: bytes {br:.2}x >= {HARD_LIMIT_RATIO:.2}x").into());
    }
    Ok(())
}

#[test]
fn pmu_ocp_mx_and_t158_scaling_with_negative_controls() -> TestRes {
    let rep_mx = check_scaling(
        "ocp_mx_quantize_dequantize_1024_to_8192",
        1_024,
        RUNS,
        |n| {
            (0..n)
                .map(|i| ((i % 97) as f64 - 48.0) * 0.375)
                .collect::<Vec<f64>>()
        },
        |vals| {
            let blk = try_quantize_mx_block(FloatFormat::F8E4M3Fn, vals)
                .expect("valid OCP-MX element format");
            let deq = dequantize_mx_block(&blk);
            black_box((blk.scale.to_bits(), deq.len()))
        },
    )?;
    rep_mx.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("ocp_mx_quantize_dequantize_1024_to_8192", &rep_mx)?;

    let rep_t158 = check_scaling(
        "t158_2bit_dot_zero_alloc_4096_to_32768",
        4_096,
        RUNS,
        |n| {
            let trits: Vec<i8> = (0..n).map(|i| (i % 3) as i8 - 1).collect();
            let packed = pack_t1_58_2bit(&trits).expect("valid trits");
            let act: Vec<i32> = (0..n).map(|i| ((i % 29) as i32) - 14).collect();
            (packed, act)
        },
        |(packed, act)| black_box(dot_t1_58_2bit(packed, act).expect("valid dot")),
    )?;
    rep_t158.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("t158_2bit_dot_zero_alloc_4096_to_32768", &rep_t158)?;

    let rep_o1 = check_scaling(
        "low_float_total_order_key_o1_zero_alloc",
        1_024,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u32;
            for i in 0..512usize {
                let raw = ((i.wrapping_mul(13) ^ n) & 0xff) as u8;
                let a = CanonF8E4M3Fn::from_bits(raw);
                let b = CanonF8E4M3Fn::from_total_order_key(a.total_order_key());
                acc = acc.wrapping_add(u32::from(b.to_bits()));
            }
            black_box(acc)
        },
    )?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_o1.work_ratio.is_finite() && rep_o1.work_ratio <= CONST_HARD_LIMIT,
        "O(1) ratio {:.2}x > {CONST_HARD_LIMIT:.2}x",
        rep_o1.work_ratio
    );

    let quad = check_scaling(
        "neg_ctrl_quadratic_fails_linear",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling(
        "neg_ctrl_alloc_fails_expect_zero",
        64,
        RUNS,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let zero_alloc = check_scaling(
        "neg_ctrl_zero_alloc_fails_must_allocate",
        64,
        RUNS,
        |n| n,
        |&n| black_box(n.wrapping_mul(31)),
    )?;
    assert!(matches!(
        zero_alloc.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
