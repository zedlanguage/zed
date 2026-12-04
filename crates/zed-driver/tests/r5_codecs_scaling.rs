//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `R5-01b/codec-verify` composed multi-layer binary + text codec stacks:
//! 1. `lengthPrefixed -> utf8Text -> lines -> escaped` (`1,024 -> 8,192`, `MustAllocate`),
//! 2. `delimited -> base64 -> utf8Text -> csv` (`512 -> 4,096`, `MustAllocate`),
//! 3. Zero-copy composed `fixedSize` borrowed slice view -> `LinesSliceIter`
//!    (`1,024 -> 8,192`, **`0 -> 0 B` `ExpectZero`**),
//! 4. Quadratic (`WorkLimitExceeded`) & `ExpectZero` (`UnexpectedAllocation`) negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_allocating,
};
use zed_rt::{
    BinCursor, CsvConfig, Endian, InvalidMode, LengthWidth, NewlineMode, decode_base64, decode_csv,
    decode_delimited_slice, decode_escaped, decode_fixed_size_slice, decode_length_prefixed_slice,
    decode_lines_slice, decode_utf8, encode_base64, encode_csv, encode_delimited, encode_escaped,
    encode_fixed_size, encode_length_prefixed, encode_lines, encode_utf8,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_and_verify(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
) -> TestRes {
    eprintln!(
        "[r5_codecs_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(work_exp)?;
    rep.assert_bytes(bytes_exp)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x > {PREFERRED_RATIO:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes_ratio {br:.2}x > {PREFERRED_RATIO:.2}x",
            rep.name
        );
    }
    Ok(())
}

fn build_lp_stack_inputs(n: usize) -> Vec<String> {
    (0..n)
        .map(|i| format!("evt_{}\tval={}\x1b!", i & 255, i & 31))
        .collect()
}

fn build_csv_stack_inputs(n: usize) -> Vec<Vec<String>> {
    (0..n)
        .map(|i| {
            vec![
                format!("k{}", i & 255),
                format!("a,b\"{}", i & 15),
                format!("v{}", i & 63),
            ]
        })
        .collect()
}

fn build_fixed_lines_wire(n: usize) -> (usize, usize, Vec<u8>) {
    // Each fixed frame is exactly 16 bytes containing two 8-byte lines: "aaaaaaa\nbbbbbbb\n".
    let frame = b"aaaaaaa\nbbbbbbb\n";
    let mut wire = Vec::with_capacity(n * frame.len());
    for _ in 0..n {
        assert!(encode_fixed_size(frame, frame.len(), &mut wire).is_ok());
    }
    (n, frame.len(), wire)
}

#[test]
fn composed_codec_stacks_hardware_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. Composed stack: `lengthPrefixed -> utf8Text -> lines -> escaped` (`1,024 -> 8,192`).
    let r_stack_a = check_scaling_allocating(
        "r5_codecs_composed_lp_utf8_lines_escaped_1024_to_8192",
        1024,
        3,
        build_lp_stack_inputs,
        |items| {
            let mut escaped_lines = Vec::with_capacity(items.len());
            for s in items {
                let mut e = String::with_capacity(s.len() + 8);
                encode_escaped(s, &mut e);
                escaped_lines.push(e);
            }
            let refs: Vec<&str> = escaped_lines.iter().map(String::as_str).collect();
            let mut lines_text = String::with_capacity(items.len() * 24);
            encode_lines(&refs, NewlineMode::Lf, &mut lines_text).expect("encode_lines");
            let mut utf8 = Vec::with_capacity(lines_text.len());
            encode_utf8(&lines_text, &mut utf8);
            let mut wire = Vec::with_capacity(utf8.len() + 4);
            encode_length_prefixed(&utf8, LengthWidth::W4, Endian::Big, 1 << 24, &mut wire)
                .expect("lp encode");

            let mut cur = BinCursor::new(&wire);
            let frame =
                decode_length_prefixed_slice(&mut cur, LengthWidth::W4, Endian::Big, 1 << 24)
                    .expect("lp decode");
            let mut txt = String::with_capacity(frame.bytes.len());
            decode_utf8(
                frame.bytes,
                InvalidMode::Strict,
                frame.base_offset,
                None,
                &mut txt,
            )
            .expect("utf8 decode");
            let mut out = Vec::with_capacity(items.len());
            for sl in decode_lines_slice(&txt, frame.base_offset) {
                let mut dec = String::with_capacity(sl.text.len());
                decode_escaped(sl.text, sl.base_offset, None, &mut dec).expect("escaped decode");
                out.push(dec);
            }
            assert_eq!(out.len(), items.len());
            black_box((wire, txt, out))
        },
    )?;
    log_and_verify(
        &r_stack_a,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
    )?;

    // 2. Composed stack: `delimited -> base64 -> utf8Text -> csv` (`512 -> 4,096`).
    let r_stack_b = check_scaling_allocating(
        "r5_codecs_composed_delim_base64_utf8_csv_512_to_4096",
        512,
        3,
        build_csv_stack_inputs,
        |rows| {
            let cfg = CsvConfig::rfc4180();
            let inner: Vec<Vec<&str>> = rows
                .iter()
                .map(|r| r.iter().map(String::as_str).collect())
                .collect();
            let outer: Vec<&[&str]> = inner.iter().map(Vec::as_slice).collect();
            let mut csv_text = String::with_capacity(rows.len() * 24);
            encode_csv(&outer, &cfg, &mut csv_text).expect("csv encode");
            let mut b64 = Vec::with_capacity(csv_text.len() * 4 / 3 + 4);
            encode_base64(csv_text.as_bytes(), &mut b64);
            let mut wire = Vec::with_capacity(b64.len() + 1);
            encode_delimited(&b64, 0, 1 << 24, &mut wire).expect("delim encode");

            let mut cur = BinCursor::new(&wire);
            let frame = decode_delimited_slice(&mut cur, 0, 1 << 24).expect("delim decode");
            let mut raw = Vec::with_capacity(frame.bytes.len());
            decode_base64(frame.bytes, frame.base_offset, None, &mut raw).expect("b64 decode");
            let mut txt = String::with_capacity(raw.len());
            decode_utf8(&raw, InvalidMode::Strict, frame.base_offset, None, &mut txt)
                .expect("utf8 decode");
            let mut decoded = Vec::with_capacity(rows.len());
            let count =
                decode_csv(&txt, &cfg, frame.base_offset, None, &mut decoded).expect("csv decode");
            assert_eq!(count, rows.len());
            black_box((wire, raw, txt, decoded))
        },
    )?;
    log_and_verify(
        &r_stack_b,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
    )?;

    // 3. Zero-copy composed stack: `fixedSize` slice view -> `LinesSliceIter` (`0 -> 0 B` `ExpectZero`!).
    let r_zero = check_scaling(
        "r5_codecs_zero_copy_fixed_size_lines_slice_1024_to_8192",
        1024,
        3,
        build_fixed_lines_wire,
        |(n, fsize, wire)| {
            let mut cur = BinCursor::new(wire);
            let mut line_count = 0usize;
            let mut acc = 0u64;
            for _ in 0..*n {
                let frame = decode_fixed_size_slice(&mut cur, *fsize).expect("fixed slice");
                let text = std::str::from_utf8(frame.bytes).expect("utf8 view");
                for sl in decode_lines_slice(text, frame.base_offset) {
                    acc = acc.wrapping_add(sl.base_offset ^ sl.text.len() as u64);
                    line_count += 1;
                }
            }
            assert!(cur.is_empty());
            assert_eq!(line_count, *n * 2);
            black_box(acc)
        },
    )?;
    log_and_verify(
        &r_zero,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::ExpectZero,
    )?;

    // 4. Negative controls proving BOTH quadratic blowup and unexpected allocation fail loudly!
    let quad_err = check_scaling(
        "r5_codecs_neg_quadratic",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a ^ b);
                }
            }
            black_box(acc)
        },
    );
    match quad_err {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => assert!(ratio > 20.0),
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    let alloc_rep = check_scaling_allocating(
        "r5_codecs_neg_expect_zero",
        64,
        3,
        |n| n,
        |&n| black_box(vec![1u8; n]),
    )?;
    match alloc_rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => {}
        other => return Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
    Ok(())
}
