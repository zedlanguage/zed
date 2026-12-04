//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `R5-01b/text-codecs` (`zed-rt::codec_text`):
//! 1. `1,024 -> 8,192` UTF-8/16/32 encode + decode round-trip (`MustAllocate`, `<= 9.0x`),
//! 2. `1,024 -> 8,192` zero-copy borrowed `lines` + `rawLines` + `textDelimited` slice views
//!    (**`0 -> 0 B` `ExpectZero`**, `<= 9.0x`),
//! 3. `1,024 -> 8,192` RFC-4180 CSV encode + decode round-trip (`MustAllocate`, `<= 9.0x`),
//! 4. `1,024 -> 8,192` canonical `escaped()` encode + decode round-trip (`MustAllocate`, `<= 9.0x`),
//! 5. `512 -> 4,096` `RtHeap` line rope-array decoding (`MustAllocate`, `<= 9.0x`, `live_objects() == 0`),
//! 6. Explicit quadratic (`WorkLimitExceeded`) and `ExpectZero` (`UnexpectedAllocation`) negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_allocating,
};
use zed_rt::{
    CsvConfig, Endian, InvalidMode, NewlineMode, RtHeap, decode_csv, decode_escaped,
    decode_lines_heap, decode_lines_slice, decode_raw_lines_slice, decode_text_delimited_slice,
    decode_utf8, decode_utf16, decode_utf32, encode_csv, encode_escaped, encode_utf8, encode_utf16,
    encode_utf32,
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
        "[codec_text_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn build_unicode_payload(n: usize) -> String {
    let mut s = String::with_capacity(n * 18);
    for i in 0..n {
        s.push_str("row_");
        s.push_str(&(i & 255).to_string());
        s.push_str("_café_🦀\n");
    }
    s
}

fn build_lines_payload(n: usize) -> String {
    let mut s = String::with_capacity(n * 16);
    for i in 0..n {
        s.push_str("line_");
        s.push_str(&(i & 255).to_string());
        if (i & 1) == 0 {
            s.push_str("\r\n");
        } else {
            s.push('\n');
        }
    }
    s
}

fn build_delim_payload(n: usize) -> String {
    let mut s = String::with_capacity(n * 12);
    for i in 0..n {
        s.push_str("item_");
        s.push_str(&(i & 255).to_string());
        s.push('§');
    }
    s
}

fn build_csv_rows(n: usize) -> Vec<Vec<String>> {
    (0..n)
        .map(|i| {
            vec![
                format!("id_{i}"),
                format!("a,b\"{}", i & 31),
                format!("line1\nline2_{}", i & 15),
            ]
        })
        .collect()
}

fn build_escape_payload(n: usize) -> String {
    let mut s = String::with_capacity(n * 12);
    for i in 0..n {
        s.push_str("msg");
        s.push('\t');
        s.push((b'a' + (i as u8 % 26)) as char);
        s.push('\x1b');
        s.push('\n');
    }
    s
}

#[test]
fn text_codecs_hardware_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. UTF-8 / UTF-16 / UTF-32 encode + decode round-trip (`1,024 -> 8,192`, `MustAllocate`).
    let r_uni = check_scaling_allocating(
        "zed_rt_text_unicode_utf8_16_32_roundtrip_1024_to_8192",
        1024,
        3,
        build_unicode_payload,
        |src| {
            let mut b8 = Vec::new();
            let mut b16 = Vec::new();
            let mut b32 = Vec::new();
            encode_utf8(src, &mut b8);
            encode_utf16(src, Endian::Little, &mut b16);
            encode_utf32(src, Endian::Big, &mut b32);
            let mut o8 = String::new();
            let mut o16 = String::new();
            let mut o32 = String::new();
            let n8 = decode_utf8(&b8, InvalidMode::Strict, 0, None, &mut o8).expect("utf8");
            let n16 = decode_utf16(&b16, Endian::Little, InvalidMode::Strict, 0, None, &mut o16)
                .expect("utf16");
            let n32 = decode_utf32(&b32, Endian::Big, InvalidMode::Strict, 0, None, &mut o32)
                .expect("utf32");
            assert_eq!(n8, src.len());
            assert_eq!(n16, src.len());
            assert_eq!(n32, src.len());
            black_box((b8, b16, b32, o8, o16, o32))
        },
    )?;
    log_and_verify(
        &r_uni,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
    )?;

    // 2. Zero-copy borrowed `lines` + `rawLines` + `textDelimited` slice views (`0 -> 0 B` `ExpectZero`!).
    let r_slices = check_scaling(
        "zed_rt_text_lines_raw_delim_slice_zero_alloc_1024_to_8192",
        1024,
        3,
        |n| (n, build_lines_payload(n), build_delim_payload(n)),
        |(n, lines_in, delim_in)| {
            let mut acc = 0u64;
            let mut count = 0usize;
            for s in decode_lines_slice(lines_in, 0) {
                acc = acc.wrapping_add(s.base_offset ^ s.text.len() as u64);
                count += 1;
            }
            assert_eq!(count, *n);
            let mut raw_count = 0usize;
            for s in decode_raw_lines_slice(lines_in, 0) {
                acc = acc.wrapping_add(s.line ^ s.text.len() as u64);
                raw_count += 1;
            }
            assert_eq!(raw_count, *n);
            let mut delim_count = 0usize;
            for s in decode_text_delimited_slice(delim_in, '§', 0) {
                acc = acc.wrapping_add(s.base_offset ^ s.text.len() as u64);
                delim_count += 1;
            }
            assert_eq!(delim_count, *n);
            black_box(acc)
        },
    )?;
    log_and_verify(
        &r_slices,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::ExpectZero,
    )?;

    // 3. RFC-4180 CSV encode + decode round-trip (`1,024 -> 8,192`, `MustAllocate`).
    let r_csv = check_scaling_allocating(
        "zed_rt_text_csv_rfc4180_roundtrip_1024_to_8192",
        1024,
        3,
        build_csv_rows,
        |rows| {
            let cfg = CsvConfig {
                newline: NewlineMode::Crlf,
                ..CsvConfig::rfc4180()
            };
            let refs_inner: Vec<Vec<&str>> = rows
                .iter()
                .map(|r| r.iter().map(String::as_str).collect())
                .collect();
            let refs_outer: Vec<&[&str]> = refs_inner.iter().map(Vec::as_slice).collect();
            let mut wire = String::new();
            encode_csv(&refs_outer, &cfg, &mut wire).expect("csv encode");
            let mut out = Vec::new();
            let count = decode_csv(&wire, &cfg, 0, None, &mut out).expect("csv decode");
            assert_eq!(count, rows.len());
            black_box((wire, out))
        },
    )?;
    log_and_verify(
        &r_csv,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
    )?;

    // 4. Canonical `escaped()` round-trip (`1,024 -> 8,192`, `MustAllocate`).
    let r_esc = check_scaling_allocating(
        "zed_rt_text_escaped_canonical_roundtrip_1024_to_8192",
        1024,
        3,
        build_escape_payload,
        |src| {
            let mut enc = String::new();
            encode_escaped(src, &mut enc);
            let mut dec = String::new();
            let n = decode_escaped(&enc, 0, None, &mut dec).expect("escaped decode");
            assert_eq!(n, src.len());
            black_box((enc, dec))
        },
    )?;
    log_and_verify(
        &r_esc,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
    )?;

    // 5. `RtHeap` line rope-array decoding with zero leaks (`512 -> 4,096`, `MustAllocate`).
    let r_heap = check_scaling_allocating(
        "zed_rt_text_lines_heap_rope_array_512_to_4096",
        512,
        3,
        build_lines_payload,
        |src| {
            let mut heap = RtHeap::new();
            let arr = decode_lines_heap(&mut heap, src, 0).expect("heap lines");
            heap.release(arr).expect("release");
            assert_eq!(heap.live_objects(), 0);
            black_box(heap)
        },
    )?;
    log_and_verify(
        &r_heap,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
    )?;

    // 6. Negative controls proving BOTH quadratic blowup and unexpected allocation fail loudly!
    let quad_err = check_scaling(
        "zed_rt_text_neg_quadratic",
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
        "zed_rt_text_neg_expect_zero",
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
