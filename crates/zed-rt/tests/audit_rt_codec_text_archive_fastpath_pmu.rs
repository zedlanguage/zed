//! Core-0 PMU scaling and fast-path edge tests for text/archive/value codecs.

#![forbid(unsafe_code)]

use std::borrow::Cow;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling_fresh,
};
use zed_rt::codec_archive::{
    ArchiveEntry, ArchiveLimits, ZipMethod, crc32_ieee, deflate_raw, gzip_decode, gzip_encode,
    inflate_raw, tar_decode_raw, tar_encode, zip_decode, zip_encode,
};
use zed_rt::codec_text::{
    CsvConfig, InvalidMode, TsvConfig, decode_csv, decode_csv_heap, decode_escaped,
    decode_lines_slice, decode_tsv, decode_utf8, encode_csv_row, encode_escaped, encode_tsv_row,
};
use zed_rt::codec_value::{CodecValue, apply_codec};
use zed_rt::{OwnedWord, RtHeap};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct OwnedFixture(RtHeap, Option<OwnedWord>);
impl Drop for OwnedFixture {
    fn drop(&mut self) {
        if let Some(w) = self.1.take() {
            let _ = self.0.release(w);
        }
        assert_eq!(self.0.live_objects(), 0, "RtHeap leaked objects");
    }
}

fn log_and_check_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[audit_rt_codec_fastpath_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {PREFERRED_RATIO}x",
        rep.name,
        rep.work_ratio
    );
    assert!(
        rep.bytes_ratio.is_none_or(|b| b <= PREFERRED_RATIO),
        "{} bytes > {PREFERRED_RATIO}x",
        rep.name
    );
    Ok(())
}

fn build_csv_payload(rows: usize) -> String {
    let mut s = String::with_capacity(rows * 96);
    for i in 0..rows {
        let _ = std::fmt::Write::write_fmt(
            &mut s,
            format_args!(
                "alpha_field_{i},bravo_plain_value,charlie_1234567890,\"quoted,field\"\"ok\",delta_end\r\n"
            ),
        );
    }
    s
}
fn build_tsv_payload(rows: usize, escaped: bool) -> String {
    let mid = if escaped {
        "esc\\tval\\nline\\\\ok"
    } else {
        "plain_tsv_value_0123456789"
    };
    let mut s = String::with_capacity(rows * 88);
    for i in 0..rows {
        let _ = std::fmt::Write::write_fmt(
            &mut s,
            format_args!("col_alpha_{i}\t{mid}\tthird_column_abcdef\tfourth_9876543210\n"),
        );
    }
    s
}
fn build_lines_payload(lines: usize) -> String {
    let mut s = String::with_capacity(lines * 64);
    for i in 0..lines {
        let _ = std::fmt::Write::write_fmt(
            &mut s,
            format_args!("log_entry_line_payload_0123456789_abcdef_{i}\n"),
        );
    }
    s
}
fn build_escape_payload(reps: usize) -> String {
    "plain_ascii_segment_0123456789_abcdef\\n\\t\\\\tail_run_xyz".repeat(reps)
}

fn build_archive_bytes(blocks: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(blocks * 64);
    for i in 0..blocks {
        let tag = (i & 0x3f) as u8;
        out.extend_from_slice(b"zedc-runtime-codec-payload-header-");
        out.push(b'A' + (tag % 26));
        out.push(b'0' + (tag % 10));
        out.extend_from_slice(b":{\"status\":\"ok\",\"seq\":12345}\n");
    }
    out
}

fn build_zip_entries(count: usize) -> Vec<ArchiveEntry> {
    let body = build_archive_bytes(8);
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        out.push(ArchiveEntry::file(
            format!("dir/file_{i:04}.txt"),
            body.clone(),
        ));
    }
    out
}

#[test]
fn pmu_csv_decode_and_encode_scaling() -> TestRes {
    let cfg = CsvConfig::rfc4180();
    let rep_dec = check_scaling_fresh("csv_decode_1x_to_8x", 512, 3, build_csv_payload, |input| {
        let mut rows = Vec::new();
        let count = decode_csv(&input, &cfg, 0, None, &mut rows).expect("csv decode");
        assert!(count > 0);
        black_box((input, rows))
    })?;
    log_and_check_linear(&rep_dec, BytesExpectation::MustAllocate)?;
    let rep_enc = check_scaling_fresh(
        "csv_encode_1x_to_8x",
        512,
        3,
        |n| {
            let mut rows = Vec::with_capacity(n);
            for i in 0..n {
                rows.push(vec![
                    format!("alpha_{i}"),
                    "plain_unquoted_value_1234567890".to_string(),
                    "quoted,\"inner\"_val".to_string(),
                    "delta_tail_abcdef".to_string(),
                ]);
            }
            rows
        },
        |rows| {
            let mut out = String::new();
            for row in &rows {
                let refs = [
                    row[0].as_str(),
                    row[1].as_str(),
                    row[2].as_str(),
                    row[3].as_str(),
                ];
                encode_csv_row(&refs, &cfg, &mut out).expect("csv encode");
            }
            black_box((rows, out))
        },
    )?;
    log_and_check_linear(&rep_enc, BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn pmu_tsv_decode_and_encode_scaling() -> TestRes {
    let strict_cfg = TsvConfig::iana_strict();
    let esc_cfg = TsvConfig::iana_escaped();
    let rep_strict = check_scaling_fresh(
        "tsv_strict_decode_1x_to_8x",
        512,
        3,
        |n| build_tsv_payload(n, false),
        |input| {
            let mut rows = Vec::new();
            let count = decode_tsv(&input, &strict_cfg, 0, None, &mut rows).expect("tsv strict");
            assert!(count > 0);
            black_box((input, rows))
        },
    )?;
    log_and_check_linear(&rep_strict, BytesExpectation::MustAllocate)?;
    let rep_esc = check_scaling_fresh(
        "tsv_escaped_decode_and_encode_1x_to_8x",
        512,
        3,
        |n| build_tsv_payload(n, true),
        |input| {
            let mut rows = Vec::new();
            let count = decode_tsv(&input, &esc_cfg, 0, None, &mut rows).expect("tsv escaped");
            assert!(count > 0);
            let mut reenc = String::new();
            for row in &rows {
                let refs = [
                    row.fields[0].as_str(),
                    row.fields[1].as_str(),
                    row.fields[2].as_str(),
                    row.fields[3].as_str(),
                ];
                encode_tsv_row(&refs, &esc_cfg, &mut reenc).expect("tsv re-encode");
            }
            black_box((input, rows, reenc))
        },
    )?;
    log_and_check_linear(&rep_esc, BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn pmu_lines_escape_and_utf8_scaling() -> TestRes {
    let rep_lines = check_scaling_fresh(
        "lines_slice_scan_zero_alloc_1x_to_8x",
        1024,
        3,
        build_lines_payload,
        |input| {
            let mut total_bytes = 0usize;
            for slice in decode_lines_slice(&input, 0) {
                total_bytes += slice.text.len();
            }
            assert!(total_bytes > 0);
            black_box((input, total_bytes))
        },
    )?;
    log_and_check_linear(&rep_lines, BytesExpectation::ExpectZero)?;
    let rep_esc = check_scaling_fresh(
        "escape_decode_encode_1x_to_8x",
        512,
        3,
        build_escape_payload,
        |input| {
            let mut dec = String::new();
            decode_escaped(&input, 0, None, &mut dec).expect("escape decode");
            let mut enc = String::new();
            encode_escaped(&dec, &mut enc);
            assert_eq!(enc, input);
            black_box((input, dec, enc))
        },
    )?;
    log_and_check_linear(&rep_esc, BytesExpectation::MustAllocate)?;
    let rep_utf8 = check_scaling_fresh(
        "utf8_strict_decode_1x_to_8x",
        1024,
        3,
        |n| build_lines_payload(n).into_bytes(),
        |input| {
            let mut out = String::new();
            let wrote = decode_utf8(&input, InvalidMode::Strict, 0, None, &mut out).expect("utf8");
            assert_eq!(wrote, input.len());
            black_box((input, out))
        },
    )?;
    log_and_check_linear(&rep_utf8, BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn pmu_crc32_and_deflate_gzip_scaling() -> TestRes {
    let rep_crc = check_scaling_fresh(
        "crc32_ieee_zero_alloc_1x_to_8x",
        16 * 1024,
        3,
        |n| {
            (0..n)
                .map(|i| (i.wrapping_mul(31) ^ (i >> 3)) as u8)
                .collect::<Vec<u8>>()
        },
        |buf| {
            let crc = crc32_ieee(&buf);
            assert_ne!(crc, 0);
            black_box((buf, crc))
        },
    )?;
    log_and_check_linear(&rep_crc, BytesExpectation::ExpectZero)?;

    let limits = ArchiveLimits::default();
    let rep_deflate = check_scaling_fresh(
        "deflate_inflate_roundtrip_1x_to_8x",
        256,
        3,
        build_archive_bytes,
        |raw| {
            let comp = deflate_raw(&raw);
            let dec = inflate_raw(&comp, &limits).expect("inflate");
            assert_eq!(dec.len(), raw.len());
            black_box((raw, comp, dec))
        },
    )?;
    log_and_check_linear(&rep_deflate, BytesExpectation::MustAllocate)?;
    let rep_gzip = check_scaling_fresh(
        "gzip_roundtrip_1x_to_8x",
        256,
        3,
        build_archive_bytes,
        |raw| {
            let gz = gzip_encode(&raw);
            let dec = gzip_decode(&gz, &limits).expect("gzip decode");
            assert_eq!(dec.len(), raw.len());
            black_box((raw, gz, dec))
        },
    )?;
    log_and_check_linear(&rep_gzip, BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn pmu_zip_tar_and_codec_value_scaling() -> TestRes {
    let limits = ArchiveLimits::default();
    let rep_zip = check_scaling_fresh(
        "zip_deflate_roundtrip_1x_to_8x",
        16,
        3,
        build_zip_entries,
        |entries| {
            let wire = zip_encode(&entries, ZipMethod::Deflate).expect("zip encode");
            let dec = zip_decode(&wire, &limits).expect("zip decode");
            assert_eq!(dec.len(), entries.len());
            black_box((entries, wire, dec))
        },
    )?;
    log_and_check_linear(&rep_zip, BytesExpectation::MustAllocate)?;
    let rep_tar = check_scaling_fresh(
        "tar_roundtrip_1x_to_8x",
        32,
        3,
        build_zip_entries,
        |entries| {
            let wire = tar_encode(&entries).expect("tar encode");
            let dec = tar_decode_raw(&wire, &limits).expect("tar decode");
            assert_eq!(dec.len(), entries.len());
            black_box((entries, wire, dec))
        },
    )?;
    log_and_check_linear(&rep_tar, BytesExpectation::MustAllocate)?;
    let rep_val = check_scaling_fresh(
        "codec_value_csv_and_heap_1x_to_8x",
        128,
        3,
        |n| (build_csv_payload(n), RtHeap::new()),
        |(csv_text, mut heap)| {
            let root = decode_csv_heap(&mut heap, &csv_text, &CsvConfig::rfc4180(), 0)
                .expect("decode_csv_heap");
            let val = apply_codec(-26, 0, CodecValue::Text(csv_text)).expect("apply_codec csv");
            let gz =
                apply_codec(31, 0, CodecValue::Bytes(Cow::Borrowed(b"hello world!"))).expect("gz");
            black_box((OwnedFixture(heap, Some(root)), val, gz))
        },
    )?;
    log_and_check_linear(&rep_val, BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling_fresh(
        "codec_neg_quadratic_work",
        256,
        3,
        |n| n,
        |n| {
            let mut acc = 0u64;
            for i in 0..(n as u64) {
                for j in 0..(n as u64) {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let o1 = check_scaling_fresh(
        "codec_neg_constant_work",
        64,
        3,
        |n| n,
        |n| black_box(n as u64 + 1),
    )?;
    assert!(matches!(
        o1.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }),
        Err(BenchError::WorkBelowMinimum { .. })
    ));
    let leak = check_scaling_fresh(
        "codec_neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |n| black_box(vec![0u8; n * 64]),
    )?;
    assert!(matches!(
        leak.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

#[test]
fn fastpath_edge_coverage() {
    use zed_rt::codec_text::{
        CsvHeaderSchema, decode_tsv_heap, decode_tsv_strict_slice, decode_tsv_with_headers,
        encode_tsv, encode_tsv_with_header,
    };
    let bom = decode_tsv_strict_slice("\u{FEFF}a\tb\n1\t2\n", 0).next();
    assert_eq!(bom.map(|r| r.text), Some("a\tb"));
    let (mut u, mut u2, mut c_out) = (String::new(), String::new(), String::new());
    let _ = decode_utf8("\u{50000}".as_bytes(), InvalidMode::Strict, 0, None, &mut u).expect("u8");
    let h16 = RtHeap::with_memory_limit(16);
    assert!(
        decode_utf8(
            "€€€€€€€€€€".as_bytes(),
            InvalidMode::Strict,
            0,
            Some(&h16),
            &mut u2
        )
        .is_err()
    );
    let uni = CsvConfig {
        separator: '§',
        quote: '»',
        ..CsvConfig::rfc4180()
    };
    encode_csv_row(&["a»b", "plain"], &uni, &mut c_out).expect("uni csv");
    let bad_t = TsvConfig {
        max_fields: 0,
        ..TsvConfig::iana_strict()
    };
    let hdr = CsvHeaderSchema {
        expected_names: &["a"],
    };
    let rows: [&[&str]; 1] = [&["a"]];
    assert!(encode_tsv_row(&["a"], &bad_t, &mut c_out).is_err());
    assert!(encode_tsv(&rows, &bad_t, &mut c_out).is_err());
    assert!(encode_tsv(&[&["a\tb"][..]], &TsvConfig::iana_strict(), &mut c_out).is_err());
    assert!(encode_tsv_with_header(&hdr, &rows, &bad_t, &mut c_out).is_err());
    assert!(decode_tsv_with_headers("a\n", &hdr, &bad_t, 0, None, &mut Vec::new()).is_err());
    let (mut th, big_mb) = (RtHeap::new(), format!("{}a\tb\n", "é".repeat(2100)));
    let root = decode_tsv_heap(&mut th, &big_mb, &TsvConfig::iana_strict(), 0).expect("tsv");
    th.release(root).expect("rel");
    for id in [39_i64, 40_i64] {
        let mk = || {
            CodecValue::List(vec![CodecValue::Tuple(vec![
                CodecValue::Text("f.txt".to_owned()),
                CodecValue::Int(0),
                CodecValue::Bytes(Cow::Borrowed(b"rar-payload-rar-payload")),
            ])])
        };
        let enc = apply_codec(id, 0, mk()).expect("rar5 enc");
        assert_eq!(apply_codec(-id, 0, enc).expect("rar5 dec"), mk());
    }
    assert!(zed_rt::codec_value::valid_param(-31, 1024));
    let gz = apply_codec(31, 0, CodecValue::Bytes(Cow::Borrowed(b"hi"))).expect("gz");
    assert!(apply_codec(-31, 1024, gz).is_ok());
    assert!(apply_codec(-31, 1_i64 << 40, CodecValue::Bytes(Cow::Borrowed(&[]))).is_err());
    assert!(apply_codec(-39, 0, CodecValue::Bytes(Cow::Borrowed(b"bad"))).is_err());
    let z = zip_encode(
        &[ArchiveEntry::file("a.txt", b"ok".to_vec())],
        ZipMethod::Stored,
    )
    .expect("z");
    assert!(apply_codec(-36, 0, CodecValue::Bytes(Cow::Borrowed(&z))).is_ok());
    assert!(
        apply_codec(
            -37,
            0,
            CodecValue::Tuple(vec![
                CodecValue::Bytes(Cow::Borrowed(&z)),
                CodecValue::Text("../bad".to_owned())
            ])
        )
        .is_err()
    );
    let bad_e = CodecValue::List(vec![CodecValue::Tuple(vec![
        CodecValue::Text("a".repeat(65540)),
        CodecValue::Int(0),
        CodecValue::Bytes(Cow::Borrowed(&[])),
    ])]);
    assert!(apply_codec(35, 0, bad_e).is_err());
    let mut t1 = RtHeap::with_memory_limit(128);
    let l_in = "line-longer-than-small-inline-buf\n".repeat(8);
    assert!(zed_rt::decode_lines_heap(&mut t1, &l_in, 0).is_err());
    let c_in = "alpha-long-field,beta-long-field\n".repeat(16);
    for lim in [256_u64, 512, 768, 1280] {
        let mut h = RtHeap::with_memory_limit(lim);
        if let Ok(w) = decode_csv_heap(&mut h, &c_in, &CsvConfig::rfc4180(), 0) {
            h.release(w).expect("rel");
        }
    }
}
