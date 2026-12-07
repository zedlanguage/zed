//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! out-of-the-box `zed_rt::codec_text::tsv` (`R9-02c/data-formats`):
//! 1. `IanaStrict` encode + decode round-trip (`MustAllocate`, `<= 9.0x`),
//! 2. `IanaEscaped` bijective encode + decode round-trip (`MustAllocate`, `<= 9.0x`),
//! 3. `QuotedRfc4180` TSV encode + decode round-trip (`MustAllocate`, `<= 9.0x`),
//! 4. Zero-copy borrowed `decode_tsv_strict_slice` streaming scan (`0 -> 0 B` `ExpectZero`, `<= 9.0x`),
//! 5. Quadratic (`WorkLimitExceeded`) and `ExpectZero` (`UnexpectedAllocation`) negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_rt::codec_text::{
    TsvConfig, decode_tsv, decode_tsv_strict_slice, encode_tsv, tsv_strict_fields,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn log_and_verify(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
) -> TestRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_tsv_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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
        rep.work_ratio <= WORK_CAP,
        "{} work_ratio {:.2}x > {WORK_CAP:.2}x",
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

fn build_strict_rows(n: usize) -> Vec<Vec<String>> {
    (0..n)
        .map(|i| {
            vec![
                format!("id_{i}"),
                format!("val\"q_{}", i & 63),
                format!("col_{}", i & 31),
            ]
        })
        .collect()
}

fn build_escaped_rows(n: usize) -> Vec<Vec<String>> {
    (0..n)
        .map(|i| {
            vec![
                format!("id_{i}"),
                format!("a\tb\nc\\{}", i & 31),
                format!("r\r_{}", i & 15),
            ]
        })
        .collect()
}

fn build_strict_tsv_payload(n: usize) -> String {
    let mut s = String::with_capacity(n * 24);
    for i in 0..n {
        s.push_str("row_");
        s.push_str(&(i & 255).to_string());
        s.push_str("\tval\"");
        s.push_str(&(i & 63).to_string());
        s.push_str("\tcol3\n");
    }
    s
}

fn roundtrip_rows(rows: &[Vec<String>], cfg: &TsvConfig) -> usize {
    let slices: Vec<Vec<&str>> = rows
        .iter()
        .map(|r| r.iter().map(String::as_str).collect())
        .collect();
    let row_refs: Vec<&[&str]> = slices.iter().map(Vec::as_slice).collect();
    let mut encoded = String::new();
    let enc_ok = encode_tsv(&row_refs, cfg, &mut encoded).is_ok();
    assert!(enc_ok, "encode_tsv failed during scaling");
    let mut decoded = Vec::new();
    let dec_n = decode_tsv(&encoded, cfg, 0, None, &mut decoded).unwrap_or(0);
    assert_eq!(dec_n, rows.len(), "decoded row count mismatch");
    black_box(decoded.len() + encoded.len())
}

#[test]
fn r9_tsv_pmu_scaling_and_negative_controls() -> TestRes {
    let strict_cfg = TsvConfig::iana_strict();
    let r_strict = check_scaling(
        "r9_tsv_iana_strict_roundtrip_512_to_4096",
        512,
        3,
        build_strict_rows,
        |rows| roundtrip_rows(rows, &strict_cfg),
    )?;
    log_and_verify(
        &r_strict,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
    )?;

    let esc_cfg = TsvConfig::iana_escaped();
    let r_esc = check_scaling(
        "r9_tsv_iana_escaped_roundtrip_512_to_4096",
        512,
        3,
        build_escaped_rows,
        |rows| roundtrip_rows(rows, &esc_cfg),
    )?;
    log_and_verify(
        &r_esc,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
    )?;

    let quoted_cfg = TsvConfig::quoted_rfc4180();
    let r_quoted = check_scaling(
        "r9_tsv_quoted_rfc4180_roundtrip_512_to_4096",
        512,
        3,
        build_escaped_rows,
        |rows| roundtrip_rows(rows, &quoted_cfg),
    )?;
    log_and_verify(
        &r_quoted,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
    )?;

    // Zero-allocation borrowed strict TSV scan (`0 -> 0 B` ExpectZero).
    let r_zero = check_scaling(
        "r9_tsv_strict_slice_scan_1024_to_8192",
        1_024,
        3,
        build_strict_tsv_payload,
        |payload| {
            let mut field_bytes = 0usize;
            for row in decode_tsv_strict_slice(payload, 0) {
                for f in tsv_strict_fields(row) {
                    field_bytes = field_bytes.wrapping_add(f.len());
                }
            }
            assert!(field_bytes > 0);
            black_box(field_bytes)
        },
    )?;
    log_and_verify(
        &r_zero,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::ExpectZero,
    )?;

    // Negative controls: quadratic work and ExpectZero allocation failure.
    let quad_err = check_scaling(
        "r9_tsv_neg_ctrl_quadratic",
        96,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(black_box(a).wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    match quad_err {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            assert!(ratio >= HARD_LIMIT_RATIO);
            eprintln!("[r9_tsv_scaling] negative_control_quadratic rejected: {ratio:.2}x");
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    assert!(
        matches!(
            r_strict.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating TSV round-trip must fail ExpectZero"
    );
    assert!(
        matches!(
            r_zero.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "linear TSV slice scan must fail Sublinear(2.0x)"
    );
    Ok(())
}
