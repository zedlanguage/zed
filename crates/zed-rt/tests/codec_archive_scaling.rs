//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for `zed_rt::codec_archive`:
//! 1. `gzip` encode+decode round-trip (`8 KiB -> 64 KiB`, `MustAllocate`, `<= 9.0x`).
//! 2. `bzip2` encode+decode round-trip (`8 KiB -> 64 KiB`, `MustAllocate`, `<= 9.0x`).
//! 3. `xz` encode+decode round-trip (`8 KiB -> 64 KiB`, `MustAllocate`, `<= 9.0x`).
//! 4. `.tar.gz` and `.zip` multi-file archive extraction (`64 -> 512` files, `MustAllocate`, `<= 9.0x`).
//! 5. `O(1)` magic detection (`detect_compression` + `detect_archive`, `ExpectZero`, `0 -> 0 B`, `<= 1.5x`).
//! 6. `O(1)` `ArchiveIndex::get_exact` lookup (`1,024 -> 8,192` entries, `ExpectZero`, `0 -> 0 B`, `<= 1.5x`).
//! 7. Three negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`, `SublinearLimitExceeded`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_rt::codec_archive::{
    ArchiveEntry, ArchiveIndex, ArchiveLimits, CompressionCodec, GzipCodec, TarArchiveCodec,
    ZipMethod, bzip2_decode, bzip2_encode, detect_archive, detect_compression, extract_archive,
    gzip_decode, gzip_encode, xz_decode, xz_encode, zip_encode,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn build_payload(n: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(n);
    let seed = b"zed-archive-scaling-record-0123456789-abcdef\n";
    while out.len() < n {
        let rem = n - out.len();
        let take = rem.min(seed.len());
        out.extend_from_slice(&seed[..take]);
    }
    out
}

fn build_entries(count: usize) -> Vec<ArchiveEntry> {
    (0..count)
        .map(|i| {
            ArchiveEntry::file(
                format!("dir_{}/item_{i:05}.txt", i % 16),
                format!("payload-entry-{i:05}-zed-codec-check\n").into_bytes(),
            )
        })
        .collect()
}

fn assert_report(
    report: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[codec_archive_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
    );
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x in `{}`",
        report.work_ratio,
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x in `{}`",
            br,
            report.name
        );
    }
    Ok(())
}

#[test]
fn codec_archive_pmu_scaling_and_negative_controls() -> TestRes {
    let limits = ArchiveLimits {
        max_uncompressed_bytes: 32 * 1024 * 1024,
        max_entry_count: 65_536,
        max_compression_ratio: 1_000,
    };

    // 1. Linear 1x -> 8x gzip round-trip (8 KiB -> 64 KiB).
    let r_gz = check_scaling(
        "r9_archive_gzip_roundtrip_8k_to_64k",
        8_192,
        5,
        build_payload,
        |raw| {
            let c = gzip_encode(raw);
            let d = gzip_decode(&c, &limits);
            assert!(d.as_ref().is_ok_and(|v| v.len() == raw.len()));
            black_box(c.len())
        },
    )?;
    r_gz.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_report(
        &r_gz,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )?;

    // 2. Linear 1x -> 8x bzip2 round-trip (8 KiB -> 64 KiB).
    let r_bz = check_scaling(
        "r9_archive_bzip2_roundtrip_8k_to_64k",
        8_192,
        5,
        build_payload,
        |raw| {
            let c = bzip2_encode(raw);
            let d = bzip2_decode(&c, &limits);
            assert!(d.as_ref().is_ok_and(|v| v.len() == raw.len()));
            black_box(c.len())
        },
    )?;
    r_bz.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_report(
        &r_bz,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )?;

    // 3. Linear 1x -> 8x xz round-trip (8 KiB -> 64 KiB).
    let r_xz = check_scaling(
        "r9_archive_xz_roundtrip_8k_to_64k",
        8_192,
        5,
        build_payload,
        |raw| {
            let c = xz_encode(raw);
            let d = xz_decode(&c, &limits);
            assert!(d.as_ref().is_ok_and(|v| v.len() == raw.len()));
            black_box(c.len())
        },
    )?;
    r_xz.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_report(
        &r_xz,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )?;

    // 4. Linear 1x -> 8x .tar.gz & .zip extraction (64 -> 512 entries).
    let r_arc = check_scaling(
        "r9_archive_targz_zip_extract_64_to_512",
        64,
        5,
        |n| {
            let ents = build_entries(n);
            let tgz = GzipCodec.then(TarArchiveCodec).wrap_encode(&ents).ok();
            let zp = zip_encode(&ents, ZipMethod::Deflate).ok();
            (n, tgz.unwrap_or_default(), zp.unwrap_or_default())
        },
        |(n, tgz, zp)| {
            let i1 = extract_archive(tgz, &limits);
            let i2 = extract_archive(zp, &limits);
            assert!(i1.as_ref().is_ok_and(|idx| idx.len() == *n));
            assert!(i2.as_ref().is_ok_and(|idx| idx.len() == *n));
            black_box(*n)
        },
    )?;
    r_arc.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_report(
        &r_arc,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )?;

    // 5. O(1) zero-allocation magic detection over 4 KiB -> 32 KiB buffers (`0 -> 0 B`).
    let r_magic = check_scaling(
        "r9_archive_magic_detect_o1_4k_to_32k",
        4_096,
        5,
        |n| {
            let mut buf = vec![0_u8; n];
            buf[0] = 0x1f;
            buf[1] = 0x8b;
            buf
        },
        |buf| {
            let mut acc = 0_usize;
            for _ in 0..2048 {
                acc += detect_compression(buf) as usize + detect_archive(buf) as usize;
            }
            assert!(acc > 0);
            black_box(acc)
        },
    )?;
    r_magic.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    assert_report(&r_magic, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    // 6. O(1) zero-allocation ArchiveIndex entry lookup over 1,024 -> 8,192 entries (`0 -> 0 B`).
    let r_lookup = check_scaling(
        "r9_archive_index_lookup_o1_1024_to_8192",
        1_024,
        5,
        |n| {
            let ents = build_entries(n);
            let queries: Vec<String> = (0..256)
                .map(|k| {
                    let i = (k * 37) % n;
                    format!("dir_{}/item_{i:05}.txt", i % 16)
                })
                .collect();
            (ArchiveIndex::from_entries(ents), queries)
        },
        |(idx, queries)| {
            let mut total_bytes = 0_usize;
            for q in queries {
                let ent = idx.get_exact(q);
                assert!(ent.is_some(), "expected indexed entry `{q}`");
                if let Some(e) = ent {
                    total_bytes += e.data.len();
                }
            }
            assert!(total_bytes > 0);
            black_box(total_bytes)
        },
    )?;
    r_lookup.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    assert_report(&r_lookup, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    // 7. Three negative controls: WorkLimitExceeded, UnexpectedAllocation, SublinearLimitExceeded.
    let quad = check_scaling(
        "r9_archive_neg_quadratic_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "r9_archive_neg_alloc_control_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            black_box(buf.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin_rep = check_scaling(
        "r9_archive_neg_sublinear_control_1024_to_8192",
        1_024,
        3,
        |n| n,
        |&n| {
            let mut acc = 1_u64;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64) | 1);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
