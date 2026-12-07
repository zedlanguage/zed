//! Pinned hardware-PMU `1x -> 8x` scaling verification suite covering:
//! - VFS nested walk (`16 -> 128`), overlapping-ZIP rejection (`64 -> 512`),
//!   direct streaming `O(1)` memory (`VfsMount::stream_entry`), stored CRC open,
//!   host `DirView::open`, and `TarView::open`.
//! - TSV streaming `push_chunk` linear scaling and `O(1)` cumulative-budget early fail.
//! - RAR5 LZSS and multi-stream `bzip2` linear decoding.
//! - Negative controls proving quadratic work, unexpected allocation, and linear-as-`O(1)` fail.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_rt::codec_archive::{
    ArchiveEntry, ArchiveLimits, RarMethod, ZipMethod, bzip2_decode, bzip2_encode, rar_decode,
    rar5_encode, tar_encode, zip_encode,
};
use zed_rt::codec_text::tsv::{TsvConfig, TsvStreamDecoder, decode_tsv};
use zed_rt::heap::RtHeap;
use zed_rt::vfs::{
    AccessHint, DirView, InflationBudgetConfig, TarView, VfsCachePolicy, VfsMount, VfsMountContext,
    VfsSlice, ZipView, crc32_ieee,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed-a22-scale-{tag}-{}-{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn lcg_16_bytes(len: usize, mut seed: u64) -> Vec<u8> {
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        out.push(b'a' + ((seed >> 33) % 16) as u8);
    }
    out
}

fn assert_linear(rep: &ScalingReport, min_ratio: f64, check_bytes: bool) -> TestRes {
    println!(
        "[vfs_a22_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio })?;
    if check_bytes {
        rep.assert_bytes(BytesExpectation::MustAllocate)?;
    }
    if !cfg!(debug_assertions) {
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "{}: work {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.name,
            rep.work_ratio
        );
        if check_bytes && let Some(br) = rep.bytes_ratio {
            assert!(
                br <= PREFERRED_RATIO,
                "{}: bytes {:.2}x > {PREFERRED_RATIO:.2}x",
                rep.name,
                br
            );
        }
    }
    Ok(())
}

fn build_overlapping_zip(fanout: usize) -> Vec<u8> {
    let inner = zip_encode(
        &[ArchiveEntry::file("x.txt", b"hi".to_vec())],
        ZipMethod::Stored,
    )
    .unwrap_or_default();
    let crc = crc32_ieee(&inner);
    let mut out = Vec::new();
    let name0 = b"e0000.zip";
    out.extend_from_slice(&0x0403_4b50u32.to_le_bytes());
    out.extend_from_slice(&20u16.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&crc.to_le_bytes());
    out.extend_from_slice(&(inner.len() as u32).to_le_bytes());
    out.extend_from_slice(&(inner.len() as u32).to_le_bytes());
    out.extend_from_slice(&(name0.len() as u16).to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(name0);
    out.extend_from_slice(&inner);
    let cd_off = out.len() as u32;
    let mut cd = Vec::with_capacity(fanout * 64);
    for i in 0..fanout {
        let nm = format!("e{i:04}.zip");
        let nb = nm.as_bytes();
        cd.extend_from_slice(&0x0201_4b50u32.to_le_bytes());
        cd.extend_from_slice(&20u16.to_le_bytes());
        cd.extend_from_slice(&20u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u32.to_le_bytes());
        cd.extend_from_slice(&crc.to_le_bytes());
        cd.extend_from_slice(&(inner.len() as u32).to_le_bytes());
        cd.extend_from_slice(&(inner.len() as u32).to_le_bytes());
        cd.extend_from_slice(&(nb.len() as u16).to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u32.to_le_bytes());
        cd.extend_from_slice(&0u32.to_le_bytes()); // overlapping lfh_offset = 0
        cd.extend_from_slice(nb);
    }
    let cd_sz = cd.len() as u32;
    out.extend_from_slice(&cd);
    out.extend_from_slice(&0x0605_4b50u32.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&(fanout as u16).to_le_bytes());
    out.extend_from_slice(&(fanout as u16).to_le_bytes());
    out.extend_from_slice(&cd_sz.to_le_bytes());
    out.extend_from_slice(&cd_off.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out
}

#[test]
fn vfs_a22_nested_walk_overlap_stream_and_stored_crc_scaling() -> TestRes {
    let walk_rep = check_scaling(
        "vfs_a22_nested_walk_16_to_128",
        16,
        RUNS,
        |n| {
            let mut entries = Vec::with_capacity(n);
            for i in 0..n {
                let inner = zip_encode(
                    &[
                        ArchiveEntry::file("a.txt", b"aa".to_vec()),
                        ArchiveEntry::file("b.txt", b"bb".to_vec()),
                    ],
                    ZipMethod::Stored,
                )
                .unwrap_or_default();
                entries.push(ArchiveEntry::file(format!("n{i:04}.zip"), inner));
            }
            let outer = zip_encode(&entries, ZipMethod::Stored).unwrap_or_default();
            let ctx =
                VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
            VfsMount::open_slice(VfsSlice::from_bytes(outer), ctx)
        },
        |mount_res| {
            assert!(mount_res.is_ok());
            let mut cnt = 0usize;
            if let Ok(m) = mount_res {
                let res = black_box(m).walk_recursive(2);
                assert!(res.is_ok());
                if let Ok(v) = res {
                    cnt = v.len();
                }
            }
            black_box(cnt)
        },
    )?;
    assert_linear(&walk_rep, 3.5, true)?;

    let ov_rep = check_scaling(
        "vfs_a22_overlap_reject_256_to_2048",
        256,
        RUNS,
        |n| VfsSlice::from_bytes(build_overlapping_zip(n)),
        |sl| {
            let res = ZipView::open(black_box(sl).clone(), 10_000);
            assert!(res.is_err());
            black_box(res.is_err())
        },
    )?;
    assert_linear(&ov_rep, 3.5, true)?;
    Ok(())
}

#[test]
fn vfs_a22_stream_direct_and_stored_crc_scaling() -> TestRes {
    let stream_rep = check_scaling(
        "vfs_a22_stream_direct_o1_mem_256k_to_2m",
        256 * 1024,
        RUNS,
        |n| {
            let raw = lcg_16_bytes(n, 0x1234);
            let z = zip_encode(&[ArchiveEntry::file("d.bin", raw)], ZipMethod::Deflate)
                .unwrap_or_default();
            let ctx =
                VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
            (n, VfsMount::open_slice(VfsSlice::from_bytes(z), ctx))
        },
        |(n, mres)| {
            let mut sum = 0u64;
            if let Ok(m) = mres {
                let res = black_box(m).stream_entry("d.bin", &mut |chunk| {
                    sum = sum.wrapping_add(chunk.len() as u64);
                    Ok(())
                });
                assert_eq!(res.ok(), Some(*n as u64));
            }
            black_box(sum)
        },
    )?;
    assert_linear(&stream_rep, 3.5, false)?;
    if let Some(br) = stream_rep.bytes_ratio {
        assert!(br <= 1.5, "stream_entry heap bytes ratio {br:.2}x > 1.5x");
    }

    let crc_rep = check_scaling(
        "vfs_a22_stored_crc_open_64k_to_512k",
        64 * 1024,
        RUNS,
        |n| {
            let raw = lcg_16_bytes(n, 0x5678);
            let z = zip_encode(&[ArchiveEntry::file("s.bin", raw)], ZipMethod::Stored)
                .unwrap_or_default();
            let ctx =
                VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
            (n, VfsMount::open_slice(VfsSlice::from_bytes(z), ctx))
        },
        |(n, mres)| {
            let mut got_len = 0u64;
            if let Ok(m) = mres {
                let res = black_box(m).open_entry("s.bin", AccessHint::SingleSequential);
                assert!(res.is_ok());
                if let Ok(sl) = res {
                    got_len = sl.len();
                }
            }
            assert_eq!(got_len, *n as u64);
            black_box(got_len)
        },
    )?;
    assert_linear(&crc_rep, 3.5, false)?;
    if let Some(br) = crc_rep.bytes_ratio {
        assert!(br <= 1.5, "stored open_entry bytes ratio {br:.2}x > 1.5x");
    }
    Ok(())
}

#[test]
fn vfs_a22_dir_tar_tsv_and_archive_codecs_scaling() -> TestRes {
    let dir_rep = check_scaling(
        "vfs_a22_dir_open_32_to_256",
        32,
        RUNS,
        |n| {
            let g = TempDirGuard::new("dir_scale");
            if let Ok(ref guard) = g {
                for d in 0..n {
                    let sub = guard.path().join(format!("d{d:04}"));
                    let _ = fs::create_dir_all(&sub);
                    for f in 0..4 {
                        let _ = fs::write(sub.join(format!("f{f}.txt")), b"abcd");
                    }
                }
            }
            g
        },
        |guard_res| {
            let mut count = 0usize;
            if let Ok(guard) = guard_res {
                let res = DirView::open(black_box(guard.path()), 10_000);
                assert!(res.is_ok());
                if let Ok(v) = res {
                    use zed_rt::vfs::VfsMountedContainer;
                    count = v.list_entries().len();
                }
            }
            black_box(count)
        },
    )?;
    assert_linear(&dir_rep, 3.5, true)?;

    let tar_rep = check_scaling(
        "vfs_a22_tar_open_64_to_512",
        64,
        RUNS,
        |n| {
            let ents: Vec<ArchiveEntry> = (0..n)
                .map(|i| ArchiveEntry::file(format!("e{i:04}.bin"), vec![b'x'; 512]))
                .collect();
            VfsSlice::from_bytes(tar_encode(&ents).unwrap_or_default())
        },
        |sl| {
            let res = TarView::open(black_box(sl).clone(), 10_000);
            assert!(res.is_ok());
            black_box(res.is_ok())
        },
    )?;
    assert_linear(&tar_rep, 3.5, true)?;
    Ok(())
}

#[test]
fn tsv_a22_push_chunk_and_budget_early_fail_scaling() -> TestRes {
    let tsv_lin = check_scaling(
        "tsv_a22_push_chunk_1024_to_8192",
        1024,
        RUNS,
        |n| {
            let s = "alpha\tbeta\t42\n".repeat(n);
            (n, s)
        },
        |(n, s)| {
            let mut dec = TsvStreamDecoder::new(TsvConfig::iana_strict(), 0);
            let mut rows = Vec::new();
            if let Ok(ref mut d) = dec {
                let bytes = black_box(s.as_str()).as_bytes();
                let mut pos = 0usize;
                while pos < bytes.len() {
                    let end = (pos + 4096).min(bytes.len());
                    if let Ok(chunk) = std::str::from_utf8(&bytes[pos..end]) {
                        let _ = d.push_chunk(chunk, None, &mut rows);
                    }
                    pos = end;
                }
                let _ = d.finish(&mut rows);
            }
            assert_eq!(rows.len(), *n);
            black_box(rows.len())
        },
    )?;
    assert_linear(&tsv_lin, 3.5, true)?;

    let tsv_early = check_scaling(
        "tsv_a22_budget_fail_early_o1",
        8192,
        RUNS,
        |n| "a\tb\n".repeat(n),
        |s| {
            let heap = RtHeap::with_memory_limit(64 * 1024);
            let mut out = Vec::new();
            let res = decode_tsv(
                black_box(s.as_str()),
                &TsvConfig::iana_strict(),
                0,
                Some(&heap),
                &mut out,
            );
            assert!(res.is_err());
            black_box(res.is_err())
        },
    )?;
    println!(
        "[vfs_a22_scaling] {} ({:?}): work={:.2}x ({}->{})",
        tsv_early.name,
        tsv_early.metric,
        tsv_early.work_ratio,
        tsv_early.work_small,
        tsv_early.work_large
    );
    tsv_early.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn codec_archive_a22_rar5_and_bzip2_scaling() -> TestRes {
    let rar_rep = check_scaling(
        "codec_archive_a22_rar5_decode_4_to_32_blocks",
        4,
        RUNS,
        |n| {
            let payload = lcg_16_bytes(n * 16 * 1024, 0xabcd);
            let enc = rar5_encode(
                &[ArchiveEntry::file("r.bin", payload)],
                RarMethod::LzssHuffman,
            )
            .unwrap_or_default();
            (n * 16 * 1024, enc)
        },
        |(want_len, enc)| {
            let lim = ArchiveLimits::default();
            let res = rar_decode(black_box(enc.as_slice()), &lim);
            assert_eq!(res.as_ref().map(|v| v[0].data.len()), Ok(*want_len));
            black_box(res.is_ok())
        },
    )?;
    assert_linear(&rar_rep, 3.5, true)?;

    let bz_rep = check_scaling(
        "codec_archive_a22_bzip2_multistream_4_to_32_blocks",
        4,
        RUNS,
        |n| {
            let unit = lcg_16_bytes(32 * 1024, 0x7777);
            let block = bzip2_encode(&unit);
            let mut multi = Vec::with_capacity(block.len() * n);
            for _ in 0..n {
                multi.extend_from_slice(&block);
            }
            (n * 32 * 1024, multi)
        },
        |(want_len, enc)| {
            let lim = ArchiveLimits::default();
            let res = bzip2_decode(black_box(enc.as_slice()), &lim);
            assert_eq!(res.as_ref().map(Vec::len), Ok(*want_len));
            black_box(res.is_ok())
        },
    )?;
    assert_linear(&bz_rep, 3.5, true)?;
    Ok(())
}

#[test]
fn vfs_a22_scaling_negative_controls() -> TestRes {
    let quad = check_scaling(
        "vfs_a22_neg_quad",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling(
        "vfs_a22_neg_alloc",
        64,
        RUNS,
        |n| n,
        |&n| (0..n).map(black_box).collect::<Vec<usize>>(),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin = check_scaling(
        "vfs_a22_neg_linear_as_o1",
        1024,
        RUNS,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut sum = 0u64;
            for &x in xs {
                sum = sum.wrapping_add(black_box(x ^ 0x5555));
            }
            black_box(sum)
        },
    )?;
    assert!(matches!(
        lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
