//! End-to-end integration tests for `zed_rt::vfs` (`R9-02c/vfs-core`):
//! 1. Real `/usr/bin/zip -0` & `/usr/bin/tar` 3-level nested stored containers
//!    (`outer.zip!/mid.zip!/inner.tar!/deep/hello.txt`) with `O(1)` zero-copy
//!    slicing (`bytes_copied == 0`, `decompression_count == 0`) and exact Perceus
//!    FD lifetime accounting when dropping outer mount before inner slice.
//! 2. Real `/usr/bin/zip -9` DEFLATE entries exercising ALL 3 cost-driven paths:
//!    `SingleSequential` direct stream, `RepeatedReads`/`RandomAccess` bounded LRU
//!    RAM cache (`decompression_count == 1` across 8 opens + LRU eviction), and
//!    large-entry + nested-compressed-zip `TempDirCap` spill file with automatic
//!    Perceus unlink on drop (`open_fds == 0`, `live_spill_files == 0`, file gone!).
//! 3. Security & error paths: nested zip-bomb (`max_compression_ratio` +
//!    `max_total_inflated_bytes`), `max_nesting_depth`, `max_open_fds`,
//!    `MissingTempDirCap`, path traversal, host `DirView` symlink-escape confinement,
//!    ZIP64 EOCD/extra, PAX + GNU long-name tar, corrupt CRC-32 & DEFLATE bitstreams.
//! 4. Pluggable `VfsDecompressor` + `VfsContainerDriver` extension hooks and
//!    4-thread concurrent `read_at` safety across `File`, `SpillFile`, and `Bytes`.

#![forbid(unsafe_code)]

#[path = "vfs/edges.rs"]
mod edges;
#[path = "vfs/regressions.rs"]
mod regressions;

use std::error::Error;
use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_rt::vfs::{
    AccessHint, CompressionCodec, Crc32Hasher, InflationBudgetConfig, NestedInflationAllowance,
    SliceBackingKind, TempDirCap, TrackedFd, TrackedSpillFd, VfsCacheKey, VfsCachePolicy,
    VfsContainerDriver, VfsDecompressor, VfsDriverRegistry, VfsEntryKind, VfsEntryMeta, VfsError,
    VfsMount, VfsMountContext, VfsMountedContainer, VfsResourceTracker, VfsSlice, crc32_ieee,
    inflate_deflate_streaming, normalize_entry_path, normalize_vfs_path, split_vfs_chain,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed-vfs-test-{tag}-{}-{}",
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

fn run_cmd(dir: &Path, bin: &str, args: &[&str]) -> TestRes {
    let out = Command::new(bin).current_dir(dir).args(args).output()?;
    assert!(
        out.status.success(),
        "`{bin} {:?}` failed: stdout={} stderr={}",
        args,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(())
}

/// Builds a synthetic single-entry stored ZIP archive (optionally with ZIP64 EOCD & extra field
/// or corrupted CRC-32 or custom compression method) for deterministic edge-case verification.
fn build_synthetic_zip(
    entry_name: &str,
    method: u16,
    payload: &[u8],
    declared_uncomp: u64,
    crc_override: Option<u32>,
    force_zip64: bool,
) -> Vec<u8> {
    let crc = crc_override.unwrap_or_else(|| crc32_ieee(payload));
    let name_b = entry_name.as_bytes();
    let comp_len = payload.len() as u64;

    let mut out = Vec::new();
    // Local File Header
    out.extend_from_slice(&0x0403_4b50u32.to_le_bytes());
    out.extend_from_slice(&(if force_zip64 { 45u16 } else { 20u16 }).to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&method.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&crc.to_le_bytes());
    out.extend_from_slice(
        &(if force_zip64 {
            u32::MAX
        } else {
            comp_len as u32
        })
        .to_le_bytes(),
    );
    out.extend_from_slice(
        &(if force_zip64 {
            u32::MAX
        } else {
            declared_uncomp as u32
        })
        .to_le_bytes(),
    );
    out.extend_from_slice(&(name_b.len() as u16).to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(name_b);
    out.extend_from_slice(payload);

    let cd_off = out.len() as u64;
    let mut extra = Vec::new();
    if force_zip64 {
        extra.extend_from_slice(&0x0001u16.to_le_bytes());
        extra.extend_from_slice(&24u16.to_le_bytes());
        extra.extend_from_slice(&declared_uncomp.to_le_bytes());
        extra.extend_from_slice(&comp_len.to_le_bytes());
        extra.extend_from_slice(&0u64.to_le_bytes());
    }
    // Central Directory Header
    out.extend_from_slice(&0x0201_4b50u32.to_le_bytes());
    out.extend_from_slice(&(if force_zip64 { 45u16 } else { 20u16 }).to_le_bytes());
    out.extend_from_slice(&(if force_zip64 { 45u16 } else { 20u16 }).to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&method.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&crc.to_le_bytes());
    out.extend_from_slice(
        &(if force_zip64 {
            u32::MAX
        } else {
            comp_len as u32
        })
        .to_le_bytes(),
    );
    out.extend_from_slice(
        &(if force_zip64 {
            u32::MAX
        } else {
            declared_uncomp as u32
        })
        .to_le_bytes(),
    );
    out.extend_from_slice(&(name_b.len() as u16).to_le_bytes());
    out.extend_from_slice(&(extra.len() as u16).to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&(if force_zip64 { u32::MAX } else { 0u32 }).to_le_bytes());
    out.extend_from_slice(name_b);
    out.extend_from_slice(&extra);

    let cd_size = (out.len() as u64) - cd_off;
    if force_zip64 {
        let z64_off = out.len() as u64;
        // ZIP64 EOCD
        out.extend_from_slice(&0x0606_4b50u32.to_le_bytes());
        out.extend_from_slice(&44u64.to_le_bytes());
        out.extend_from_slice(&45u16.to_le_bytes());
        out.extend_from_slice(&45u16.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&1u64.to_le_bytes());
        out.extend_from_slice(&1u64.to_le_bytes());
        out.extend_from_slice(&cd_size.to_le_bytes());
        out.extend_from_slice(&cd_off.to_le_bytes());
        // ZIP64 EOCD Locator
        out.extend_from_slice(&0x0706_4b50u32.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&z64_off.to_le_bytes());
        out.extend_from_slice(&1u32.to_le_bytes());
    }
    // EOCD
    out.extend_from_slice(&0x0605_4b50u32.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&(if force_zip64 { u16::MAX } else { 1u16 }).to_le_bytes());
    out.extend_from_slice(&(if force_zip64 { u16::MAX } else { 1u16 }).to_le_bytes());
    out.extend_from_slice(
        &(if force_zip64 {
            u32::MAX
        } else {
            cd_size as u32
        })
        .to_le_bytes(),
    );
    out.extend_from_slice(&(if force_zip64 { u32::MAX } else { cd_off as u32 }).to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out
}

fn write_tar_header(
    name: &str,
    typeflag: u8,
    size: u64,
    prefix: &str,
    binary_size: bool,
) -> [u8; 512] {
    let mut hdr = [0u8; 512];
    let nb = name.as_bytes();
    hdr[..nb.len().min(100)].copy_from_slice(&nb[..nb.len().min(100)]);
    hdr[100..108].copy_from_slice(b"0000644\0");
    hdr[108..116].copy_from_slice(b"0000000\0");
    hdr[116..124].copy_from_slice(b"0000000\0");
    if binary_size {
        hdr[124] = 0x80;
        hdr[128..136].copy_from_slice(&size.to_be_bytes());
    } else {
        let oct = format!("{size:011o}\0");
        hdr[124..136].copy_from_slice(oct.as_bytes());
    }
    hdr[136..148].copy_from_slice(b"00000000000\0");
    hdr[148..156].copy_from_slice(b"        ");
    hdr[156] = typeflag;
    hdr[257..263].copy_from_slice(b"ustar\0");
    hdr[263..265].copy_from_slice(b"00");
    let pb = prefix.as_bytes();
    hdr[345..345 + pb.len().min(155)].copy_from_slice(&pb[..pb.len().min(155)]);
    let sum: u32 = hdr.iter().map(|&b| u32::from(b)).sum();
    let chk = format!("{sum:06o}\0 ");
    hdr[148..156].copy_from_slice(chk.as_bytes());
    hdr
}

fn append_tar_record(out: &mut Vec<u8>, hdr: &[u8; 512], data: &[u8]) {
    out.extend_from_slice(hdr);
    out.extend_from_slice(data);
    let rem = data.len() % 512;
    if rem != 0 {
        out.resize(out.len() + (512 - rem), 0);
    }
}

#[test]
fn vfs_zero_copy_3level_nested_stored_archives_and_perceus_fd_drop() -> TestRes {
    let tmp = TempDirGuard::new("nested_stored")?;
    let stage = tmp.path().join("stage");
    fs::create_dir_all(stage.join("deep"))?;
    let hello_payload =
        b"hello from 3-level zero-copy outer.zip!/mid.zip!/inner.tar!/deep/hello.txt\n";
    let bin_payload: Vec<u8> = (0u8..=255).cycle().take(2048).collect();
    fs::write(stage.join("deep/hello.txt"), hello_payload)?;
    fs::write(stage.join("deep/nums.bin"), &bin_payload)?;

    // Level 3: real /usr/bin/tar
    run_cmd(&stage, "/usr/bin/tar", &["-cf", "../inner.tar", "deep"])?;
    // Level 2: real /usr/bin/zip -0 (stored!)
    run_cmd(
        tmp.path(),
        "/usr/bin/zip",
        &["-q", "-0", "mid.zip", "inner.tar"],
    )?;
    // Level 1: real /usr/bin/zip -0 (stored!)
    run_cmd(
        tmp.path(),
        "/usr/bin/zip",
        &["-q", "-0", "outer.zip", "mid.zip"],
    )?;

    let ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
    let tracker = ctx.tracker.clone();
    let outer_path = tmp.path().join("outer.zip");

    let inner_slice = {
        let outer = VfsMount::open_path(&outer_path, ctx)?;
        assert_eq!(outer.format_name(), "zip");
        assert!(
            outer
                .get_entry("mid.zip")
                .is_some_and(|m| m.is_zero_copy_eligible)
        );
        assert_eq!(tracker.snapshot().open_fds, 1);

        // Recursive iterative walk descends all 3 archive levels cleanly.
        let walked = outer.walk_recursive(4)?;
        let vpaths: Vec<&str> = walked.iter().map(|w| w.virtual_path.as_str()).collect();
        assert!(
            vpaths.contains(&"mid.zip!/inner.tar!/deep/hello.txt"),
            "walked: {vpaths:?}"
        );
        assert!(
            vpaths.contains(&"mid.zip!/inner.tar!/deep/nums.bin"),
            "walked: {vpaths:?}"
        );

        let nums_slice = outer.resolve_chain(
            "mid.zip!/inner.tar!/deep/nums.bin",
            AccessHint::RandomAccess,
        )?;
        assert_eq!(nums_slice.backing_kind(), SliceBackingKind::File);
        assert_eq!(nums_slice.read_all(4096)?, bin_payload);

        let hello_slice = outer.resolve_chain(
            "mid.zip!/inner.tar!/deep/hello.txt",
            AccessHint::SingleSequential,
        )?;
        assert_eq!(hello_slice.backing_kind(), SliceBackingKind::File);
        assert!(hello_slice.offset() > 0);
        assert!(hello_slice.strong_count() >= 2);
        // Zero bytes copied and zero decompressions across all 3 nested containers!
        let mid_stats = tracker.snapshot();
        assert_eq!(mid_stats.bytes_copied_to_mem, 0);
        assert_eq!(mid_stats.bytes_spilled_to_disk, 0);
        assert_eq!(mid_stats.decompression_count, 0);
        assert_eq!(mid_stats.live_spill_files, 0);
        assert!(mid_stats.zero_copy_slices_created >= 3);
        hello_slice
        // `outer` (and its `VfsMountContext`) drops HERE while `hello_slice` lives on!
    };

    // Perceus invariant: outer mount dropped, child slice still owns the FD!
    assert_eq!(tracker.snapshot().open_fds, 1);
    assert_eq!(inner_slice.strong_count(), 1);
    let mut head = [0u8; 5];
    inner_slice.read_exact_at(0, &mut head)?;
    assert_eq!(&head, b"hello");
    let sub = inner_slice.subslice(11, 17)?;
    assert_eq!(sub.read_all(64)?, b"3-level zero-copy");
    let mut eof_buf = [0u8; 8];
    assert_eq!(sub.read_at(sub.len(), &mut eof_buf)?, 0);
    assert_eq!(sub.read_at(0, &mut [])?, 0);
    drop(sub);
    drop(inner_slice);

    // Exact Perceus cleanup the instant the last inner slice drops!
    let final_stats = tracker.snapshot();
    assert_eq!(final_stats.open_fds, 0);
    assert_eq!(final_stats.live_spill_files, 0);
    assert_eq!(final_stats.total_fds_opened, final_stats.total_fds_closed);
    assert_eq!(final_stats.peak_open_fds, 1);
    Ok(())
}

fn pseudo_text(len: usize, mut seed: u64) -> Vec<u8> {
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        let tok = ((seed >> 33) % 16) as u8;
        out.push(b'a' + tok);
    }
    out
}

#[test]
fn vfs_cost_driven_deflate_streaming_lru_cache_and_spill_perceus_unlink() -> TestRes {
    let tmp = TempDirGuard::new("deflate_cost")?;
    let work = tmp.path().join("work");
    let spill_dir = tmp.path().join("spill");
    fs::create_dir_all(&work)?;
    fs::create_dir_all(&spill_dir)?;

    let small_data = pseudo_text(13_200, 0x1111_2222);
    let small2_data = pseudo_text(13_200, 0x3333_4444);
    let large_data = pseudo_text(120_000, 0x5555_6666);

    fs::write(work.join("small.txt"), &small_data)?;
    fs::write(work.join("small2.txt"), &small2_data)?;
    fs::write(work.join("large.bin"), &large_data)?;

    // Build a nested inner zip > 32 KiB so it spills to TempDirCap when deflated inside outer.zip!
    let inner_dir = tmp.path().join("inner_src");
    fs::create_dir_all(&inner_dir)?;
    let nested_payload = pseudo_text(48_000, 0x7777_8888);
    fs::write(inner_dir.join("payload.txt"), &nested_payload)?;
    run_cmd(
        &inner_dir,
        "/usr/bin/zip",
        &["-q", "-0", "../work/nested_deflated.zip", "payload.txt"],
    )?;

    // Deflate everything into outer.zip with real `/usr/bin/zip -9`!
    run_cmd(
        &work,
        "/usr/bin/zip",
        &[
            "-q",
            "-9",
            "../outer_deflated.zip",
            "small.txt",
            "small2.txt",
            "large.bin",
            "nested_deflated.zip",
        ],
    )?;
    let outer_zip = tmp.path().join("outer_deflated.zip");

    // 1. Without TempDirCap: large reused entry MUST fail closed with MissingTempDirCap.
    let no_cap_policy = VfsCachePolicy {
        mem_cache_threshold: 32 * 1024,
        max_mem_cache_bytes: 20 * 1024, // Forces LRU eviction when both small.txt & small2.txt are cached!
        max_spill_bytes: 2 * 1024 * 1024,
        temp_dir_cap: None,
    };
    let no_cap_ctx = VfsMountContext::new(no_cap_policy, InflationBudgetConfig::default());
    let m_nocap = VfsMount::open_path(&outer_zip, no_cap_ctx)?;
    assert!(matches!(
        m_nocap.open_entry("large.bin", AccessHint::RandomAccess),
        Err(VfsError::MissingTempDirCap { .. })
    ));
    drop(m_nocap);

    // 2. With TempDirCap: verify SingleSequential (no cache), RepeatedReads (LRU cache hit + eviction),
    //    and large SpillFile + nested compressed zip mount + exact Perceus unlink on drop!
    let cap = TempDirCap::from_dir(&spill_dir)?;
    assert_eq!(cap.dir(), spill_dir.as_path());
    let policy = VfsCachePolicy {
        mem_cache_threshold: 32 * 1024,
        max_mem_cache_bytes: 20 * 1024,
        max_spill_bytes: 2 * 1024 * 1024,
        temp_dir_cap: Some(cap),
    };
    let ctx = VfsMountContext::new(policy, InflationBudgetConfig::default());
    let tracker = ctx.tracker.clone();
    let cache = ctx.cache.clone();

    let (kept_spill_slice, spill_disk_path) = {
        let mount = VfsMount::open_path(&outer_zip, ctx)?;

        // (a) SingleSequential -> direct stream, zero cache inserts, zero spills!
        let seq_slice = mount.open_entry("small.txt", AccessHint::SingleSequential)?;
        assert_eq!(seq_slice.backing_kind(), SliceBackingKind::Bytes);
        assert_eq!(seq_slice.read_all(64 * 1024)?, small_data);
        assert_eq!(tracker.snapshot().decompression_count, 1);
        assert_eq!(cache.stats().mem_entries, 0);
        assert_eq!(tracker.snapshot().live_spill_files, 0);

        // (b) RepeatedReads(8) -> decompress ONCE into bounded LRU RAM cache, 7 cache hits!
        for i in 0..8usize {
            let s =
                mount.open_entry("small.txt", AccessHint::RepeatedReads { expected_reads: 8 })?;
            let off = ((i * 997) % (small_data.len() - 32)) as u64;
            let mut probe = [0u8; 32];
            s.read_exact_at(off, &mut probe)?;
            assert_eq!(&probe[..], &small_data[off as usize..off as usize + 32]);
        }
        assert_eq!(tracker.snapshot().decompression_count, 2);
        assert_eq!(tracker.snapshot().cache_hits, 7);
        assert_eq!(cache.stats().mem_entries, 1);

        // Inserting small2.txt (13.2 KiB) into 20 KiB cache evicts small.txt!
        let s2 = mount.open_entry("small2.txt", AccessHint::RandomAccess)?;
        assert_eq!(s2.read_all(64 * 1024)?, small2_data);
        assert_eq!(tracker.snapshot().cache_evictions, 1);
        assert_eq!(cache.stats().mem_entries, 1);

        // (c) Large entry (> 32 KiB) + RandomAccess -> SpillFile inside TempDirCap!
        let large_s1 = mount.open_entry("large.bin", AccessHint::RandomAccess)?;
        assert_eq!(large_s1.backing_kind(), SliceBackingKind::SpillFile);
        let sp_path = large_s1
            .spill_path()
            .ok_or("expected spill path")?
            .to_path_buf();
        assert!(sp_path.starts_with(&spill_dir));
        assert!(sp_path.exists());
        assert_eq!(tracker.snapshot().live_spill_files, 1);
        // Second open hits spill cache without re-decompressing!
        let decomp_before = tracker.snapshot().decompression_count;
        let large_s2 = mount.open_entry("large.bin", AccessHint::RandomAccess)?;
        assert_eq!(tracker.snapshot().decompression_count, decomp_before);
        let mut mid = [0u8; 64];
        large_s2.read_exact_at(50_000, &mut mid)?;
        assert_eq!(&mid[..], &large_data[50_000..50_064]);

        // (d) Deflated inner zip (> 32 KiB) mounted via spill file & read cleanly!
        let nested_leaf = mount.resolve_chain(
            "nested_deflated.zip!/payload.txt",
            AccessHint::SingleSequential,
        )?;
        assert_eq!(nested_leaf.backing_kind(), SliceBackingKind::SpillFile);
        assert_eq!(nested_leaf.read_all(128 * 1024)?, nested_payload);
        drop(nested_leaf);

        // Clear cache references while keeping ONLY a sub-slice of `large.bin`.
        cache.clear();
        assert_eq!(cache.stats().spill_entries, 0);
        let kept = large_s1.subslice(1000, 128)?;
        drop(large_s1);
        drop(large_s2);
        (kept, sp_path)
    };

    // Outer mount dropped & cache cleared, yet `kept_spill_slice` keeps ONLY that 1 spill FD alive!
    assert_eq!(tracker.snapshot().open_fds, 1);
    assert_eq!(tracker.snapshot().live_spill_files, 1);
    assert!(spill_disk_path.exists());
    assert_eq!(kept_spill_slice.read_all(256)?, &large_data[1000..1128]);

    // Drop the final slice: Perceus immediately closes FD AND unlinks the spill file on disk!
    drop(kept_spill_slice);
    let end = tracker.snapshot();
    assert_eq!(end.open_fds, 0);
    assert_eq!(end.live_spill_files, 0);
    assert_eq!(end.live_spill_bytes, 0);
    assert_eq!(
        end.total_spill_files_created,
        end.total_spill_files_unlinked
    );
    assert_eq!(end.total_fds_opened, end.total_fds_closed);
    assert!(
        !spill_disk_path.exists(),
        "spill file must be unlinked on Perceus drop"
    );
    Ok(())
}

#[test]
fn vfs_security_budgets_traversal_symlinks_zip64_pax_and_corrupt_streams() -> TestRes {
    let tmp = TempDirGuard::new("security")?;

    // 1. Real nested zip-bomb: 512 KiB of zeros compressed > 500:1 inside inner.zip inside outer.zip!
    let bdir = tmp.path().join("bomb");
    fs::create_dir_all(&bdir)?;
    fs::write(bdir.join("zeros.bin"), vec![0u8; 512 * 1024])?;
    run_cmd(
        &bdir,
        "/usr/bin/zip",
        &["-q", "-9", "../bomb_inner.zip", "zeros.bin"],
    )?;
    run_cmd(
        tmp.path(),
        "/usr/bin/zip",
        &["-q", "-0", "bomb_outer.zip", "bomb_inner.zip"],
    )?;
    let bomb_path = tmp.path().join("bomb_outer.zip");

    let ratio_ctx = VfsMountContext::new(
        VfsCachePolicy::default(),
        InflationBudgetConfig {
            max_compression_ratio: 50,
            ..InflationBudgetConfig::default()
        },
    );
    let bm = VfsMount::open_path(&bomb_path, ratio_ctx)?;
    assert!(matches!(
        bm.resolve_chain("bomb_inner.zip!/zeros.bin", AccessHint::SingleSequential),
        Err(VfsError::BudgetExceeded {
            kind: "max_compression_ratio",
            ..
        })
    ));

    let total_ctx = VfsMountContext::new(
        VfsCachePolicy::default(),
        InflationBudgetConfig {
            max_compression_ratio: 10_000,
            max_total_inflated_bytes: 64 * 1024,
            ..InflationBudgetConfig::default()
        },
    );
    let bm2 = VfsMount::open_path(&bomb_path, total_ctx)?;
    assert!(matches!(
        bm2.resolve_chain("bomb_inner.zip!/zeros.bin", AccessHint::SingleSequential),
        Err(VfsError::BudgetExceeded {
            kind: "max_total_inflated_bytes",
            ..
        })
    ));

    // 2. Nesting depth cap & open FD cap fail closed.
    let depth_ctx = VfsMountContext::new(
        VfsCachePolicy::default(),
        InflationBudgetConfig {
            max_nesting_depth: 0,
            ..InflationBudgetConfig::default()
        },
    );
    let bm3 = VfsMount::open_path(&bomb_path, depth_ctx)?;
    assert!(matches!(
        bm3.open_nested_mount("bomb_inner.zip"),
        Err(VfsError::BudgetExceeded {
            kind: "max_nesting_depth",
            ..
        })
    ));
    drop((bm, bm2, bm3));

    let fd_tracker = VfsResourceTracker::new();
    assert!(matches!(
        TrackedFd::open(&bomb_path, &fd_tracker, 0),
        Err(VfsError::BudgetExceeded {
            kind: "max_open_fds",
            ..
        })
    ));
    assert_eq!(fd_tracker.snapshot().open_fds, 0);

    // 3. Path normalization & chain splitting reject traversal, absolute paths, drives, NUL.
    assert_eq!(normalize_vfs_path("a/./b/c.txt")?, "a/b/c.txt");
    for bad in [
        "../x",
        "a/../../b",
        "/etc/passwd",
        "\\win\\path",
        "C:file",
        "a\0b",
    ] {
        assert!(matches!(
            normalize_vfs_path(bad),
            Err(VfsError::UnsafePath { .. })
        ));
    }
    assert!(matches!(
        normalize_entry_path(""),
        Err(VfsError::UnsafePath { .. })
    ));
    assert!(matches!(
        split_vfs_chain(""),
        Err(VfsError::UnsafePath { .. })
    ));
    assert!(matches!(
        split_vfs_chain("a.zip!/"),
        Err(VfsError::UnsafePath { .. })
    ));
    assert_eq!(
        split_vfs_chain("a.zip!/b.tar!/c.txt")?,
        vec!["a.zip", "b.tar", "c.txt"]
    );

    // 4. Host DirView: normal walk/open + symlink escape confinement!
    let dir_root = tmp.path().join("host_root");
    let outside = tmp.path().join("secret_outside.txt");
    fs::create_dir_all(dir_root.join("sub"))?;
    fs::write(dir_root.join("sub/ok.txt"), b"confined-ok")?;
    fs::write(&outside, b"secret-outside")?;
    let dctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
    let dtracker = dctx.tracker.clone();
    let dmount = VfsMount::open_path(&dir_root, dctx)?;
    assert_eq!(dmount.format_name(), "dir");
    let ok_s = dmount.open_entry("sub/ok.txt", AccessHint::SingleSequential)?;
    assert_eq!(ok_s.read_all(64)?, b"confined-ok");
    drop(ok_s);
    assert!(matches!(
        dmount.open_entry("sub", AccessHint::SingleSequential),
        Err(VfsError::NotAFile { .. })
    ));
    assert!(matches!(
        dmount.open_entry("missing.txt", AccessHint::SingleSequential),
        Err(VfsError::EntryNotFound { .. })
    ));
    assert!(matches!(
        dmount.open_entry("../secret_outside.txt", AccessHint::SingleSequential),
        Err(VfsError::UnsafePath { .. })
    ));
    // Add escaping symlink after mount and verify open_entry rejects escape!
    symlink(&outside, dir_root.join("escape_link"))?;
    assert!(matches!(
        dmount.open_entry("escape_link", AccessHint::SingleSequential),
        Err(VfsError::UnsafePath { .. })
    ));
    // Mounting a dir containing an escaping symlink also fails closed!
    let dctx2 = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
    assert!(matches!(
        VfsMount::open_path(&dir_root, dctx2),
        Err(VfsError::UnsafePath { .. })
    ));
    drop(dmount);
    assert_eq!(dtracker.snapshot().open_fds, 0);

    // 5. ZIP64 EOCD + ZIP64 extra field + corrupt CRC-32 + DEFLATE stored/bad blocks + PAX/GNU tar.
    let z64_bytes = build_synthetic_zip("z64/item.txt", 0, b"zip64-payload", 13, None, true);
    let zctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
    let z64_m = VfsMount::open_slice(VfsSlice::from_bytes(z64_bytes), zctx.clone())?;
    let z64_s = z64_m.open_entry("z64/item.txt", AccessHint::SingleSequential)?;
    assert_eq!(z64_s.read_all(64)?, b"zip64-payload");

    // DEFLATE stored block (BFINAL=1, BTYPE=00, LEN=5, NLEN=!5, "hello") + corrupt CRC check!
    let stored_deflate = vec![0x01, 0x05, 0x00, 0xFA, 0xFF, b'h', b'e', b'l', b'l', b'o'];
    let bad_crc_zip =
        build_synthetic_zip("bad.txt", 8, &stored_deflate, 5, Some(0xDEAD_BEEF), false);
    let bad_m = VfsMount::open_slice(VfsSlice::from_bytes(bad_crc_zip), zctx.clone())?;
    assert!(matches!(
        bad_m.open_entry("bad.txt", AccessHint::SingleSequential),
        Err(VfsError::CorruptChecksum { .. })
    ));
    let good_crc_zip = build_synthetic_zip(
        "ok.txt",
        8,
        &stored_deflate,
        5,
        Some(crc32_ieee(b"hello")),
        false,
    );
    let good_m = VfsMount::open_slice(VfsSlice::from_bytes(good_crc_zip), zctx.clone())?;
    assert_eq!(
        good_m
            .open_entry("ok.txt", AccessHint::SingleSequential)?
            .read_all(64)?,
        b"hello"
    );

    // Corrupt DEFLATE bitstreams (reserved btype=3, bad stored NLEN, truncated) fail closed.
    let allow = NestedInflationAllowance::new(InflationBudgetConfig::default());
    for bad_stream in [vec![0x07], vec![0x01, 0x05, 0x00, 0x00, 0x00], vec![]] {
        let mut sink = |_: &[u8]| Ok(());
        assert!(matches!(
            inflate_deflate_streaming(&VfsSlice::from_bytes(bad_stream), &allow, &mut sink),
            Err(VfsError::DecompressFailed { .. })
        ));
    }

    // Synthetic TAR with PAX extended header (`path=` & `size=`), GNU `'L'` long name, ustar prefix,
    // binary base-256 size, and corrupt tar checksum test!
    let mut tar_buf = Vec::new();
    let pax_rec = "25 path=pax/override.txt\n10 size=4\n";
    append_tar_record(
        &mut tar_buf,
        &write_tar_header("PaxHeader", b'x', pax_rec.len() as u64, "", false),
        pax_rec.as_bytes(),
    );
    append_tar_record(
        &mut tar_buf,
        &write_tar_header("ignored", b'0', 4, "", true),
        b"PAX!",
    );
    let gnu_name = b"gnu/very/long/name.txt\0";
    append_tar_record(
        &mut tar_buf,
        &write_tar_header("././@LongLink", b'L', gnu_name.len() as u64, "", false),
        gnu_name,
    );
    append_tar_record(
        &mut tar_buf,
        &write_tar_header("short", b'0', 3, "", false),
        b"GNU",
    );
    append_tar_record(
        &mut tar_buf,
        &write_tar_header("leaf.txt", b'0', 5, "pref", false),
        b"USTAR",
    );
    tar_buf.resize(tar_buf.len() + 1024, 0);

    let tar_m = VfsMount::open_slice(VfsSlice::from_bytes(tar_buf.clone()), zctx.clone())?;
    assert_eq!(tar_m.format_name(), "tar");
    assert_eq!(
        tar_m
            .open_entry("pax/override.txt", AccessHint::SingleSequential)?
            .read_all(32)?,
        b"PAX!"
    );
    assert_eq!(
        tar_m
            .open_entry("gnu/very/long/name.txt", AccessHint::SingleSequential)?
            .read_all(32)?,
        b"GNU"
    );
    assert_eq!(
        tar_m
            .open_entry("pref/leaf.txt", AccessHint::SingleSequential)?
            .read_all(32)?,
        b"USTAR"
    );

    // Corrupt tar checksum rejected fail-closed!
    tar_buf[10] ^= 0x55;
    assert!(matches!(
        VfsMount::open_slice(VfsSlice::from_bytes(tar_buf), zctx),
        Err(VfsError::NotAContainer { .. } | VfsError::CorruptChecksum { .. })
    ));
    Ok(())
}

struct XorDecompressor;
impl VfsDecompressor for XorDecompressor {
    fn name(&self) -> &str {
        "zip:method-99"
    }
    fn decompress_stream(
        &self,
        src: &VfsSlice,
        sink: &mut dyn FnMut(&[u8]) -> Result<(), VfsError>,
    ) -> Result<(), VfsError> {
        let raw = src.read_all(1024 * 1024)?;
        let decoded: Vec<u8> = raw.into_iter().map(|b| b ^ 0x5A).collect();
        sink(&decoded)
    }
}

struct MiniPackDriver;
struct MiniPackView {
    slice: VfsSlice,
    entries: Vec<VfsEntryMeta>,
}
impl VfsContainerDriver for MiniPackDriver {
    fn format_name(&self) -> &'static str {
        "minipack"
    }
    fn sniff(&self, slice: &VfsSlice) -> bool {
        let mut hdr = [0u8; 4];
        slice.read_exact_at(0, &mut hdr).is_ok() && &hdr == b"MPAK"
    }
    fn open_container(
        &self,
        slice: VfsSlice,
        _ctx: &VfsMountContext,
    ) -> Result<Box<dyn VfsMountedContainer>, VfsError> {
        let len = slice.len().saturating_sub(4);
        Ok(Box::new(MiniPackView {
            slice,
            entries: vec![VfsEntryMeta {
                path: "body.bin".to_owned(),
                kind: VfsEntryKind::File,
                uncompressed_size: len,
                compressed_size: len,
                compression: CompressionCodec::Stored,
                crc32: None,
                is_zero_copy_eligible: true,
            }],
        }))
    }
}
impl VfsMountedContainer for MiniPackView {
    fn format_name(&self) -> &'static str {
        "minipack"
    }
    fn list_entries(&self) -> &[VfsEntryMeta] {
        &self.entries
    }
    fn open_entry(
        &self,
        path: &str,
        _hint: AccessHint,
        ctx: &VfsMountContext,
    ) -> Result<VfsSlice, VfsError> {
        if normalize_entry_path(path)? != "body.bin" {
            return Err(VfsError::EntryNotFound {
                path: path.to_owned(),
            });
        }
        ctx.tracker.record_zero_copy_slice();
        self.slice.subslice(4, self.slice.len().saturating_sub(4))
    }
}

#[test]
fn vfs_pluggable_codecs_and_parallel_random_read_at() -> TestRes {
    let mut reg = VfsDriverRegistry::with_builtins();
    reg.register_decompressor(Arc::new(XorDecompressor));
    reg.register_driver(Arc::new(MiniPackDriver));

    let ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default())
        .with_registry(reg);

    // 1. Pluggable decompressor (`zip:method-99`) plugged straight into ZipView!
    let plain = b"pluggable-codec-hello";
    let encoded: Vec<u8> = plain.iter().map(|b| b ^ 0x5A).collect();
    let custom_zip = build_synthetic_zip(
        "plug.txt",
        99,
        &encoded,
        plain.len() as u64,
        Some(crc32_ieee(plain)),
        false,
    );
    let zm = VfsMount::open_slice(VfsSlice::from_bytes(custom_zip), ctx.clone())?;
    let ps = zm.open_entry("plug.txt", AccessHint::SingleSequential)?;
    assert_eq!(ps.read_all(64)?, plain);

    // 2. Pluggable container driver (`minipack`)!
    let mut mp = b"MPAK".to_vec();
    mp.extend_from_slice(b"custom-pack-data");
    let mm = VfsMount::open_slice(VfsSlice::from_bytes(mp), ctx.clone())?;
    assert_eq!(mm.format_name(), "minipack");
    assert_eq!(
        mm.open_entry("body.bin", AccessHint::SingleSequential)?
            .read_all(64)?,
        b"custom-pack-data"
    );

    // 3. Parallel 4-thread stateless random `read_at` over real OS File-backed VfsSlice!
    let tmp = TempDirGuard::new("par_pread")?;
    let fpath = tmp.path().join("blob.bin");
    let expected: Vec<u8> = (0..65_536usize)
        .map(|i| ((i * 31 + 7) & 0xFF) as u8)
        .collect();
    fs::write(&fpath, &expected)?;
    let tracker = ctx.tracker.clone();
    let fd = TrackedFd::open(&fpath, &tracker, 16)?;
    let slice = VfsSlice::from_file(fd);
    let _ck = VfsCacheKey::new(&slice, "blob.bin");
    assert!(!slice.is_empty());

    std::thread::scope(|s| {
        for tid in 0..4usize {
            let sl = slice.clone();
            let exp = &expected;
            s.spawn(move || {
                let mut buf = [0u8; 128];
                for step in 0..64usize {
                    let off = ((tid * 1021 + step * 509) % (exp.len() - 128)) as u64;
                    let ok = sl.read_exact_at(off, &mut buf).is_ok();
                    assert!(ok);
                    assert_eq!(&buf[..], &exp[off as usize..off as usize + 128]);
                }
            });
        }
    });
    let mut c = Crc32Hasher::default();
    c.update(&expected);
    assert_eq!(c.finalize(), crc32_ieee(&expected));
    drop(slice);
    assert_eq!(tracker.snapshot().open_fds, 0);
    Ok(())
}

#[test]
fn vfs_idempotent_close_once_and_non_closing_on_error() -> TestRes {
    let tmp = TempDirGuard::new("close_once")?;
    let host_file = tmp.path().join("sample.bin");
    fs::write(&host_file, b"perceus-idempotent-payload")?;
    let tracker = VfsResourceTracker::new();

    // 1. TrackedFd: default on_error is non-closing; close_once is strictly idempotent.
    let fd = TrackedFd::open(&host_file, &tracker, 8)?;
    let s1 = VfsSlice::from_file(Arc::clone(&fd));
    let s2 = s1.subslice(0, 7)?;
    let err = VfsError::Io {
        detail: "transient-read-fault".to_owned(),
    };
    fd.on_error(&err);
    s1.on_error(&err);
    assert!(!fd.is_closed());
    assert!(!s2.is_backing_closed());
    assert_eq!(s2.read_all(32)?, b"perceus");
    assert_eq!(tracker.snapshot().open_fds, 1);

    let mut hook_ran = false;
    fd.on_error_with(&err, |h, _| {
        hook_ran = h.close_once();
    });
    assert!(hook_ran);
    assert!(fd.is_closed());
    assert!(s2.is_backing_closed());
    assert!(!fd.close_once());
    assert!(!s1.close_backing_once());
    assert!(matches!(s2.read_all(32), Err(VfsError::Io { .. })));
    assert_eq!(tracker.snapshot().open_fds, 0);
    drop((s1, s2, fd));
    let st = tracker.snapshot();
    assert_eq!(st.open_fds, 0);
    assert_eq!(st.total_fds_opened, 1);
    assert_eq!(st.total_fds_closed, 1);

    // 2. TrackedSpillFd: default on_error keeps spill live; close_once unlinks strictly once.
    let cap = TempDirCap::from_dir(tmp.path())?;
    let spill = TrackedSpillFd::create_streaming(&cap, &tracker, 8, 4096, |sink| {
        sink(b"spill-idempotent-body")
    })?;
    let spath = spill.spill_path().to_path_buf();
    let sp1 = VfsSlice::from_spill(Arc::clone(&spill));
    let sp2 = sp1.subslice(0, 5)?;
    spill.on_error(&err);
    sp1.on_error(&err);
    assert!(spath.exists());
    assert_eq!(sp2.read_all(16)?, b"spill");

    let mut spill_hook = false;
    spill.on_error_with(&err, |h, _| {
        spill_hook = h.close_once();
    });
    assert!(spill_hook);
    assert!(spill.is_closed());
    assert!(sp1.is_backing_closed());
    assert!(!spath.exists());
    assert!(!spill.close_once());
    assert!(!sp2.close_backing_once());
    assert!(matches!(sp2.read_all(16), Err(VfsError::Io { .. })));
    drop((sp1, sp2, spill));
    let st2 = tracker.snapshot();
    assert_eq!(st2.open_fds, 0);
    assert_eq!(st2.live_spill_files, 0);
    assert_eq!(st2.live_spill_bytes, 0);
    assert_eq!(st2.total_spill_files_created, 1);
    assert_eq!(st2.total_spill_files_unlinked, 1);
    assert_eq!(st2.total_fds_opened, 2);
    assert_eq!(st2.total_fds_closed, 2);

    // 3. In-memory slice: close_backing_once is a safe no-op.
    let mem = VfsSlice::from_bytes(b"mem".to_vec());
    mem.on_error(&err);
    assert!(!mem.is_backing_closed());
    assert!(!mem.close_backing_once());
    Ok(())
}
