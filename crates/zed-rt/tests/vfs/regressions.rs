//! Targeted Round-2 adversarial regressions covering:
//! - `P0-1`: `O(log K)` `VfsSliceCache` LRU eviction + spill-cache LRU eviction under
//!   tight `max_spill_bytes` and `max_open_fds` budgets (zero spill deadlock!).
//! - `P0-2`: ZIP encrypted entry refusal (`UnsupportedMethod`), strict `eocd.entry_count`
//!   enforcement on distinct paths, immediate streaming over-inflation abort past declared
//!   `uncompressed_size`, and unresolved ZIP64 `0xFFFF_FFFF` sentinel rejection.
//! - `P0-3`: TAR PAX `'x'` `size=` followed by GNU `'L'` long-name header + nested
//!   `VfsMount::walk_recursive` depth remaining cap without spurious `BudgetExceeded`.
//! - `P1`: `TrackedFd::content_id` includes `(dev, ino, mtime, mtime_nsec)` so replacing
//!   a same-length host file never collides in `VfsSliceCache`.

#![forbid(unsafe_code)]

use std::fs;

use zed_rt::vfs::{
    AccessHint, InflationBudgetConfig, SliceBackingKind, TempDirCap, TrackedFd, VfsCachePolicy,
    VfsError, VfsMount, VfsMountContext, VfsResourceTracker, VfsSlice, ZipView, crc32_ieee,
};

use super::{TempDirGuard, TestRes, build_synthetic_zip, run_cmd, write_tar_header};

type ZipEntrySpec<'a> = (&'a str, u16, &'a [u8], u64, u32, u16);

fn build_multi_entry_zip(entries: &[ZipEntrySpec<'_>], eocd_count: u16) -> Vec<u8> {
    let mut out = Vec::new();
    let mut cd = Vec::new();
    for &(name, method, payload, uncomp, crc, gp_flags) in entries {
        let nb = name.as_bytes();
        let lfh_off = out.len() as u32;
        out.extend_from_slice(&0x0403_4b50u32.to_le_bytes());
        out.extend_from_slice(&20u16.to_le_bytes());
        out.extend_from_slice(&gp_flags.to_le_bytes());
        out.extend_from_slice(&method.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&crc.to_le_bytes());
        out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        out.extend_from_slice(&(uncomp as u32).to_le_bytes());
        out.extend_from_slice(&(nb.len() as u16).to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(nb);
        out.extend_from_slice(payload);

        cd.extend_from_slice(&0x0201_4b50u32.to_le_bytes());
        cd.extend_from_slice(&20u16.to_le_bytes());
        cd.extend_from_slice(&20u16.to_le_bytes());
        cd.extend_from_slice(&gp_flags.to_le_bytes());
        cd.extend_from_slice(&method.to_le_bytes());
        cd.extend_from_slice(&0u32.to_le_bytes());
        cd.extend_from_slice(&crc.to_le_bytes());
        cd.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        cd.extend_from_slice(&(uncomp as u32).to_le_bytes());
        cd.extend_from_slice(&(nb.len() as u16).to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u32.to_le_bytes());
        cd.extend_from_slice(&lfh_off.to_le_bytes());
        cd.extend_from_slice(nb);
    }
    let cd_off = out.len() as u32;
    let cd_size = cd.len() as u32;
    out.extend_from_slice(&cd);
    out.extend_from_slice(&0x0605_4b50u32.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&eocd_count.to_le_bytes());
    out.extend_from_slice(&eocd_count.to_le_bytes());
    out.extend_from_slice(&cd_size.to_le_bytes());
    out.extend_from_slice(&cd_off.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out
}

#[test]
fn vfs_p0_1_spill_cache_evicts_before_deadlocking_under_tight_fd_and_spill_budgets() -> TestRes {
    let tmp = TempDirGuard::new("p0_1_spill_evict")?;
    let work = tmp.path().join("work");
    let spill_dir = tmp.path().join("spill");
    fs::create_dir_all(&work)?;
    fs::create_dir_all(&spill_dir)?;

    let make_blob = |mut seed: u64| -> Vec<u8> {
        let mut out = Vec::with_capacity(6 * 1024);
        for _ in 0..(6 * 1024) {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            out.push(b'a' + ((seed >> 33) % 16) as u8);
        }
        out
    };
    let a = make_blob(0x101);
    let b = make_blob(0x202);
    let c = make_blob(0x303);
    fs::write(work.join("a.bin"), &a)?;
    fs::write(work.join("b.bin"), &b)?;
    fs::write(work.join("c.bin"), &c)?;
    run_cmd(
        &work,
        "/usr/bin/zip",
        &["-q", "-9", "../three.zip", "a.bin", "b.bin", "c.bin"],
    )?;

    let policy = VfsCachePolicy {
        mem_cache_threshold: 1024, // force SpillTempFile for all three 6 KiB entries
        max_mem_cache_bytes: 4096,
        max_spill_bytes: 10 * 1024, // only room for 1 x 6 KiB live spill at a time!
        temp_dir_cap: Some(TempDirCap::from_dir(&spill_dir)?),
    };
    let budget = InflationBudgetConfig {
        max_open_fds: 2, // 1 for outer three.zip + at most 1 live spill FD!
        ..InflationBudgetConfig::default()
    };
    let ctx = VfsMountContext::new(policy, budget);
    let tracker = ctx.tracker.clone();
    let cache = ctx.cache.clone();

    {
        let mount = VfsMount::open_path(&tmp.path().join("three.zip"), ctx)?;
        for (name, expected) in [("a.bin", &a), ("b.bin", &b), ("c.bin", &c)] {
            let sl = mount.open_entry(name, AccessHint::RandomAccess)?;
            assert_eq!(sl.backing_kind(), SliceBackingKind::SpillFile);
            assert_eq!(sl.read_all(16 * 1024)?, *expected);
            drop(sl);
        }
        // Cache holds c.bin while a.bin & b.bin were evicted and unlinked cleanly!
        assert_eq!(cache.stats().spill_entries, 1);
        assert!(tracker.snapshot().cache_evictions >= 2);

        // If caller holds an active slice on c.bin, opening a.bin cannot evict live FD -> fails closed!
        let held = mount.open_entry("c.bin", AccessHint::RandomAccess)?;
        assert!(matches!(
            mount.open_entry("a.bin", AccessHint::RandomAccess),
            Err(VfsError::BudgetExceeded { .. })
        ));
        drop(held);
        cache.clear();
    }
    let end = tracker.snapshot();
    assert_eq!(end.open_fds, 0);
    assert_eq!(end.live_spill_files, 0);
    assert_eq!(end.live_spill_bytes, 0);
    assert_eq!(
        end.total_spill_files_created,
        end.total_spill_files_unlinked
    );
    assert_eq!(end.total_fds_opened, end.total_fds_closed);
    Ok(())
}

#[test]
fn vfs_p0_2_zip_encrypted_forged_count_over_inflate_and_unresolved_zip64() -> TestRes {
    let ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());

    // 1. Encrypted stored entry (gp_flags bit 0 = 0x0001 and bit 6 = 0x0040) fails closed!
    for flag in [0x0001u16, 0x0040u16] {
        let enc = build_multi_entry_zip(
            &[(
                "secret.bin",
                0,
                b"ciphertext",
                10,
                crc32_ieee(b"ciphertext"),
                flag,
            )],
            1,
        );
        let zm = VfsMount::open_slice(VfsSlice::from_bytes(enc), ctx.clone())?;
        assert!(!zm.entries()[0].is_zero_copy_eligible);
        assert!(matches!(
            zm.open_entry("secret.bin", AccessHint::SingleSequential),
            Err(VfsError::UnsupportedMethod {
                format: "zip",
                method,
            }) if method == "encrypted"
        ));
    }

    // 2. Forged EOCD entry_count = 1 with TWO distinct paths "a.txt" & "b.txt" -> CorruptContainer!
    let forged = build_multi_entry_zip(
        &[
            ("a.txt", 0, b"a", 1, crc32_ieee(b"a"), 0),
            ("b.txt", 0, b"b", 1, crc32_ieee(b"b"), 0),
        ],
        1,
    );
    assert!(matches!(
        ZipView::open(VfsSlice::from_bytes(forged), 16),
        Err(VfsError::CorruptContainer { format: "zip", .. })
    ));
    // Duplicate normalized entry path with matching eocd_count = 2 -> CorruptContainer!
    let dup = build_multi_entry_zip(
        &[
            ("dup.txt", 0, b"a", 1, crc32_ieee(b"a"), 0),
            ("dup.txt", 0, b"b", 1, crc32_ieee(b"b"), 0),
        ],
        2,
    );
    assert!(matches!(
        ZipView::open(VfsSlice::from_bytes(dup), 16),
        Err(VfsError::CorruptContainer { format: "zip", .. })
    ));

    // 3. Forged small uncompressed_size = 2 on a 40 KiB DEFLATE payload aborts IMMEDIATELY
    //    on the very first chunk without inflating the entire 40 KiB payload!
    let big_def = std::process::Command::new("/usr/bin/python3")
        .args([
            "-c",
            "import zlib,sys; c=zlib.compressobj(9,zlib.DEFLATED,-15); sys.stdout.buffer.write(c.compress(b'Z'*40960)+c.flush())",
        ])
        .output()?;
    assert!(big_def.status.success());
    let over_zip = build_synthetic_zip("lie.bin", 8, &big_def.stdout, 2, Some(0), false);
    let over_ctx = VfsMountContext::new(
        VfsCachePolicy::default(),
        InflationBudgetConfig {
            max_compression_ratio: 100_000,
            max_total_inflated_bytes: 1024 * 1024,
            ..InflationBudgetConfig::default()
        },
    );
    let om = VfsMount::open_slice(VfsSlice::from_bytes(over_zip), over_ctx.clone())?;
    assert!(matches!(
        om.open_entry("lie.bin", AccessHint::SingleSequential),
        Err(VfsError::CorruptContainer { format: "zip", .. })
    ));
    // Aborted on first 4 KiB window flush, strictly well below full 40 KiB payload!
    assert!(over_ctx.allowance.total_inflated_bytes() <= 8192);

    // 4. Truncated ZIP64 extra field leaving 0xFFFF_FFFF sentinel unresolved -> CorruptContainer!
    let mut trunc_z64 = build_synthetic_zip("z64.txt", 0, b"z", 1, None, true);
    let z64_eocd_len = 56 + 20 + 22;
    let cd_start = 30 + 7 + 1;
    // Shrink extra_len in CDH to 4 (only tag+len header, zero 8-byte fields -> sentinels remain 0xFFFF_FFFF!)
    let mut patched = trunc_z64[..cd_start + 46 + 7].to_vec();
    patched[cd_start + 30..cd_start + 32].copy_from_slice(&4u16.to_le_bytes());
    patched.extend_from_slice(&[0x01, 0x00, 0x00, 0x00]); // empty ZIP64 extra
    let new_cd_size = (patched.len() - cd_start) as u64;
    let z64_off = patched.len() as u64;
    let tail = trunc_z64.split_off(trunc_z64.len() - z64_eocd_len);
    let mut new_tail = tail;
    new_tail[40..48].copy_from_slice(&new_cd_size.to_le_bytes());
    new_tail[56 + 8..56 + 16].copy_from_slice(&z64_off.to_le_bytes());
    patched.extend_from_slice(&new_tail);
    assert!(matches!(
        ZipView::open(VfsSlice::from_bytes(patched), 16),
        Err(VfsError::CorruptContainer { format: "zip", .. })
    ));
    Ok(())
}

#[test]
fn vfs_p0_3_tar_pax_size_before_gnu_longname_nested_walk_depth_and_fd_mtime_id() -> TestRes {
    let ctx = VfsMountContext::new(
        VfsCachePolicy::default(),
        InflationBudgetConfig {
            max_nesting_depth: 2,
            ..InflationBudgetConfig::default()
        },
    );

    // 1. PAX 'x' setting `size=11` followed by GNU 'L' long name + regular file MUST NOT let 'L' steal pax_size!
    let pax_sz = b"11 size=11\n";
    let long_name = format!("{}/target.txt", "nested_dir_segment".repeat(7));
    let payload = b"pax-plus-ln";
    let mut tar = Vec::new();
    tar.extend_from_slice(&write_tar_header("p", b'x', pax_sz.len() as u64, "", false));
    tar.extend_from_slice(pax_sz);
    tar.resize(tar.len().div_ceil(512) * 512, 0);
    tar.extend_from_slice(&write_tar_header(
        "././@LongLink",
        b'L',
        (long_name.len() + 1) as u64,
        "",
        false,
    ));
    tar.extend_from_slice(long_name.as_bytes());
    tar.push(0);
    tar.resize(tar.len().div_ceil(512) * 512, 0);
    tar.extend_from_slice(&write_tar_header("short", b'0', 0, "", false));
    tar.extend_from_slice(payload);
    tar.resize(tar.len().div_ceil(512) * 512, 0);
    tar.extend_from_slice(&[0u8; 1024]);
    let tm = VfsMount::open_slice(VfsSlice::from_bytes(tar), ctx.clone())?;
    assert_eq!(
        tm.open_entry(&long_name, AccessHint::SingleSequential)?
            .read_all(64)?,
        payload
    );

    // 2. Nested `walk_recursive(4)` on an already-nested mount (depth == 1) under max_nesting_depth == 2
    //    caps remaining depth cleanly to 1 (no spurious BudgetExceeded!).
    let l3 = build_synthetic_zip("deep.txt", 0, b"ok", 2, None, false);
    let l2 = build_synthetic_zip("l3.zip", 0, &l3, l3.len() as u64, None, false);
    let l1 = build_synthetic_zip("l2.zip", 0, &l2, l2.len() as u64, None, false);
    let l0 = build_synthetic_zip("l1.zip", 0, &l1, l1.len() as u64, None, false);
    let root = VfsMount::open_slice(VfsSlice::from_bytes(l0), ctx)?;
    let nested = root.open_nested_mount("l1.zip")?;
    assert_eq!(nested.context().allowance.depth(), 1);
    let walked = nested.walk_recursive(4)?;
    // Sees l2.zip (depth 0 relative) and l2.zip!/l3.zip (depth 1 relative == global depth 2), stopping cleanly!
    assert!(walked.iter().any(|e| e.virtual_path == "l2.zip!/l3.zip"));
    assert!(!walked.iter().any(|e| e.virtual_path.ends_with("deep.txt")));

    // 3. P1: TrackedFd::content_id distinguishes replaced same-length host files via (dev, ino, mtime)!
    let tmp = TempDirGuard::new("p1_fd_id")?;
    let tracker = VfsResourceTracker::new();
    let fpath = tmp.path().join("same_len.bin");
    let repl = tmp.path().join("replacement.bin");
    fs::write(&fpath, b"AAAA")?;
    let fd1 = TrackedFd::open(&fpath, &tracker, 8)?;
    let id1 = fd1.content_id();
    drop(fd1);
    fs::write(&repl, b"BBBB")?;
    fs::rename(&repl, &fpath)?; // atomic replace with distinct inode, exact same path & length!
    let fd2 = TrackedFd::open(&fpath, &tracker, 8)?;
    assert_ne!(id1, fd2.content_id());
    drop(fd2);
    assert_eq!(tracker.snapshot().open_fds, 0);
    Ok(())
}
