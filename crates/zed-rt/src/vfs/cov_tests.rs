//! Targeted unit coverage for `vfs::archive_bridge`, `vfs::container`,
//! `vfs::zip_view`, `vfs::zip_parse`, `vfs::tar_view`, `vfs::dir_view`,
//! and `vfs::fd_pool`.

use std::os::unix::fs::symlink;

use crate::codec_archive::{
    ArchiveEntry, ArchiveError, RarMethod, ZipMethod, bzip2_encode, gzip_encode, rar5_encode,
    tar_encode, xz_encode, zip_encode,
};

use super::archive_bridge::map_archive_err;
use super::{
    AccessHint, InflationBudgetConfig, TempDirCap, TrackedFd, TrackedSpillFd, VfsCachePolicy,
    VfsDriverRegistry, VfsError, VfsMount, VfsMountContext, VfsResourceTracker, VfsSlice,
};

type TestResult = Result<(), Box<dyn std::error::Error>>;

fn default_ctx() -> VfsMountContext {
    VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default())
}

#[test]
fn cov_archive_bridge_compressed_tars_rar_and_zip_bzip2() -> TestResult {
    let entries = vec![
        ArchiveEntry::dir("sub"),
        ArchiveEntry::file("sub/hello.txt", b"hello compressed tar".to_vec()),
    ];
    let tar_bytes = tar_encode(&entries).unwrap_or_default();
    assert!(!tar_bytes.is_empty());

    // .tar.gz, .tar.bz2, .tar.xz
    let gz = gzip_encode(&tar_bytes);
    let bz2 = bzip2_encode(&tar_bytes);
    let xz = xz_encode(&tar_bytes);
    for (bytes, expected_fmt) in [(gz, "tar.gz"), (bz2, "tar.bz2"), (xz, "tar.xz")] {
        let m = VfsMount::open_slice(VfsSlice::from_bytes(bytes), default_ctx())?;
        assert_eq!(m.format_name(), expected_fmt);
        assert!(!m.entries().is_empty());
        let s = m.open_entry("sub/hello.txt", AccessHint::SingleSequential)?;
        assert_eq!(
            s.read_all(1024).unwrap_or_default(),
            b"hello compressed tar"
        );
        // Exercise default VfsMountedContainer::stream_entry via VfsMount::stream_entry.
        let mut streamed = Vec::new();
        let n = m
            .stream_entry("sub/hello.txt", &mut |chunk| {
                streamed.extend_from_slice(chunk);
                Ok(())
            })
            .unwrap_or(0);
        assert_eq!(n, 20);
        assert_eq!(streamed, b"hello compressed tar");
    }

    // Non-tar gzip rejected as NotAContainer.
    let non_tar_gz = gzip_encode(b"just plain text, not tar");
    assert!(matches!(
        VfsMount::open_slice(VfsSlice::from_bytes(non_tar_gz), default_ctx()),
        Err(VfsError::NotAContainer { .. })
    ));

    // RAR5 container: file, dir, NotAFile, EntryNotFound, stream_entry.
    let rar_bytes = rar5_encode(&entries, RarMethod::Stored).unwrap_or_default();
    let rm = VfsMount::open_slice(VfsSlice::from_bytes(rar_bytes), default_ctx())?;
    assert_eq!(rm.format_name(), "rar");
    assert_eq!(rm.entries().len(), 2);
    assert_eq!(
        rm.open_entry("sub/hello.txt", AccessHint::SingleSequential)
            .and_then(|s| s.read_all(1024))
            .unwrap_or_default(),
        b"hello compressed tar"
    );
    assert!(matches!(
        rm.open_entry("sub", AccessHint::SingleSequential),
        Err(VfsError::NotAFile { .. })
    ));
    assert!(matches!(
        rm.open_entry("missing.txt", AccessHint::SingleSequential),
        Err(VfsError::EntryNotFound { .. })
    ));

    // ZIP stored + deflate stream_entry.
    let zip_entries = vec![
        ArchiveEntry::file("a.txt", b"stored payload".to_vec()),
        ArchiveEntry::file("b.txt", b"deflate payload repeated repeated".to_vec()),
    ];
    let z_stored = zip_encode(&zip_entries, ZipMethod::Stored).unwrap_or_default();
    let z_deflate = zip_encode(&zip_entries, ZipMethod::Deflate).unwrap_or_default();
    for zbytes in [z_stored, z_deflate] {
        let zm = VfsMount::open_slice(VfsSlice::from_bytes(zbytes), default_ctx())?;
        let mut out = Vec::new();
        let n = zm
            .stream_entry("b.txt", &mut |chunk| {
                out.extend_from_slice(chunk);
                Ok(())
            })
            .unwrap_or(0);
        assert_eq!(n as usize, out.len());
        assert_eq!(out, b"deflate payload repeated repeated");
    }

    // Direct ZipBzip2Decompressor::decompress_stream via registry.
    let reg = VfsDriverRegistry::with_builtins();
    if let Some(dec) = reg.decompressor("zip:method-12") {
        let raw_bz2 = bzip2_encode(b"direct bzip2");
        let mut out = Vec::new();
        let res = dec.decompress_stream(&VfsSlice::from_bytes(raw_bz2), &mut |c| {
            out.extend_from_slice(c);
            Ok(())
        });
        assert!(res.is_ok());
        assert_eq!(out, b"direct bzip2");
    }

    // Exercise all map_archive_err arms.
    let _ = map_archive_err(
        "x",
        ArchiveError::OutputLimitExceeded {
            layer: "x",
            limit: 10,
        },
    );
    let _ = map_archive_err(
        "x",
        ArchiveError::CompressionRatioExceeded {
            layer: "x",
            ratio: 200,
            max_ratio: 100,
        },
    );
    let _ = map_archive_err(
        "x",
        ArchiveError::EntryCountExceeded {
            layer: "x",
            limit: 4,
        },
    );
    let _ = map_archive_err(
        "x",
        ArchiveError::CorruptChecksum {
            layer: "x",
            expected: 1,
            actual: 2,
        },
    );
    let _ = map_archive_err(
        "x",
        ArchiveError::UnsafeArchivePath {
            path: "../x".to_owned(),
        },
    );
    let _ = map_archive_err("x", ArchiveError::EncryptedArchive { layer: "rar" });
    let _ = map_archive_err(
        "x",
        ArchiveError::CorruptData {
            layer: "x",
            at: 0,
            why: "bad",
        },
    );
    Ok(())
}

#[test]
fn cov_zip_parse_non_utf8_and_tar_edge_errors() {
    // 1. Minimal ZIP with non-UTF-8 entry name in Central Directory -> hits zip_parse L147.
    let mut zip = Vec::new();
    zip.extend_from_slice(&0x0403_4b50u32.to_le_bytes());
    zip.extend_from_slice(&20u16.to_le_bytes());
    zip.extend_from_slice(&0u16.to_le_bytes());
    zip.extend_from_slice(&0u16.to_le_bytes());
    zip.extend_from_slice(&0u16.to_le_bytes());
    zip.extend_from_slice(&0u16.to_le_bytes());
    zip.extend_from_slice(&0u32.to_le_bytes());
    zip.extend_from_slice(&0u32.to_le_bytes());
    zip.extend_from_slice(&0u32.to_le_bytes());
    zip.extend_from_slice(&2u16.to_le_bytes());
    zip.extend_from_slice(&0u16.to_le_bytes());
    zip.extend_from_slice(&[0xff, 0xfe]);
    let cd_off = zip.len() as u32;
    zip.extend_from_slice(&0x0201_4b50u32.to_le_bytes());
    zip.extend_from_slice(&20u16.to_le_bytes());
    zip.extend_from_slice(&20u16.to_le_bytes());
    zip.extend_from_slice(&0u16.to_le_bytes());
    zip.extend_from_slice(&0u16.to_le_bytes());
    zip.extend_from_slice(&0u16.to_le_bytes());
    zip.extend_from_slice(&0u16.to_le_bytes());
    zip.extend_from_slice(&0u32.to_le_bytes());
    zip.extend_from_slice(&0u32.to_le_bytes());
    zip.extend_from_slice(&0u32.to_le_bytes());
    zip.extend_from_slice(&2u16.to_le_bytes());
    zip.extend_from_slice(&0u16.to_le_bytes());
    zip.extend_from_slice(&0u16.to_le_bytes());
    zip.extend_from_slice(&0u16.to_le_bytes());
    zip.extend_from_slice(&0u16.to_le_bytes());
    zip.extend_from_slice(&0u32.to_le_bytes());
    zip.extend_from_slice(&0u32.to_le_bytes());
    zip.extend_from_slice(&[0xff, 0xfe]);
    let cd_size = zip.len() as u32 - cd_off;
    zip.extend_from_slice(&0x0605_4b50u32.to_le_bytes());
    zip.extend_from_slice(&0u16.to_le_bytes());
    zip.extend_from_slice(&0u16.to_le_bytes());
    zip.extend_from_slice(&1u16.to_le_bytes());
    zip.extend_from_slice(&1u16.to_le_bytes());
    zip.extend_from_slice(&cd_size.to_le_bytes());
    zip.extend_from_slice(&cd_off.to_le_bytes());
    zip.extend_from_slice(&0u16.to_le_bytes());
    assert!(matches!(
        VfsMount::open_slice(VfsSlice::from_bytes(zip), default_ctx()),
        Err(VfsError::CorruptContainer { .. })
    ));

    // 2. Truncated tar with non-zero tail bytes -> hits tar_view L110-116.
    let mut trunc_tar =
        tar_encode(&[ArchiveEntry::file("a.txt", b"hi".to_vec())]).unwrap_or_default();
    trunc_tar.truncate(1024);
    trunc_tar.extend_from_slice(&[1, 2, 3, 4]);
    assert!(matches!(
        VfsMount::open_slice(VfsSlice::from_bytes(trunc_tar), default_ctx()),
        Err(VfsError::CorruptContainer { .. })
    ));

    // 3. PAX global header ('g') + malformed PAX record missing '=' + invalid PAX size.
    fn make_tar_hdr(name: &[u8], size: usize, typeflag: u8) -> [u8; 512] {
        let mut h = [0u8; 512];
        h[..name.len()].copy_from_slice(name);
        let sz = format!("{size:011o}\0");
        h[124..136].copy_from_slice(sz.as_bytes());
        h[148..156].fill(b' ');
        h[156] = typeflag;
        h[257..263].copy_from_slice(b"ustar\0");
        let csum: u32 = h.iter().map(|&b| u32::from(b)).sum();
        let cs = format!("{csum:06o}\0 ");
        h[148..156].copy_from_slice(cs.as_bytes());
        h
    }
    let pax_g_body = b"11 k=val12\n";
    let mut tar_g = Vec::new();
    tar_g.extend_from_slice(&make_tar_hdr(b"pax_global", pax_g_body.len(), b'g'));
    let mut blk = [0u8; 512];
    blk[..pax_g_body.len()].copy_from_slice(pax_g_body);
    tar_g.extend_from_slice(&blk);
    tar_g.extend_from_slice(&[0u8; 1024]);
    assert!(VfsMount::open_slice(VfsSlice::from_bytes(tar_g), default_ctx()).is_ok());

    for bad_pax in [b"10 noequals\n".as_slice(), b"14 size=notnum\n".as_slice()] {
        let mut t = Vec::new();
        t.extend_from_slice(&make_tar_hdr(b"pax", bad_pax.len(), b'x'));
        let mut b = [0u8; 512];
        b[..bad_pax.len()].copy_from_slice(bad_pax);
        t.extend_from_slice(&b);
        t.extend_from_slice(&[0u8; 1024]);
        assert!(VfsMount::open_slice(VfsSlice::from_bytes(t), default_ctx()).is_err());
    }
}

#[test]
fn cov_fd_pool_dir_view_and_container_walk_budget() {
    let base = std::env::temp_dir().join(format!("zed_r2a_vfs_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let sub = base.join("sub");
    let _ = std::fs::create_dir_all(&sub);
    let _ = std::fs::write(sub.join("a.txt"), b"hello");
    let _ = std::fs::write(sub.join("b.txt"), b"world");
    let _ = symlink(&sub, base.join("link_sub"));

    let tracker = std::sync::Arc::new(VfsResourceTracker::new());
    // TrackedFd::open missing file -> rollback_fd_reservation.
    assert!(TrackedFd::open(&base.join("no_such.txt"), &tracker, 4).is_err());
    assert_eq!(tracker.snapshot().open_fds, 0);
    // TrackedFd::open_confined on directory (non-regular file) -> UnsafePath.
    assert!(matches!(
        TrackedFd::open_confined(&base, &sub, &tracker, 4),
        Err(VfsError::UnsafePath { .. })
    ));
    assert_eq!(tracker.snapshot().open_fds, 0);

    // TrackedSpillFd streaming create + read + on_error_with + drop.
    if let Ok(spill_cap) = TempDirCap::from_dir(&base)
        && let Ok(sp) =
            TrackedSpillFd::create_streaming(&spill_cap, &tracker, 4, 4096, |write_chunk| {
                write_chunk(b"abc")
            })
    {
        let sl = VfsSlice::from_spill(sp.clone());
        let mut buf = [0u8; 3];
        assert!(sl.read_exact_at(0, &mut buf).is_ok());
        assert_eq!(&buf, b"abc");
        let err = VfsError::EntryNotFound {
            path: "x".to_owned(),
        };
        sp.on_error_with(&err, |_, _| {});
    }
    assert_eq!(tracker.snapshot().open_fds, 0);

    // Container get_entry invalid path + walk_recursive.
    let cfg = InflationBudgetConfig {
        max_entries_per_container: 10,
        ..InflationBudgetConfig::default()
    };
    let ctx = VfsMountContext::new(VfsCachePolicy::default(), cfg);
    if let Ok(m) = VfsMount::open_path(&base, ctx) {
        assert!(m.get_entry("../escape").is_none());
        assert!(m.walk_recursive(4).is_ok());
    }
    let _ = std::fs::remove_dir_all(&base);
}
