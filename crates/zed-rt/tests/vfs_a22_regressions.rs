//! Non-vacuous `#1077` regression tests for Perceus VFS, archive codec parity,
//! host confinement, spill-file isolation, archive-bridge mounting, and TSV
//! BOM/cumulative heap budget enforcement.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_rt::codec_archive::{
    ArchiveEntry, ArchiveLimits, RarMethod, ZipMethod, bzip2_encode, gzip_encode, rar5_encode,
    tar_decode_raw, tar_encode, xz_encode, zip_encode,
};
use zed_rt::codec_text::TextCodecError;
use zed_rt::codec_text::csv::CsvHeaderSchema;
use zed_rt::codec_text::tsv::{
    TsvConfig, TsvMode, decode_tsv, decode_tsv_strict_slice, encode_tsv, encode_tsv_with_header,
    tsv_strict_fields,
};
use zed_rt::heap::RtHeap;
use zed_rt::vfs::{
    AccessHint, DirView, InflationBudgetConfig, TarView, TempDirCap, TrackedFd, TrackedSpillFd,
    VfsCachePolicy, VfsEntryKind, VfsError, VfsMount, VfsMountContext, VfsResourceTracker,
    VfsSlice, ZipView, crc32_ieee,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed-a22-reg-{tag}-{}-{}",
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

fn push_lfh(out: &mut Vec<u8>, name: &[u8], method: u16, crc: u32, payload: &[u8], uncomp: u32) {
    out.extend_from_slice(&0x0403_4b50u32.to_le_bytes());
    out.extend_from_slice(&20u16.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&method.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&crc.to_le_bytes());
    out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    out.extend_from_slice(&uncomp.to_le_bytes());
    out.extend_from_slice(&(name.len() as u16).to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(name);
    out.extend_from_slice(payload);
}

#[expect(
    clippy::too_many_arguments,
    reason = "builds synthetic ZIP Central Directory header record for test fixtures"
)]
fn push_cdh(
    cd: &mut Vec<u8>,
    name: &[u8],
    extra: &[u8],
    method: u16,
    crc: u32,
    comp: u32,
    uncomp: u32,
    lfh_off: u32,
) {
    cd.extend_from_slice(&0x0201_4b50u32.to_le_bytes());
    cd.extend_from_slice(&20u16.to_le_bytes());
    cd.extend_from_slice(&20u16.to_le_bytes());
    cd.extend_from_slice(&0u16.to_le_bytes());
    cd.extend_from_slice(&method.to_le_bytes());
    cd.extend_from_slice(&0u32.to_le_bytes());
    cd.extend_from_slice(&crc.to_le_bytes());
    cd.extend_from_slice(&comp.to_le_bytes());
    cd.extend_from_slice(&uncomp.to_le_bytes());
    cd.extend_from_slice(&(name.len() as u16).to_le_bytes());
    cd.extend_from_slice(&(extra.len() as u16).to_le_bytes());
    cd.extend_from_slice(&0u16.to_le_bytes());
    cd.extend_from_slice(&0u16.to_le_bytes());
    cd.extend_from_slice(&0u16.to_le_bytes());
    cd.extend_from_slice(&0u32.to_le_bytes());
    cd.extend_from_slice(&lfh_off.to_le_bytes());
    cd.extend_from_slice(name);
    cd.extend_from_slice(extra);
}

fn push_eocd(out: &mut Vec<u8>, count: u16, cd_size: u32, cd_off: u32) {
    out.extend_from_slice(&0x0605_4b50u32.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&count.to_le_bytes());
    out.extend_from_slice(&count.to_le_bytes());
    out.extend_from_slice(&cd_size.to_le_bytes());
    out.extend_from_slice(&cd_off.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
}

fn make_tar_hdr(name: &str, typeflag: u8, size: u64, prefix: &str) -> [u8; 512] {
    let mut hdr = [0u8; 512];
    let nb = name.as_bytes();
    hdr[..nb.len().min(100)].copy_from_slice(&nb[..nb.len().min(100)]);
    hdr[100..108].copy_from_slice(b"0000644\0");
    hdr[124..136].copy_from_slice(format!("{size:011o}\0").as_bytes());
    hdr[148..156].copy_from_slice(b"        ");
    hdr[156] = typeflag;
    hdr[257..263].copy_from_slice(b"ustar\0");
    hdr[263..265].copy_from_slice(b"00");
    let pb = prefix.as_bytes();
    hdr[345..345 + pb.len().min(155)].copy_from_slice(&pb[..pb.len().min(155)]);
    let sum: u32 = hdr.iter().map(|&b| u32::from(b)).sum();
    hdr[148..156].copy_from_slice(format!("{sum:06o}\0 ").as_bytes());
    hdr
}

fn append_tar_blk(out: &mut Vec<u8>, hdr: &[u8; 512], body: &[u8]) {
    out.extend_from_slice(hdr);
    out.extend_from_slice(body);
    let rem = body.len() % 512;
    if rem != 0 {
        out.resize(out.len() + (512 - rem), 0);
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

#[test]
fn vfs_zip_overlap_walk_cap_stored_crc_stream_and_utf8_zip64_parity() -> TestRes {
    // 1. Overlapping CD records pointing to the same LFH offset must be rejected.
    let inner = zip_encode(
        &[ArchiveEntry::file("x.txt", b"hi".to_vec())],
        ZipMethod::Stored,
    )?;
    let inner_crc = crc32_ieee(&inner);
    let mut outer = Vec::new();
    push_lfh(
        &mut outer,
        b"e0.zip",
        0,
        inner_crc,
        &inner,
        inner.len() as u32,
    );
    let cd_off = outer.len() as u32;
    let mut cd = Vec::new();
    for i in 0..8usize {
        let name = format!("e{i}.zip");
        push_cdh(
            &mut cd,
            name.as_bytes(),
            &[],
            0,
            inner_crc,
            inner.len() as u32,
            inner.len() as u32,
            0,
        );
    }
    outer.extend_from_slice(&cd);
    push_eocd(&mut outer, 8, cd.len() as u32, cd_off);
    assert!(matches!(
        ZipView::open(VfsSlice::from_bytes(outer), 100_000),
        Err(VfsError::CorruptContainer { format: "zip", detail })
            if detail == "overlapping local entry data ranges"
    ));

    // Span extending past cd_offset must also be rejected.
    let mut cd_overlap = Vec::new();
    push_lfh(&mut cd_overlap, b"a.bin", 0, crc32_ieee(b"ab"), b"ab", 2);
    let cd_off2 = cd_overlap.len() as u32;
    let mut cd2 = Vec::new();
    push_cdh(&mut cd2, b"a.bin", &[], 0, crc32_ieee(b"ab"), 999, 999, 0);
    cd_overlap.extend_from_slice(&cd2);
    push_eocd(&mut cd_overlap, 1, cd2.len() as u32, cd_off2);
    assert!(matches!(
        ZipView::open(VfsSlice::from_bytes(cd_overlap), 16),
        Err(VfsError::CorruptContainer { format: "zip", detail })
            if detail == "local entry data overlaps central directory"
    ));
    Ok(())
}

#[test]
fn vfs_nested_walk_global_entry_cap_enforced() -> TestRes {
    let sub = zip_encode(
        &[
            ArchiveEntry::file("1.txt", b"1".to_vec()),
            ArchiveEntry::file("2.txt", b"2".to_vec()),
            ArchiveEntry::file("3.txt", b"3".to_vec()),
        ],
        ZipMethod::Stored,
    )?;
    let root = zip_encode(
        &[
            ArchiveEntry::file("a.zip", sub),
            ArchiveEntry::file("b.txt", b"b".to_vec()),
        ],
        ZipMethod::Stored,
    )?;
    let cap_ctx = VfsMountContext::new(
        VfsCachePolicy::default(),
        InflationBudgetConfig {
            max_entries_per_container: 4,
            ..InflationBudgetConfig::default()
        },
    );
    let mount = VfsMount::open_slice(VfsSlice::from_bytes(root), cap_ctx)?;
    assert!(matches!(
        mount.walk_recursive(2),
        Err(VfsError::BudgetExceeded {
            kind: "max_walk_entries",
            limit: 4,
            attempted: 5,
        })
    ));
    Ok(())
}

#[test]
fn vfs_zip_stored_crc_stream_and_utf8_zip64_parity() -> TestRes {
    // Stored entry CRC corruption is detected on open_entry and stream_entry.
    let mut stored_zip = zip_encode(
        &[ArchiveEntry::file("e", b"hello".to_vec())],
        ZipMethod::Stored,
    )?;
    let payload_off = 30 + 1;
    stored_zip[payload_off] = b'j';
    let ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
    let sm = VfsMount::open_slice(VfsSlice::from_bytes(stored_zip), ctx.clone())?;
    assert!(matches!(
        sm.open_entry("e", AccessHint::SingleSequential),
        Err(VfsError::CorruptChecksum { ref entry, expected, actual })
            if entry == "e" && expected == crc32_ieee(b"hello") && actual == crc32_ieee(b"jello")
    ));

    // 4. stream_entry verifies CRC on both stored and deflated entries and streams exact bytes.
    let plain = b"streamed-payload-0123456789-abcdef".repeat(16);
    let ok_def = zip_encode(
        &[ArchiveEntry::file("d.txt", plain.clone())],
        ZipMethod::Deflate,
    )?;
    let dm = VfsMount::open_slice(VfsSlice::from_bytes(ok_def.clone()), ctx.clone())?;
    let mut got = Vec::new();
    let n_streamed = dm.stream_entry("d.txt", &mut |chunk| {
        got.extend_from_slice(chunk);
        Ok(())
    })?;
    assert_eq!(n_streamed as usize, plain.len());
    assert_eq!(got, plain);

    let mut bad_def = ok_def;
    let cd_pos = bad_def
        .windows(4)
        .position(|w| w == 0x0201_4b50u32.to_le_bytes())
        .ok_or("missing CDH")?;
    bad_def[cd_pos + 16] ^= 1;
    let bad_dm = VfsMount::open_slice(VfsSlice::from_bytes(bad_def), ctx.clone())?;
    assert!(matches!(
        bad_dm.stream_entry("d.txt", &mut |_| Ok(())),
        Err(VfsError::CorruptChecksum { .. })
    ));

    // Stored stream_entry happy path + length mismatch check + default trait impl on TAR.
    let ok_st = zip_encode(
        &[ArchiveEntry::file("s.txt", b"stored!".to_vec())],
        ZipMethod::Stored,
    )?;
    let ok_sm = VfsMount::open_slice(VfsSlice::from_bytes(ok_st), ctx.clone())?;
    let mut st_out = Vec::new();
    assert_eq!(
        ok_sm.stream_entry("s.txt", &mut |c| {
            st_out.extend_from_slice(c);
            Ok(())
        })?,
        7
    );
    assert_eq!(st_out, b"stored!");

    let tar_bytes = tar_encode(&[ArchiveEntry::file("t.txt", b"tar-stream".to_vec())])?;
    let tm = VfsMount::open_slice(VfsSlice::from_bytes(tar_bytes), ctx.clone())?;
    let mut tar_out = Vec::new();
    assert_eq!(
        tm.stream_entry("t.txt", &mut |c| {
            tar_out.extend_from_slice(c);
            Ok(())
        })?,
        10
    );
    assert_eq!(tar_out, b"tar-stream");
    Ok(())
}

#[test]
fn vfs_zip_stream_entry_mismatch_missing_and_ratio_bomb() -> TestRes {
    let ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
    let mut mismatch_zip = Vec::new();
    push_lfh(
        &mut mismatch_zip,
        b"m.bin",
        0,
        crc32_ieee(b"abc"),
        b"abc",
        99,
    );
    let m_cd_off = mismatch_zip.len() as u32;
    let mut m_cd = Vec::new();
    push_cdh(&mut m_cd, b"m.bin", &[], 0, crc32_ieee(b"abc"), 3, 99, 0);
    mismatch_zip.extend_from_slice(&m_cd);
    push_eocd(&mut mismatch_zip, 1, m_cd.len() as u32, m_cd_off);
    let mm = VfsMount::open_slice(VfsSlice::from_bytes(mismatch_zip), ctx)?;
    assert!(matches!(
        mm.stream_entry("m.bin", &mut |_| Ok(())),
        Err(VfsError::CorruptContainer { format: "zip", .. })
    ));
    assert!(matches!(
        mm.stream_entry("missing.bin", &mut |_| Ok(())),
        Err(VfsError::EntryNotFound { .. })
    ));

    let bomb_zip = zip_encode(
        &[ArchiveEntry::file("z.bin", vec![0u8; 64 * 1024])],
        ZipMethod::Deflate,
    )?;
    let tight_ctx = VfsMountContext::new(
        VfsCachePolicy::default(),
        InflationBudgetConfig {
            max_compression_ratio: 10,
            ..InflationBudgetConfig::default()
        },
    );
    let bm = VfsMount::open_slice(VfsSlice::from_bytes(bomb_zip), tight_ctx)?;
    assert!(matches!(
        bm.stream_entry("z.bin", &mut |_| Ok(())),
        Err(VfsError::BudgetExceeded {
            kind: "max_compression_ratio",
            ..
        })
    ));
    Ok(())
}

#[test]
fn vfs_zip_rejects_non_utf8_and_truncated_zip64_extra() -> TestRes {
    // Reject non-UTF-8 entry name and truncated ZIP64 extra field.
    let mut bad_utf8 = Vec::new();
    push_lfh(&mut bad_utf8, &[0xff, b'a'], 0, crc32_ieee(b"x"), b"x", 1);
    let u_cd_off = bad_utf8.len() as u32;
    let mut u_cd = Vec::new();
    push_cdh(&mut u_cd, &[0xff, b'a'], &[], 0, crc32_ieee(b"x"), 1, 1, 0);
    bad_utf8.extend_from_slice(&u_cd);
    push_eocd(&mut bad_utf8, 1, u_cd.len() as u32, u_cd_off);
    assert!(matches!(
        ZipView::open(VfsSlice::from_bytes(bad_utf8), 16),
        Err(VfsError::CorruptContainer { format: "zip", .. })
    ));

    let mut trunc_extra = Vec::new();
    push_lfh(&mut trunc_extra, b"a", 0, crc32_ieee(b"x"), b"x", 1);
    let e_cd_off = trunc_extra.len() as u32;
    let mut bad_ex = vec![0x01, 0x00, 16, 0]; // tag 0x0001 declaring 16 bytes, only 8 present!
    bad_ex.extend_from_slice(&[0u8; 8]);
    let mut e_cd = Vec::new();
    push_cdh(&mut e_cd, b"a", &bad_ex, 0, crc32_ieee(b"x"), 1, 1, 0);
    trunc_extra.extend_from_slice(&e_cd);
    push_eocd(&mut trunc_extra, 1, e_cd.len() as u32, e_cd_off);
    assert!(matches!(
        ZipView::open(VfsSlice::from_bytes(trunc_extra), 16),
        Err(VfsError::CorruptContainer { format: "zip", .. })
    ));
    Ok(())
}

#[test]
fn vfs_host_symlink_alias_confined_fd_and_spill_isolation() -> TestRes {
    let tmp = TempDirGuard::new("host")?;

    // 1. Non-ancestor directory symlink alias succeeds without descending.
    let root = tmp.path().join("root");
    fs::create_dir_all(root.join("real"))?;
    fs::write(root.join("real/f.txt"), b"x")?;
    symlink(root.join("real"), root.join("latest"))?;
    let view = DirView::open(&root, 100)?;
    let paths: Vec<&str> = view
        .list_entries_for_check()
        .iter()
        .map(|e| e.path.as_str())
        .collect();
    assert_eq!(paths, vec!["latest", "real", "real/f.txt"]);
    assert_eq!(
        view.list_entries_for_check()[0].kind,
        VfsEntryKind::Directory
    );

    // 2. TrackedFd::open_confined rejects outside-root file & non-regular directory cleanly.
    let sibling = tmp.path().join("outside.txt");
    fs::write(&sibling, b"secret")?;
    let tracker = VfsResourceTracker::new();
    let root_canon = fs::canonicalize(&root)?;
    assert!(matches!(
        TrackedFd::open_confined(&root_canon, &sibling, &tracker, 8),
        Err(VfsError::UnsafePath { ref reason, .. })
            if reason == "opened file escapes mounted root"
    ));
    assert_eq!(tracker.snapshot().open_fds, 0);

    assert!(matches!(
        TrackedFd::open_confined(&root_canon, &root_canon.join("real"), &tracker, 8),
        Err(VfsError::UnsafePath { ref reason, .. }) if reason == "not a regular file"
    ));
    assert_eq!(tracker.snapshot().open_fds, 0);

    assert!(matches!(
        TrackedFd::open_confined(&root_canon, &root_canon.join("no_such_file"), &tracker, 8),
        Err(VfsError::Io { .. })
    ));
    assert_eq!(tracker.snapshot().open_fds, 0);
    Ok(())
}

#[test]
fn vfs_spill_isolation_and_permissions() -> TestRes {
    let tmp = TempDirGuard::new("spill_iso")?;
    let tracker = VfsResourceTracker::new();
    // Two independent TempDirCaps targeting the same dir never collide and create 0o600 files.
    let spill_dir = tmp.path().join("spill");
    fs::create_dir_all(&spill_dir)?;
    let blob = lcg_16_bytes(300 * 1024, 0x9999);
    let zip_bytes = zip_encode(
        &[ArchiveEntry::file("big.bin", blob.clone())],
        ZipMethod::Deflate,
    )?;

    let make_ctx = || -> Result<VfsMountContext, VfsError> {
        Ok(VfsMountContext::new(
            VfsCachePolicy {
                mem_cache_threshold: 64 * 1024,
                max_mem_cache_bytes: 128 * 1024,
                max_spill_bytes: 2 * 1024 * 1024,
                temp_dir_cap: Some(TempDirCap::from_dir(&spill_dir)?),
            },
            InflationBudgetConfig::default(),
        ))
    };
    let m1 = VfsMount::open_slice(VfsSlice::from_bytes(zip_bytes.clone()), make_ctx()?)?;
    let m2 = VfsMount::open_slice(VfsSlice::from_bytes(zip_bytes), make_ctx()?)?;
    let s1 = m1.open_entry("big.bin", AccessHint::RandomAccess)?;
    let s2 = m2.open_entry("big.bin", AccessHint::RandomAccess)?;
    let p1 = s1.spill_path().ok_or("expected spill path 1")?;
    let p2 = s2.spill_path().ok_or("expected spill path 2")?;
    assert_ne!(p1, p2);
    assert_eq!(fs::metadata(p1)?.permissions().mode() & 0o777, 0o600);
    assert_eq!(fs::metadata(p2)?.permissions().mode() & 0o777, 0o600);
    assert_eq!(s1.read_all(400 * 1024)?, blob);
    assert_eq!(s2.read_all(400 * 1024)?, blob);
    drop((s1, s2, m1, m2));

    // Also exercise AlreadyExists retry loop in create_spill_file explicitly.
    let cap3 = TempDirCap::from_dir(&spill_dir)?;
    let probe = TrackedSpillFd::create_streaming(&cap3, &tracker, 8, 1024, |s| s(b"ok"))?;
    let next_name = probe
        .spill_path()
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or("spill name")?
        .replace("-0.tmp", "-1.tmp");
    let blocker = spill_dir.join(next_name);
    fs::write(&blocker, b"pre-existing")?;
    let retry_ok = TrackedSpillFd::create_streaming(&cap3, &tracker, 8, 1024, |s| s(b"ok2"))?;
    assert_ne!(retry_ok.spill_path(), blocker.as_path());
    drop((probe, retry_ok));
    let _ = fs::remove_file(&blocker);
    assert_eq!(tracker.snapshot().open_fds, 0);
    Ok(())
}

trait DirViewListExt {
    fn list_entries_for_check(&self) -> &[zed_rt::vfs::VfsEntryMeta];
}

impl DirViewListExt for DirView {
    fn list_entries_for_check(&self) -> &[zed_rt::vfs::VfsEntryMeta] {
        use zed_rt::vfs::VfsMountedContainer;
        self.list_entries()
    }
}

#[test]
fn vfs_and_codec_archive_tar_pax_longname_and_trailing_block_parity() -> TestRes {
    let lim = ArchiveLimits::default();
    let ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());

    // 1. Global PAX 'g' header is validated and discarded by both tar_decode_raw and TarView.
    let mut gtar = Vec::new();
    let gp = b"17 path=gp/a.txt\n9 size=2\n";
    append_tar_blk(
        &mut gtar,
        &make_tar_hdr("global", b'g', gp.len() as u64, ""),
        gp,
    );
    append_tar_blk(&mut gtar, &make_tar_hdr("lnk", b'2', 0, ""), b"");
    append_tar_blk(&mut gtar, &make_tar_hdr("u.tx", b'0', 2, "pre"), b"ok");
    gtar.extend_from_slice(&[0u8; 1024]);
    let decoded = tar_decode_raw(&gtar, &lim)?;
    assert_eq!(decoded.len(), 1);
    assert_eq!(decoded[0].path, "pre/u.tx");
    assert_eq!(decoded[0].data, b"ok");
    let tv = VfsMount::open_slice(VfsSlice::from_bytes(gtar), ctx.clone())?;
    assert_eq!(
        tv.open_entry("pre/u.tx", AccessHint::SingleSequential)?
            .read_all(16)?,
        b"ok"
    );
    assert!(tv.get_entry("gp/a.txt").is_none());

    // 2. Stale GNU 'L' longname is consumed even when PAX 'x' path overrides it.
    let mut stale = Vec::new();
    let gnu = b"long/a.txt\0";
    append_tar_blk(
        &mut stale,
        &make_tar_hdr("././@LongLink", b'L', gnu.len() as u64, ""),
        gnu,
    );
    let pax = b"18 path=pax/b.txt\n";
    append_tar_blk(
        &mut stale,
        &make_tar_hdr("pax", b'x', pax.len() as u64, ""),
        pax,
    );
    append_tar_blk(&mut stale, &make_tar_hdr("b0", b'0', 0, ""), b"");
    append_tar_blk(&mut stale, &make_tar_hdr("c.txt", b'0', 0, ""), b"");
    stale.extend_from_slice(&[0u8; 1024]);

    let dec_entries = tar_decode_raw(&stale, &lim)?;
    let dec_names: Vec<&str> = dec_entries.iter().map(|e| e.path.as_str()).collect();
    assert_eq!(dec_names, vec!["pax/b.txt", "c.txt"]);
    let tv_stale = TarView::open(VfsSlice::from_bytes(stale), 100)?;
    let mut vfs_names: Vec<&str> = {
        use zed_rt::vfs::VfsMountedContainer;
        tv_stale
            .list_entries()
            .iter()
            .map(|e| e.path.as_str())
            .collect()
    };
    vfs_names.sort_unstable();
    assert_eq!(vfs_names, vec!["c.txt", "pax/b.txt"]);

    // 3. Trailing non-zero partial block without EOF markers is rejected; all-zero tail is accepted.
    let mut partial = Vec::new();
    append_tar_blk(&mut partial, &make_tar_hdr("a.txt", b'0', 2, ""), b"hi");
    let mut zero_tail = partial.clone();
    zero_tail.extend_from_slice(&[0u8; 64]);
    assert!(TarView::open(VfsSlice::from_bytes(zero_tail), 100).is_ok());
    partial.extend_from_slice(&[0x41u8; 100]);
    assert!(matches!(
        TarView::open(VfsSlice::from_bytes(partial), 100),
        Err(VfsError::CorruptContainer { format: "tar", .. })
    ));
    Ok(())
}

#[test]
fn vfs_archive_bridge_mounts_compressed_tar_rar_and_zip_bzip2() -> TestRes {
    let ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
    let inner_tar = tar_encode(&[ArchiveEntry::file("a.txt", b"hi".to_vec())])?;

    // 1. .tar.gz, .tar.bz2, .tar.xz mount cleanly with exact format names.
    for (want_fmt, wrapped) in [
        ("tar.gz", gzip_encode(&inner_tar)),
        ("tar.bz2", bzip2_encode(&inner_tar)),
        ("tar.xz", xz_encode(&inner_tar)),
    ] {
        let sl = VfsSlice::from_bytes(wrapped);
        assert_eq!(
            ctx.registry.sniff_driver(&sl).map(|d| d.format_name()),
            Some(want_fmt)
        );
        let m = VfsMount::open_slice(sl, ctx.clone())?;
        assert_eq!(m.format_name(), want_fmt);
        assert_eq!(m.entries().len(), 1);
        assert_eq!(
            m.open_entry("a.txt", AccessHint::SingleSequential)?
                .read_all(16)?,
            b"hi"
        );
    }
    assert!(
        ctx.registry
            .sniff_driver(&VfsSlice::from_bytes(b"tiny".to_vec()))
            .is_none()
    );

    // Single-file non-tar .gz fails closed with NotAContainer.
    let raw_gz = gzip_encode(b"not a tar payload");
    assert!(matches!(
        VfsMount::open_slice(VfsSlice::from_bytes(raw_gz), ctx.clone()),
        Err(VfsError::NotAContainer { .. })
    ));

    // 2. RAR5 with file + directory mounts cleanly; EntryNotFound, NotAFile & duplicates handled.
    let rar_bytes = rar5_encode(
        &[
            ArchiveEntry::dir("sub"),
            ArchiveEntry::file("sub/r.txt", b"rr".to_vec()),
        ],
        RarMethod::LzssHuffman,
    )?;
    let rar_sl = VfsSlice::from_bytes(rar_bytes);
    assert_eq!(
        ctx.registry.sniff_driver(&rar_sl).map(|d| d.format_name()),
        Some("rar")
    );
    let rm = VfsMount::open_slice(rar_sl, ctx.clone())?;
    assert_eq!(rm.format_name(), "rar");
    assert_eq!(rm.entries().len(), 2);
    assert_eq!(
        rm.open_entry("sub/r.txt", AccessHint::SingleSequential)?
            .read_all(16)?,
        b"rr"
    );
    assert!(matches!(
        rm.open_entry("sub", AccessHint::SingleSequential),
        Err(VfsError::NotAFile { .. })
    ));
    assert!(matches!(
        rm.open_entry("missing.txt", AccessHint::SingleSequential),
        Err(VfsError::EntryNotFound { .. })
    ));

    let dup_rar = rar5_encode(
        &[
            ArchiveEntry::file("dup.txt", b"1".to_vec()),
            ArchiveEntry::file("dup.txt", b"2".to_vec()),
        ],
        RarMethod::Stored,
    )?;
    assert!(matches!(
        VfsMount::open_slice(VfsSlice::from_bytes(dup_rar), ctx.clone()),
        Err(VfsError::CorruptContainer { format: "rar", .. })
    ));
    Ok(())
}

#[test]
fn vfs_archive_bridge_zip_bzip2_and_security_error_mapping() -> TestRes {
    let ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());

    // ZIP method 12 (bzip2) decompresses via built-in ZipBzip2Decompressor.
    let bz_body = bzip2_encode(b"hello");
    let mut bz_zip = Vec::new();
    push_lfh(&mut bz_zip, b"b.txt", 12, crc32_ieee(b"hello"), &bz_body, 5);
    let bz_cd_off = bz_zip.len() as u32;
    let mut bz_cd = Vec::new();
    push_cdh(
        &mut bz_cd,
        b"b.txt",
        &[],
        12,
        crc32_ieee(b"hello"),
        bz_body.len() as u32,
        5,
        0,
    );
    bz_zip.extend_from_slice(&bz_cd);
    push_eocd(&mut bz_zip, 1, bz_cd.len() as u32, bz_cd_off);
    let bzm = VfsMount::open_slice(VfsSlice::from_bytes(bz_zip), ctx.clone())?;
    assert_eq!(
        bzm.open_entry("b.txt", AccessHint::SingleSequential)?
            .read_all(16)?,
        b"hello"
    );

    // Corrupt ZIP method 12 bzip2 payload fails closed via ZipBzip2Decompressor error mapping.
    let bad_bz = b"BZh9corrupt!";
    let mut bad_bz_zip = Vec::new();
    push_lfh(&mut bad_bz_zip, b"b.txt", 12, 0, bad_bz, 5);
    let bb_cd_off = bad_bz_zip.len() as u32;
    let mut bb_cd = Vec::new();
    push_cdh(&mut bb_cd, b"b.txt", &[], 12, 0, bad_bz.len() as u32, 5, 0);
    bad_bz_zip.extend_from_slice(&bb_cd);
    push_eocd(&mut bad_bz_zip, 1, bb_cd.len() as u32, bb_cd_off);
    let bbzm = VfsMount::open_slice(VfsSlice::from_bytes(bad_bz_zip), ctx.clone())?;
    assert!(matches!(
        bbzm.open_entry("b.txt", AccessHint::SingleSequential),
        Err(VfsError::DecompressFailed { .. })
    ));
    Ok(())
}

#[test]
fn vfs_archive_bridge_gzip_bomb_and_crc_error_mapping() -> TestRes {
    let ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
    let inner_tar = tar_encode(&[ArchiveEntry::file("a.txt", b"hi".to_vec())])?;
    let bomb_gz = gzip_encode(&vec![0u8; 4 * 1024 * 1024]);
    let tight_bytes_ctx = VfsMountContext::new(
        VfsCachePolicy::default(),
        InflationBudgetConfig {
            max_total_inflated_bytes: 1 << 20,
            max_compression_ratio: 100_000,
            ..InflationBudgetConfig::default()
        },
    );
    assert!(matches!(
        VfsMount::open_slice(VfsSlice::from_bytes(bomb_gz.clone()), tight_bytes_ctx),
        Err(VfsError::BudgetExceeded {
            kind: "max_total_inflated_bytes",
            ..
        })
    ));
    let tight_ratio_ctx = VfsMountContext::new(
        VfsCachePolicy::default(),
        InflationBudgetConfig {
            max_compression_ratio: 10,
            ..InflationBudgetConfig::default()
        },
    );
    assert!(matches!(
        VfsMount::open_slice(VfsSlice::from_bytes(bomb_gz), tight_ratio_ctx),
        Err(VfsError::BudgetExceeded {
            kind: "max_compression_ratio",
            ..
        })
    ));
    let mut bad_gz = gzip_encode(&inner_tar);
    let last = bad_gz.len() - 5;
    bad_gz[last] ^= 0xff;
    assert!(matches!(
        VfsMount::open_slice(VfsSlice::from_bytes(bad_gz), ctx),
        Err(VfsError::CorruptChecksum { .. })
    ));
    Ok(())
}

#[test]
fn vfs_archive_bridge_rar_limits_encryption_and_traversal_errors() -> TestRes {
    let ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
    // Entry count limit & corrupt stream error mapping on RAR.
    let one_entry_ctx = VfsMountContext::new(
        VfsCachePolicy::default(),
        InflationBudgetConfig {
            max_entries_per_container: 1,
            ..InflationBudgetConfig::default()
        },
    );
    let two_rar = rar5_encode(
        &[
            ArchiveEntry::file("1.txt", b"a".to_vec()),
            ArchiveEntry::file("2.txt", b"b".to_vec()),
        ],
        RarMethod::Stored,
    )?;
    assert!(matches!(
        VfsMount::open_slice(VfsSlice::from_bytes(two_rar), one_entry_ctx),
        Err(VfsError::BudgetExceeded {
            kind: "max_entries_per_container",
            ..
        })
    ));
    let mut bad_rar = rar5_encode(
        &[ArchiveEntry::file("a.txt", b"hi".to_vec())],
        RarMethod::Stored,
    )?;
    bad_rar.truncate(12);
    assert!(matches!(
        VfsMount::open_slice(VfsSlice::from_bytes(bad_rar), ctx.clone()),
        Err(VfsError::DecompressFailed { .. })
    ));

    // Encrypted RAR5 header (htype = 4) and unsafe RAR5 traversal path map cleanly.
    let mut enc_rar = zed_rt::codec_archive::RAR5_MAGIC.to_vec();
    let enc_inner = [2_u8, 4, 0];
    enc_rar.extend_from_slice(&crc32_ieee(&enc_inner).to_le_bytes());
    enc_rar.extend_from_slice(&enc_inner);
    assert!(matches!(
        VfsMount::open_slice(VfsSlice::from_bytes(enc_rar), ctx.clone()),
        Err(VfsError::UnsupportedMethod {
            format: "rar",
            ref method,
        }) if method == "encrypted"
    ));

    let mut trav_body = vec![2_u8, 0, 0, 0, 0, 0, 0, 4];
    trav_body.extend_from_slice(b"../x");
    let mut trav_sz = vec![trav_body.len() as u8];
    trav_sz.extend_from_slice(&trav_body);
    let mut trav_rar = zed_rt::codec_archive::RAR5_MAGIC.to_vec();
    trav_rar.extend_from_slice(&crc32_ieee(&trav_sz).to_le_bytes());
    trav_rar.extend_from_slice(&trav_sz);
    assert!(matches!(
        VfsMount::open_slice(VfsSlice::from_bytes(trav_rar), ctx),
        Err(VfsError::UnsafePath { .. })
    ));
    Ok(())
}

#[test]
fn tsv_bom_slice_parity_cumulative_budget_and_noncanonical_witnesses() -> TestRes {
    // 1. decode_tsv_strict_slice strips leading UTF-8 BOM and adjusts base_offset by +3.
    let bom_input = "\u{FEFF}id\tname\n1\tada\n";
    let first = decode_tsv_strict_slice(bom_input, 0)
        .next()
        .ok_or("missing row 0")?;
    assert_eq!(first.text, "id\tname");
    assert_eq!(first.base_offset, 3);
    let slice_fields: Vec<&str> = tsv_strict_fields(first).collect();
    assert_eq!(slice_fields, vec!["id", "name"]);

    let mut owned_rows = Vec::new();
    decode_tsv(
        bom_input,
        &TsvConfig::iana_strict(),
        0,
        None,
        &mut owned_rows,
    )?;
    assert_eq!(owned_rows[0].fields, vec!["id", "name"]);

    // 2. Cumulative heap budget rejects large multi-row inputs in all TSV modes.
    let strict_big = "a\tb\n".repeat(200_000);
    let heap = RtHeap::with_memory_limit(1 << 20);
    let mut out = Vec::new();
    assert!(matches!(
        decode_tsv(
            &strict_big,
            &TsvConfig::iana_strict(),
            0,
            Some(&heap),
            &mut out
        ),
        Err(TextCodecError::BudgetExceeded { layer: "tsv", .. })
    ));
    assert!(out.is_empty());

    let quoted_big = "\"a\"\t\"b\"\n".repeat(200_000);
    assert!(matches!(
        decode_tsv(
            &quoted_big,
            &TsvConfig::quoted_rfc4180(),
            0,
            Some(&heap),
            &mut out
        ),
        Err(TextCodecError::BudgetExceeded { layer: "tsv", .. })
    ));
    assert!(out.is_empty());

    // Multi-byte UTF-8 across the 4 KiB QuotedRfc4180 chunk split boundary stays exact.
    let utf8_quoted = "\"é\"\t\"λ\"\n".repeat(700);
    let mut utf8_out = Vec::new();
    let count = decode_tsv(
        &utf8_quoted,
        &TsvConfig::quoted_rfc4180(),
        0,
        None,
        &mut utf8_out,
    )?;
    assert_eq!(count, 700);
    assert_eq!(utf8_out[0].fields, vec!["é", "λ"]);
    Ok(())
}

#[test]
fn tsv_noncanonical_witnesses_and_encoder_errors() -> TestRes {
    for input in ["a\r\n", "a\r", "a", "\u{FEFF}a\n"] {
        let mut rows = Vec::new();
        decode_tsv(
            input,
            &TsvConfig::with_mode(TsvMode::IanaStrict),
            0,
            None,
            &mut rows,
        )?;
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].fields, vec!["a"]);
        let mut enc = String::new();
        encode_tsv(&[&["a"]], &TsvConfig::iana_strict(), &mut enc)?;
        assert_eq!(enc, "a\n");
        assert_ne!(enc, input);
    }

    // 4. TSV encoder error-propagation checks (invalid config & forbidden chars).
    let bad_cfg = TsvConfig {
        max_fields: 0,
        ..TsvConfig::iana_strict()
    };
    let mut enc_buf = String::new();
    assert!(encode_tsv(&[&["a"]], &bad_cfg, &mut enc_buf).is_err());
    assert!(encode_tsv(&[&["a\tb"]], &TsvConfig::iana_strict(), &mut enc_buf).is_err());
    let ok_schema = CsvHeaderSchema {
        expected_names: &["h1"],
    };
    let bad_schema = CsvHeaderSchema {
        expected_names: &["h\t1"],
    };
    assert!(encode_tsv_with_header(&ok_schema, &[&["v"]], &bad_cfg, &mut enc_buf).is_err());
    assert!(
        encode_tsv_with_header(
            &bad_schema,
            &[&["v"]],
            &TsvConfig::iana_strict(),
            &mut enc_buf
        )
        .is_err()
    );
    assert!(
        encode_tsv_with_header(
            &ok_schema,
            &[&["v\t2"]],
            &TsvConfig::iana_strict(),
            &mut enc_buf
        )
        .is_err()
    );
    Ok(())
}
