//! Comprehensive fail-closed edge, error-branch, and whitebox coverage tests
//! for all `zed_rt::vfs` modules (`budget`, `cache`, `container`, `deflate`,
//! `dir_view`, `error`, `fd_pool`, `path`, `slice`, `tar_view`, `zip_view`).

#![forbid(unsafe_code)]

use std::fs;
use std::os::unix::fs::symlink;

use zed_rt::vfs::{
    AccessHint, CompressionCodec, InflationBudgetConfig, MaterializationPlan,
    NestedInflationAllowance, TempDirCap, TrackedFd, TrackedSpillFd, VfsCacheKey, VfsCachePolicy,
    VfsContainerDriver, VfsError, VfsMount, VfsMountContext, VfsMountedContainer,
    VfsResourceTracker, VfsSlice, VfsSliceCache, ZipDriver, ZipView, crc32_ieee,
    inflate_deflate_streaming,
};

use super::{TempDirGuard, TestRes, build_synthetic_zip, write_tar_header};

struct BitWriter {
    out: Vec<u8>,
    bit_buf: u64,
    bit_count: u32,
}

impl BitWriter {
    fn new() -> Self {
        Self {
            out: Vec::new(),
            bit_buf: 0,
            bit_count: 0,
        }
    }

    fn write_bits(&mut self, val: u32, n: u32) {
        self.bit_buf |= u64::from(val) << self.bit_count;
        self.bit_count += n;
        while self.bit_count >= 8 {
            self.out.push((self.bit_buf & 0xFF) as u8);
            self.bit_buf >>= 8;
            self.bit_count -= 8;
        }
    }

    fn write_huff_msb(&mut self, code: u32, bits: u32) {
        for i in (0..bits).rev() {
            self.write_bits((code >> i) & 1, 1);
        }
    }

    fn finish(mut self) -> Vec<u8> {
        if self.bit_count > 0 {
            self.out.push((self.bit_buf & 0xFF) as u8);
        }
        self.out
    }
}

#[test]
fn vfs_edges_budget_cache_error_fd_pool_and_slice() -> TestRes {
    // 1. error.rs helpers
    assert!(CompressionCodec::Stored.is_stored());
    assert!(!CompressionCodec::Deflate.is_stored());
    let io_err = VfsError::from_io(std::io::Error::other("synthetic-io"));
    assert!(matches!(io_err, VfsError::Io { .. }));

    // 2. budget.rs + fd_pool.rs error & rollback paths
    let tmp = TempDirGuard::new("edges_budget")?;
    let tracker = VfsResourceTracker::new();
    let missing = tmp.path().join("does_not_exist.bin");
    assert!(matches!(
        TrackedFd::open(&missing, &tracker, 4),
        Err(VfsError::Io { .. })
    ));
    assert_eq!(tracker.snapshot().open_fds, 0);
    assert_eq!(tracker.snapshot().total_fds_opened, 0);

    let empty_file = tmp.path().join("empty.bin");
    fs::write(&empty_file, b"")?;
    assert!(matches!(
        TempDirCap::from_dir(&empty_file),
        Err(VfsError::UnsafePath { .. })
    ));
    let empty_fd = TrackedFd::open(&empty_file, &tracker, 4)?;
    assert!(empty_fd.is_empty());
    let empty_slice = VfsSlice::from_file(empty_fd);
    assert!(empty_slice.spill_path().is_none());
    drop(empty_slice);

    // Externally truncated OS file triggers short read in read_at_loop + OutOfBounds in read_exact_at.
    let shrink_path = tmp.path().join("shrink.bin");
    fs::write(&shrink_path, b"0123456789")?;
    let shrink_fd = TrackedFd::open(&shrink_path, &tracker, 4)?;
    let shrink_slice = VfsSlice::from_file(shrink_fd);
    fs::write(&shrink_path, b"01")?;
    let mut ten = [0u8; 10];
    assert!(matches!(
        shrink_slice.read_exact_at(0, &mut ten),
        Err(VfsError::OutOfBounds { .. })
    ));
    drop(shrink_slice);

    // Spill failure rollback + max_spill_bytes enforcement + empty spill + spill content_id/strong_count.
    let cap = TempDirCap::from_dir(tmp.path())?;
    let spill_fail = TrackedSpillFd::create_streaming(&cap, &tracker, 4, 64, |sink| {
        sink(b"12345678")?;
        Err(VfsError::Io {
            detail: "producer-abort".to_owned(),
        })
    });
    assert!(matches!(spill_fail, Err(VfsError::Io { .. })));
    assert_eq!(tracker.snapshot().open_fds, 0);
    assert_eq!(tracker.snapshot().live_spill_bytes, 0);

    let spill_over =
        TrackedSpillFd::create_streaming(&cap, &tracker, 4, 4, |sink| sink(b"12345678"));
    assert!(matches!(
        spill_over,
        Err(VfsError::BudgetExceeded {
            kind: "max_spill_bytes",
            ..
        })
    ));
    assert_eq!(tracker.snapshot().open_fds, 0);
    assert_eq!(tracker.snapshot().live_spill_bytes, 0);

    let empty_spill = TrackedSpillFd::create_streaming(&cap, &tracker, 4, 64, |_sink| Ok(()))?;
    assert!(empty_spill.is_empty());
    let sp_slice = VfsSlice::from_spill(empty_spill);
    assert_eq!(sp_slice.strong_count(), 1);
    let _sp_id = sp_slice.slice_identity();
    drop(sp_slice);

    // Externally truncated spill file exercises TrackedSpillFd::read_at_loop EOF break.
    let spill_shrink =
        TrackedSpillFd::create_streaming(&cap, &tracker, 4, 64, |sink| sink(b"abcdefgh"))?;
    fs::write(spill_shrink.spill_path(), b"ab")?;
    let spill_shrink_slice = VfsSlice::from_spill(spill_shrink);
    let mut eight = [0u8; 8];
    assert!(matches!(
        spill_shrink_slice.read_exact_at(0, &mut eight),
        Err(VfsError::OutOfBounds { .. })
    ));
    drop(spill_shrink_slice);

    // Spill into deleted dir fails cleanly with rollback_fd_reservation.
    let vanished = tmp.path().join("vanished");
    fs::create_dir_all(&vanished)?;
    let bad_cap = TempDirCap::from_dir(&vanished)?;
    fs::remove_dir_all(&vanished)?;
    assert!(matches!(
        TrackedSpillFd::create_streaming(&bad_cap, &tracker, 4, 64, |sink| sink(b"x")),
        Err(VfsError::Io { .. })
    ));
    assert_eq!(tracker.snapshot().open_fds, 0);

    // Allowance accessors + decide_materialization stored & max_spill_bytes exceeded.
    let allowance = NestedInflationAllowance::new(InflationBudgetConfig::default());
    assert_eq!(allowance.depth(), 0);
    assert_eq!(allowance.total_inflated_bytes(), 0);
    let pol = VfsCachePolicy {
        mem_cache_threshold: 16,
        max_mem_cache_bytes: 32,
        max_spill_bytes: 64,
        temp_dir_cap: Some(cap.clone()),
    };
    assert_eq!(
        pol.decide_materialization("s", true, 999, AccessHint::RandomAccess)?,
        MaterializationPlan::ZeroCopySlice
    );
    assert!(matches!(
        pol.decide_materialization("big", false, 128, AccessHint::RandomAccess),
        Err(VfsError::BudgetExceeded {
            kind: "max_spill_bytes",
            ..
        })
    ));

    // 3. cache.rs: oversized bytes/spill, key overwrite for both bytes & spill, File backing no-op!
    let cache = VfsSliceCache::new(16, 16);
    let parent = VfsSlice::from_bytes(b"parent".to_vec());
    assert_eq!(parent.strong_count(), 1);
    assert!(parent.spill_path().is_none());
    let k1 = VfsCacheKey::new(&parent, "a");
    cache.insert(k1.clone(), VfsSlice::from_bytes(vec![1u8; 32]), &tracker); // > max_mem_bytes
    assert_eq!(cache.stats().mem_entries, 0);
    cache.insert(k1.clone(), VfsSlice::from_bytes(vec![2u8; 8]), &tracker);
    cache.insert(k1, VfsSlice::from_bytes(vec![3u8; 10]), &tracker); // overwrite existing
    assert_eq!(cache.stats().mem_bytes, 10);

    let sp_big = TrackedSpillFd::create_streaming(&cap, &tracker, 8, 64, |s| s(&[9u8; 24]))?;
    let k2 = VfsCacheKey::new(&parent, "sp");
    cache.insert(k2.clone(), VfsSlice::from_spill(sp_big), &tracker); // > max_spill_bytes
    assert_eq!(cache.stats().spill_entries, 0);
    let sp_a = TrackedSpillFd::create_streaming(&cap, &tracker, 8, 64, |s| s(&[4u8; 8]))?;
    let sp_b = TrackedSpillFd::create_streaming(&cap, &tracker, 8, 64, |s| s(&[5u8; 10]))?;
    cache.insert(k2.clone(), VfsSlice::from_spill(sp_a), &tracker);
    cache.insert(k2, VfsSlice::from_spill(sp_b), &tracker); // overwrite existing spill
    assert_eq!(cache.stats().spill_bytes, 10);

    let file_fd = TrackedFd::open(&empty_file, &tracker, 8)?;
    cache.insert(
        VfsCacheKey::new(&parent, "f"),
        VfsSlice::from_file(file_fd),
        &tracker,
    );
    cache.clear();

    // 4. slice.rs bounds & overflow checks
    let sl = VfsSlice::from_bytes(b"hello".to_vec());
    assert!(matches!(
        sl.subslice(u64::MAX, 1),
        Err(VfsError::OutOfBounds { .. })
    ));
    assert!(matches!(
        sl.subslice(2, 10),
        Err(VfsError::OutOfBounds { .. })
    ));
    let mut b4 = [0u8; 4];
    assert!(matches!(
        sl.read_exact_at(u64::MAX, &mut b4),
        Err(VfsError::OutOfBounds { .. })
    ));
    assert!(matches!(
        sl.read_exact_at(3, &mut b4),
        Err(VfsError::OutOfBounds { .. })
    ));
    assert!(matches!(
        sl.read_all(2),
        Err(VfsError::BudgetExceeded {
            kind: "read_all_limit",
            ..
        })
    ));
    Ok(())
}

#[test]
fn vfs_edges_deflate_fixed_and_malformed_bitstreams() -> TestRes {
    let allow = NestedInflationAllowance::new(InflationBudgetConfig::default());
    let run_inflate = |bytes: Vec<u8>| -> Result<Vec<u8>, VfsError> {
        let mut out = Vec::new();
        let mut sink = |c: &[u8]| {
            out.extend_from_slice(c);
            Ok(())
        };
        let _ = inflate_deflate_streaming(&VfsSlice::from_bytes(bytes), &allow, &mut sink)?;
        Ok(out)
    };

    // 1. Valid Fixed Huffman block (`btype == 1`) with literal 'A' + back-ref (len=4, dist=1) -> "AAAAA"!
    // Fixed Huffman: 'A' (65) = 8-bit code (0x30 + 65 = 0x71 = 0b01110001); len 4 (sym 258) = 7-bit 0b0000010;
    // dist 1 (sym 0) = 5-bit 0b00000; EOB (sym 256) = 7-bit 0b0000000.
    let mut bw = BitWriter::new();
    bw.write_bits(1, 1); // bfinal
    bw.write_bits(1, 2); // btype = fixed
    bw.write_huff_msb(0x30 + 65, 8); // 'A'
    bw.write_huff_msb(2, 7); // sym 258 -> len 4
    bw.write_huff_msb(0, 5); // dist sym 0 -> dist 1
    bw.write_huff_msb(0, 7); // EOB 256
    assert_eq!(run_inflate(bw.finish())?, b"AAAAA");

    // 2. Empty valid fixed block (exercises WindowSink::flush empty early return).
    let mut bw_empty = BitWriter::new();
    bw_empty.write_bits(1, 1);
    bw_empty.write_bits(1, 2);
    bw_empty.write_huff_msb(0, 7);
    assert_eq!(run_inflate(bw_empty.finish())?, b"");

    // 3. Fixed block with invalid back-ref distance > produced (`dist=1` at offset 0).
    let mut bw_dist = BitWriter::new();
    bw_dist.write_bits(1, 1);
    bw_dist.write_bits(1, 2);
    bw_dist.write_huff_msb(1, 7); // sym 257 (len 3)
    bw_dist.write_huff_msb(0, 5); // dist 1 > produced 0!
    assert!(matches!(
        run_inflate(bw_dist.finish()),
        Err(VfsError::DecompressFailed { .. })
    ));

    // 4. Fixed block with invalid length symbol 286 (8-bit code 192 + 6 = 198 = 0b11000110).
    let mut bw_badlen = BitWriter::new();
    bw_badlen.write_bits(1, 1);
    bw_badlen.write_bits(1, 2);
    bw_badlen.write_huff_msb(198, 8);
    assert!(matches!(
        run_inflate(bw_badlen.finish()),
        Err(VfsError::DecompressFailed { .. })
    ));

    // 5. Fixed block with invalid distance symbol 30 (5-bit code 30).
    let mut bw_baddist = BitWriter::new();
    bw_baddist.write_bits(1, 1);
    bw_baddist.write_bits(1, 2);
    bw_baddist.write_huff_msb(0x30 + 65, 8);
    bw_baddist.write_huff_msb(1, 7); // len 3
    bw_baddist.write_huff_msb(30, 5); // invalid dist 30
    assert!(matches!(
        run_inflate(bw_baddist.finish()),
        Err(VfsError::DecompressFailed { .. })
    ));

    // 6. Dynamic block: hlit > 286 (`hlit_raw = 30 -> 287`).
    let mut bw_hlit = BitWriter::new();
    bw_hlit.write_bits(1, 1);
    bw_hlit.write_bits(2, 2);
    bw_hlit.write_bits(30, 5);
    bw_hlit.write_bits(0, 5);
    bw_hlit.write_bits(0, 4);
    assert!(matches!(
        run_inflate(bw_hlit.finish()),
        Err(VfsError::DecompressFailed { .. })
    ));

    // 7. Dynamic block: oversubscribed code-length tree (4 symbols all length 1).
    let mut bw_over = BitWriter::new();
    bw_over.write_bits(1, 1);
    bw_over.write_bits(2, 2);
    bw_over.write_bits(0, 5);
    bw_over.write_bits(0, 5);
    bw_over.write_bits(0, 4); // hclen = 4
    for _ in 0..4 {
        bw_over.write_bits(1, 3);
    }
    assert!(matches!(
        run_inflate(bw_over.finish()),
        Err(VfsError::DecompressFailed { .. })
    ));

    // Helper building dynamic block header with cl_table mapping:
    // CL_ORDER[0]=16 (len 2 -> 00), CL_ORDER[1]=17 (len 2 -> 01), CL_ORDER[2]=18 (len 2 -> 10), CL_ORDER[3]=0 (len 3 -> 110), CL_ORDER[4]=8? Wait:
    // Simpler: hclen=4 gives CL_ORDER[0..4] = [16, 17, 18, 0]:
    // lengths: 16->2 (code 00), 17->2 (code 01), 18->2 (code 10), 0->2 (code 11).
    let dyn_prefix = |hlit_off: u32, hdist_off: u32| -> BitWriter {
        let mut b = BitWriter::new();
        b.write_bits(1, 1);
        b.write_bits(2, 2);
        b.write_bits(hlit_off, 5);
        b.write_bits(hdist_off, 5);
        b.write_bits(0, 4); // hclen = 4: syms 16,17,18,0
        b.write_bits(2, 3); // sym 16: len 2 (code 01? canonical order by sym: 0->00, 16->01, 17->10, 18->11!)
        b.write_bits(2, 3); // sym 17: len 2
        b.write_bits(2, 3); // sym 18: len 2
        b.write_bits(2, 3); // sym 0: len 2
        b
    };

    // 8. Repeat code 16 with no previous length (`01` = sym 16 first!).
    let mut b16_first = dyn_prefix(0, 0);
    b16_first.write_huff_msb(0b01, 2);
    assert!(matches!(
        run_inflate(b16_first.finish()),
        Err(VfsError::DecompressFailed { .. })
    ));

    // 9. Repeat 18 overflow (`total = 258`: emit 2x 138 = 276 > 258!).
    let mut b18_over = dyn_prefix(0, 0);
    b18_over.write_huff_msb(0b11, 2);
    b18_over.write_bits(127, 7); // 138 zeros
    b18_over.write_huff_msb(0b11, 2);
    b18_over.write_bits(127, 7); // +138 > 258
    assert!(matches!(
        run_inflate(b18_over.finish()),
        Err(VfsError::DecompressFailed { .. })
    ));

    // 10. Repeat 17 overflow (`256 zeros` then repeat 17 for 10 -> 266 > 258).
    let mut b17_over = dyn_prefix(0, 0);
    b17_over.write_huff_msb(0b11, 2);
    b17_over.write_bits(127, 7); // 138
    b17_over.write_huff_msb(0b11, 2);
    b17_over.write_bits(107, 7); // +118 = 256
    b17_over.write_huff_msb(0b10, 2); // sym 17
    b17_over.write_bits(7, 3); // +10 = 266 > 258
    assert!(matches!(
        run_inflate(b17_over.finish()),
        Err(VfsError::DecompressFailed { .. })
    ));

    // 11. Repeat 16 overflow (`256 zeros` then sym 16 for 6 -> 262 > 258).
    let mut b16_over = dyn_prefix(0, 0);
    b16_over.write_huff_msb(0b11, 2);
    b16_over.write_bits(127, 7);
    b16_over.write_huff_msb(0b11, 2);
    b16_over.write_bits(107, 7);
    b16_over.write_huff_msb(0b01, 2); // sym 16
    b16_over.write_bits(3, 2); // +6 = 262 > 258
    assert!(matches!(
        run_inflate(b16_over.finish()),
        Err(VfsError::DecompressFailed { .. })
    ));

    // 12. Missing EOB symbol 256 (`258` all-zero lengths!).
    let mut b_noeob = dyn_prefix(0, 0);
    b_noeob.write_huff_msb(0b11, 2);
    b_noeob.write_bits(127, 7); // 138
    b_noeob.write_huff_msb(0b11, 2);
    b_noeob.write_bits(109, 7); // +120 = 258 (all 0!)
    assert!(matches!(
        run_inflate(b_noeob.finish()),
        Err(VfsError::DecompressFailed { .. })
    ));

    // 13. Valid dynamic block with empty distance tree (`max_len == 0`) & incomplete single-code lit tree
    //     + invalid Huffman code test (bit `1` when only `0` is assigned!).
    // hclen=11 covers CL_ORDER[0..11] = [16,17,18,0,8,7,9,6,10,5,11], wait: symbol 1 is at CL_ORDER[17]!
    // Even simpler: use hclen=18 (`hclen_raw=14`): assign cl len=2 to sym 18, sym 1, sym 0 (canonical: 0->00, 1->01, 18->10; code 11 unassigned!).
    let build_dyn_single_eob = |emit_bad_bit: bool| -> Vec<u8> {
        let mut b = BitWriter::new();
        b.write_bits(1, 1);
        b.write_bits(2, 2);
        b.write_bits(0, 5); // hlit = 257
        b.write_bits(0, 5); // hdist = 1 (all zeros -> max_len == 0!)
        b.write_bits(14, 4); // hclen = 18
        for idx in 0..18usize {
            let cl_sym = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1][idx];
            let l = if cl_sym == 0 || cl_sym == 1 || cl_sym == 18 {
                2
            } else {
                0
            };
            b.write_bits(l, 3);
        }
        // Emit 256 zeros (138 + 118), then sym 256 length=1 (code 01), then dist sym 0 length=0 (code 00).
        b.write_huff_msb(0b10, 2);
        b.write_bits(127, 7); // 138
        b.write_huff_msb(0b10, 2);
        b.write_bits(107, 7); // 118 -> total 256
        b.write_huff_msb(0b01, 2); // sym 256 -> len 1 (code 0)
        b.write_huff_msb(0b00, 2); // dist 0 -> len 0 (empty dist tree!)
        b.write_bits(u32::from(emit_bad_bit), 1); // 0 = valid EOB, 1 = invalid Huffman code!
        b.finish()
    };
    assert_eq!(run_inflate(build_dyn_single_eob(false))?, b"");
    assert!(matches!(
        run_inflate(build_dyn_single_eob(true)),
        Err(VfsError::DecompressFailed { .. })
    ));
    Ok(())
}

#[test]
fn vfs_edges_dir_tar_zip_and_container_error_paths() -> TestRes {
    let tmp = TempDirGuard::new("edges_containers")?;

    // 1. DirView edges: open file (NotAContainer), max_entries exceeded, symlink cycle, list_entries, missing & NotAFile.
    let reg_file = tmp.path().join("plain.txt");
    fs::write(&reg_file, b"hi")?;
    assert!(matches!(
        zed_rt::vfs::DirView::open(&reg_file, 10),
        Err(VfsError::NotAContainer { .. })
    ));

    let droot = tmp.path().join("droot");
    fs::create_dir_all(droot.join("sub"))?;
    fs::write(droot.join("a.txt"), b"a")?;
    fs::write(droot.join("sub/b.txt"), b"b")?;
    assert!(matches!(
        zed_rt::vfs::DirView::open(&droot, 1),
        Err(VfsError::BudgetExceeded {
            kind: "max_entries_per_container",
            ..
        })
    ));
    let ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
    let dm = VfsMount::open_path(&droot, ctx.clone())?;
    assert_eq!(dm.entries().len(), 3);
    assert!(dm.get_entry("missing.txt").is_none());
    assert!(format!("{dm:?}").contains("VfsMount"));
    assert!(format!("{:?}", dm.context().registry).contains("VfsDriverRegistry"));
    assert_eq!(
        dm.resolve_chain("a.txt", AccessHint::SingleSequential)?
            .read_all(16)?,
        b"a"
    );
    assert!(matches!(
        dm.open_entry("sub", AccessHint::SingleSequential),
        Err(VfsError::NotAFile { .. })
    ));
    assert!(matches!(
        dm.open_entry("missing.txt", AccessHint::SingleSequential),
        Err(VfsError::EntryNotFound { .. })
    ));

    // Symlink cycle inside mounted root fails closed cleanly!
    symlink(&droot, droot.join("sub/cycle"))?;
    assert!(matches!(
        zed_rt::vfs::DirView::open(&droot, 64),
        Err(VfsError::UnsafePath { .. })
    ));

    // 2. TarView & TarDriver edges: format_name, sniff short/zero, truncated, duplicate, max_entries,
    //    ignored symlink typeflag, empty octal, bad binary size, PAX size= + malformed PAX, >1MiB ext header,
    //    open_entry missing & NotAFile.
    let td = zed_rt::vfs::TarDriver;
    assert_eq!(td.format_name(), "tar");
    assert!(!td.sniff(&VfsSlice::from_bytes(vec![0u8; 10])));
    assert!(!td.sniff(&VfsSlice::from_bytes(vec![0u8; 512])));

    // Truncated payload
    let mut trunc_tar = Vec::new();
    trunc_tar.extend_from_slice(&write_tar_header("a.txt", b'0', 200, "", false));
    assert!(matches!(
        zed_rt::vfs::TarView::open(VfsSlice::from_bytes(trunc_tar), 16),
        Err(VfsError::CorruptContainer { format: "tar", .. })
    ));

    // Duplicate path + max_entries + ignored typeflag + empty octal + directory NotAFile + missing EntryNotFound
    let mut dup_tar = Vec::new();
    dup_tar.extend_from_slice(&write_tar_header("dup.txt", b'0', 0, "", false));
    dup_tar.extend_from_slice(&write_tar_header("dup.txt", b'0', 0, "", false));
    dup_tar.extend_from_slice(&[0u8; 1024]);
    assert!(matches!(
        zed_rt::vfs::TarView::open(VfsSlice::from_bytes(dup_tar.clone()), 16),
        Err(VfsError::CorruptContainer { format: "tar", .. })
    ));
    assert!(matches!(
        zed_rt::vfs::TarView::open(VfsSlice::from_bytes(dup_tar), 1),
        Err(VfsError::BudgetExceeded {
            kind: "max_entries_per_container",
            ..
        })
    ));

    // PAX size= + ignored symlink typeflag + empty octal + directory
    let pax_rec = b"10 size=3\n";
    let mut rich_tar = Vec::new();
    rich_tar.extend_from_slice(&write_tar_header("link", b'2', 0, "", false)); // ignored typeflag
    let mut empty_oct_hdr = write_tar_header("dir/", b'5', 0, "", false);
    empty_oct_hdr[124..136].fill(b' '); // empty octal -> Ok(0)
    // Recompute tar checksum after editing size field
    empty_oct_hdr[148..156].fill(b' ');
    let sum: u64 = empty_oct_hdr.iter().map(|&b| u64::from(b)).sum();
    let chk = format!("{sum:06o}\0 ");
    empty_oct_hdr[148..156].copy_from_slice(chk.as_bytes());
    rich_tar.extend_from_slice(&empty_oct_hdr);
    rich_tar.extend_from_slice(&write_tar_header(
        "pax",
        b'x',
        pax_rec.len() as u64,
        "",
        false,
    ));
    rich_tar.extend_from_slice(pax_rec);
    rich_tar.resize(rich_tar.len().div_ceil(512) * 512, 0);
    rich_tar.extend_from_slice(&write_tar_header("sized.bin", b'0', 0, "", false));
    rich_tar.extend_from_slice(b"XYZ");
    rich_tar.resize(rich_tar.len().div_ceil(512) * 512, 0);
    rich_tar.extend_from_slice(&[0u8; 1024]);
    let tm = VfsMount::open_slice(VfsSlice::from_bytes(rich_tar), ctx.clone())?;
    assert_eq!(
        tm.open_entry("sized.bin", AccessHint::SingleSequential)?
            .read_all(16)?,
        b"XYZ"
    );
    assert!(matches!(
        tm.open_entry("dir", AccessHint::SingleSequential),
        Err(VfsError::NotAFile { .. })
    ));
    assert!(matches!(
        tm.open_entry("nope", AccessHint::SingleSequential),
        Err(VfsError::EntryNotFound { .. })
    ));

    // Overflowing binary size (0x80 with non-zero byte at index 1)
    let mut bad_bin_hdr = write_tar_header("b.bin", b'0', 1, "", true);
    bad_bin_hdr[125] = 1;
    bad_bin_hdr[148..156].fill(b' ');
    let s2: u64 = bad_bin_hdr.iter().map(|&b| u64::from(b)).sum();
    bad_bin_hdr[148..156].copy_from_slice(format!("{s2:06o}\0 ").as_bytes());
    assert!(matches!(
        zed_rt::vfs::TarView::open(VfsSlice::from_bytes(bad_bin_hdr.to_vec()), 16),
        Err(VfsError::CorruptContainer { format: "tar", .. })
    ));

    // 3. ZipView, ZipDriver & walk_recursive edges!
    let zd = ZipDriver;
    assert_eq!(zd.format_name(), "zip");
    assert!(!zd.sniff(&VfsSlice::from_bytes(
        b"not-a-zip-at-all-0123456789".to_vec()
    )));
    assert!(matches!(
        ZipView::open(VfsSlice::from_bytes(b"short".to_vec()), 16),
        Err(VfsError::CorruptContainer { format: "zip", .. })
    ));

    // Stored length mismatch, unsupported method, inflated length mismatch, directory entry, EntryNotFound, NotAFile
    let mismatch_stored = build_synthetic_zip("m.bin", 0, b"abc", 99, None, false);
    let mz = VfsMount::open_slice(VfsSlice::from_bytes(mismatch_stored), ctx.clone())?;
    assert!(matches!(
        mz.open_entry("m.bin", AccessHint::SingleSequential),
        Err(VfsError::CorruptContainer { format: "zip", .. })
    ));
    assert!(matches!(
        mz.open_entry("missing.bin", AccessHint::SingleSequential),
        Err(VfsError::EntryNotFound { .. })
    ));

    let unsup = build_synthetic_zip("u.bin", 77, b"abc", 3, None, false);
    let uz = VfsMount::open_slice(VfsSlice::from_bytes(unsup), ctx.clone())?;
    assert!(matches!(
        uz.open_entry("u.bin", AccessHint::SingleSequential),
        Err(VfsError::UnsupportedMethod { format: "zip", .. })
    ));

    // Deflated entry with declared length != inflated length (stored block of 2 bytes "hi", declared 5!)
    let def_hi = vec![0x01, 0x02, 0x00, 0xFD, 0xFF, b'h', b'i'];
    let bad_len_zip = build_synthetic_zip("l.txt", 8, &def_hi, 5, Some(crc32_ieee(b"hi")), false);
    let lz = VfsMount::open_slice(VfsSlice::from_bytes(bad_len_zip), ctx.clone())?;
    assert!(matches!(
        lz.open_entry("l.txt", AccessHint::SingleSequential),
        Err(VfsError::CorruptContainer { format: "zip", .. })
    ));

    // Directory entry in ZIP + NotAFile + bad LFH signature
    let dir_zip = build_synthetic_zip("folder/", 0, b"", 0, Some(0), false);
    let dz = VfsMount::open_slice(VfsSlice::from_bytes(dir_zip), ctx.clone())?;
    assert!(matches!(
        dz.open_entry("folder", AccessHint::SingleSequential),
        Err(VfsError::NotAFile { .. })
    ));
    let mut bad_lfh = build_synthetic_zip("x.txt", 0, b"x", 1, None, false);
    bad_lfh[0] = 0xFF;
    let blz = VfsMount::open_slice(VfsSlice::from_bytes(bad_lfh), ctx.clone())?;
    assert!(matches!(
        blz.open_entry("x.txt", AccessHint::SingleSequential),
        Err(VfsError::CorruptContainer { format: "zip", .. })
    ));

    // EOCD entry_count > max_entries + CD out of bounds + corrupt CDH + ZIP64 bad locator/sig
    let ok_zip = build_synthetic_zip("ok.txt", 0, b"ok", 2, None, false);
    assert!(matches!(
        ZipView::open(VfsSlice::from_bytes(ok_zip.clone()), 0),
        Err(VfsError::BudgetExceeded {
            kind: "max_entries_per_container",
            ..
        })
    ));
    let mut oob_cd = ok_zip.clone();
    let eocd_pos = oob_cd.len() - 22;
    oob_cd[eocd_pos + 16..eocd_pos + 20].copy_from_slice(&9999u32.to_le_bytes());
    assert!(matches!(
        ZipView::open(VfsSlice::from_bytes(oob_cd), 16),
        Err(VfsError::CorruptContainer { format: "zip", .. })
    ));
    let mut bad_cdh = ok_zip;
    let cd_pos = 30 + 6 + 2;
    bad_cdh[cd_pos] = 0x00;
    assert!(matches!(
        ZipView::open(VfsSlice::from_bytes(bad_cdh), 16),
        Err(VfsError::CorruptContainer { format: "zip", .. })
    ));

    // Forged EOCD entry_count=1 with 2 actual CDH records + duplicate entry check!
    let two_cdh = {
        let mut z = build_synthetic_zip("a.txt", 0, b"a", 1, None, false);
        let eocd = z.split_off(z.len() - 22);
        let cd_start = 30 + 5 + 1;
        let cd1 = z[cd_start..].to_vec();
        z.extend_from_slice(&cd1); // duplicate CDH record!
        let new_cd_sz = (z.len() - cd_start) as u32;
        let mut new_eocd = eocd;
        new_eocd[12..16].copy_from_slice(&new_cd_sz.to_le_bytes());
        z.extend_from_slice(&new_eocd);
        z
    };
    assert!(matches!(
        ZipView::open(VfsSlice::from_bytes(two_cdh.clone()), 1),
        Err(VfsError::BudgetExceeded {
            kind: "max_entries_per_container",
            ..
        })
    ));
    assert!(matches!(
        ZipView::open(VfsSlice::from_bytes(two_cdh), 8),
        Err(VfsError::CorruptContainer { format: "zip", .. })
    ));

    // ZIP64 error paths: missing locator (22-byte ZIP64 sentinel EOCD), bad locator sig, bad Z64 EOCD sig.
    let mut z64_short = vec![0u8; 22];
    z64_short[0..4].copy_from_slice(&0x0605_4b50u32.to_le_bytes());
    z64_short[10..12].copy_from_slice(&0xFFFFu16.to_le_bytes());
    assert!(matches!(
        ZipView::open(VfsSlice::from_bytes(z64_short), 16),
        Err(VfsError::CorruptContainer { format: "zip", .. })
    ));
    let mut z64_bad_loc = build_synthetic_zip("z64.txt", 0, b"z", 1, None, true);
    let loc_pos = z64_bad_loc.len() - 42;
    z64_bad_loc[loc_pos] = 0x00;
    assert!(matches!(
        ZipView::open(VfsSlice::from_bytes(z64_bad_loc), 16),
        Err(VfsError::CorruptContainer { format: "zip", .. })
    ));
    let mut z64_bad_eocd = build_synthetic_zip("z64.txt", 0, b"z", 1, None, true);
    let z64_eocd_pos = z64_bad_eocd.len() - 42 - 56;
    z64_bad_eocd[z64_eocd_pos] = 0x00;
    assert!(matches!(
        ZipView::open(VfsSlice::from_bytes(z64_bad_eocd), 16),
        Err(VfsError::CorruptContainer { format: "zip", .. })
    ));

    // walk_recursive: compressed non-archive (.txt skipped), compressed .zip with corrupt CRC propagates Err,
    // compressed .zip with unsupported method skipped cleanly!
    let def_corrupt_zip = build_synthetic_zip("bad.zip", 8, &def_hi, 2, Some(0xDEAD_BEEF), false);
    let wz = VfsMount::open_slice(VfsSlice::from_bytes(def_corrupt_zip), ctx.clone())?;
    assert!(matches!(
        wz.walk_recursive(2),
        Err(VfsError::CorruptChecksum { .. })
    ));
    let def_unsup_jar = build_synthetic_zip("skip.jar", 77, b"abc", 3, None, false);
    let wz2 = VfsMount::open_slice(VfsSlice::from_bytes(def_unsup_jar), ctx.clone())?;
    assert_eq!(wz2.walk_recursive(2)?.len(), 1);
    let def_txt = build_synthetic_zip("note.txt", 8, &def_hi, 2, Some(crc32_ieee(b"hi")), false);
    let wz3 = VfsMount::open_slice(VfsSlice::from_bytes(def_txt), ctx)?;
    assert_eq!(wz3.walk_recursive(2)?.len(), 1);
    Ok(())
}

#[test]
fn vfs_edges_truncation_fuzz_and_deep_error_branches() -> TestRes {
    let tmp = TempDirGuard::new("edges_deep")?;
    let ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());

    // 1. Byte-by-byte truncation safety across stored, fixed (with extra length/dist bits!), and dynamic DEFLATE!
    let allow = NestedInflationAllowance::new(InflationBudgetConfig::default());
    let try_inf = |bytes: &[u8]| -> Result<Vec<u8>, VfsError> {
        let mut out = Vec::new();
        let mut sink = |c: &[u8]| {
            out.extend_from_slice(c);
            Ok(())
        };
        let _ =
            inflate_deflate_streaming(&VfsSlice::from_bytes(bytes.to_vec()), &allow, &mut sink)?;
        Ok(out)
    };
    let stored_valid = vec![0x01, 0x05, 0x00, 0xFA, 0xFF, b'h', b'e', b'l', b'l', b'o'];
    assert_eq!(try_inf(&stored_valid)?, b"hello");
    for cut in 0..stored_valid.len() {
        assert!(try_inf(&stored_valid[..cut]).is_err());
    }

    // Fixed block using extra bits: literals 'A','B','C','D','E','F' then len 11 (sym 265, 1 extra bit) + dist 5 (sym 4, 1 extra bit)!
    let mut bw_fix = BitWriter::new();
    bw_fix.write_bits(1, 1);
    bw_fix.write_bits(1, 2);
    for ch in b"ABCDEF" {
        bw_fix.write_huff_msb(0x30 + u32::from(*ch), 8);
    }
    bw_fix.write_huff_msb(9, 7); // sym 265 (base 11, 1 extra bit)
    bw_fix.write_bits(1, 1); // len = 12
    bw_fix.write_huff_msb(4, 5); // dist sym 4 (base 5, 1 extra bit)
    bw_fix.write_bits(1, 1); // dist = 6
    bw_fix.write_huff_msb(0, 7); // EOB
    let fixed_valid = bw_fix.finish();
    assert_eq!(try_inf(&fixed_valid)?, b"ABCDEFABCDEFABCDEF");
    for cut in 0..fixed_valid.len() {
        assert!(try_inf(&fixed_valid[..cut]).is_err());
    }

    // Real dynamic DEFLATE stream from zlib-style multi-symbol payload via `/usr/bin/python3` zlib raw deflate!
    let dyn_out = std::process::Command::new("/usr/bin/python3")
        .args([
            "-c",
            "import zlib,sys; c=zlib.compressobj(9,zlib.DEFLATED,-15); d=b''.join(f'row-{i:04d}-xyz\\n'.encode() for i in range(60)); sys.stdout.buffer.write(c.compress(d)+c.flush())",
        ])
        .output()?;
    assert!(dyn_out.status.success());
    let dyn_valid = dyn_out.stdout;
    assert!(!try_inf(&dyn_valid)?.is_empty());
    for cut in [0, 1, 2, 3, 4, 5, 6, 8, 12, 20, dyn_valid.len() - 1] {
        if cut < dyn_valid.len() {
            assert!(try_inf(&dyn_valid[..cut]).is_err());
        }
    }

    // 2. container.rs & dir_view.rs error propagation (`?` regions):
    assert!(matches!(
        VfsMount::open_path(&tmp.path().join("no_such_file"), ctx.clone()),
        Err(VfsError::Io { .. })
    ));
    let zero_fd_ctx = VfsMountContext::new(
        VfsCachePolicy::default(),
        InflationBudgetConfig {
            max_open_fds: 0,
            ..InflationBudgetConfig::default()
        },
    );
    let some_file = tmp.path().join("f.zip");
    fs::write(
        &some_file,
        build_synthetic_zip("x", 0, b"x", 1, None, false),
    )?;
    assert!(matches!(
        VfsMount::open_path(&some_file, zero_fd_ctx.clone()),
        Err(VfsError::BudgetExceeded {
            kind: "max_open_fds",
            ..
        })
    ));

    // DirView: late-created file after mount (hits EntryNotFound line 126!) + zero_fd_ctx TrackedFd failure!
    let ddir = tmp.path().join("ddir");
    fs::create_dir_all(&ddir)?;
    fs::write(ddir.join("a.txt"), b"a")?;
    let dm = VfsMount::open_path(&ddir, zero_fd_ctx)?;
    fs::write(ddir.join("late.txt"), b"late")?;
    assert!(matches!(
        dm.open_entry("late.txt", AccessHint::SingleSequential),
        Err(VfsError::EntryNotFound { .. })
    ));
    assert!(matches!(
        dm.open_entry("a.txt", AccessHint::SingleSequential),
        Err(VfsError::BudgetExceeded {
            kind: "max_open_fds",
            ..
        })
    ));
    // Removing indexed file after mount exercises DirView::open_entry confined-path failure!
    fs::remove_file(ddir.join("a.txt"))?;
    assert!(matches!(
        dm.open_entry("a.txt", AccessHint::SingleSequential),
        Err(VfsError::EntryNotFound { .. })
    ));
    assert!(matches!(
        zed_rt::vfs::DirView::open(&tmp.path().join("nonexistent_dir"), 10),
        Err(VfsError::Io { .. })
    ));

    // resolve_chain error in middle segment (`a.zip!/missing.zip!/leaf`)
    let inner_z = build_synthetic_zip("only.txt", 0, b"ok", 2, None, false);
    let outer_z = build_synthetic_zip("a.zip", 0, &inner_z, inner_z.len() as u64, None, false);
    let om = VfsMount::open_slice(VfsSlice::from_bytes(outer_z), ctx.clone())?;
    assert!(matches!(
        om.resolve_chain("a.zip!/missing.zip!/leaf", AccessHint::SingleSequential),
        Err(VfsError::EntryNotFound { .. })
    ));

    // 3. tar_view.rs remaining edges: closed-FD sniff, PAX u64::MAX overflow, invalid octal, malformed PAX,
    //    >1 MiB GNU longname & PAX header caps!
    let f_closed = tmp.path().join("closed_tar.bin");
    fs::write(&f_closed, vec![0u8; 512])?;
    let cfd = TrackedFd::open(&f_closed, &ctx.tracker, 8)?;
    cfd.close_once();
    assert!(!zed_rt::vfs::TarDriver.sniff(&VfsSlice::from_file(cfd)));

    let mut bad_oct = write_tar_header("o.txt", b'0', 0, "", false);
    bad_oct[124..136].copy_from_slice(b"zzzzzzzzzzz\0");
    bad_oct[148..156].fill(b' ');
    let osum: u64 = bad_oct.iter().map(|&b| u64::from(b)).sum();
    bad_oct[148..156].copy_from_slice(format!("{osum:06o}\0 ").as_bytes());
    assert!(matches!(
        zed_rt::vfs::TarView::open(VfsSlice::from_bytes(bad_oct.to_vec()), 16),
        Err(VfsError::CorruptContainer { format: "tar", .. })
    ));

    // PAX size=u64::MAX triggers entry size overflow!
    let pax_ovf = b"29 size=18446744073709551615\n";
    let mut ovf_tar = Vec::new();
    ovf_tar.extend_from_slice(&write_tar_header(
        "p",
        b'x',
        pax_ovf.len() as u64,
        "",
        false,
    ));
    ovf_tar.extend_from_slice(pax_ovf);
    ovf_tar.resize(ovf_tar.len().div_ceil(512) * 512, 0);
    ovf_tar.extend_from_slice(&write_tar_header("ovf.bin", b'0', 0, "", false));
    assert!(matches!(
        zed_rt::vfs::TarView::open(VfsSlice::from_bytes(ovf_tar), 16),
        Err(VfsError::CorruptContainer { format: "tar", .. })
    ));

    // Malformed PAX records MUST fail closed with CorruptContainer!
    for bad_pax in [
        b"badline_no_space\n".as_slice(),
        b"xx a=b\n",
        b"\xFF a=b\n",
        b"1 \n",
        b"7 a=bcd",
        b"6 abcd\n",
        b"11 size=NaN\n",
    ] {
        let mut t = Vec::new();
        t.extend_from_slice(&write_tar_header(
            "p",
            b'x',
            bad_pax.len() as u64,
            "",
            false,
        ));
        t.extend_from_slice(bad_pax);
        t.resize(t.len().div_ceil(512) * 512, 0);
        t.extend_from_slice(&write_tar_header("ok.txt", b'0', 0, "", false));
        t.extend_from_slice(&[0u8; 1024]);
        assert!(matches!(
            zed_rt::vfs::TarView::open(VfsSlice::from_bytes(t), 16),
            Err(VfsError::CorruptContainer { format: "tar", .. })
        ));
    }

    // GNU 'L' and PAX 'x' headers > 1 MiB cap
    let big_sz = 1024 * 1024 + 16;
    for flag in *b"Lx" {
        let mut t = Vec::with_capacity(512 + big_sz as usize);
        t.extend_from_slice(&write_tar_header("big", flag, big_sz, "", false));
        t.resize(512 + big_sz as usize, 0);
        assert!(matches!(
            zed_rt::vfs::TarView::open(VfsSlice::from_bytes(t), 16),
            Err(VfsError::CorruptContainer { format: "tar", .. })
        ));
    }

    // 4. zip_view.rs remaining edges: ZIP64 cd_offset+cd_size overflow, CD entry past EOF,
    //    preceding non-ZIP64 extra tag + truncated extra tag, corrupt DEFLATE during spill!
    let mut z64_ovf = build_synthetic_zip("z.txt", 0, b"z", 1, None, true);
    let z64_eocd_pos = z64_ovf.len() - 42 - 56;
    z64_ovf[z64_eocd_pos + 40..z64_eocd_pos + 48].copy_from_slice(&10u64.to_le_bytes());
    z64_ovf[z64_eocd_pos + 48..z64_eocd_pos + 56].copy_from_slice(&u64::MAX.to_le_bytes());
    assert!(matches!(
        ZipView::open(VfsSlice::from_bytes(z64_ovf), 16),
        Err(VfsError::CorruptContainer { format: "zip", .. })
    ));

    let mut cd_eof = build_synthetic_zip("a.txt", 0, b"a", 1, None, false);
    let cd_start = 30 + 5 + 1;
    cd_eof[cd_start + 28..cd_start + 30].copy_from_slice(&9999u16.to_le_bytes());
    assert!(matches!(
        ZipView::open(VfsSlice::from_bytes(cd_eof), 16),
        Err(VfsError::CorruptContainer { format: "zip", .. })
    ));

    // Preceding extra tag + truncated ZIP64 extra tag inside CDH fails closed!
    let mut ext_zip = build_synthetic_zip("e.txt", 0, b"e", 1, None, false);
    let eocd_tail = ext_zip.split_off(ext_zip.len() - 22);
    let cd_s = 30 + 5 + 1;
    let valid_extra: [u8; 6] = [0x55, 0x54, 0x02, 0x00, 0x00, 0x00];
    let mut ok_ext = ext_zip.clone();
    ok_ext[cd_s + 30..cd_s + 32].copy_from_slice(&(valid_extra.len() as u16).to_le_bytes());
    ok_ext.extend_from_slice(&valid_extra);
    let ok_cd_sz = (ok_ext.len() - cd_s) as u32;
    let mut ok_eocd = eocd_tail.clone();
    ok_eocd[12..16].copy_from_slice(&ok_cd_sz.to_le_bytes());
    ok_ext.extend_from_slice(&ok_eocd);
    let ez = ZipView::open(VfsSlice::from_bytes(ok_ext), 16)?;
    assert_eq!(ez.list_entries().len(), 1);

    let custom_extra: [u8; 10] = [0x55, 0x54, 0x02, 0x00, 0x00, 0x00, 0x01, 0x00, 0xFF, 0x00];
    ext_zip[cd_s + 30..cd_s + 32].copy_from_slice(&(custom_extra.len() as u16).to_le_bytes());
    ext_zip.extend_from_slice(&custom_extra);
    let new_cd_sz = (ext_zip.len() - cd_s) as u32;
    let mut new_eocd = eocd_tail;
    new_eocd[12..16].copy_from_slice(&new_cd_sz.to_le_bytes());
    ext_zip.extend_from_slice(&new_eocd);
    assert!(matches!(
        ZipView::open(VfsSlice::from_bytes(ext_zip), 16),
        Err(VfsError::CorruptContainer { format: "zip", .. })
    ));

    // Corrupt DEFLATE during SpillTempFile -> fails closed & unlinks partial spill!
    let spill_ctx = VfsMountContext::new(
        VfsCachePolicy {
            mem_cache_threshold: 16,
            max_mem_cache_bytes: 64,
            max_spill_bytes: 4096,
            temp_dir_cap: Some(TempDirCap::from_dir(tmp.path())?),
        },
        InflationBudgetConfig::default(),
    );
    let bad_spill_zip = build_synthetic_zip("bad.bin", 8, &[0xFF, 0xFF], 64, Some(0), false);
    let bsm = VfsMount::open_slice(VfsSlice::from_bytes(bad_spill_zip), spill_ctx.clone())?;
    assert!(matches!(
        bsm.open_entry("bad.bin", AccessHint::RandomAccess),
        Err(VfsError::DecompressFailed { .. })
    ));
    assert_eq!(spill_ctx.tracker.snapshot().live_spill_files, 0);
    assert_eq!(spill_ctx.tracker.snapshot().open_fds, 0);
    Ok(())
}
