//! Round-2 VFS & LRU differential parity and crafted overflow regressions:
//! - True `O(log K)` LRU touch/duplicate-key/`> 4,096` parity vs `VfsSliceCache`
//! - VFS TAR PAX `'x'`/`'g'`, GNU `'L'`, base-256 size, `>= 512` B checksum sniff
//! - VFS ZIP `is_dir -> NotAFile`, benign `"./"` skip, LFH encryption check,
//!   and `vfs_slice_subslice` signed-64-bit overflow refusal.

#![forbid(unsafe_code)]

use crate::harness::{CompiledJit, TestRes, bytes_to_pvec, call_err_bytes_tuple, pvec_to_ints};
use zed_rt::OwnedWord;
use zed_rt::codec_archive::{ArchiveEntry, crc32_ieee, tar_encode};
use zed_rt::vfs::{
    AccessHint, InflationBudgetConfig, VfsCacheKey, VfsCachePolicy, VfsMount, VfsMountContext,
    VfsResourceTracker, VfsSlice, VfsSliceCache,
};

fn build_tar_block_with_csum(mut hdr: [u8; 512]) -> [u8; 512] {
    hdr[148..156].fill(b' ');
    let sum: u32 = hdr.iter().map(|&b| u32::from(b)).sum();
    hdr[148..156].copy_from_slice(format!("{sum:06o}\0 ").as_bytes());
    hdr
}

fn build_gnu_and_base256_tar(long_name: &str, payload: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut l_hdr = [0u8; 512];
    l_hdr[..13].copy_from_slice(b"././@LongLink");
    l_hdr[124..136].copy_from_slice(format!("{:011o}\0", long_name.len() + 1).as_bytes());
    l_hdr[156] = b'L';
    l_hdr[257..262].copy_from_slice(b"ustar");
    out.extend_from_slice(&build_tar_block_with_csum(l_hdr));
    out.extend_from_slice(long_name.as_bytes());
    out.push(0);
    while !out.len().is_multiple_of(512) {
        out.push(0);
    }
    let mut f_hdr = [0u8; 512];
    f_hdr[..10].copy_from_slice(b"short.name");
    f_hdr[124] = 0x80;
    f_hdr[128..136].copy_from_slice(&(payload.len() as u64).to_be_bytes());
    f_hdr[156] = b'0';
    f_hdr[257..262].copy_from_slice(b"ustar");
    out.extend_from_slice(&build_tar_block_with_csum(f_hdr));
    out.extend_from_slice(payload);
    while !out.len().is_multiple_of(512) {
        out.push(0);
    }
    out.resize(out.len() + 1024, 0);
    out
}

fn build_zip_dot_dir_lfh(lfh_encrypted: bool) -> Vec<u8> {
    let (mut out, mut cd) = (Vec::new(), Vec::new());
    let entries: &[(&[u8], &[u8], bool)] = &[
        (b"./", b"", false),
        (b"docs/", b"", false),
        (b"docs/ok.txt", b"zip-vfs-ok", lfh_encrypted),
    ];
    for &(name, body, enc_lfh) in entries {
        let loff = out.len() as u32;
        let crc = crc32_ieee(body);
        let blen = body.len() as u32;
        let nlen = name.len() as u16;
        let flg = if enc_lfh { 0x0001_u16 } else { 0_u16 };
        out.extend_from_slice(&0x0403_4b50_u32.to_le_bytes());
        out.extend_from_slice(&20_u16.to_le_bytes());
        out.extend_from_slice(&flg.to_le_bytes());
        out.extend_from_slice(&[0; 6]);
        out.extend_from_slice(&crc.to_le_bytes());
        out.extend_from_slice(&blen.to_le_bytes());
        out.extend_from_slice(&blen.to_le_bytes());
        out.extend_from_slice(&nlen.to_le_bytes());
        out.extend_from_slice(&0_u16.to_le_bytes());
        out.extend_from_slice(name);
        out.extend_from_slice(body);

        cd.extend_from_slice(&0x0201_4b50_u32.to_le_bytes());
        cd.extend_from_slice(&20_u16.to_le_bytes());
        cd.extend_from_slice(&20_u16.to_le_bytes());
        cd.extend_from_slice(&[0; 8]);
        cd.extend_from_slice(&crc.to_le_bytes());
        cd.extend_from_slice(&blen.to_le_bytes());
        cd.extend_from_slice(&blen.to_le_bytes());
        cd.extend_from_slice(&nlen.to_le_bytes());
        cd.extend_from_slice(&[0; 12]);
        cd.extend_from_slice(&loff.to_le_bytes());
        cd.extend_from_slice(name);
    }
    let (cd_off, cd_sz) = (out.len() as u32, cd.len() as u32);
    out.extend_from_slice(&cd);
    out.extend_from_slice(&0x0605_4b50_u32.to_le_bytes());
    out.extend_from_slice(&0_u32.to_le_bytes());
    out.extend_from_slice(&(entries.len() as u16).to_le_bytes());
    out.extend_from_slice(&(entries.len() as u16).to_le_bytes());
    out.extend_from_slice(&cd_sz.to_le_bytes());
    out.extend_from_slice(&cd_off.to_le_bytes());
    out.extend_from_slice(&0_u16.to_le_bytes());
    out
}

pub fn verify_vfs_tar_pax_gnu_and_zip_hardening_parity(
    jit: &CompiledJit,
    ctx: &mut zed_rt::RtContext,
) -> TestRes {
    verify_vfs_tar_pax_gnu_parity(jit, ctx)?;
    verify_vfs_zip_dir_dot_lfh_parity(jit, ctx)
}

fn verify_vfs_tar_pax_gnu_parity(jit: &CompiledJit, ctx: &mut zed_rt::RtContext) -> TestRes {
    let pax_path = format!("{}/pax_leaf.txt", "nested_seg".repeat(12));
    let pax_tar = tar_encode(&[
        ArchiveEntry::dir("docs"),
        ArchiveEntry::file(pax_path.clone(), b"pax-vfs-body".to_vec()),
    ])?;
    let r_ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
    let r_mount = VfsMount::open_slice(VfsSlice::from_bytes(pax_tar.clone()), r_ctx)?;
    assert_eq!(
        r_mount
            .resolve_chain(&pax_path, AccessHint::RandomAccess)?
            .read_all(4096)?,
        b"pax-vfs-body"
    );
    assert!(
        r_mount
            .resolve_chain("docs", AccessHint::RandomAccess)
            .is_err()
    );

    let w_pt = bytes_to_pvec(ctx, &pax_tar)?;
    let w_pp = bytes_to_pvec(ctx, pax_path.as_bytes())?;
    let w_dir = bytes_to_pvec(ctx, b"docs")?;
    let (e_pt, b_pt) = call_err_bytes_tuple(jit, "test_vfs_tar_open", ctx, &[&w_pt, &w_pp])?;
    let (e_pd, _) = call_err_bytes_tuple(jit, "test_vfs_tar_open", ctx, &[&w_pt, &w_dir])?;
    assert_eq!((e_pt, b_pt), (0, b"pax-vfs-body".to_vec()));
    assert_eq!(e_pd, 11, "VFS TAR directory open must fail with NotAFile");

    let gnu_path = format!("{}/gnu_leaf.txt", "gnu_dir".repeat(16));
    let gnu_tar = build_gnu_and_base256_tar(&gnu_path, b"gnu-b256-ok");
    let g_ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
    let g_mount = VfsMount::open_slice(VfsSlice::from_bytes(gnu_tar.clone()), g_ctx)?;
    assert_eq!(
        g_mount
            .resolve_chain(&gnu_path, AccessHint::RandomAccess)?
            .read_all(4096)?,
        b"gnu-b256-ok"
    );
    let w_gt = bytes_to_pvec(ctx, &gnu_tar)?;
    let w_gp = bytes_to_pvec(ctx, gnu_path.as_bytes())?;
    let (e_gt, b_gt) = call_err_bytes_tuple(jit, "test_vfs_tar_open", ctx, &[&w_gt, &w_gp])?;
    assert_eq!((e_gt, b_gt), (0, b"gnu-b256-ok".to_vec()));

    let mut bad_csum_tar = vec![0u8; 512];
    bad_csum_tar[257..262].copy_from_slice(b"ustar");
    let w_bc = bytes_to_pvec(ctx, &bad_csum_tar)?;
    assert_eq!(jit.call_int("test_vfs_detect_fmt", ctx, &[&w_bc])?, 0);
    for w in [w_pt, w_pp, w_dir, w_gt, w_gp, w_bc] {
        ctx.heap.release(w)?;
    }
    Ok(())
}

fn verify_vfs_zip_dir_dot_lfh_parity(jit: &CompiledJit, ctx: &mut zed_rt::RtContext) -> TestRes {
    let z_ok = build_zip_dot_dir_lfh(false);
    let z_ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
    let z_mount = VfsMount::open_slice(VfsSlice::from_bytes(z_ok.clone()), z_ctx)?;
    assert_eq!(
        z_mount
            .resolve_chain("docs/ok.txt", AccessHint::RandomAccess)?
            .read_all(4096)?,
        b"zip-vfs-ok"
    );
    assert!(
        z_mount
            .resolve_chain("docs", AccessHint::RandomAccess)
            .is_err()
    );

    let w_zo = bytes_to_pvec(ctx, &z_ok)?;
    let w_f = bytes_to_pvec(ctx, b"docs/ok.txt")?;
    let w_d = bytes_to_pvec(ctx, b"docs")?;
    let (e_zf, b_zf) = call_err_bytes_tuple(jit, "test_vfs_zip_open", ctx, &[&w_zo, &w_f])?;
    let (e_zd, _) = call_err_bytes_tuple(jit, "test_vfs_zip_open", ctx, &[&w_zo, &w_d])?;
    assert_eq!((e_zf, b_zf), (0, b"zip-vfs-ok".to_vec()));
    assert_eq!(e_zd, 11, "VFS ZIP directory open must fail with NotAFile");

    let z_enc = build_zip_dot_dir_lfh(true);
    let w_ze = bytes_to_pvec(ctx, &z_enc)?;
    let (e_ze, _) = call_err_bytes_tuple(jit, "test_vfs_zip_open", ctx, &[&w_ze, &w_f])?;
    assert_eq!(e_ze, 10, "VFS ZIP LFH encryption must fail closed");
    for w in [w_zo, w_f, w_d, w_ze] {
        ctx.heap.release(w)?;
    }
    Ok(())
}

pub fn verify_lru_touch_dup_and_large_parity(
    jit: &CompiledJit,
    ctx: &mut zed_rt::RtContext,
) -> TestRes {
    let tr = VfsResourceTracker::new();
    let cache = VfsSliceCache::new(100, 0);
    let p = VfsSlice::from_bytes(b"p".to_vec());
    cache.insert(
        VfsCacheKey::new(&p, "k1"),
        VfsSlice::from_bytes(vec![1; 50]),
        &tr,
    );
    cache.insert(
        VfsCacheKey::new(&p, "k2"),
        VfsSlice::from_bytes(vec![2; 50]),
        &tr,
    );
    assert!(cache.get(&VfsCacheKey::new(&p, "k1"), &tr).is_some());
    cache.insert(
        VfsCacheKey::new(&p, "k3"),
        VfsSlice::from_bytes(vec![3; 50]),
        &tr,
    );
    assert!(cache.get(&VfsCacheKey::new(&p, "k2"), &tr).is_none());
    assert!(cache.get(&VfsCacheKey::new(&p, "k1"), &tr).is_some());
    assert_eq!(
        (tr.snapshot().cache_hits, tr.snapshot().cache_misses),
        (2, 1)
    );

    let tw = jit
        .jit
        .call_by_name_owned(jit.sym("test_vfs_lru_touch_evict")?, ctx, &[])?;
    assert_eq!(pvec_to_ints(ctx, &tw)?, vec![1, 1, 100, 2, 1, 0, 1]);
    ctx.heap.release(tw)?;

    let cache2 = VfsSliceCache::new(100, 0);
    for (k, sz) in [("k1", 40), ("k2", 40), ("k1", 60)] {
        cache2.insert(
            VfsCacheKey::new(&p, k),
            VfsSlice::from_bytes(vec![1; sz]),
            &tr,
        );
    }
    assert_eq!(
        (cache2.stats().mem_entries, cache2.stats().mem_bytes),
        (2, 100)
    );
    cache2.insert(
        VfsCacheKey::new(&p, "k1"),
        VfsSlice::from_bytes(vec![1; 70]),
        &tr,
    );
    assert_eq!(
        (cache2.stats().mem_entries, cache2.stats().mem_bytes),
        (1, 70)
    );
    let dw = jit
        .jit
        .call_by_name_owned(jit.sym("test_vfs_lru_dup_key")?, ctx, &[])?;
    assert_eq!(pvec_to_ints(ctx, &dw)?, vec![0, 2, 100, 1, 1, 70]);
    ctx.heap.release(dw)?;

    let lw = jit
        .jit
        .call_by_name_owned(jit.sym("test_vfs_lru_over_4096")?, ctx, &[])?;
    assert_eq!(pvec_to_ints(ctx, &lw)?, vec![5000, 320_000, 1, 3, 0, 1, 1]);
    ctx.heap.release(lw)?;
    Ok(())
}

pub fn verify_vfs_overflow_guards(jit: &CompiledJit, ctx: &mut zed_rt::RtContext) -> TestRes {
    let wb = bytes_to_pvec(ctx, b"abcdef")?;
    let err = jit.call_int(
        "test_vfs_subslice_ovf",
        ctx,
        &[&wb, &OwnedWord::int(i64::MAX - 4), &OwnedWord::int(16)],
    )?;
    ctx.heap.release(wb)?;
    assert_eq!(err, 3, "vfs_slice_subslice overflow must return OOB");
    Ok(())
}
