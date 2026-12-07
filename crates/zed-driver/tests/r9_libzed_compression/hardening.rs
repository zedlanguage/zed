#![forbid(unsafe_code)]
//! Fail-closed hardening regressions covering ZIP64/LFH/CD bounds, TAR
//! truncation/base-256/PAX/GNU-L interactions, XZ/LZMA2 DoS & header checks,
//! bzip2 Huffman/RLE1 checks, DEFLATE limits, and RAR4/RAR5/LZSS edge cases.

use std::error::Error;

use super::fixtures::{build_rar4_archive, build_rar5_block, crc32_ieee_host, push_vint};
use super::{JitHost, alloc_byte_array, call_b2b, call_find, call_pack2};
use zed_rt::{OwnedWord, RtContext, Word};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_arch_err(
    host: &JitHost,
    rt: &mut RtContext,
    raw: &[u8],
    want: i64,
    tag: &str,
) -> TestRes {
    let w = alloc_byte_array(rt, raw)?;
    let code = host.call_int("jit_arch_err", &[&w], rt)?;
    rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    assert_eq!(code, want, "{tag}: expected {want}, got {code}");
    Ok(())
}

fn build_tar_block(name: &[u8], size: usize, typeflag: u8, base256_neg: bool) -> [u8; 512] {
    let mut b = [0u8; 512];
    let n = name.len().min(100);
    b[..n].copy_from_slice(&name[..n]);
    b[100..107].copy_from_slice(b"0000644");
    b[108..115].copy_from_slice(b"0000000");
    b[116..123].copy_from_slice(b"0000000");
    if base256_neg {
        b[124] = 0xFF;
        b[135] = 0xFF;
    } else {
        b[124..135].copy_from_slice(format!("{size:011o}").as_bytes());
    }
    b[136..147].copy_from_slice(b"00000000000");
    b[148..156].fill(b' ');
    b[156] = typeflag;
    b[257..263].copy_from_slice(b"ustar\0");
    b[263..265].copy_from_slice(b"00");
    let sum: u32 = b.iter().map(|&x| u32::from(x)).sum();
    b[148..156].copy_from_slice(format!("{sum:06o}\0 ").as_bytes());
    b
}

fn build_xz_single_block(
    comp_vli: Option<u64>,
    uncomp_vli: Option<u64>,
    bad_pad: bool,
    lzma2_payload: &[u8],
) -> Vec<u8> {
    let mut out = vec![0xFD, b'7', b'z', b'X', b'Z', 0x00, 0x00, 0x00];
    out.extend_from_slice(&crc32_ieee_host(&out[6..8]).to_le_bytes());
    let mut bh = vec![0u8, 0u8];
    if let Some(cv) = comp_vli {
        bh[1] |= 0x40;
        push_vint(&mut bh, cv);
    }
    if let Some(uv) = uncomp_vli {
        bh[1] |= 0x80;
        push_vint(&mut bh, uv);
    }
    bh.extend_from_slice(&[0x21, 0x01, 0x00]);
    while (bh.len() + 4) % 4 != 0 {
        bh.push(0);
    }
    if bad_pad && let Some(last) = bh.last_mut() {
        *last = 0x77;
    }
    bh[0] = u8::try_from((bh.len() + 4) / 4 - 1).unwrap_or(0);
    let bh_crc = crc32_ieee_host(&bh);
    bh.extend_from_slice(&bh_crc.to_le_bytes());
    let mut blk = bh;
    blk.extend_from_slice(lzma2_payload);
    while blk.len() % 4 != 0 {
        blk.push(0);
    }
    let unpadded = blk.len() as u64;
    out.extend_from_slice(&blk);
    let mut idx = vec![0x00, 0x01];
    push_vint(&mut idx, unpadded);
    push_vint(&mut idx, 0);
    while idx.len() % 4 != 0 {
        idx.push(0);
    }
    let idx_crc = crc32_ieee_host(&idx);
    idx.extend_from_slice(&idx_crc.to_le_bytes());
    let bwd = u32::try_from(idx.len() / 4 - 1).unwrap_or(0);
    out.extend_from_slice(&idx);
    let mut fbody = bwd.to_le_bytes().to_vec();
    fbody.extend_from_slice(&[0x00, 0x00]);
    out.extend_from_slice(&crc32_ieee_host(&fbody).to_le_bytes());
    out.extend_from_slice(&fbody);
    out.extend_from_slice(b"YZ");
    out
}

fn build_bz2_bad_block(oversub_huff: bool) -> Vec<u8> {
    let mut bits: Vec<u8> = Vec::new();
    let push_bits = |dst: &mut Vec<u8>, v: u64, n: usize| {
        for i in (0..n).rev() {
            dst.push(((v >> i) & 1) as u8);
        }
    };
    for &b in b"BZh9" {
        push_bits(&mut bits, u64::from(b), 8);
    }
    push_bits(&mut bits, 0x3141_5926_5359, 48);
    push_bits(&mut bits, 0, 32);
    push_bits(&mut bits, 0, 25);
    push_bits(&mut bits, 0x8000, 16);
    push_bits(&mut bits, 0x8000, 16);
    push_bits(&mut bits, 2, 3);
    push_bits(&mut bits, 1, 15);
    push_bits(&mut bits, 0, 1);
    for _ in 0..2 {
        if oversub_huff {
            push_bits(&mut bits, 1, 5);
            push_bits(&mut bits, 0, 3);
        } else {
            push_bits(&mut bits, 1, 5);
            push_bits(&mut bits, 0, 1);
            push_bits(&mut bits, 0b100, 3);
            push_bits(&mut bits, 0, 1);
        }
    }
    if !oversub_huff {
        push_bits(&mut bits, 0b10011, 5);
    }
    while bits.len() % 8 != 0 {
        bits.push(0);
    }
    bits.chunks(8)
        .map(|c| c.iter().fold(0u8, |acc, &b| (acc << 1) | b))
        .collect()
}

fn build_rar4_nonfile_block(hflags: u16, hsize: u16, add_sz: Option<u32>) -> Vec<u8> {
    let mut out = vec![0x52, 0x61, 0x72, 0x21, 0x1A, 0x07, 0x00];
    let main_body = [0x73u8, 0x00, 0x00, 0x0D, 0x00, 0, 0, 0, 0, 0, 0];
    let mcrc = (crc32_ieee_host(&main_body) & 0xFFFF) as u16;
    out.extend_from_slice(&mcrc.to_le_bytes());
    out.extend_from_slice(&main_body);
    let mut body = vec![0x7Au8];
    body.extend_from_slice(&hflags.to_le_bytes());
    body.extend_from_slice(&hsize.to_le_bytes());
    if let Some(asz) = add_sz {
        body.extend_from_slice(&asz.to_le_bytes());
    }
    while body.len() + 2 < usize::from(hsize) {
        body.push(0);
    }
    let crc = (crc32_ieee_host(&body) & 0xFFFF) as u16;
    out.extend_from_slice(&crc.to_le_bytes());
    out.extend_from_slice(&body);
    out
}

fn build_rar5_hardening_case(kind: u8) -> Vec<u8> {
    let mut out = vec![0x52, 0x61, 0x72, 0x21, 0x1A, 0x07, 0x01, 0x00];
    out.extend_from_slice(&build_rar5_block(1, 0, &[0]));
    if kind == 0 {
        let mut rest = Vec::new();
        push_vint(&mut rest, 9999);
        out.extend_from_slice(&build_rar5_block(3, 2, &rest));
    } else if kind == 1 {
        let frest = [3, 0, 0, 0, 0, 1, 1, b'a', 0x80, 0x80, 0x80];
        out.extend_from_slice(&build_rar5_block(2, 1, &frest));
    } else {
        let bsz: u16 = if kind == 2 { 131 } else { 500 };
        let bflags: u8 = 0xC8;
        let sz = bsz.to_le_bytes();
        let mut payload = vec![bflags, 0x5Au8 ^ bflags ^ sz[0] ^ sz[1], sz[0], sz[1]];
        let mut tbl = vec![0u8; 129];
        tbl[0] = 0x11;
        tbl[1] = 0x10;
        payload.extend_from_slice(&tbl);
        payload.extend_from_slice(&[0, 0]);
        let mut frest = Vec::new();
        for v in [payload.len() as u64, 0, 1, 0, 128, 1, 1] {
            push_vint(&mut frest, v);
        }
        frest.push(b'z');
        out.extend_from_slice(&build_rar5_block(2, 2, &frest));
        out.extend_from_slice(&payload);
    }
    out
}

fn verify_zip_hardening(host: &JitHost, rt: &mut RtContext) -> TestRes {
    let z_base = call_pack2(
        host,
        rt,
        "jit_zip_pack_one_def",
        b"a.txt",
        b"hello-zip-world",
    )?;
    let mut z_lfh_enc = z_base.clone();
    z_lfh_enc[6] |= 0x40;
    assert_arch_err(host, rt, &z_lfh_enc, -5, "zip LFH strong enc 0x40")?;

    let cd_pos = z_base
        .windows(4)
        .position(|w| w == b"PK\x01\x02")
        .ok_or("cd")?;
    let mut z_unres = z_base.clone();
    z_unres[cd_pos + 24..cd_pos + 28].copy_from_slice(&0xFFFF_FFFFu32.to_le_bytes());
    assert_arch_err(host, rt, &z_unres, -11, "zip unresolved z64 sentinel")?;

    let eocd_pos = z_base
        .windows(4)
        .position(|w| w == b"PK\x05\x06")
        .ok_or("eocd")?;
    let mut z_z64_neg = z_base[..eocd_pos].to_vec();
    z_z64_neg[cd_pos + 24..cd_pos + 28].copy_from_slice(&0xFFFF_FFFFu32.to_le_bytes());
    z_z64_neg[cd_pos + 30..cd_pos + 32].copy_from_slice(&12u16.to_le_bytes());
    z_z64_neg.extend_from_slice(&[0x01, 0x00, 0x08, 0x00]);
    z_z64_neg.extend_from_slice(&0x8000_0000_0000_0000u64.to_le_bytes());
    let mut eocd_neg = z_base[eocd_pos..].to_vec();
    let cd_sz = u32::from_le_bytes([eocd_neg[12], eocd_neg[13], eocd_neg[14], eocd_neg[15]]);
    eocd_neg[12..16].copy_from_slice(&(cd_sz + 12).to_le_bytes());
    z_z64_neg.extend_from_slice(&eocd_neg);
    assert_arch_err(host, rt, &z_z64_neg, -11, "zip bit-63 z64 negative size")?;

    let mut z_cd_mis = z_base.clone();
    z_cd_mis[eocd_pos + 12..eocd_pos + 16].copy_from_slice(&(cd_sz - 1).to_le_bytes());
    assert_arch_err(host, rt, &z_cd_mis, -11, "zip cd_size mismatch")?;

    let mut z_trail = z_base[..cd_pos].to_vec();
    z_trail.push(0xAA);
    let mut cd_tail = z_base[cd_pos..].to_vec();
    let old_csz = u32::from_le_bytes([cd_tail[20], cd_tail[21], cd_tail[22], cd_tail[23]]);
    cd_tail[20..24].copy_from_slice(&(old_csz + 1).to_le_bytes());
    let new_eocd = cd_tail
        .windows(4)
        .position(|w| w == b"PK\x05\x06")
        .ok_or("eocd2")?;
    cd_tail[new_eocd + 16..new_eocd + 20]
        .copy_from_slice(&u32::try_from(z_trail.len())?.to_le_bytes());
    z_trail.extend_from_slice(&cd_tail);
    assert_arch_err(host, rt, &z_trail, -11, "zip deflate trailing garbage")
}

fn verify_tar_hardening(host: &JitHost, rt: &mut RtContext) -> TestRes {
    let mut t_trunc = build_tar_block(b"a.txt", 3, b'0', false).to_vec();
    t_trunc.extend_from_slice(&[b'x'; 512]);
    t_trunc.extend_from_slice(&[1, 2, 3]);
    assert_arch_err(host, rt, &t_trunc, -10, "tar truncated <512 tail")?;

    let mut t_dang = build_tar_block(b"././@LongLink", 9, b'L', false).to_vec();
    let mut lp = [0u8; 512];
    lp[..9].copy_from_slice(b"long.txt\0");
    t_dang.extend_from_slice(&lp);
    t_dang.extend_from_slice(&[0u8; 1024]);
    assert_arch_err(host, rt, &t_dang, -10, "tar dangling L before EOF")?;

    let mut t_neg = build_tar_block(b"neg.txt", 0, b'0', true).to_vec();
    t_neg.extend_from_slice(&[0u8; 1024]);
    assert_arch_err(host, rt, &t_neg, -10, "tar negative base-256 size")?;

    let bad_pax = b"15 size=12abc3\n";
    let mut t_pax_bad = build_tar_block(b"pax", bad_pax.len(), b'x', false).to_vec();
    let mut pb = [0u8; 512];
    pb[..bad_pax.len()].copy_from_slice(bad_pax);
    t_pax_bad.extend_from_slice(&pb);
    t_pax_bad.extend_from_slice(&build_tar_block(b"a.txt", 0, b'0', false));
    t_pax_bad.extend_from_slice(&[0u8; 1024]);
    assert_arch_err(host, rt, &t_pax_bad, -10, "tar malformed PAX size=")?;

    let pax_mtime = b"19 mtime=170000000\n";
    let mut t_combo = build_tar_block(b"././@LongLink", 13, b'L', false).to_vec();
    let mut lpb = [0u8; 512];
    lpb[..13].copy_from_slice(b"sub/kept.txt\0");
    t_combo.extend_from_slice(&lpb);
    t_combo.extend_from_slice(&build_tar_block(b"pax", pax_mtime.len(), b'x', false));
    let mut mpb = [0u8; 512];
    mpb[..pax_mtime.len()].copy_from_slice(pax_mtime);
    t_combo.extend_from_slice(&mpb);
    t_combo.extend_from_slice(&build_tar_block(b"short", 4, b'0', false));
    let mut db = [0u8; 512];
    db[..4].copy_from_slice(b"ok99");
    t_combo.extend_from_slice(&db);
    t_combo.extend_from_slice(&[0u8; 1024]);
    assert_eq!(call_find(host, rt, &t_combo, b"sub/kept.txt")?, b"ok99");
    Ok(())
}

fn verify_stream_hardening(host: &JitHost, rt: &mut RtContext) -> TestRes {
    let lz_dos = [0xE0u8, 0x00, 0x00, 0x00, 0x05, 44, 0, 0, 0, 0, 0, 0];
    let xz_dos = build_xz_single_block(None, None, false, &lz_dos);
    assert_arch_err(host, rt, &xz_dos, -8, "lzma2 lc+lp>4 DoS")?;
    let xz_noreset = build_xz_single_block(None, None, false, &[0x02, 0x00, 0x00, 65, 0x00]);
    assert_arch_err(host, rt, &xz_noreset, -8, "lzma2 0x02 before dict reset")?;
    let xz_pad = build_xz_single_block(None, None, true, &[0x01, 0x00, 0x00, 65, 0x00]);
    assert_arch_err(host, rt, &xz_pad, -8, "xz non-zero block header pad")?;
    let xz_csz = build_xz_single_block(Some(99), None, false, &[0x01, 0x00, 0x00, 65, 0x00]);
    assert_arch_err(host, rt, &xz_csz, -8, "xz compressed size VLI mismatch")?;

    let wbig = OwnedWord::from_scalar(Word::int(65536))?;
    let w100 = OwnedWord::from_scalar(Word::int(1000))?;
    for (flag, tag) in [(true, "bz2 oversub huff"), (false, "bz2 trunc rle1")] {
        let bz = build_bz2_bad_block(flag);
        let wb = alloc_byte_array(rt, &bz)?;
        let code = host.call_int("jit_bz2_dec_lim", &[&wb, &wbig, &w100], rt)?;
        rt.heap.release(wb).map_err(|e| format!("{e:?}"))?;
        assert_eq!(code, -1, "{tag}: expected -1, got {code}");
    }

    let def_raw = call_b2b(host, rt, "jit_def_enc", &vec![b'Q'; 2048])?;
    let mut def_trail = def_raw.clone();
    def_trail.push(0xFF);
    let wk = OwnedWord::from_scalar(Word::int(4))?;
    let wrat = OwnedWord::from_scalar(Word::int(4))?;
    let wt = alloc_byte_array(rt, &def_trail)?;
    assert_eq!(
        host.call_int("jit_comp_dec_lim", &[&wk, &wt, &wbig, &w100], rt)?,
        -9
    );
    let wb = alloc_byte_array(rt, &def_raw)?;
    assert_eq!(
        host.call_int("jit_comp_dec_lim", &[&wk, &wb, &wbig, &wrat], rt)?,
        -15
    );
    for w in [wk, wbig, wrat, w100, wt, wb] {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    Ok(())
}

fn verify_rar_hardening(host: &JitHost, rt: &mut RtContext) -> TestRes {
    assert_arch_err(
        host,
        rt,
        &build_rar4_archive(b"a.txt", b"hi", 0x8100, 0x30),
        -4,
        "rar4 LHD_LARGE",
    )?;
    assert_arch_err(
        host,
        rt,
        &build_rar4_archive(b"a.txt", b"hi", 0x8010, 0x30),
        -4,
        "rar4 LHD_SOLID",
    )?;
    assert_arch_err(
        host,
        rt,
        &build_rar4_nonfile_block(0x8000, 7, None),
        -12,
        "rar4 LONG_BLOCK hsize<11",
    )?;
    assert_arch_err(
        host,
        rt,
        &build_rar4_nonfile_block(0x8000, 11, Some(9999)),
        -12,
        "rar4 LONG_BLOCK OOB",
    )?;
    assert_arch_err(
        host,
        rt,
        &build_rar5_hardening_case(0),
        -12,
        "rar5 skip block OOB",
    )?;
    assert_arch_err(
        host,
        rt,
        &build_rar5_hardening_case(1),
        -12,
        "rar5 malformed extra area",
    )?;
    assert_arch_err(
        host,
        rt,
        &build_rar5_hardening_case(2),
        -12,
        "rar5 oversubscribed Huffman",
    )?;
    assert_arch_err(host, rt, &build_rar5_hardening_case(3), -12, "rar5 bsz OOB")?;

    // Verify 3-byte `body_sz >= 65536` header framing (no 16-bit wrap) + 3-byte decode round-trip.
    assert_eq!(host.call_int("jit_rar5_check_3byte_frame", &[], rt)?, 1);
    let r5_small = call_pack2(
        host,
        rt,
        "jit_rar5_pack_lzss_one",
        b"b3.bin",
        b"hello-3byte-hdr",
    )?;
    assert_eq!(
        call_find(host, rt, &r5_small, b"b3.bin")?,
        b"hello-3byte-hdr"
    );
    Ok(())
}

pub(crate) fn run_all_hardening_regressions(host: &JitHost, rt: &mut RtContext) -> TestRes {
    verify_zip_hardening(host, rt)?;
    verify_tar_hardening(host, rt)?;
    verify_stream_hardening(host, rt)?;
    verify_rar_hardening(host, rt)?;
    Ok(())
}
