//! Round-2 archive differential parity & crafted overflow regressions covering:
//! - Multi-block `.xz` cumulative anti-zip-bomb ratio, 4-byte zero padding, SHA-256 (`0x0a`)
//! - 8-variant `arc_detect_archive` parity vs `zed_rt::codec_archive::detect_archive`
//! - Crafted signed-64-bit overflow regressions (RAR5 10-byte vints, ZIP64 offsets/sizes)
//!   and ZIP filename `> 65535` rejection.

#![forbid(unsafe_code)]

use crate::harness::{
    CompiledJit, TestRes, bytes_to_pvec, call_err_bytes_tuple, call_err_cnt_bytes_triple,
    ints_to_pvec, vec_bytes_to_pvec,
};
use zed_rt::OwnedWord;
use zed_rt::codec_archive::{
    ArchiveEntry, ArchiveKind, ArchiveLimits, RAR4_MAGIC, RAR5_MAGIC, ZipMethod, bzip2_encode,
    crc32_ieee, crc64_xz, detect_archive, gzip_encode, rar_decode, tar_encode, xz_decode,
    xz_encode, zip_decode, zip_encode,
};

fn encode_vli(mut v: u64, out: &mut Vec<u8>) {
    while v >= 0x80 {
        out.push(((v & 0x7f) as u8) | 0x80);
        v >>= 7;
    }
    out.push(v as u8);
}

fn append_xz_block(out: &mut Vec<u8>, raw: &[u8], check_bytes: &[u8]) -> (u64, u64) {
    let one = xz_encode(raw);
    let bh_end = 12 + (usize::from(one[12]) + 1) * 4;
    let ft = one.len() - 12;
    let back =
        (u32::from_le_bytes([one[ft + 4], one[ft + 5], one[ft + 6], one[ft + 7]]) as usize + 1) * 4;
    let lz_pad = &one[bh_end..ft - back - 8];
    let mut lz_len = lz_pad.len();
    while lz_len > 1 && lz_pad[lz_len - 1] == 0 && lz_pad[lz_len - 2] == 0 {
        lz_len -= 1;
    }
    let pad = (4 - (lz_len & 3)) & 3;
    out.extend_from_slice(&one[12..bh_end]);
    out.extend_from_slice(&lz_pad[..lz_len]);
    out.resize(out.len() + pad, 0);
    out.extend_from_slice(check_bytes);
    (
        ((bh_end - 12) + lz_len + check_bytes.len()) as u64,
        raw.len() as u64,
    )
}

fn build_xz_stream_custom(check_flag: u8, blocks: &[(&[u8], Vec<u8>)]) -> Vec<u8> {
    let flags = [0x00_u8, check_flag];
    let mut out = vec![0xfd, b'7', b'z', b'X', b'Z', 0x00, flags[0], flags[1]];
    out.extend_from_slice(&crc32_ieee(&flags).to_le_bytes());
    let recs: Vec<(u64, u64)> = blocks
        .iter()
        .map(|(raw, chk)| append_xz_block(&mut out, raw, chk))
        .collect();
    let idx_s = out.len();
    out.push(0x00);
    encode_vli(recs.len() as u64, &mut out);
    for (u, uc) in recs {
        encode_vli(u, &mut out);
        encode_vli(uc, &mut out);
    }
    while !(out.len() - idx_s).is_multiple_of(4) {
        out.push(0);
    }
    out.extend_from_slice(&crc32_ieee(&out[idx_s..]).to_le_bytes());
    let back = (((out.len() - idx_s) / 4) - 1) as u32;
    let mut fbody = [0u8; 6];
    fbody[..4].copy_from_slice(&back.to_le_bytes());
    fbody[4..6].copy_from_slice(&flags);
    out.extend_from_slice(&crc32_ieee(&fbody).to_le_bytes());
    out.extend_from_slice(&fbody);
    out.extend_from_slice(b"YZ");
    out
}

pub fn verify_xz_multiblock_padding_sha256_and_detect_parity(
    jit: &CompiledJit,
    ctx: &mut zed_rt::RtContext,
) -> TestRes {
    let blk4k = vec![0u8; 4000];
    let c64 = crc64_xz(&blk4k).to_le_bytes().to_vec();
    let bomb_blocks: Vec<(&[u8], Vec<u8>)> =
        (0..10).map(|_| (blk4k.as_slice(), c64.clone())).collect();
    let multi_bomb = build_xz_stream_custom(0x04, &bomb_blocks);
    let tight = ArchiveLimits {
        max_uncompressed_bytes: 1_048_576,
        max_entry_count: 16,
        max_compression_ratio: 20,
    };
    assert!(xz_decode(&multi_bomb, &tight).is_err());
    let w_mb = bytes_to_pvec(ctx, &multi_bomb)?;
    let (e_mb, _) = call_err_bytes_tuple(
        jit,
        "test_xz_decode_full",
        ctx,
        &[&w_mb, &OwnedWord::int(1_048_576), &OwnedWord::int(20)],
    )?;
    ctx.heap.release(w_mb)?;
    assert_eq!(e_mb, 5, "multi-block xz bomb must fail with ratio error");

    let s1 = xz_encode(b"part-one-");
    let s2 = xz_encode(b"part-two!");
    let mut padded = [s1.as_slice(), &[0, 0, 0, 0], s2.as_slice(), &[0; 8]].concat();
    let lim = ArchiveLimits::default();
    assert_eq!(xz_decode(&padded, &lim)?, b"part-one-part-two!");
    let w_pad = bytes_to_pvec(ctx, &padded)?;
    let (e_pad, b_pad) = call_err_bytes_tuple(
        jit,
        "test_xz_decode_full",
        ctx,
        &[&w_pad, &OwnedWord::int(65536), &OwnedWord::int(100)],
    )?;
    ctx.heap.release(w_pad)?;
    assert_eq!((e_pad, b_pad), (0, b"part-one-part-two!".to_vec()));

    padded.extend_from_slice(&[0, 0]);
    assert!(xz_decode(&padded, &lim).is_err());
    let w_bp = bytes_to_pvec(ctx, &padded)?;
    let (e_bp, _) = call_err_bytes_tuple(
        jit,
        "test_xz_decode_full",
        ctx,
        &[&w_bp, &OwnedWord::int(65536), &OwnedWord::int(100)],
    )?;
    ctx.heap.release(w_bp)?;
    assert_ne!(e_bp, 0);

    verify_xz_sha256_parity(jit, ctx)?;
    verify_detect_archive_8way_parity(jit, ctx)
}

fn verify_xz_sha256_parity(jit: &CompiledJit, ctx: &mut zed_rt::RtContext) -> TestRes {
    let msg = b"xz-sha256-check-parity-payload";
    let w_msg = bytes_to_pvec(ctx, msg)?;
    let z_sha = jit.call_bytes("arc_xz_sha256", ctx, &[&w_msg])?;
    ctx.heap.release(w_msg)?;
    assert_eq!(z_sha.len(), 32);

    let xz_sha = build_xz_stream_custom(0x0a, &[(msg.as_slice(), z_sha.clone())]);
    let lim = ArchiveLimits::default();
    assert_eq!(xz_decode(&xz_sha, &lim)?, msg);
    let w_xsha = bytes_to_pvec(ctx, &xz_sha)?;
    let (e_xs, b_xs) = call_err_bytes_tuple(
        jit,
        "test_xz_decode_full",
        ctx,
        &[&w_xsha, &OwnedWord::int(65536), &OwnedWord::int(100)],
    )?;
    ctx.heap.release(w_xsha)?;
    assert_eq!((e_xs, b_xs), (0, msg.to_vec()));

    let mut bad_sha = z_sha;
    bad_sha[15] ^= 0x01;
    let xz_bad = build_xz_stream_custom(0x0a, &[(msg.as_slice(), bad_sha)]);
    assert!(xz_decode(&xz_bad, &lim).is_err());
    let w_bsha = bytes_to_pvec(ctx, &xz_bad)?;
    let (e_bs, _) = call_err_bytes_tuple(
        jit,
        "test_xz_decode_full",
        ctx,
        &[&w_bsha, &OwnedWord::int(65536), &OwnedWord::int(100)],
    )?;
    ctx.heap.release(w_bsha)?;
    assert_eq!(e_bs, 3, "corrupt SHA-256 check must return checksum error");
    Ok(())
}

fn verify_detect_archive_8way_parity(jit: &CompiledJit, ctx: &mut zed_rt::RtContext) -> TestRes {
    let mut short_tar = vec![0u8; 300];
    short_tar[257..262].copy_from_slice(b"ustar");
    let valid_tar = tar_encode(&[ArchiveEntry::file("a.txt", b"ok".to_vec())])?;
    let gz = gzip_encode(b"x");
    let bz = bzip2_encode(b"x");
    let xz = xz_encode(b"x");
    let cases: &[(&[u8], i64)] = &[
        (&valid_tar, 1),
        (&short_tar, 0),
        (&gz, 5),
        (&bz, 6),
        (&xz, 7),
        (b"PK\x03\x04rest", 2),
        (b"PK\x05\x06rest", 2),
        (b"PK\x07\x08rest", 0),
        (&RAR4_MAGIC, 3),
        (&RAR5_MAGIC, 4),
        (b"plain-bytes", 0),
    ];
    for &(buf, exp_code) in cases {
        let r_code = match detect_archive(buf) {
            ArchiveKind::Unknown => 0,
            ArchiveKind::Tar => 1,
            ArchiveKind::Zip => 2,
            ArchiveKind::Rar4 => 3,
            ArchiveKind::Rar5 => 4,
            ArchiveKind::TarGzip => 5,
            ArchiveKind::TarBzip2 => 6,
            ArchiveKind::TarXz => 7,
        };
        assert_eq!(r_code, exp_code);
        let wb = bytes_to_pvec(ctx, buf)?;
        let z_code = jit.call_int("arc_detect_archive", ctx, &[&wb])?;
        ctx.heap.release(wb)?;
        assert_eq!(z_code, r_code);
    }
    Ok(())
}

pub fn verify_signed64_overflow_and_zip_name_cap(
    jit: &CompiledJit,
    ctx: &mut zed_rt::RtContext,
) -> TestRes {
    let lim = ArchiveLimits::default();
    let rar_zero10 = [RAR5_MAGIC.as_slice(), &[0; 4], &[0x80; 9], &[0x00]].concat();
    let rar_big63 = [RAR5_MAGIC.as_slice(), &[0; 4], &[0xff; 8], &[0x7f]].concat();
    for blob in [&rar_zero10, &rar_big63] {
        assert!(rar_decode(blob, &lim).is_err());
        let wb = bytes_to_pvec(ctx, blob)?;
        let (err, _, _) = call_err_cnt_bytes_triple(
            jit,
            "test_rar_decode_flat",
            ctx,
            &[
                &wb,
                &OwnedWord::int(65536),
                &OwnedWord::int(16),
                &OwnedWord::int(100),
            ],
        )?;
        ctx.heap.release(wb)?;
        assert_ne!(err, 0);
    }

    let z64_ovf = [
        &0x0706_4b50_u32.to_le_bytes()[..],
        &0_u32.to_le_bytes(),
        &((i64::MAX - 10) as u64).to_le_bytes(),
        &1_u32.to_le_bytes(),
        &0x0605_4b50_u32.to_le_bytes(),
        &0_u32.to_le_bytes(),
        &0xffff_u16.to_le_bytes(),
        &0xffff_u16.to_le_bytes(),
        &0xffff_ffff_u32.to_le_bytes(),
        &0xffff_ffff_u32.to_le_bytes(),
        &0_u16.to_le_bytes(),
    ]
    .concat();
    assert!(zip_decode(&z64_ovf, &lim).is_err());
    let wz = bytes_to_pvec(ctx, &z64_ovf)?;
    let (ez, _, _) = call_err_cnt_bytes_triple(
        jit,
        "test_zip_decode_full",
        ctx,
        &[
            &wz,
            &OwnedWord::int(65536),
            &OwnedWord::int(16),
            &OwnedWord::int(100),
        ],
    )?;
    ctx.heap.release(wz)?;
    assert_ne!(ez, 0);

    let huge_name = "a".repeat(65536);
    assert!(
        zip_encode(
            &[ArchiveEntry::file(huge_name.clone(), vec![1])],
            ZipMethod::Stored
        )
        .is_err()
    );
    let wp = vec_bytes_to_pvec(ctx, &[huge_name.as_bytes()])?;
    let wk = ints_to_pvec(ctx, &[0])?;
    let wd = vec_bytes_to_pvec(ctx, &[b"x"])?;
    let (e_hn, _) = call_err_bytes_tuple(jit, "arc_zip_encode_stored", ctx, &[&wp, &wk, &wd])?;
    for w in [wp, wk, wd] {
        ctx.heap.release(w)?;
    }
    assert_ne!(e_hn, 0, "ZIP filename > 65535 bytes must fail closed");
    Ok(())
}
