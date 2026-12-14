//! Targeted closure coverage tests for `worker_env`, `keypath_fmt`, `keypath_shard`,
//! and `codec_archive::rar` RAR4/RAR5 edge paths with strict zero-leak verification.

use std::error::Error;

use zed_rt::abi_keypath::{zed_rt_keypath_entries, zed_rt_keypath_shard, zed_rt_keypath_show};
use zed_rt::codec_archive::rar::rar_decode;
use zed_rt::codec_archive::{ArchiveError, ArchiveLimits};
use zed_rt::{RtContext, Word, resolve_executor_workers, resolve_executor_workers_from};

type TestRes = Result<(), Box<dyn Error>>;

fn crc32_ieee_local(data: &[u8]) -> u32 {
    let mut crc = 0xFFFF_FFFF_u32;
    for &b in data {
        crc ^= u32::from(b);
        for _ in 0..8 {
            let mask = (crc & 1).wrapping_neg();
            crc = (crc >> 1) ^ (0xEDB8_8320 & mask);
        }
    }
    !crc
}

fn push_rar4_block(out: &mut Vec<u8>, htype: u8, hflags: u16, body: &[u8]) {
    let hsize = u16::try_from(7 + body.len()).unwrap_or(u16::MAX);
    let mut hdr = Vec::with_capacity(usize::from(hsize));
    hdr.push(htype);
    hdr.extend_from_slice(&hflags.to_le_bytes());
    hdr.extend_from_slice(&hsize.to_le_bytes());
    hdr.extend_from_slice(body);
    let crc = (crc32_ieee_local(&hdr) & 0xFFFF) as u16;
    out.extend_from_slice(&crc.to_le_bytes());
    out.extend_from_slice(&hdr);
}

#[test]
fn worker_env_explicit_requested_and_ctx_override_branches() {
    assert_eq!(resolve_executor_workers(0, None, 1, 64, 1, 8), 1);
    assert_eq!(resolve_executor_workers(3, Some(5), 100, 64, 1, 8), 3);
    assert_eq!(resolve_executor_workers(0, Some(4), 100, 64, 1, 8), 4);
    assert_eq!(
        resolve_executor_workers_from(2, Some(6), Some("8"), Some("9"), 16, 100, 64, 1, 8),
        2
    );
    assert_eq!(
        resolve_executor_workers_from(0, Some(5), Some("8"), Some("9"), 16, 100, 64, 1, 8),
        5
    );
    assert_eq!(
        resolve_executor_workers_from(0, Some(0), None, None, 16, 10, 64, 1, 8),
        1
    );
    assert_eq!(
        resolve_executor_workers_from(0, None, Some("bad"), Some("6"), 16, 100, 64, 1, 8),
        6
    );
    assert_eq!(
        resolve_executor_workers_from(0, None, Some("0"), Some("  "), 16, 100, 64, 2, 8),
        8
    );
    assert_eq!(
        resolve_executor_workers_from(0, None, None, None, 1, 100, 64, 2, 8),
        2
    );
    assert!(resolve_executor_workers(0, None, 256, 64, 1, 8) >= 1);
}

#[test]
#[expect(
    unsafe_code,
    reason = "test exercises C-ABI zed_rt_keypath_* with heap rope, bytes, and flat_i64 words"
)]
fn keypath_fmt_and_shard_cover_heap_rope_bytes_flat_and_zero_shards() -> TestRes {
    let mut ctx = RtContext::default();
    // SAFETY: `ctx` is initialized and all heap words are allocated and released on `ctx.heap`.
    unsafe {
        let long_str = ctx
            .heap
            .alloc_rope_str("heap-backed-string-exceeding-sso-threshold-123456")?;
        let long_bytes = ctx
            .heap
            .alloc_bytes(b"heap-backed-bytes-exceeding-small-bytes-threshold-123456")?;
        let flat_i = ctx.heap.alloc_flat_i64(&[10, 20, 30], 4)?;
        let kp_tup = ctx.heap.alloc_tuple(&[long_str, long_bytes, flat_i])?;

        // Format heap rope, heap bytes, and flat_i64 carriers via keypath_show.
        let args = [Word::unit(), Word::int(0), kp_tup];
        let shown = zed_rt_keypath_show(&mut ctx, args.as_ptr(), args.len());
        let text = ctx.heap.rope_to_string(shown)?;
        assert!(text.contains("heap-backed-string-exceeding-sso-threshold-123456"));
        assert!(text.contains("bytes(56)"));
        assert!(text.contains("(10, 20, 30)"));
        ctx.heap.dec_rc(shown)?;

        // Shard count 0, FlatI64 keypath, non-sequence heap keypath, and nested values.
        let shard = |c: &mut RtContext, kp: Word, plen: i64, sc: i64| {
            let (p, s) = (Word::int(plen), Word::int(sc));
            zed_rt_keypath_shard(
                c,
                kp.tag(),
                kp.payload_bits(),
                p.tag(),
                p.payload_bits(),
                s.tag(),
                s.payload_bits(),
            )
        };
        assert_eq!(shard(&mut ctx, kp_tup, 3, 0).as_int(), Some(0));
        let s_flat = shard(&mut ctx, flat_i, 2, 16);
        assert!(s_flat.as_int().is_some_and(|v| (0..16).contains(&v)));
        let s_str = shard(&mut ctx, long_str, 1, 16);
        assert!(s_str.as_int().is_some_and(|v| (0..16).contains(&v)));
        let s_tup = shard(&mut ctx, kp_tup, 3, 16);
        assert!(s_tup.as_int().is_some_and(|v| (0..16).contains(&v)));

        // Cover scalar, Array, PVecRoot, PamSeq, and nested Tuple keypaths in shard.
        assert!(shard(&mut ctx, Word::int(7), 1, 16).as_int().is_some());
        let arr = ctx.heap.alloc_array(&[Word::int(1), Word::int(2)])?;
        assert!(shard(&mut ctx, arr, 2, 16).as_int().is_some());
        let pvec = ctx.heap.alloc_pvec(&[Word::int(3), Word::int(4)])?;
        assert!(shard(&mut ctx, pvec, 2, 16).as_int().is_some());
        let pam = ctx.heap.alloc_pam_seq(&[Word::int(5), Word::int(6)])?;
        assert!(shard(&mut ctx, pam, 2, 16).as_int().is_some());
        let nested_tup = ctx.heap.alloc_tuple(&[kp_tup])?;
        assert!(shard(&mut ctx, nested_tup, 1, 16).as_int().is_some());
        let bad_heap = Word::from_raw_parts(4, 0);
        let _ = shard(&mut ctx, bad_heap, 1, 16);
        let bad_show_args = [Word::unit(), Word::int(2), bad_heap];
        let _ = zed_rt_keypath_show(&mut ctx, bad_show_args.as_ptr(), bad_show_args.len());
        let _ = zed_rt_keypath_entries(&mut ctx, 99, bad_heap.tag(), bad_heap.payload_bits());
        ctx.heap.dec_rc(nested_tup)?;
        ctx.heap.dec_rc(pam)?;
        ctx.heap.dec_rc(pvec)?;
        ctx.heap.dec_rc(arr)?;

        // Enumerate keypath entries over a FlatI64 collection.
        let entries = zed_rt_keypath_entries(&mut ctx, 99, flat_i.tag(), flat_i.payload_bits());
        assert_eq!(ctx.heap.pvec_len(entries)?, 3);
        ctx.heap.dec_rc(entries)?;

        ctx.heap.dec_rc(kp_tup)?;
        ctx.heap.dec_rc(flat_i)?;
        ctx.heap.dec_rc(long_bytes)?;
        ctx.heap.dec_rc(long_str)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn rar4_decode_covers_large_flag_end_block_truncated_and_bad_crc() -> TestRes {
    let sig = b"Rar!\x1a\x07\x00";
    let limits = ArchiveLimits::default();

    // 1. Valid RAR4 with large-size flag (0x0100) + 0x7b end-of-archive marker.
    let payload = b"hello rar4 large";
    let name = b"big.txt";
    let mut fbody = Vec::new();
    fbody.extend_from_slice(&(payload.len() as u32).to_le_bytes()); // pack_lo (off 7)
    fbody.extend_from_slice(&(payload.len() as u32).to_le_bytes()); // unp_lo (off 11)
    fbody.push(3); // host os (off 15)
    fbody.extend_from_slice(&crc32_ieee_local(payload).to_le_bytes()); // crc (off 16)
    fbody.extend_from_slice(&0_u32.to_le_bytes()); // ftime (off 20)
    fbody.push(29); // unp_ver (off 24)
    fbody.push(0x30); // method = stored (off 25)
    fbody.extend_from_slice(&(name.len() as u16).to_le_bytes()); // name_size (off 26)
    fbody.extend_from_slice(&0_u32.to_le_bytes()); // attr (off 28)
    fbody.extend_from_slice(&0_u32.to_le_bytes()); // pack_hi (off 32)
    fbody.extend_from_slice(&0_u32.to_le_bytes()); // unp_hi (off 36)
    fbody.extend_from_slice(name);

    let mut archive = sig.to_vec();
    push_rar4_block(&mut archive, 0x73, 0, &[0_u8; 6]);
    push_rar4_block(&mut archive, 0x74, 0x0100, &fbody);
    archive.extend_from_slice(payload);
    push_rar4_block(&mut archive, 0x7b, 0, &[]);

    let decoded = rar_decode(&archive, &limits)?;
    assert_eq!(decoded.len(), 1);
    assert_eq!(decoded[0].path, "big.txt");
    assert_eq!(decoded[0].data, payload);

    // 2. Truncated header (hsize > remaining bytes).
    let mut trunc = sig.to_vec();
    trunc.extend_from_slice(&[0, 0, 0x73, 0, 0, 0x40, 0x00]);
    assert!(matches!(
        rar_decode(&trunc, &limits),
        Err(ArchiveError::Truncated { .. })
    ));

    // 3. Corrupt header CRC.
    let mut bad_crc = sig.to_vec();
    push_rar4_block(&mut bad_crc, 0x73, 0, &[0_u8; 6]);
    bad_crc[sig.len()] ^= 0xFF;
    assert!(matches!(
        rar_decode(&bad_crc, &limits),
        Err(ArchiveError::CorruptChecksum { .. })
    ));
    Ok(())
}
