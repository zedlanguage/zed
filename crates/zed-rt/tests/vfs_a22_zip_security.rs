//! Security regression tests for ZIP local-header `extra_len`/`name_len`
//! span-overlap enforcement and bounded ZIP method-12 (`bzip2`) inflation.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_rt::codec_archive::{ArchiveEntry, ZipMethod, bzip2_encode, zip_encode};
use zed_rt::vfs::{
    AccessHint, InflationBudgetConfig, VfsCachePolicy, VfsDriverRegistry, VfsError, VfsMount,
    VfsMountContext, VfsSlice, crc32_ieee,
};

type TestRes = Result<(), Box<dyn Error>>;

fn push_raw_lfh(
    out: &mut Vec<u8>,
    name: &[u8],
    extra: &[u8],
    method: u16,
    crc: u32,
    comp_len: u32,
    uncomp_len: u32,
) {
    out.extend_from_slice(&0x0403_4b50u32.to_le_bytes());
    out.extend_from_slice(&20u16.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&method.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&crc.to_le_bytes());
    out.extend_from_slice(&comp_len.to_le_bytes());
    out.extend_from_slice(&uncomp_len.to_le_bytes());
    out.extend_from_slice(&(name.len() as u16).to_le_bytes());
    out.extend_from_slice(&(extra.len() as u16).to_le_bytes());
    out.extend_from_slice(name);
    out.extend_from_slice(extra);
}

fn push_cdh(
    out: &mut Vec<u8>,
    name: &[u8],
    method: u16,
    crc: u32,
    comp_len: u32,
    uncomp_len: u32,
    lfh_off: u32,
) {
    out.extend_from_slice(&0x0201_4b50u32.to_le_bytes());
    out.extend_from_slice(&20u16.to_le_bytes());
    out.extend_from_slice(&20u16.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&method.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&crc.to_le_bytes());
    out.extend_from_slice(&comp_len.to_le_bytes());
    out.extend_from_slice(&uncomp_len.to_le_bytes());
    out.extend_from_slice(&(name.len() as u16).to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&lfh_off.to_le_bytes());
    out.extend_from_slice(name);
}

fn push_eocd(out: &mut Vec<u8>, count: u16, cd_size: u32, cd_offset: u32) {
    out.extend_from_slice(&0x0605_4b50u32.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&count.to_le_bytes());
    out.extend_from_slice(&count.to_le_bytes());
    out.extend_from_slice(&cd_size.to_le_bytes());
    out.extend_from_slice(&cd_offset.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
}

#[test]
fn vfs_zip_extra_len_shared_payload_fanout_bomb_rejected() -> TestRes {
    // Construct F=4 entries whose CD lower bounds [i*(30+P) .. (i+1)*(30+P)) are
    // contiguous, while each LFH sets extra_len so data_offset jumps to ONE shared
    // inner ZIP placed at F*(30+P). Every overlapping entry must fail closed on open & stream.
    let inner = zip_encode(
        &[ArchiveEntry::file("x.txt", b"hi".to_vec())],
        ZipMethod::Stored,
    )?;
    let p = inner.len();
    let stride = 30 + p;
    let fanout = 4usize;
    let shared_off = fanout * stride;
    let inner_crc = crc32_ieee(&inner);

    let mut raw = vec![0u8; shared_off + p];
    let mut cd = Vec::new();
    for i in 0..fanout {
        let lfh_off = i * stride;
        let extra_len = shared_off - (lfh_off + 30);
        let mut hdr = Vec::with_capacity(30);
        push_raw_lfh(&mut hdr, &[], &[], 0, inner_crc, p as u32, p as u32);
        hdr[28..30].copy_from_slice(&(extra_len as u16).to_le_bytes());
        raw[lfh_off..lfh_off + 30].copy_from_slice(&hdr);
        let name = format!("e{i}.zip");
        push_cdh(
            &mut cd,
            name.as_bytes(),
            0,
            inner_crc,
            p as u32,
            p as u32,
            lfh_off as u32,
        );
    }
    raw[shared_off..shared_off + p].copy_from_slice(&inner);
    let cd_off = raw.len() as u32;
    raw.extend_from_slice(&cd);
    push_eocd(&mut raw, fanout as u16, cd.len() as u32, cd_off);

    let ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
    let mount = VfsMount::open_slice(VfsSlice::from_bytes(raw), ctx)?;
    for i in 0..(fanout - 1) {
        let name = format!("e{i}.zip");
        assert!(matches!(
            mount.open_entry(&name, AccessHint::SingleSequential),
            Err(VfsError::CorruptContainer { format: "zip", detail })
                if detail == "local entry data overlaps next entry or central directory"
        ));
        assert!(matches!(
            mount.stream_entry(&name, &mut |_| Ok(())),
            Err(VfsError::CorruptContainer { format: "zip", detail })
                if detail == "local entry data overlaps next entry or central directory"
        ));
    }
    Ok(())
}

#[test]
fn vfs_zip_lfh_name_len_central_directory_overlap_rejected() -> TestRes {
    // Entry at lfh_offset=0 with compressed_size=100, cd_offset=130 passes lower-bound
    // 0+30+100 <= 130, yet lfh.name_len=100 pushes payload [130..230) into the CD.
    let mut raw = Vec::new();
    let lfh_name = vec![b'a'; 100];
    push_raw_lfh(&mut raw, &lfh_name, &[], 0, 0, 100, 100);
    let cd_off = raw.len() as u32; // 130
    let mut cd = Vec::new();
    push_cdh(&mut cd, b"leak.bin", 0, 0, 100, 100, 0);
    // Pad extra CD comment bytes so backing slice covers [130..230) without short-read error.
    let cd_size = cd.len() as u32;
    raw.extend_from_slice(&cd);
    push_eocd(&mut raw, 1, cd_size, cd_off);
    let pad_len = 128u16;
    let eocd_comment_len_pos = raw.len() - 2;
    raw[eocd_comment_len_pos..].copy_from_slice(&pad_len.to_le_bytes());
    raw.extend_from_slice(&vec![0x5a; usize::from(pad_len)]);

    let ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
    let mount = VfsMount::open_slice(VfsSlice::from_bytes(raw), ctx)?;
    assert!(matches!(
        mount.open_entry("leak.bin", AccessHint::SingleSequential),
        Err(VfsError::CorruptContainer { format: "zip", detail })
            if detail == "local entry data overlaps next entry or central directory"
    ));
    assert!(matches!(
        mount.stream_entry("leak.bin", &mut |_| Ok(())),
        Err(VfsError::CorruptContainer { format: "zip", detail })
            if detail == "local entry data overlaps next entry or central directory"
    ));
    Ok(())
}

#[test]
fn vfs_zip_bzip2_method12_enforces_inflation_and_ratio_budgets_up_front() -> TestRes {
    // ZIP method-12 entry declaring 64 KiB whose bzip2 stream actually inflates to 2 MiB
    // must fail closed inside bzip2_decode BEFORE delivering any bytes to the sink.
    let bz_bomb = bzip2_encode(&vec![0u8; 2 * 1024 * 1024]);
    let declared = 64 * 1024u32;
    let mut raw = Vec::new();
    push_raw_lfh(
        &mut raw,
        b"bomb.bin",
        &[],
        12,
        0,
        bz_bomb.len() as u32,
        declared,
    );
    raw.extend_from_slice(&bz_bomb);
    let cd_off = raw.len() as u32;
    let mut cd = Vec::new();
    push_cdh(
        &mut cd,
        b"bomb.bin",
        12,
        0,
        bz_bomb.len() as u32,
        declared,
        0,
    );
    raw.extend_from_slice(&cd);
    push_eocd(&mut raw, 1, cd.len() as u32, cd_off);

    let tight_ctx = VfsMountContext::new(
        VfsCachePolicy::default(),
        InflationBudgetConfig {
            max_total_inflated_bytes: u64::from(declared),
            max_compression_ratio: 100_000,
            ..InflationBudgetConfig::default()
        },
    );
    let mount = VfsMount::open_slice(VfsSlice::from_bytes(raw), tight_ctx)?;
    assert!(matches!(
        mount.open_entry("bomb.bin", AccessHint::SingleSequential),
        Err(VfsError::BudgetExceeded {
            kind: "max_total_inflated_bytes",
            limit,
            ..
        }) if limit == u64::from(declared)
    ));
    let mut sink_calls = 0usize;
    assert!(matches!(
        mount.stream_entry("bomb.bin", &mut |_| {
            sink_calls += 1;
            Ok(())
        }),
        Err(VfsError::BudgetExceeded {
            kind: "max_total_inflated_bytes",
            limit,
            ..
        }) if limit == u64::from(declared)
    ));
    assert_eq!(sink_calls, 0);
    Ok(())
}

#[test]
fn vfs_zip_bzip2_decompressor_direct_ratio_and_default_stream() -> TestRes {
    let bz_bomb = bzip2_encode(&vec![0u8; 2 * 1024 * 1024]);
    let reg = VfsDriverRegistry::with_builtins();
    let dec = reg
        .decompressor("zip:method-12")
        .ok_or("missing built-in zip:method-12 decompressor")?;
    assert!(matches!(
        dec.decompress_stream_bounded(&VfsSlice::from_bytes(bz_bomb), 4 << 20, 10, &mut |_| Ok(())),
        Err(VfsError::BudgetExceeded {
            kind: "max_compression_ratio",
            limit: 10,
            ..
        })
    ));
    let small_bz = bzip2_encode(b"bounded-bzip2-ok");
    let mut decoded = Vec::new();
    dec.decompress_stream(&VfsSlice::from_bytes(small_bz), &mut |c| {
        decoded.extend_from_slice(c);
        Ok(())
    })?;
    assert_eq!(decoded, b"bounded-bzip2-ok");
    Ok(())
}
