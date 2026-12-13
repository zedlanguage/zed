//! Binary wire-format parser for `.zip` EOCD, ZIP64 EOCD/locator/extra fields,
//! and Central Directory records with fail-closed validation of entry counts,
//! encryption flags, ZIP64 sentinels, and path normalization.

#![forbid(unsafe_code)]

use super::error::{CompressionCodec, VfsEntryKind, VfsEntryMeta, VfsError};
use super::path::normalize_vfs_path;
use super::slice::VfsSlice;

pub(crate) const SIG_LFH: u32 = 0x0403_4b50;
pub(crate) const SIG_CDH: u32 = 0x0201_4b50;
pub(crate) const SIG_EOCD: u32 = 0x0605_4b50;
pub(crate) const SIG_ZIP64_LOC: u32 = 0x0706_4b50;
pub(crate) const SIG_ZIP64_EOCD: u32 = 0x0606_4b50;
pub(crate) const MAX_EOCD_SCAN: u64 = 65_557;
pub(crate) const MAX_CD_BYTES: u64 = 64 * 1024 * 1024;
const GP_FLAG_ENCRYPTED_MASK: u16 = 0x0041;

#[derive(Clone, Debug)]
pub(crate) struct ZipRecord {
    pub(crate) meta: VfsEntryMeta,
    pub(crate) method: u16,
    pub(crate) crc32: u32,
    pub(crate) lfh_offset: u64,
    pub(crate) max_data_end: u64,
    pub(crate) encrypted: bool,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct EocdInfo {
    pub(crate) cd_offset: u64,
    pub(crate) cd_size: u64,
    pub(crate) entry_count: u64,
}

pub(crate) fn zip_err(detail: impl Into<String>) -> VfsError {
    VfsError::CorruptContainer {
        format: "zip",
        detail: detail.into(),
    }
}

pub(crate) fn read_u16(buf: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([buf[off], buf[off + 1]])
}

pub(crate) fn read_u32(buf: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([buf[off], buf[off + 1], buf[off + 2], buf[off + 3]])
}

pub(crate) fn read_u64(buf: &[u8], off: usize) -> u64 {
    let lo = u64::from(read_u32(buf, off));
    let hi = u64::from(read_u32(buf, off + 4));
    lo | (hi << 32)
}

pub(crate) fn find_eocd(slice: &VfsSlice) -> Result<EocdInfo, VfsError> {
    if slice.len() < 22 {
        return Err(zip_err("archive shorter than 22-byte EOCD"));
    }
    let scan_len = slice.len().min(MAX_EOCD_SCAN);
    let scan_start = slice.len() - scan_len;
    let mut tail = vec![0u8; scan_len as usize];
    slice.read_exact_at(scan_start, &mut tail)?;

    let mut pos = tail.len().saturating_sub(22);
    loop {
        if read_u32(&tail, pos) == SIG_EOCD {
            let comment_len = usize::from(read_u16(&tail, pos + 20));
            if pos + 22 + comment_len == tail.len() {
                let eocd_abs = scan_start + (pos as u64);
                let mut info = EocdInfo {
                    entry_count: u64::from(read_u16(&tail, pos + 10)),
                    cd_size: u64::from(read_u32(&tail, pos + 12)),
                    cd_offset: u64::from(read_u32(&tail, pos + 16)),
                };
                if info.entry_count == 0xFFFF
                    || info.cd_size == 0xFFFF_FFFF
                    || info.cd_offset == 0xFFFF_FFFF
                {
                    info = read_zip64_eocd(slice, eocd_abs)?;
                }
                return Ok(info);
            }
        }
        if pos == 0 {
            break;
        }
        pos -= 1;
    }
    Err(zip_err("End of Central Directory record not found"))
}

fn read_zip64_eocd(slice: &VfsSlice, eocd_abs: u64) -> Result<EocdInfo, VfsError> {
    if eocd_abs < 20 {
        return Err(zip_err("missing ZIP64 EOCD locator"));
    }
    let mut loc = [0u8; 20];
    slice.read_exact_at(eocd_abs - 20, &mut loc)?;
    if read_u32(&loc, 0) != SIG_ZIP64_LOC {
        return Err(zip_err("invalid ZIP64 EOCD locator signature"));
    }
    let z64_off = read_u64(&loc, 8);
    let mut hdr = [0u8; 56];
    slice.read_exact_at(z64_off, &mut hdr)?;
    if read_u32(&hdr, 0) != SIG_ZIP64_EOCD {
        return Err(zip_err("invalid ZIP64 EOCD signature"));
    }
    Ok(EocdInfo {
        entry_count: read_u64(&hdr, 32),
        cd_size: read_u64(&hdr, 40),
        cd_offset: read_u64(&hdr, 48),
    })
}

pub(crate) fn parse_central_directory(
    cd: &[u8],
    expected_count: usize,
    max_entries: usize,
) -> Result<Vec<ZipRecord>, VfsError> {
    let mut records = Vec::with_capacity(expected_count.min(max_entries).min(4096));
    let mut parsed_entries = 0usize;
    let mut pos = 0usize;
    while pos < cd.len() {
        if pos + 46 > cd.len() || read_u32(cd, pos) != SIG_CDH {
            return Err(zip_err("corrupt central directory header"));
        }
        parsed_entries += 1;
        let gp_flags = read_u16(cd, pos + 8);
        let encrypted = (gp_flags & GP_FLAG_ENCRYPTED_MASK) != 0;
        let method = read_u16(cd, pos + 10);
        let crc32 = read_u32(cd, pos + 16);
        let mut comp = u64::from(read_u32(cd, pos + 20));
        let mut uncomp = u64::from(read_u32(cd, pos + 24));
        let name_len = usize::from(read_u16(cd, pos + 28));
        let extra_len = usize::from(read_u16(cd, pos + 30));
        let comment_len = usize::from(read_u16(cd, pos + 32));
        let mut lfh_off = u64::from(read_u32(cd, pos + 42));
        let name_start = pos + 46;
        let extra_start = name_start + name_len;
        let next_pos = extra_start + extra_len + comment_len;
        if next_pos > cd.len() {
            return Err(zip_err("central directory entry extends past EOF"));
        }
        let raw_name = std::str::from_utf8(&cd[name_start..extra_start])
            .map_err(|_| zip_err("non-UTF-8 entry name"))?;
        apply_zip64_extra(
            &cd[extra_start..extra_start + extra_len],
            &mut uncomp,
            &mut comp,
            &mut lfh_off,
        )?;
        let is_dir = raw_name.ends_with('/');
        let norm = normalize_vfs_path(raw_name)?;
        if !norm.is_empty() {
            if records.len() >= max_entries {
                return Err(VfsError::BudgetExceeded {
                    kind: "max_entries_per_container",
                    limit: max_entries as u64,
                    attempted: (records.len() + 1) as u64,
                });
            }
            records.push(build_zip_record(
                norm, is_dir, method, crc32, uncomp, comp, lfh_off, encrypted,
            ));
        }
        pos = next_pos;
    }
    if parsed_entries != expected_count {
        return Err(zip_err(format!(
            "EOCD entry count mismatch: declared {expected_count}, parsed {parsed_entries}"
        )));
    }
    Ok(records)
}

#[expect(
    clippy::too_many_arguments,
    reason = "constructs ZipRecord from parsed Central Directory header fields"
)]
fn build_zip_record(
    path: String,
    is_dir: bool,
    method: u16,
    crc32: u32,
    uncomp: u64,
    comp: u64,
    lfh_offset: u64,
    encrypted: bool,
) -> ZipRecord {
    let compression = match method {
        0 => CompressionCodec::Stored,
        8 => CompressionCodec::Deflate,
        other => CompressionCodec::Named(format!("zip:method-{other}")),
    };
    let kind = if is_dir {
        VfsEntryKind::Directory
    } else {
        VfsEntryKind::File
    };
    ZipRecord {
        meta: VfsEntryMeta {
            path,
            kind,
            uncompressed_size: if is_dir { 0 } else { uncomp },
            compressed_size: if is_dir { 0 } else { comp },
            compression,
            crc32: Some(crc32),
            is_zero_copy_eligible: !is_dir && method == 0 && !encrypted,
        },
        method,
        crc32,
        lfh_offset,
        max_data_end: 0,
        encrypted,
    }
}

fn apply_zip64_extra(
    extra: &[u8],
    uncomp: &mut u64,
    comp: &mut u64,
    lfh_off: &mut u64,
) -> Result<(), VfsError> {
    let mut need_u = *uncomp == 0xFFFF_FFFF;
    let mut need_c = *comp == 0xFFFF_FFFF;
    let mut need_o = *lfh_off == 0xFFFF_FFFF;
    let mut pos = 0usize;
    while pos + 4 <= extra.len() {
        let tag = read_u16(extra, pos);
        let len = usize::from(read_u16(extra, pos + 2));
        let data_start = pos + 4;
        if data_start + len > extra.len() {
            return Err(zip_err("truncated ZIP64 extra field"));
        }
        if tag == 0x0001 {
            let mut cur = data_start;
            let end = data_start + len;
            if need_u && cur + 8 <= end {
                *uncomp = read_u64(extra, cur);
                cur += 8;
                need_u = false;
            }
            if need_c && cur + 8 <= end {
                *comp = read_u64(extra, cur);
                cur += 8;
                need_c = false;
            }
            if need_o && cur + 8 <= end {
                *lfh_off = read_u64(extra, cur);
                need_o = false;
            }
            break;
        }
        pos = data_start + len;
    }
    if need_u || need_c || need_o {
        return Err(zip_err(
            "unresolved ZIP64 0xFFFFFFFF sentinel in extra field",
        ));
    }
    Ok(())
}

/// Rejects overlapping local-file-header spans or spans extending past `cd_offset`
/// in `O(N log N)` time without extra I/O, and records each entry's strict upper
/// bound (`next_lfh_offset` or `cd_offset`) for local-header validation on open.
pub(crate) fn reject_overlapping_spans(
    records: &mut [ZipRecord],
    cd_offset: u64,
) -> Result<(), VfsError> {
    let mut spans: Vec<(u64, u64, usize)> = records
        .iter()
        .enumerate()
        .map(|(idx, r)| {
            (
                r.lfh_offset,
                r.lfh_offset
                    .saturating_add(30)
                    .saturating_add(r.meta.compressed_size),
                idx,
            )
        })
        .collect();
    spans.sort_unstable();
    let mut prev_end = 0u64;
    for (k, &(start, end, idx)) in spans.iter().enumerate() {
        if start < prev_end {
            return Err(zip_err("overlapping local entry data ranges"));
        }
        prev_end = end;
        let next_start = if k + 1 < spans.len() {
            spans[k + 1].0
        } else {
            cd_offset
        };
        records[idx].max_data_end = next_start;
    }
    if prev_end > cd_offset {
        return Err(zip_err("local entry data overlaps central directory"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::apply_zip64_extra;

    #[test]
    fn zip64_extra_allows_exact_u32_max_resolved_value() {
        // ZIP64 extra field (tag 0x0001, len 24) resolving all three fields to 0xFFFF_FFFF.
        let mut extra = Vec::new();
        extra.extend_from_slice(&0x0001u16.to_le_bytes());
        extra.extend_from_slice(&24u16.to_le_bytes());
        extra.extend_from_slice(&0xFFFF_FFFFu64.to_le_bytes());
        extra.extend_from_slice(&0xFFFF_FFFFu64.to_le_bytes());
        extra.extend_from_slice(&0xFFFF_FFFFu64.to_le_bytes());

        let mut uncomp = 0xFFFF_FFFFu64;
        let mut comp = 0xFFFF_FFFFu64;
        let mut lfh_off = 0xFFFF_FFFFu64;
        let res = apply_zip64_extra(&extra, &mut uncomp, &mut comp, &mut lfh_off);
        assert!(
            res.is_ok(),
            "valid ZIP64 extra with 0xFFFF_FFFF failed: {res:?}"
        );
        assert_eq!(uncomp, 0xFFFF_FFFF);
        assert_eq!(comp, 0xFFFF_FFFF);
        assert_eq!(lfh_off, 0xFFFF_FFFF);
    }
}
