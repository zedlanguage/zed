//! PKZIP archive container codec (Central Directory, Local File Headers, Stored
//! method `0`, DEFLATE method `8`, data descriptors, UTF-8, and ZIP64 fields).

#![forbid(unsafe_code)]

use std::borrow::Cow;

use super::crc::crc32_ieee;
use super::deflate::{deflate_raw, inflate_raw};
use super::limits::{ArchiveError, ArchiveLimits, normalize_archive_path, u16_le, u32_le, u64_le};
use super::{ArchiveEntry, EntryKind};

const LAYER: &str = "zip";
const SIG_LOCAL: u32 = 0x0403_4b50;
const SIG_CD: u32 = 0x0201_4b50;
const SIG_EOCD: u32 = 0x0605_4b50;
const SIG_ZIP64_LOC: u32 = 0x0706_4b50;
const SIG_ZIP64_EOCD: u32 = 0x0606_4b50;

/// Compression method used when building PKZIP archives.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ZipMethod {
    /// Uncompressed stored entry (method `0`).
    Stored = 0,
    /// RFC 1951 DEFLATE compressed entry (method `8`).
    Deflate = 8,
}

#[derive(Clone, Debug)]
struct CdEntry {
    path: String,
    kind: EntryKind,
    method: u16,
    crc32: u32,
    comp_size: u64,
    uncomp_size: u64,
    local_offset: u64,
}

fn locate_eocd(data: &[u8]) -> Result<(usize, u64, u64, u64), ArchiveError> {
    if data.len() < 22 {
        return Err(ArchiveError::Truncated {
            layer: LAYER,
            at: 0,
        });
    }
    let min_start = data.len().saturating_sub(22 + 65_535);
    let mut eocd_pos = None;
    for p in (min_start..=data.len() - 22).rev() {
        if u32_le(data, p) == SIG_EOCD {
            let comment_len = usize::from(u16_le(data, p + 20));
            if p + 22 + comment_len == data.len() {
                eocd_pos = Some(p);
                break;
            }
        }
    }
    let pos = eocd_pos.ok_or(ArchiveError::CorruptData {
        layer: LAYER,
        at: 0,
        why: "missing ZIP end-of-central-directory record",
    })?;
    let mut cd_entries = u64::from(u16_le(data, pos + 10));
    let mut cd_size = u64::from(u32_le(data, pos + 12));
    let mut cd_offset = u64::from(u32_le(data, pos + 16));
    let mut has_zip64 = false;
    if pos >= 20 && u32_le(data, pos - 20) == SIG_ZIP64_LOC {
        has_zip64 = true;
        let z64_u64 = u64_le(data, pos - 12);
        if z64_u64.saturating_add(56) > data.len() as u64 {
            return Err(ArchiveError::corrupt(
                LAYER,
                (pos - 12) as u64,
                "ZIP64 EOCD offset out of bounds",
            ));
        }
        let z64_off = z64_u64 as usize;
        if u32_le(data, z64_off) != SIG_ZIP64_EOCD {
            return Err(ArchiveError::corrupt(
                LAYER,
                z64_off as u64,
                "invalid ZIP64 EOCD signature",
            ));
        }
        cd_entries = u64_le(data, z64_off + 32);
        cd_size = u64_le(data, z64_off + 40);
        cd_offset = u64_le(data, z64_off + 48);
    }
    if !has_zip64
        && (cd_entries == u64::from(u16::MAX)
            || cd_size == u64::from(u32::MAX)
            || cd_offset == u64::from(u32::MAX))
    {
        return Err(ArchiveError::corrupt(
            LAYER,
            pos as u64,
            "unresolved ZIP64 EOCD sentinel",
        ));
    }
    Ok((pos, cd_entries, cd_size, cd_offset))
}

fn apply_zip64_extra(
    extra: &[u8],
    uncomp: &mut u64,
    comp: &mut u64,
    local_off: &mut u64,
) -> Result<(), ArchiveError> {
    let mut need_u = *uncomp == u64::from(u32::MAX);
    let mut need_c = *comp == u64::from(u32::MAX);
    let mut need_o = *local_off == u64::from(u32::MAX);
    let mut p = 0_usize;
    while p + 4 <= extra.len() {
        let tag = u16_le(extra, p);
        let sz = usize::from(u16_le(extra, p + 2));
        let body = extra
            .get(p + 4..p + 4 + sz)
            .ok_or(ArchiveError::Truncated {
                layer: LAYER,
                at: (p + 4) as u64,
            })?;
        if tag == 0x0001 {
            let mut ep = 0_usize;
            if need_u && ep + 8 <= body.len() {
                *uncomp = u64_le(body, ep);
                ep += 8;
                need_u = false;
            }
            if need_c && ep + 8 <= body.len() {
                *comp = u64_le(body, ep);
                ep += 8;
                need_c = false;
            }
            if need_o && ep + 8 <= body.len() {
                *local_off = u64_le(body, ep);
                need_o = false;
            }
            break;
        }
        p += 4 + sz;
    }
    if need_u || need_c || need_o {
        return Err(ArchiveError::corrupt(
            LAYER,
            0,
            "unresolved ZIP64 extra field sentinel",
        ));
    }
    Ok(())
}

fn parse_cd_entry(
    data: &[u8],
    pos: usize,
    eocd_pos: usize,
) -> Result<(CdEntry, usize), ArchiveError> {
    if pos + 46 > eocd_pos || u32_le(data, pos) != SIG_CD {
        return Err(ArchiveError::corrupt(
            LAYER,
            pos as u64,
            "invalid ZIP central directory entry",
        ));
    }
    let cd = &data[pos..pos + 46];
    if (u16_le(cd, 8) & 0x0041) != 0 {
        return Err(ArchiveError::EncryptedArchive { layer: LAYER });
    }
    let method = u16_le(cd, 10);
    let crc32 = u32_le(cd, 16);
    let mut comp_size = u64::from(u32_le(cd, 20));
    let mut uncomp_size = u64::from(u32_le(cd, 24));
    let name_len = usize::from(u16_le(cd, 28));
    let extra_len = usize::from(u16_le(cd, 30));
    let comment_len = usize::from(u16_le(cd, 32));
    let mut local_offset = u64::from(u32_le(cd, 42));
    let name_start = pos + 46;
    let name_end = name_start + name_len;
    let extra_end = name_end + extra_len;
    let next_pos = extra_end + comment_len;
    if next_pos > eocd_pos {
        return Err(ArchiveError::truncated(LAYER, name_start as u64));
    }
    let raw_name = std::str::from_utf8(&data[name_start..name_end])
        .map_err(|_| ArchiveError::corrupt(LAYER, name_start as u64, "non-UTF-8 ZIP entry path"))?;
    apply_zip64_extra(
        &data[name_end..extra_end],
        &mut uncomp_size,
        &mut comp_size,
        &mut local_offset,
    )?;
    let kind = if raw_name.ends_with('/') {
        EntryKind::Directory
    } else {
        EntryKind::File
    };
    let norm_path = normalize_archive_path(raw_name)?;
    Ok((
        CdEntry {
            path: norm_path,
            kind,
            method,
            crc32,
            comp_size,
            uncomp_size,
            local_offset,
        },
        next_pos,
    ))
}

fn parse_central_directory(
    data: &[u8],
    limits: &ArchiveLimits,
) -> Result<Vec<CdEntry>, ArchiveError> {
    let (eocd_pos, cd_count, cd_size, cd_off_u64) = locate_eocd(data)?;
    if cd_count > limits.max_entry_count as u64 {
        return Err(ArchiveError::EntryCountExceeded {
            layer: LAYER,
            limit: limits.max_entry_count,
        });
    }
    let count = cd_count as usize;
    let cd_end_u64 = cd_off_u64.saturating_add(cd_size);
    if cd_off_u64 > eocd_pos as u64 || cd_end_u64 > eocd_pos as u64 {
        return Err(ArchiveError::corrupt(
            LAYER,
            cd_off_u64,
            "central directory range out of bounds",
        ));
    }
    let cd_end = cd_end_u64 as usize;
    let mut pos = cd_off_u64 as usize;
    let mut entries = Vec::with_capacity(count);
    for _ in 0..count {
        let (entry, next_pos) = parse_cd_entry(data, pos, cd_end)?;
        entries.push(entry);
        pos = next_pos;
    }
    if pos != cd_end {
        return Err(ArchiveError::corrupt(
            LAYER,
            pos as u64,
            "central directory size mismatch",
        ));
    }
    Ok(entries)
}

fn extract_cd_entry(
    data: &[u8],
    cd: &CdEntry,
    limits: &ArchiveLimits,
) -> Result<Vec<u8>, ArchiveError> {
    if cd.kind == EntryKind::Directory {
        return Ok(Vec::new());
    }
    if cd.local_offset > data.len() as u64 {
        return Err(ArchiveError::corrupt(
            LAYER,
            cd.local_offset,
            "local header offset OOB",
        ));
    }
    let loff = cd.local_offset as usize;
    if loff.saturating_add(30) > data.len() || u32_le(data, loff) != SIG_LOCAL {
        return Err(ArchiveError::corrupt(
            LAYER,
            loff as u64,
            "invalid ZIP local file header",
        ));
    }
    let lfh = &data[loff..loff + 30];
    if (u16_le(lfh, 6) & 0x0041) != 0 {
        return Err(ArchiveError::EncryptedArchive { layer: LAYER });
    }
    let data_start = loff
        .saturating_add(30)
        .saturating_add(usize::from(u16_le(lfh, 26)))
        .saturating_add(usize::from(u16_le(lfh, 28)));
    let end = data_start.saturating_add(cd.comp_size.min(data.len() as u64 + 1) as usize);
    let comp = data.get(data_start..end).ok_or(ArchiveError::Truncated {
        layer: LAYER,
        at: data_start as u64,
    })?;
    limits.check_output(LAYER, comp.len() as u64, cd.uncomp_size)?;
    let entry_limits = ArchiveLimits {
        max_uncompressed_bytes: limits.max_uncompressed_bytes.min(cd.uncomp_size),
        max_entry_count: limits.max_entry_count,
        max_compression_ratio: limits.max_compression_ratio,
    };
    let out = match cd.method {
        0 => {
            if comp.len() as u64 != cd.uncomp_size {
                return Err(ArchiveError::corrupt(
                    LAYER,
                    data_start as u64,
                    "ZIP stored size mismatch",
                ));
            }
            comp.to_vec()
        }
        8 => inflate_raw(comp, &entry_limits)?,
        other => {
            return Err(ArchiveError::UnsupportedMethod {
                layer: LAYER,
                method: u32::from(other),
            });
        }
    };
    if out.len() as u64 != cd.uncomp_size {
        return Err(ArchiveError::corrupt(
            LAYER,
            data_start as u64,
            "ZIP uncompressed size mismatch",
        ));
    }
    let actual_crc = crc32_ieee(&out);
    if actual_crc != cd.crc32 {
        return Err(ArchiveError::CorruptChecksum {
            layer: LAYER,
            expected: u64::from(cd.crc32),
            actual: u64::from(actual_crc),
        });
    }
    Ok(out)
}

/// Decodes and verifies all entries in a PKZIP archive under `limits`.
pub fn zip_decode(data: &[u8], limits: &ArchiveLimits) -> Result<Vec<ArchiveEntry>, ArchiveError> {
    let cds = parse_central_directory(data, limits)?;
    let mut entries = Vec::with_capacity(cds.len());
    let mut total_uncomp = 0_u64;
    for cd in cds {
        let rem = ArchiveLimits {
            max_uncompressed_bytes: limits.max_uncompressed_bytes.saturating_sub(total_uncomp),
            max_entry_count: limits.max_entry_count,
            max_compression_ratio: limits.max_compression_ratio,
        };
        let payload = extract_cd_entry(data, &cd, &rem)?;
        total_uncomp = total_uncomp.saturating_add(payload.len() as u64);
        limits.check_output(LAYER, data.len() as u64, total_uncomp)?;
        entries.push(ArchiveEntry {
            path: cd.path,
            kind: cd.kind,
            data: payload,
        });
    }
    Ok(entries)
}

pub(super) fn checked_zip_u16(val: usize, why: &'static str) -> Result<u16, ArchiveError> {
    if val > usize::from(u16::MAX) {
        return Err(ArchiveError::corrupt(LAYER, val as u64, why));
    }
    Ok(val as u16)
}

pub(super) fn checked_zip_u32(val: usize, why: &'static str) -> Result<u32, ArchiveError> {
    if val >= u32::MAX as usize {
        return Err(ArchiveError::corrupt(LAYER, val as u64, why));
    }
    Ok(val as u32)
}

/// Builds a canonical deterministic PKZIP archive (`mtime=0`, UTF-8 flag set).
pub fn zip_encode(entries: &[ArchiveEntry], method: ZipMethod) -> Result<Vec<u8>, ArchiveError> {
    if entries.len() >= usize::from(u16::MAX) {
        return Err(ArchiveError::corrupt(
            LAYER,
            entries.len() as u64,
            "ZIP entry count reaches ZIP64 sentinel",
        ));
    }
    let count = checked_zip_u16(entries.len(), "ZIP entry count exceeds u16::MAX")?;
    let cd_est: usize = entries.iter().map(|e| 47 + e.path.len()).sum();
    let stored = method == ZipMethod::Stored;
    let data_est = |n: usize| if stored { n } else { n / 2 };
    let out_est: usize = entries
        .iter()
        .map(|e| 31 + e.path.len() + data_est(e.data.len()))
        .sum::<usize>()
        + cd_est
        + 22;
    let mut out = Vec::with_capacity(out_est);
    let mut cd_buf = Vec::with_capacity(cd_est);
    for entry in entries {
        let norm = normalize_archive_path(&entry.path)?;
        let wire_name = if entry.kind == EntryKind::Directory {
            format!("{norm}/")
        } else {
            norm
        };
        let name_bytes = wire_name.as_bytes();
        let name_len = checked_zip_u16(name_bytes.len(), "ZIP entry path exceeds u16::MAX")?;
        let raw = if entry.kind == EntryKind::File {
            entry.data.as_slice()
        } else {
            &[]
        };
        let crc = crc32_ieee(raw);
        let (eff_method, payload): (u16, Cow<'_, [u8]>) =
            if entry.kind == EntryKind::Directory || method == ZipMethod::Stored {
                (0_u16, Cow::Borrowed(raw))
            } else {
                (8_u16, Cow::Owned(deflate_raw(raw)))
            };
        let local_off = checked_zip_u32(out.len(), "ZIP local offset exceeds u32::MAX")?;
        let comp_len = checked_zip_u32(payload.len(), "ZIP compressed size exceeds u32::MAX")?;
        let raw_len = checked_zip_u32(raw.len(), "ZIP uncompressed size exceeds u32::MAX")?;
        write_zip_entry_headers(
            &mut out,
            &mut cd_buf,
            eff_method,
            crc,
            comp_len,
            raw_len,
            name_len,
            local_off,
            name_bytes,
            &payload,
        );
    }
    let cd_offset = checked_zip_u32(out.len(), "ZIP central directory offset exceeds u32::MAX")?;
    let cd_size = checked_zip_u32(cd_buf.len(), "ZIP central directory size exceeds u32::MAX")?;
    out.extend_from_slice(&cd_buf);
    out.extend_from_slice(&SIG_EOCD.to_le_bytes());
    out.extend_from_slice(&0_u16.to_le_bytes());
    out.extend_from_slice(&0_u16.to_le_bytes());
    out.extend_from_slice(&count.to_le_bytes());
    out.extend_from_slice(&count.to_le_bytes());
    out.extend_from_slice(&cd_size.to_le_bytes());
    out.extend_from_slice(&cd_offset.to_le_bytes());
    out.extend_from_slice(&0_u16.to_le_bytes());
    Ok(out)
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal ZIP local + central header writer"
)]
fn write_zip_entry_headers(
    out: &mut Vec<u8>,
    cd_buf: &mut Vec<u8>,
    eff_method: u16,
    crc: u32,
    comp_len: u32,
    raw_len: u32,
    name_len: u16,
    local_off: u32,
    name_bytes: &[u8],
    payload: &[u8],
) {
    out.extend_from_slice(&SIG_LOCAL.to_le_bytes());
    out.extend_from_slice(&20_u16.to_le_bytes()); // version needed
    out.extend_from_slice(&0x0800_u16.to_le_bytes()); // UTF-8 bit 11
    out.extend_from_slice(&eff_method.to_le_bytes());
    out.extend_from_slice(&0_u32.to_le_bytes()); // mtime/mdate = 0
    out.extend_from_slice(&crc.to_le_bytes());
    out.extend_from_slice(&comp_len.to_le_bytes());
    out.extend_from_slice(&raw_len.to_le_bytes());
    out.extend_from_slice(&name_len.to_le_bytes());
    out.extend_from_slice(&0_u16.to_le_bytes()); // extra len
    out.extend_from_slice(name_bytes);
    out.extend_from_slice(payload);

    cd_buf.extend_from_slice(&SIG_CD.to_le_bytes());
    cd_buf.extend_from_slice(&20_u16.to_le_bytes()); // version made by
    cd_buf.extend_from_slice(&20_u16.to_le_bytes()); // version needed
    cd_buf.extend_from_slice(&0x0800_u16.to_le_bytes()); // UTF-8 bit 11
    cd_buf.extend_from_slice(&eff_method.to_le_bytes());
    cd_buf.extend_from_slice(&0_u32.to_le_bytes());
    cd_buf.extend_from_slice(&crc.to_le_bytes());
    cd_buf.extend_from_slice(&comp_len.to_le_bytes());
    cd_buf.extend_from_slice(&raw_len.to_le_bytes());
    cd_buf.extend_from_slice(&name_len.to_le_bytes());
    cd_buf.extend_from_slice(&0_u16.to_le_bytes()); // extra len
    cd_buf.extend_from_slice(&0_u16.to_le_bytes()); // comment len
    cd_buf.extend_from_slice(&0_u16.to_le_bytes()); // disk start
    cd_buf.extend_from_slice(&0_u16.to_le_bytes()); // internal attrs
    cd_buf.extend_from_slice(&0_u32.to_le_bytes()); // external attrs
    cd_buf.extend_from_slice(&local_off.to_le_bytes());
    cd_buf.extend_from_slice(name_bytes);
}
