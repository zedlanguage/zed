//! Pure safe-Rust RAR4 (`Rar!\x1a\x07\x00`) & RAR5 (`Rar!\x1a\x07\x01\x00`)
//! container header parser and canonical RAR5 archive builder.

#![forbid(unsafe_code)]

use super::crc::crc32_ieee;
use super::limits::{
    ArchiveError, ArchiveLimits, normalize_archive_path, read_u32_le, u16_le, u32_le,
};
use super::rar5_lzss::{rar5_compress_lzss, rar5_decompress_lzss};
use super::{ArchiveEntry, EntryKind};

const LAYER: &str = "rar";
/// 7-byte RAR4 container signature.
pub const RAR4_MAGIC: [u8; 7] = [b'R', b'a', b'r', b'!', 0x1a, 0x07, 0x00];
/// 8-byte RAR5 container signature.
pub const RAR5_MAGIC: [u8; 8] = [b'R', b'a', b'r', b'!', 0x1a, 0x07, 0x01, 0x00];

/// Compression method used when building canonical RAR5 archives.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RarMethod {
    /// Stored uncompressed entry (`method = 0`).
    Stored = 0,
    /// RAR5 general LZSS + canonical Huffman compressed entry (`method = 1`).
    LzssHuffman = 1,
}

fn rar_corrupt(at: usize, why: &'static str) -> ArchiveError {
    ArchiveError::corrupt(LAYER, at as u64, why)
}

pub(super) fn read_vint(data: &[u8], pos: &mut usize) -> Result<u64, ArchiveError> {
    let mut val = 0_u64;
    for shift in (0..70).step_by(7) {
        let b = *data.get(*pos).ok_or(ArchiveError::Truncated {
            layer: LAYER,
            at: *pos as u64,
        })?;
        *pos += 1;
        if shift == 63 && (b & 0x7e) != 0 {
            return Err(rar_corrupt(*pos - 1, "RAR5 vint overflowed u64"));
        }
        val |= u64::from(b & 0x7f) << shift;
        if (b & 0x80) == 0 {
            return Ok(val);
        }
    }
    Err(rar_corrupt(*pos, "RAR5 vint exceeded 10 bytes"))
}

pub(super) fn write_vint(mut val: u64, out: &mut Vec<u8>) {
    while val >= 0x80 {
        out.push(((val & 0x7f) as u8) | 0x80);
        val >>= 7;
    }
    out.push(val as u8);
}

pub(super) fn rar5_extra_has_encryption(extra: &[u8]) -> Result<bool, ArchiveError> {
    let mut pos = 0_usize;
    while pos < extra.len() {
        let sz_raw = read_vint(extra, &mut pos)?;
        let remaining = (extra.len() - pos) as u64;
        if sz_raw > remaining {
            return Err(ArchiveError::Truncated {
                layer: LAYER,
                at: pos as u64,
            });
        }
        let end = pos + (sz_raw as usize);
        let record = &extra[pos..end];
        let mut rpos = 0_usize;
        if read_vint(record, &mut rpos)? == 1 {
            return Ok(true);
        }
        pos = end;
    }
    Ok(false)
}

fn unpack_rar5_payload(
    method: u32,
    payload: &[u8],
    unp_size: u64,
    expected_fcrc: Option<u32>,
    total_in: u64,
    total_uncomp: &mut u64,
    limits: &ArchiveLimits,
) -> Result<Vec<u8>, ArchiveError> {
    let rem = ArchiveLimits {
        max_uncompressed_bytes: limits.max_uncompressed_bytes.saturating_sub(*total_uncomp),
        max_entry_count: limits.max_entry_count,
        max_compression_ratio: limits.max_compression_ratio,
    };
    rem.check_output(LAYER, payload.len() as u64, unp_size)?;
    let unpacked = match method {
        0 => {
            if payload.len() as u64 != unp_size {
                return Err(rar_corrupt(0, "RAR5 stored size mismatch"));
            }
            payload.to_vec()
        }
        1..=5 => rar5_decompress_lzss(payload, unp_size as usize, &rem)?,
        other => {
            return Err(ArchiveError::UnsupportedMethod {
                layer: LAYER,
                method: other,
            });
        }
    };
    if unpacked.len() as u64 != unp_size {
        return Err(rar_corrupt(0, "RAR5 uncompressed size mismatch"));
    }
    if let Some(fcrc) = expected_fcrc {
        let actual = crc32_ieee(&unpacked);
        if actual != fcrc {
            return Err(ArchiveError::CorruptChecksum {
                layer: LAYER,
                expected: u64::from(fcrc),
                actual: u64::from(actual),
            });
        }
    }
    *total_uncomp = total_uncomp.saturating_add(unpacked.len() as u64);
    limits.check_output(LAYER, total_in, *total_uncomp)?;
    Ok(unpacked)
}

pub(super) fn parse_rar5_file_entry(
    hdr: &[u8],
    total_in: u64,
    mut hpos: usize,
    extra_size: usize,
    payload: &[u8],
    total_uncomp: &mut u64,
    limits: &ArchiveLimits,
) -> Result<ArchiveEntry, ArchiveError> {
    let fflags = read_vint(hdr, &mut hpos)?;
    let unp_size = read_vint(hdr, &mut hpos)?;
    let _attrs = read_vint(hdr, &mut hpos)?;
    if (fflags & 2) != 0 {
        let _mtime = read_u32_le(hdr, hpos, LAYER)?;
        hpos += 4;
    }
    let expected_fcrc = if (fflags & 4) != 0 {
        let c = read_u32_le(hdr, hpos, LAYER)?;
        hpos += 4;
        Some(c)
    } else {
        None
    };
    if expected_fcrc.is_none() && (fflags & 1) == 0 && unp_size > 0 {
        return Err(rar_corrupt(
            hpos,
            "RAR5 file has neither CRC32 nor a supported hash",
        ));
    }
    let method = ((read_vint(hdr, &mut hpos)? >> 7) & 7) as u32;
    let _host_os = read_vint(hdr, &mut hpos)?;
    let name_len_u64 = read_vint(hdr, &mut hpos)?;
    let extra_start = hdr.len() - extra_size;
    if name_len_u64 > extra_start.saturating_sub(hpos) as u64 {
        return Err(rar_corrupt(
            hpos,
            "RAR5 file header name/extra out of bounds",
        ));
    }
    let name_end = hpos + (name_len_u64 as usize);
    let name_bytes = &hdr[hpos..name_end];
    if extra_size > 0 && rar5_extra_has_encryption(&hdr[extra_start..])? {
        return Err(ArchiveError::EncryptedArchive { layer: LAYER });
    }
    let raw_name = std::str::from_utf8(name_bytes)
        .map_err(|_| rar_corrupt(hpos, "non-UTF-8 RAR5 entry path"))?;
    let norm = normalize_archive_path(raw_name)?;
    let is_dir = (fflags & 1) != 0;
    let file_data = if is_dir {
        Vec::new()
    } else {
        unpack_rar5_payload(
            method,
            payload,
            unp_size,
            expected_fcrc,
            total_in,
            total_uncomp,
            limits,
        )?
    };
    Ok(ArchiveEntry {
        path: norm,
        kind: if is_dir {
            EntryKind::Directory
        } else {
            EntryKind::File
        },
        data: file_data,
    })
}

fn decode_rar5(data: &[u8], limits: &ArchiveLimits) -> Result<Vec<ArchiveEntry>, ArchiveError> {
    let mut pos = RAR5_MAGIC.len();
    let mut entries = Vec::new();
    let mut total_uncomp = 0_u64;
    while pos < data.len() {
        let expected_hcrc = read_u32_le(data, pos, LAYER)?;
        let crc_start = pos + 4;
        let mut hpos = crc_start;
        let hdr_size_u64 = read_vint(data, &mut hpos)?;
        if hdr_size_u64 > (data.len() - hpos) as u64 {
            return Err(ArchiveError::Truncated {
                layer: LAYER,
                at: crc_start as u64,
            });
        }
        let hdr_end = hpos + (hdr_size_u64 as usize);
        let hdr_slice = &data[crc_start..hdr_end];
        let actual_hcrc = crc32_ieee(hdr_slice);
        if actual_hcrc != expected_hcrc {
            return Err(ArchiveError::CorruptChecksum {
                layer: LAYER,
                expected: u64::from(expected_hcrc),
                actual: u64::from(actual_hcrc),
            });
        }
        let hdr = &data[..hdr_end];
        let htype = read_vint(hdr, &mut hpos)?;
        let hflags = read_vint(hdr, &mut hpos)?;
        let extra_u64 = if (hflags & 1) != 0 {
            read_vint(hdr, &mut hpos)?
        } else {
            0
        };
        let data_u64 = if (hflags & 2) != 0 {
            read_vint(hdr, &mut hpos)?
        } else {
            0
        };
        if extra_u64 > hdr.len().saturating_sub(hpos) as u64 {
            return Err(rar_corrupt(hpos, "RAR5 extra area exceeds header"));
        }
        if data_u64 > (data.len() - hdr_end) as u64 {
            return Err(ArchiveError::Truncated {
                layer: LAYER,
                at: hdr_end as u64,
            });
        }
        let extra_size = extra_u64 as usize;
        let data_end = hdr_end + (data_u64 as usize);
        let payload = &data[hdr_end..data_end];
        pos = data_end;
        match htype {
            4 => return Err(ArchiveError::EncryptedArchive { layer: LAYER }),
            5 => break,
            2 => {
                limits.check_entries(LAYER, entries.len() + 1)?;
                entries.push(parse_rar5_file_entry(
                    hdr,
                    data.len() as u64,
                    hpos,
                    extra_size,
                    payload,
                    &mut total_uncomp,
                    limits,
                )?);
            }
            _ => continue,
        }
    }
    Ok(entries)
}

fn rar4_file_sizes(
    hdr: &[u8],
    pos: usize,
    hflags: u16,
) -> Result<(usize, u64, usize), ArchiveError> {
    let large = (hflags & 0x0100) != 0;
    let name_off = if large { 40 } else { 32 };
    if hdr.len() < name_off {
        return Err(rar_corrupt(pos, "RAR4 file header too small"));
    }
    let mut pack = u64::from(u32_le(hdr, 7));
    let mut unp = u64::from(u32_le(hdr, 11));
    if large {
        pack |= u64::from(u32_le(hdr, 32)) << 32;
        unp |= u64::from(u32_le(hdr, 36)) << 32;
    }
    let Ok(pack_usize) = usize::try_from(pack) else {
        return Err(ArchiveError::Truncated {
            layer: LAYER,
            at: (pos + hdr.len()) as u64,
        });
    };
    Ok((pack_usize, unp, name_off))
}

fn parse_rar4_file(
    data: &[u8],
    pos: usize,
    hflags: u16,
    hsize: usize,
    total_uncomp: &mut u64,
    limits: &ArchiveLimits,
) -> Result<(ArchiveEntry, usize), ArchiveError> {
    if (hflags & 0x0004) != 0 {
        return Err(ArchiveError::EncryptedArchive { layer: LAYER });
    }
    let hdr = &data[pos..pos + hsize];
    let (pack_size, unp_size, name_off) = rar4_file_sizes(hdr, pos, hflags)?;
    let file_crc = u32_le(hdr, 16);
    let method = hdr[25];
    let name_len = usize::from(u16_le(hdr, 26));
    let name_slice = hdr
        .get(name_off..name_off.saturating_add(name_len))
        .ok_or_else(|| rar_corrupt(pos + name_off, "RAR4 filename exceeds header size"))?;
    let raw_name = std::str::from_utf8(name_slice)
        .map_err(|_| rar_corrupt(pos + name_off, "non-UTF-8 RAR4 path"))?;
    let norm = normalize_archive_path(raw_name)?;
    let data_start = pos + hsize;
    let payload = data
        .get(data_start..data_start.saturating_add(pack_size))
        .ok_or(ArchiveError::Truncated {
            layer: LAYER,
            at: data_start as u64,
        })?;
    let is_dir = (hflags & 0x00e0) == 0x00e0;
    let file_data = if is_dir {
        Vec::new()
    } else {
        if method != 0x30 {
            return Err(ArchiveError::UnsupportedMethod {
                layer: LAYER,
                method: u32::from(method),
            });
        }
        if pack_size as u64 != unp_size {
            return Err(rar_corrupt(data_start, "RAR4 stored size mismatch"));
        }
        limits.check_output(
            LAYER,
            data.len() as u64,
            total_uncomp.saturating_add(unp_size),
        )?;
        let actual = crc32_ieee(payload);
        if actual != file_crc {
            return Err(ArchiveError::CorruptChecksum {
                layer: LAYER,
                expected: u64::from(file_crc),
                actual: u64::from(actual),
            });
        }
        *total_uncomp = total_uncomp.saturating_add(payload.len() as u64);
        payload.to_vec()
    };
    Ok((
        ArchiveEntry {
            path: norm,
            kind: if is_dir {
                EntryKind::Directory
            } else {
                EntryKind::File
            },
            data: file_data,
        },
        data_start + pack_size,
    ))
}

fn skip_rar4_other(
    data: &[u8],
    pos: usize,
    hflags: u16,
    hsize: usize,
) -> Result<usize, ArchiveError> {
    let add = if (hflags & 0x8000) != 0 {
        if hsize < 11 {
            return Err(rar_corrupt(pos, "RAR4 LONG_BLOCK header < 11 bytes"));
        }
        u32_le(data, pos + 7) as usize
    } else {
        0
    };
    let next = pos.saturating_add(hsize).saturating_add(add);
    if next > data.len() {
        return Err(ArchiveError::Truncated {
            layer: LAYER,
            at: (pos + hsize) as u64,
        });
    }
    Ok(next)
}

fn decode_rar4(data: &[u8], limits: &ArchiveLimits) -> Result<Vec<ArchiveEntry>, ArchiveError> {
    let mut pos = RAR4_MAGIC.len();
    let mut entries = Vec::new();
    let mut total_uncomp = 0_u64;
    while pos < data.len() {
        if pos + 7 > data.len() {
            return Err(ArchiveError::truncated(LAYER, pos as u64));
        }
        let expected_hcrc = u16_le(data, pos);
        let htype = data[pos + 2];
        let hflags = u16_le(data, pos + 3);
        let hsize = usize::from(u16_le(data, pos + 5));
        if hsize < 7 || pos + hsize > data.len() {
            return Err(ArchiveError::Truncated {
                layer: LAYER,
                at: pos as u64,
            });
        }
        let actual_hcrc = (crc32_ieee(&data[pos + 2..pos + hsize]) & 0xffff) as u16;
        if actual_hcrc != expected_hcrc {
            return Err(ArchiveError::CorruptChecksum {
                layer: LAYER,
                expected: u64::from(expected_hcrc),
                actual: u64::from(actual_hcrc),
            });
        }
        match htype {
            0x73 => {
                if (hflags & 0x0080) != 0 {
                    return Err(ArchiveError::EncryptedArchive { layer: LAYER });
                }
                pos += hsize;
            }
            0x7b => break,
            0x74 => {
                limits.check_entries(LAYER, entries.len() + 1)?;
                let (entry, next_pos) =
                    parse_rar4_file(data, pos, hflags, hsize, &mut total_uncomp, limits)?;
                entries.push(entry);
                pos = next_pos;
            }
            _ => pos = skip_rar4_other(data, pos, hflags, hsize)?,
        }
    }
    Ok(entries)
}

/// Decodes a RAR4 or RAR5 container archive under `limits`.
pub fn rar_decode(data: &[u8], limits: &ArchiveLimits) -> Result<Vec<ArchiveEntry>, ArchiveError> {
    if data.starts_with(&RAR5_MAGIC) {
        decode_rar5(data, limits)
    } else if data.starts_with(&RAR4_MAGIC) {
        decode_rar4(data, limits)
    } else {
        Err(rar_corrupt(0, "invalid RAR4/RAR5 magic"))
    }
}

fn push_rar5_block(htype: u64, hflags: u64, body: &[u8], data: &[u8], out: &mut Vec<u8>) {
    let mut inner = Vec::new();
    write_vint(htype, &mut inner);
    write_vint(hflags, &mut inner);
    if (hflags & 2) != 0 {
        write_vint(data.len() as u64, &mut inner);
    }
    inner.extend_from_slice(body);
    let mut sized = Vec::new();
    write_vint(inner.len() as u64, &mut sized);
    sized.extend_from_slice(&inner);
    let crc = crc32_ieee(&sized);
    out.extend_from_slice(&crc.to_le_bytes());
    out.extend_from_slice(&sized);
    out.extend_from_slice(data);
}

/// Builds a deterministic canonical RAR5 archive (Stored or LZSS/Huffman compressed).
pub fn rar5_encode(entries: &[ArchiveEntry], method: RarMethod) -> Result<Vec<u8>, ArchiveError> {
    let mut out = Vec::new();
    out.extend_from_slice(&RAR5_MAGIC);
    push_rar5_block(1, 0, &[0], &[], &mut out);
    for entry in entries {
        let norm = normalize_archive_path(&entry.path)?;
        let is_dir = entry.kind == EntryKind::Directory;
        let raw: &[u8] = if is_dir { &[] } else { &entry.data };
        let (m_code, packed) = if is_dir || method == RarMethod::Stored || raw.is_empty() {
            (0_u64, raw.to_vec())
        } else {
            (1_u64, rar5_compress_lzss(raw))
        };
        let fflags = if is_dir { 1_u64 } else { 4_u64 };
        let mut body = Vec::new();
        write_vint(fflags, &mut body);
        write_vint(raw.len() as u64, &mut body);
        write_vint(0, &mut body);
        if !is_dir {
            body.extend_from_slice(&crc32_ieee(raw).to_le_bytes());
        }
        write_vint(m_code << 7, &mut body);
        write_vint(1, &mut body);
        write_vint(norm.len() as u64, &mut body);
        body.extend_from_slice(norm.as_bytes());
        let hflags = if is_dir { 0 } else { 2 };
        push_rar5_block(2, hflags, &body, &packed, &mut out);
    }
    push_rar5_block(5, 0, &[0], &[], &mut out);
    Ok(out)
}
