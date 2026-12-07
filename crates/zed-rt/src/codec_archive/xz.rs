//! Pure safe-Rust `.xz` Stream Format v1.0.4 wrapping codec:
//! - Liberally accepts concatenated multi-stream `.xz` files and 4-byte stream padding.
//! - Verifies all four `.xz` check types (`None`, `CRC32`, `CRC64`, `SHA256`),
//!   header/index/footer CRC-32s, and block sizes.
//! - Strictly emits canonical `.xz` streams with CRC-64 check (`0x04`) and LZMA2 filter.

#![forbid(unsafe_code)]

use super::crc::{crc32_ieee, crc64_xz, sha256};
use super::limits::{ArchiveError, ArchiveLimits, read_u32_le, u32_le, u64_le};
use super::lzma::lzma2_decode_with_consumed;
use super::lzma_enc::lzma2_encode;

const LAYER: &str = "xz";
const XZ_MAGIC: [u8; 6] = [0xfd, b'7', b'z', b'X', b'Z', 0x00];
const XZ_FOOTER_MAGIC: [u8; 2] = *b"YZ";
const FILTER_LZMA2: u64 = 0x21;

pub(super) fn decode_vli(data: &[u8], pos: &mut usize) -> Result<u64, ArchiveError> {
    let mut val = 0_u64;
    for shift in (0..63).step_by(7) {
        let b = *data.get(*pos).ok_or(ArchiveError::Truncated {
            layer: LAYER,
            at: *pos as u64,
        })?;
        *pos += 1;
        val |= u64::from(b & 0x7f) << shift;
        if (b & 0x80) == 0 {
            return Ok(val);
        }
    }
    Err(ArchiveError::CorruptData {
        layer: LAYER,
        at: *pos as u64,
        why: "xz VLI exceeded 9 bytes",
    })
}

fn encode_vli(mut val: u64, out: &mut Vec<u8>) {
    while val >= 0x80 {
        out.push(((val & 0x7f) as u8) | 0x80);
        val >>= 7;
    }
    out.push(val as u8);
}

#[derive(Clone, Copy)]
enum XzCheck {
    None,
    Crc32,
    Crc64,
    Sha256,
}

impl XzCheck {
    fn from_flag(check_type: u8) -> Result<Self, ArchiveError> {
        match check_type {
            0x00 => Ok(Self::None),
            0x01 => Ok(Self::Crc32),
            0x04 => Ok(Self::Crc64),
            0x0a => Ok(Self::Sha256),
            other => Err(ArchiveError::UnsupportedMethod {
                layer: LAYER,
                method: u32::from(other),
            }),
        }
    }

    const fn size(self) -> usize {
        match self {
            Self::None => 0,
            Self::Crc32 => 4,
            Self::Crc64 => 8,
            Self::Sha256 => 32,
        }
    }

    fn verify(self, payload: &[u8], expected_slice: &[u8]) -> Result<(), ArchiveError> {
        match self {
            Self::None => Ok(()),
            Self::Crc32 => {
                let expected = u32_le(expected_slice, 0);
                let actual = crc32_ieee(payload);
                if actual != expected {
                    return Err(ArchiveError::bad_crc(
                        LAYER,
                        u64::from(expected),
                        u64::from(actual),
                    ));
                }
                Ok(())
            }
            Self::Crc64 => {
                let expected = u64_le(expected_slice, 0);
                let actual = crc64_xz(payload);
                if actual != expected {
                    return Err(ArchiveError::bad_crc(LAYER, expected, actual));
                }
                Ok(())
            }
            Self::Sha256 => {
                let actual = sha256(payload);
                if actual.as_slice() != expected_slice {
                    return Err(ArchiveError::bad_crc(
                        LAYER,
                        u64_le(expected_slice, 0),
                        u64_le(&actual, 0),
                    ));
                }
                Ok(())
            }
        }
    }
}

fn check_zero_pad(
    data: &[u8],
    start: usize,
    len: usize,
    why: &'static str,
) -> Result<(), ArchiveError> {
    let slice = data
        .get(start..start + len)
        .ok_or(ArchiveError::Truncated {
            layer: LAYER,
            at: start as u64,
        })?;
    if slice.iter().any(|&b| b != 0) {
        return Err(ArchiveError::corrupt(LAYER, start as u64, why));
    }
    Ok(())
}

fn parse_block_header(
    data: &[u8],
    start: usize,
) -> Result<(usize, Option<u64>, Option<u64>), ArchiveError> {
    let hdr_size = (usize::from(data[start]) + 1) * 4;
    let hdr_end = start.saturating_add(hdr_size);
    let hdr = data.get(start..hdr_end).ok_or(ArchiveError::Truncated {
        layer: LAYER,
        at: start as u64,
    })?;
    let expected_hcrc = u32_le(hdr, hdr_size - 4);
    let actual_hcrc = crc32_ieee(&hdr[..hdr_size - 4]);
    if actual_hcrc != expected_hcrc {
        return Err(ArchiveError::CorruptChecksum {
            layer: LAYER,
            expected: u64::from(expected_hcrc),
            actual: u64::from(actual_hcrc),
        });
    }
    let flags = hdr[1];
    if (flags & 0x3c) != 0 {
        return Err(ArchiveError::corrupt(
            LAYER,
            (start + 1) as u64,
            "non-zero reserved xz block flags",
        ));
    }
    let n_filters = usize::from(flags & 0x03) + 1;
    let mut hpos = 2_usize;
    let declared_comp = if (flags & 0x40) != 0 {
        Some(decode_vli(hdr, &mut hpos)?)
    } else {
        None
    };
    let declared_uncomp = if (flags & 0x80) != 0 {
        Some(decode_vli(hdr, &mut hpos)?)
    } else {
        None
    };
    if n_filters != 1 {
        return Err(ArchiveError::UnsupportedMethod {
            layer: LAYER,
            method: n_filters as u32,
        });
    }
    let filter_id = decode_vli(hdr, &mut hpos)?;
    let prop_len = decode_vli(hdr, &mut hpos)? as usize;
    if filter_id != FILTER_LZMA2 || prop_len != 1 || hpos + 1 > hdr_size - 4 {
        return Err(ArchiveError::UnsupportedMethod {
            layer: LAYER,
            method: filter_id as u32,
        });
    }
    if hdr[hpos] > 40 {
        return Err(ArchiveError::corrupt(
            LAYER,
            (start + hpos) as u64,
            "invalid LZMA2 dictionary size property",
        ));
    }
    check_zero_pad(
        hdr,
        hpos + 1,
        (hdr_size - 4) - (hpos + 1),
        "non-zero xz block header padding",
    )?;
    Ok((hdr_size, declared_comp, declared_uncomp))
}

fn decode_block(
    data: &[u8],
    start: usize,
    check: XzCheck,
    total_in: u64,
    out: &mut Vec<u8>,
    limits: &ArchiveLimits,
) -> Result<(usize, u64, u64), ArchiveError> {
    let (hdr_size, declared_comp, declared_uncomp) = parse_block_header(data, start)?;
    let hdr_end = start + hdr_size;
    let rem_limits = ArchiveLimits {
        max_uncompressed_bytes: limits
            .max_uncompressed_bytes
            .saturating_sub(out.len() as u64),
        max_entry_count: limits.max_entry_count,
        max_compression_ratio: limits.max_compression_ratio,
    };
    let (block_out, comp_used) =
        lzma2_decode_with_consumed(&data[hdr_end..], total_in, &rem_limits)?;
    if let Some(dc) = declared_comp
        && dc != comp_used as u64
    {
        return Err(ArchiveError::corrupt(
            LAYER,
            hdr_end as u64,
            "xz block compressed size mismatch",
        ));
    }
    if let Some(du) = declared_uncomp
        && du != block_out.len() as u64
    {
        return Err(ArchiveError::corrupt(
            LAYER,
            hdr_end as u64,
            "xz block uncompressed size mismatch",
        ));
    }
    let pad = (4 - (comp_used & 3)) & 3;
    check_zero_pad(data, hdr_end + comp_used, pad, "non-zero xz block padding")?;
    let check_start = hdr_end + comp_used + pad;
    let csize = check.size();
    let check_end = check_start.saturating_add(csize);
    let check_slice = data
        .get(check_start..check_end)
        .ok_or(ArchiveError::Truncated {
            layer: LAYER,
            at: check_start as u64,
        })?;
    check.verify(&block_out, check_slice)?;
    limits.check_output(LAYER, total_in, (out.len() + block_out.len()) as u64)?;
    out.extend_from_slice(&block_out);
    Ok((
        check_end,
        (hdr_size + comp_used + csize) as u64,
        block_out.len() as u64,
    ))
}

fn verify_index_and_footer(
    data: &[u8],
    idx_start: usize,
    stream_flags: [u8; 2],
    records: &[(u64, u64)],
) -> Result<usize, ArchiveError> {
    let mut pos = idx_start + 1;
    let rec_cnt = decode_vli(data, &mut pos)?;
    if rec_cnt != records.len() as u64 {
        return Err(ArchiveError::CorruptData {
            layer: LAYER,
            at: idx_start as u64,
            why: "xz index record count mismatch",
        });
    }
    for &(want_unpad, want_uncomp) in records {
        let got_unpad = decode_vli(data, &mut pos)?;
        let got_uncomp = decode_vli(data, &mut pos)?;
        if got_unpad != want_unpad || got_uncomp != want_uncomp {
            return Err(ArchiveError::CorruptData {
                layer: LAYER,
                at: pos as u64,
                why: "xz index record size mismatch",
            });
        }
    }
    let pad = (4 - ((pos - idx_start) & 3)) & 3;
    check_zero_pad(data, pos, pad, "non-zero xz index padding")?;
    pos += pad;
    let expected_icrc = read_u32_le(data, pos, LAYER)?;
    let actual_icrc = crc32_ieee(&data[idx_start..pos]);
    if actual_icrc != expected_icrc {
        return Err(ArchiveError::CorruptChecksum {
            layer: LAYER,
            expected: u64::from(expected_icrc),
            actual: u64::from(actual_icrc),
        });
    }
    pos += 4;
    let index_bytes = pos - idx_start;
    let footer = data
        .get(pos..pos.saturating_add(12))
        .ok_or(ArchiveError::Truncated {
            layer: LAYER,
            at: pos as u64,
        })?;
    if footer[10..12] != XZ_FOOTER_MAGIC {
        return Err(ArchiveError::CorruptData {
            layer: LAYER,
            at: (pos + 10) as u64,
            why: "invalid xz footer magic",
        });
    }
    let expected_fcrc = u32_le(footer, 0);
    let actual_fcrc = crc32_ieee(&footer[4..10]);
    if actual_fcrc != expected_fcrc {
        return Err(ArchiveError::bad_crc(
            LAYER,
            u64::from(expected_fcrc),
            u64::from(actual_fcrc),
        ));
    }
    let back_size = (u64::from(u32_le(footer, 4)) + 1) * 4;
    if back_size != index_bytes as u64 || footer[8..10] != stream_flags {
        return Err(ArchiveError::CorruptData {
            layer: LAYER,
            at: pos as u64,
            why: "xz footer backward size or flags mismatch",
        });
    }
    Ok(pos + 12)
}

/// Decodes a single or concatenated multi-stream `.xz` payload (with optional padding).
pub fn xz_decode(data: &[u8], limits: &ArchiveLimits) -> Result<Vec<u8>, ArchiveError> {
    if data.is_empty() {
        return Err(ArchiveError::Truncated {
            layer: LAYER,
            at: 0,
        });
    }
    let mut pos = 0_usize;
    let mut out = Vec::new();
    let total_in = data.len() as u64;
    while pos < data.len() {
        let hdr = data
            .get(pos..pos.saturating_add(12))
            .ok_or(ArchiveError::Truncated {
                layer: LAYER,
                at: pos as u64,
            })?;
        if hdr[0..6] != XZ_MAGIC {
            return Err(ArchiveError::CorruptData {
                layer: LAYER,
                at: pos as u64,
                why: "invalid xz header magic",
            });
        }
        let expected_hcrc = u32_le(hdr, 8);
        let actual_hcrc = crc32_ieee(&hdr[6..8]);
        if actual_hcrc != expected_hcrc {
            return Err(ArchiveError::CorruptChecksum {
                layer: LAYER,
                expected: u64::from(expected_hcrc),
                actual: u64::from(actual_hcrc),
            });
        }
        if hdr[6] != 0 || (hdr[7] & 0xf0) != 0 {
            return Err(ArchiveError::CorruptData {
                layer: LAYER,
                at: (pos + 6) as u64,
                why: "non-zero reserved xz stream flags",
            });
        }
        let stream_flags = [hdr[6], hdr[7]];
        let check = XzCheck::from_flag(hdr[7] & 0x0f)?;
        pos += 12;
        let mut records = Vec::new();
        loop {
            let ind = *data.get(pos).ok_or(ArchiveError::Truncated {
                layer: LAYER,
                at: pos as u64,
            })?;
            if ind == 0x00 {
                pos = verify_index_and_footer(data, pos, stream_flags, &records)?;
                break;
            }
            let (next_pos, unpad, uncomp) =
                decode_block(data, pos, check, total_in, &mut out, limits)?;
            records.push((unpad, uncomp));
            pos = next_pos;
        }
        while pos + 4 <= data.len() && data[pos..pos + 4] == [0, 0, 0, 0] {
            pos += 4;
        }
    }
    Ok(out)
}

/// Encodes `data` into a canonical `.xz` Stream Format v1.0.4 payload with CRC-64 check.
#[must_use]
pub fn xz_encode(data: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(data.len() / 2 + 64);
    let flags = [0x00_u8, 0x04_u8]; // CRC-64 check
    out.extend_from_slice(&XZ_MAGIC);
    out.extend_from_slice(&flags);
    out.extend_from_slice(&crc32_ieee(&flags).to_le_bytes());

    let mut records: Vec<(u64, u64)> = Vec::new();
    if !data.is_empty() {
        let payload = lzma2_encode(data);
        // 12-byte Block Header: size_code=2 -> (2+1)*4 = 12 bytes, 1 filter (LZMA2, dict=4 MiB = 0x16).
        let mut bhdr = [0_u8; 12];
        bhdr[0] = 2;
        bhdr[1] = 0x00; // 1 filter, no optional sizes
        bhdr[2] = 0x21; // LZMA2 filter ID
        bhdr[3] = 0x01; // properties len = 1
        bhdr[4] = 0x16; // dict size 4 MiB
        let hcrc = crc32_ieee(&bhdr[..8]);
        bhdr[8..12].copy_from_slice(&hcrc.to_le_bytes());
        out.extend_from_slice(&bhdr);
        out.extend_from_slice(&payload);
        let pad = (4 - (payload.len() & 3)) & 3;
        out.resize(out.len() + pad, 0);
        out.extend_from_slice(&crc64_xz(data).to_le_bytes());
        records.push(((12 + payload.len() + 8) as u64, data.len() as u64));
    }

    let idx_start = out.len();
    out.push(0x00); // Index indicator
    encode_vli(records.len() as u64, &mut out);
    for &(unpad, uncomp) in &records {
        encode_vli(unpad, &mut out);
        encode_vli(uncomp, &mut out);
    }
    let idx_pad = (4 - ((out.len() - idx_start) & 3)) & 3;
    out.resize(out.len() + idx_pad, 0);
    let icrc = crc32_ieee(&out[idx_start..]);
    out.extend_from_slice(&icrc.to_le_bytes());
    let index_bytes = out.len() - idx_start;

    let mut fbody = [0_u8; 6];
    let back_val = ((index_bytes / 4) - 1) as u32;
    fbody[0..4].copy_from_slice(&back_val.to_le_bytes());
    fbody[4..6].copy_from_slice(&flags);
    out.extend_from_slice(&crc32_ieee(&fbody).to_le_bytes());
    out.extend_from_slice(&fbody);
    out.extend_from_slice(&XZ_FOOTER_MAGIC);
    out
}
