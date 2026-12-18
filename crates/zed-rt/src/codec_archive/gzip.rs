//! RFC 1952 `gzip` wrapping compression codec:
//! - Liberally accepts concatenated multi-member streams and optional
//!   `FEXTRA`/`FNAME`/`FCOMMENT`/`FHCRC` headers.
//! - Strictly emits canonical deterministic RFC 1952 streams (`mtime=0`, `OS=255`).

#![forbid(unsafe_code)]

use super::crc::crc32_ieee;
use super::deflate::{deflate_raw, inflate_raw_with_consumed};
use super::limits::{ArchiveError, ArchiveLimits, read_u16_le, read_u32_le};

const LAYER: &str = "gzip";
const FLG_FHCRC: u8 = 0x02;
const FLG_FEXTRA: u8 = 0x04;
const FLG_FNAME: u8 = 0x08;
const FLG_FCOMMENT: u8 = 0x10;
const FLG_RESERVED: u8 = 0xe0;

fn skip_cstring(data: &[u8], mut pos: usize) -> Result<usize, ArchiveError> {
    while pos < data.len() {
        let b = data[pos];
        pos += 1;
        if b == 0 {
            return Ok(pos);
        }
    }
    Err(ArchiveError::Truncated {
        layer: LAYER,
        at: pos as u64,
    })
}

fn parse_gzip_header(data: &[u8], start: usize) -> Result<usize, ArchiveError> {
    if data.len().saturating_sub(start) < 10 {
        return Err(ArchiveError::Truncated {
            layer: LAYER,
            at: start as u64,
        });
    }
    if data[start] != 0x1f || data[start + 1] != 0x8b {
        return Err(ArchiveError::CorruptData {
            layer: LAYER,
            at: start as u64,
            why: "invalid gzip magic",
        });
    }
    if data[start + 2] != 8 {
        return Err(ArchiveError::UnsupportedMethod {
            layer: LAYER,
            method: u32::from(data[start + 2]),
        });
    }
    let flg = data[start + 3];
    if flg & FLG_RESERVED != 0 {
        return Err(ArchiveError::CorruptData {
            layer: LAYER,
            at: (start + 3) as u64,
            why: "non-zero reserved gzip flag bits",
        });
    }
    let mut pos = start + 10;
    if flg & FLG_FEXTRA != 0 {
        let xlen = usize::from(read_u16_le(data, pos, LAYER)?);
        pos = pos.saturating_add(2 + xlen);
        if pos > data.len() {
            return Err(ArchiveError::Truncated {
                layer: LAYER,
                at: data.len() as u64,
            });
        }
    }
    if flg & FLG_FNAME != 0 {
        pos = skip_cstring(data, pos)?;
    }
    if flg & FLG_FCOMMENT != 0 {
        pos = skip_cstring(data, pos)?;
    }
    if flg & FLG_FHCRC != 0 {
        let expected = u64::from(read_u16_le(data, pos, LAYER)?);
        let actual = u64::from(crc32_ieee(&data[start..pos]) & 0xffff);
        if expected != actual {
            return Err(ArchiveError::CorruptChecksum {
                layer: LAYER,
                expected,
                actual,
            });
        }
        pos += 2;
    }
    Ok(pos)
}

/// Decodes a single-member or concatenated multi-member RFC 1952 `gzip` stream.
pub fn gzip_decode(data: &[u8], limits: &ArchiveLimits) -> Result<Vec<u8>, ArchiveError> {
    if data.is_empty() {
        return Err(ArchiveError::Truncated {
            layer: LAYER,
            at: 0,
        });
    }
    let mut out = Vec::new();
    let mut pos = 0_usize;
    let total_in = data.len() as u64;
    while pos < data.len() {
        let body_start = parse_gzip_header(data, pos)?;
        let remaining_limit = ArchiveLimits {
            max_uncompressed_bytes: limits
                .max_uncompressed_bytes
                .saturating_sub(out.len() as u64),
            max_entry_count: limits.max_entry_count,
            max_compression_ratio: limits.max_compression_ratio,
        };
        let (member, consumed) = inflate_raw_with_consumed(&data[body_start..], &remaining_limit)?;
        let trailer = body_start + consumed;
        let expected_crc = read_u32_le(data, trailer, LAYER)?;
        let expected_isize = read_u32_le(data, trailer + 4, LAYER)?;
        let actual_crc = crc32_ieee(&member);
        if actual_crc != expected_crc {
            return Err(ArchiveError::CorruptChecksum {
                layer: LAYER,
                expected: u64::from(expected_crc),
                actual: u64::from(actual_crc),
            });
        }
        if (member.len() as u32) != expected_isize {
            return Err(ArchiveError::CorruptData {
                layer: LAYER,
                at: (trailer + 4) as u64,
                why: "gzip ISIZE mismatch",
            });
        }
        let next_total = (out.len() + member.len()) as u64;
        limits.check_output(LAYER, total_in, next_total)?;
        if out.is_empty() {
            out = member;
        } else {
            out.extend_from_slice(&member);
        }
        pos = trailer + 8;
    }
    Ok(out)
}

/// Encodes `data` into a deterministic canonical RFC 1952 `gzip` stream (`mtime=0`, `OS=255`).
#[must_use]
pub fn gzip_encode(data: &[u8]) -> Vec<u8> {
    let deflated = deflate_raw(data);
    let mut out = Vec::with_capacity(18 + deflated.len());
    out.extend_from_slice(&[0x1f, 0x8b, 0x08, 0x00, 0, 0, 0, 0, 0x00, 0xff]);
    out.extend_from_slice(&deflated);
    out.extend_from_slice(&crc32_ieee(data).to_le_bytes());
    out.extend_from_slice(&(data.len() as u32).to_le_bytes());
    out
}
