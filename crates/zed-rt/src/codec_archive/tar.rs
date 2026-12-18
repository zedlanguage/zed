//! POSIX `ustar` / PAX (`x`/`g`) / GNU (`L`) / legacy V7 TAR container codec
//! with transparent `.tar.gz`/`.tar.bz2`/`.tar.xz` compression wrapping.

#![forbid(unsafe_code)]

use super::limits::{ArchiveError, ArchiveLimits, normalize_archive_path};
use super::wrap::unwrap_compressed;
use super::{ArchiveEntry, EntryKind};

const LAYER: &str = "tar";
const BLOCK_SIZE: usize = 512;

pub(super) fn parse_tar_number(field: &[u8], at: u64) -> Result<u64, ArchiveError> {
    if (field[0] & 0x80) != 0 {
        let hi_end = field.len().saturating_sub(8).max(1);
        if field[0] != 0x80 || field[1..hi_end].iter().any(|&b| b != 0) {
            return Err(ArchiveError::corrupt(
                LAYER,
                at,
                "negative or >64-bit base-256 tar numeric field",
            ));
        }
        let mut val = 0_u64;
        for &b in &field[hi_end..] {
            val = (val << 8) | u64::from(b);
        }
        return Ok(val);
    }
    let end = field.iter().position(|&b| b == 0).unwrap_or(field.len());
    let s = std::str::from_utf8(&field[..end])
        .map_err(|_| ArchiveError::CorruptData {
            layer: LAYER,
            at,
            why: "non-UTF-8 tar numeric field",
        })?
        .trim();
    if s.is_empty() {
        return Ok(0);
    }
    u64::from_str_radix(s, 8).map_err(|_| ArchiveError::CorruptData {
        layer: LAYER,
        at,
        why: "invalid octal tar numeric field",
    })
}

fn verify_tar_checksum(hdr: &[u8; BLOCK_SIZE], at: u64) -> Result<(), ArchiveError> {
    let expected = parse_tar_number(&hdr[148..156], at)?;
    let mut unsigned_sum = 8_u64 * u64::from(b' ');
    let mut signed_sum = 8_i64 * i64::from(b' ' as i8);
    for &b in hdr[..148].iter().chain(&hdr[156..]) {
        unsigned_sum += u64::from(b);
        signed_sum += i64::from(b as i8);
    }
    if expected != unsigned_sum && expected != signed_sum as u64 {
        return Err(ArchiveError::CorruptChecksum {
            layer: LAYER,
            expected,
            actual: unsigned_sum,
        });
    }
    Ok(())
}

pub(super) fn read_cstr(field: &[u8], at: u64) -> Result<String, ArchiveError> {
    let end = field.iter().position(|&b| b == 0).unwrap_or(field.len());
    std::str::from_utf8(&field[..end])
        .map(str::to_owned)
        .map_err(|_| ArchiveError::CorruptData {
            layer: LAYER,
            at,
            why: "non-UTF-8 tar path field",
        })
}

pub(super) fn parse_pax_records(
    payload: &[u8],
    at: u64,
    path_out: &mut Option<String>,
    size_out: &mut Option<u64>,
) -> Result<(), ArchiveError> {
    let mut pos = 0_usize;
    while pos < payload.len() {
        let rec_at = at + pos as u64;
        let Some(sp_rel) = payload[pos..].iter().position(|&b| b == b' ') else {
            return Err(ArchiveError::corrupt(
                LAYER,
                rec_at,
                "PAX record missing space",
            ));
        };
        let Ok(len_str) = std::str::from_utf8(&payload[pos..pos + sp_rel]) else {
            return Err(ArchiveError::corrupt(
                LAYER,
                rec_at,
                "non-UTF-8 PAX record length",
            ));
        };
        let Ok(rec_len) = len_str.parse::<usize>() else {
            return Err(ArchiveError::corrupt(
                LAYER,
                rec_at,
                "invalid PAX record length",
            ));
        };
        let body_start = pos + sp_rel + 1;
        let rec_end = pos.saturating_add(rec_len);
        if rec_len == 0
            || rec_end > payload.len()
            || body_start >= rec_end
            || payload[rec_end - 1] != b'\n'
        {
            return Err(ArchiveError::corrupt(
                LAYER,
                rec_at,
                "truncated or unterminated PAX record",
            ));
        }
        let Ok(kv) = std::str::from_utf8(&payload[body_start..rec_end - 1]) else {
            return Err(ArchiveError::corrupt(
                LAYER,
                rec_at,
                "non-UTF-8 PAX record body",
            ));
        };
        let Some((k, v)) = kv.split_once('=') else {
            return Err(ArchiveError::corrupt(
                LAYER,
                rec_at,
                "PAX record missing '='",
            ));
        };
        if k == "path" {
            *path_out = Some(v.to_owned());
        } else if k == "size" {
            let Ok(sz) = v.parse::<u64>() else {
                return Err(ArchiveError::corrupt(
                    LAYER,
                    rec_at,
                    "invalid PAX size value",
                ));
            };
            *size_out = Some(sz);
        }
        pos = rec_end;
    }
    Ok(())
}

pub(super) fn resolve_tar_name(
    hdr: &[u8; BLOCK_SIZE],
    at: u64,
    pax_path: &mut Option<String>,
    gnu_long_name: &mut Option<String>,
) -> Result<String, ArchiveError> {
    let (pax, long) = (pax_path.take(), gnu_long_name.take());
    if let Some(p) = pax.or(long) {
        return Ok(p);
    }
    let name = read_cstr(&hdr[0..100], at)?;
    let prefix = if &hdr[257..262] == b"ustar" {
        read_cstr(&hdr[345..500], at)?
    } else {
        String::new()
    };
    Ok(if prefix.is_empty() {
        name
    } else {
        format!("{prefix}/{name}")
    })
}

fn slice_tar_payload<'a>(
    data: &'a [u8],
    data_start: usize,
    eff_size: u64,
    limits: &ArchiveLimits,
) -> Result<(&'a [u8], usize), ArchiveError> {
    limits.check_output(LAYER, data.len() as u64, eff_size)?;
    if eff_size > data.len().saturating_sub(data_start) as u64 {
        return Err(ArchiveError::truncated(LAYER, data_start as u64));
    }
    let sz = eff_size as usize;
    let payload = &data[data_start..data_start + sz];
    let next_pos = data_start.saturating_add(sz.div_ceil(BLOCK_SIZE) * BLOCK_SIZE);
    Ok((payload, next_pos))
}

pub(super) fn parse_gnu_longname(payload: &[u8], at: u64) -> Result<String, ArchiveError> {
    let end = payload
        .iter()
        .position(|&b| b == 0)
        .unwrap_or(payload.len());
    std::str::from_utf8(&payload[..end])
        .map(str::to_owned)
        .map_err(|_| ArchiveError::CorruptData {
            layer: LAYER,
            at,
            why: "non-UTF-8 GNU longname",
        })
}

fn resolve_tar_size(
    hdr: &[u8; BLOCK_SIZE],
    at: u64,
    typeflag: u8,
    pax_size: Option<u64>,
) -> Result<u64, ArchiveError> {
    let override_size = if matches!(typeflag, b'L' | b'x' | b'g') {
        None
    } else {
        pax_size
    };
    match override_size {
        Some(v) => Ok(v),
        None => parse_tar_number(&hdr[124..136], at),
    }
}

fn push_tar_entry(
    raw_name: &str,
    typeflag: u8,
    payload: &[u8],
    total_in: u64,
    total_uncomp: &mut u64,
    entries: &mut Vec<ArchiveEntry>,
    limits: &ArchiveLimits,
) -> Result<(), ArchiveError> {
    let kind = match typeflag {
        b'5' => EntryKind::Directory,
        b'0' | 0 => EntryKind::File,
        _ => return Ok(()),
    };
    if kind == EntryKind::Directory && (raw_name == "." || raw_name == "./") {
        return Ok(());
    }
    let norm_path = normalize_archive_path(raw_name)?;
    limits.check_entries(LAYER, entries.len() + 1)?;
    *total_uncomp = total_uncomp.saturating_add(payload.len() as u64);
    limits.check_output(LAYER, total_in, *total_uncomp)?;
    let body = if kind == EntryKind::File {
        payload.to_vec()
    } else {
        Vec::new()
    };
    entries.push(ArchiveEntry {
        path: norm_path,
        kind,
        data: body,
    });
    Ok(())
}

/// Decodes a raw (uncompressed) TAR archive stream under `limits`.
pub fn tar_decode_raw(
    data: &[u8],
    limits: &ArchiveLimits,
) -> Result<Vec<ArchiveEntry>, ArchiveError> {
    let (mut pos, mut entries, mut total_uncomp) = (0_usize, Vec::new(), 0_u64);
    let (mut gnu_long, mut pax_path, mut pax_size) = (None, None, None);
    let mut saw_eof = false;
    while pos + BLOCK_SIZE <= data.len() {
        let Ok(hdr) = <&[u8; BLOCK_SIZE]>::try_from(&data[pos..pos + BLOCK_SIZE]) else {
            break;
        };
        if hdr
            .as_chunks::<8>()
            .0
            .iter()
            .all(|&c| u64::from_ne_bytes(c) == 0)
        {
            saw_eof = true;
            break;
        }
        verify_tar_checksum(hdr, pos as u64)?;
        let typeflag = hdr[156];
        let eff_size = resolve_tar_size(hdr, pos as u64, typeflag, pax_size)?;
        let data_start = pos + BLOCK_SIZE;
        let (payload, next_pos) = slice_tar_payload(data, data_start, eff_size, limits)?;
        pos = next_pos;
        match typeflag {
            b'L' => {
                gnu_long = Some(parse_gnu_longname(payload, data_start as u64)?);
                continue;
            }
            b'x' => {
                parse_pax_records(payload, data_start as u64, &mut pax_path, &mut pax_size)?;
                continue;
            }
            b'g' => {
                let (mut ignored_path, mut ignored_size) = (None, None);
                parse_pax_records(
                    payload,
                    data_start as u64,
                    &mut ignored_path,
                    &mut ignored_size,
                )?;
                continue;
            }
            _ => {}
        }
        let raw_name = resolve_tar_name(hdr, data_start as u64, &mut pax_path, &mut gnu_long)?;
        pax_size = None;
        push_tar_entry(
            &raw_name,
            typeflag,
            payload,
            data.len() as u64,
            &mut total_uncomp,
            &mut entries,
            limits,
        )?;
    }
    if !saw_eof && pos < data.len() && data[pos..].iter().any(|&b| b != 0) {
        return Err(ArchiveError::Truncated {
            layer: LAYER,
            at: pos as u64,
        });
    }
    Ok(entries)
}

/// Decodes a `.tar`, `.tar.gz`/`.tgz`, `.tar.bz2`/`.tbz2`, or `.tar.xz`/`.txz` archive.
pub fn tar_decode_auto(
    data: &[u8],
    limits: &ArchiveLimits,
) -> Result<Vec<ArchiveEntry>, ArchiveError> {
    let raw = unwrap_compressed(data, limits)?;
    tar_decode_raw(&raw, limits)
}

fn write_octal(dst: &mut [u8], val: u64) {
    let width = dst.len() - 1;
    let mut v = val;
    for i in (0..width).rev() {
        dst[i] = b'0' + (v & 7) as u8;
        v >>= 3;
    }
    dst[width] = 0;
}

fn write_tar_header_block(name: &str, typeflag: u8, size: u64, out: &mut Vec<u8>) {
    let mut hdr = [0_u8; BLOCK_SIZE];
    let nb = name.as_bytes();
    let copy_len = nb.len().min(100);
    hdr[..copy_len].copy_from_slice(&nb[..copy_len]);
    let mode = if typeflag == b'5' { 0o755 } else { 0o644 };
    write_octal(&mut hdr[100..108], mode);
    write_octal(&mut hdr[108..116], 0);
    write_octal(&mut hdr[116..124], 0);
    write_octal(&mut hdr[124..136], size);
    write_octal(&mut hdr[136..148], 0);
    hdr[148..156].fill(b' ');
    hdr[156] = typeflag;
    hdr[257..263].copy_from_slice(b"ustar\0");
    hdr[263..265].copy_from_slice(b"00");
    let csum: u64 = hdr.iter().map(|&b| u64::from(b)).sum();
    write_octal(&mut hdr[148..155], csum);
    hdr[155] = b' ';
    out.extend_from_slice(&hdr);
}

fn encode_pax_kv(key: &str, val: &str) -> Vec<u8> {
    let tail = format!(" {key}={val}\n");
    let mut total = tail.len() + 1;
    loop {
        let candidate = format!("{total}{tail}");
        if candidate.len() == total {
            return candidate.into_bytes();
        }
        total = candidate.len();
    }
}

pub(super) fn encode_tar_entry_header(wire_name: &str, typeflag: u8, size: u64, out: &mut Vec<u8>) {
    let mut pax = Vec::new();
    if wire_name.len() > 100 {
        pax.extend_from_slice(&encode_pax_kv("path", wire_name));
    }
    let hdr_size = if size >= (1_u64 << 33) {
        pax.extend_from_slice(&encode_pax_kv("size", &size.to_string()));
        0
    } else {
        size
    };
    if !pax.is_empty() {
        write_tar_header_block("PaxHeaders.0/pax", b'x', pax.len() as u64, out);
        out.extend_from_slice(&pax);
        let pad = (BLOCK_SIZE - (pax.len() % BLOCK_SIZE)) % BLOCK_SIZE;
        out.resize(out.len() + pad, 0);
    }
    write_tar_header_block(wire_name, typeflag, hdr_size, out);
}

/// Encodes normalized archive entries into a deterministic canonical POSIX `ustar` TAR stream.
pub fn tar_encode(entries: &[ArchiveEntry]) -> Result<Vec<u8>, ArchiveError> {
    let est: usize = entries
        .iter()
        .map(|e| {
            let pay = if e.kind == EntryKind::File {
                e.data.len()
            } else {
                0
            };
            BLOCK_SIZE + pay.div_ceil(BLOCK_SIZE) * BLOCK_SIZE
        })
        .sum::<usize>()
        + BLOCK_SIZE * 2;
    let mut out = Vec::with_capacity(est);
    for entry in entries {
        let norm = normalize_archive_path(&entry.path)?;
        let wire_name = if entry.kind == EntryKind::Directory {
            format!("{norm}/")
        } else {
            norm
        };
        let typeflag = if entry.kind == EntryKind::Directory {
            b'5'
        } else {
            b'0'
        };
        let payload = if entry.kind == EntryKind::File {
            entry.data.as_slice()
        } else {
            &[]
        };
        encode_tar_entry_header(&wire_name, typeflag, payload.len() as u64, &mut out);
        out.extend_from_slice(payload);
        let pad = (BLOCK_SIZE - (payload.len() % BLOCK_SIZE)) % BLOCK_SIZE;
        out.resize(out.len() + pad, 0);
    }
    out.resize(out.len() + BLOCK_SIZE * 2, 0);
    Ok(out)
}
