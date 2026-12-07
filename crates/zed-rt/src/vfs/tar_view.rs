//! Zero-copy `.tar` archive VFS view (`TarView` & `TarDriver`) supporting POSIX
//! ustar (`prefix + name`), PAX extended headers (`path=` & `size=`), and GNU
//! long names (`'L'`), producing `O(1)` zero-copy [`VfsSlice`] sub-slices directly
//! over the parent backing (`bytes_copied == 0`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use super::container::{VfsContainerDriver, VfsMountContext, VfsMountedContainer};
use super::error::{AccessHint, CompressionCodec, VfsEntryKind, VfsEntryMeta, VfsError};
use super::path::{normalize_entry_path, normalize_vfs_path};
use super::slice::VfsSlice;

const TAR_BLOCK: u64 = 512;
const MAX_EXT_HEADER_BYTES: u64 = 1024 * 1024;

#[derive(Clone, Debug)]
struct TarRecord {
    meta: VfsEntryMeta,
    data_offset: u64,
}

/// Built-in container driver recognizing POSIX ustar / GNU / PAX `.tar` slices.
#[derive(Clone, Copy, Debug, Default)]
pub struct TarDriver;

impl VfsContainerDriver for TarDriver {
    fn format_name(&self) -> &'static str {
        "tar"
    }

    fn sniff(&self, slice: &VfsSlice) -> bool {
        if slice.len() < TAR_BLOCK {
            return false;
        }
        let mut hdr = [0u8; 512];
        if slice.read_exact_at(0, &mut hdr).is_err() {
            return false;
        }
        if is_zero_block(&hdr) {
            return false;
        }
        let has_ustar = &hdr[257..262] == b"ustar";
        has_ustar && verify_tar_checksum(&hdr).is_ok()
    }

    fn open_container(
        &self,
        slice: VfsSlice,
        ctx: &VfsMountContext,
    ) -> Result<Box<dyn VfsMountedContainer>, VfsError> {
        let view = TarView::open(slice, ctx.allowance.config().max_entries_per_container)?;
        Ok(Box::new(view))
    }
}

/// Read-only zero-copy `.tar` archive container view.
#[derive(Debug)]
pub struct TarView {
    backing: VfsSlice,
    entries: Vec<VfsEntryMeta>,
    records: Vec<TarRecord>,
    by_path: BTreeMap<String, usize>,
}

impl TarView {
    /// Parses tar headers directly via `slice.read_at` without copying file payloads.
    pub fn open(slice: VfsSlice, max_entries: usize) -> Result<Self, VfsError> {
        let mut pos = 0u64;
        let mut records: Vec<TarRecord> = Vec::new();
        let mut pending = TarPending::default();
        let mut hdr = [0u8; 512];
        let mut saw_zero = false;

        while pos.saturating_add(TAR_BLOCK) <= slice.len() {
            slice.read_exact_at(pos, &mut hdr)?;
            if is_zero_block(&hdr) {
                saw_zero = true;
                break;
            }
            verify_tar_checksum(&hdr)?;
            let typeflag = hdr[156];
            let raw_size = parse_tar_size(&hdr[124..136])?;
            let size = if matches!(typeflag, b'L' | b'x' | b'g') {
                raw_size
            } else {
                pending.pax_size.take().unwrap_or(raw_size)
            };
            let data_offset = pos + TAR_BLOCK;
            let Some(data_end) = data_offset.checked_add(size) else {
                return Err(tar_err("entry size overflow"));
            };
            if data_end > slice.len() {
                return Err(tar_err("truncated tar entry payload"));
            }
            let next_pos = data_offset.saturating_add(align_up_512(size));
            process_tar_entry(
                &slice,
                &hdr,
                typeflag,
                data_offset,
                size,
                max_entries,
                &mut pending,
                &mut records,
            )?;
            pos = next_pos;
        }
        if !saw_zero && pos < slice.len() {
            let tail_len = (slice.len() - pos) as usize;
            let mut tail = [0u8; 512];
            slice.read_exact_at(pos, &mut tail[..tail_len])?;
            if tail[..tail_len].iter().any(|&b| b != 0) {
                return Err(tar_err("truncated tar archive"));
            }
        }

        records.sort_by(|a, b| a.meta.path.cmp(&b.meta.path));
        let mut entries = Vec::with_capacity(records.len());
        let mut by_path = BTreeMap::new();
        for (idx, rec) in records.iter().enumerate() {
            if by_path.insert(rec.meta.path.clone(), idx).is_some() {
                return Err(tar_err(format!("duplicate entry path `{}`", rec.meta.path)));
            }
            entries.push(rec.meta.clone());
        }
        Ok(Self {
            backing: slice,
            entries,
            records,
            by_path,
        })
    }
}

#[derive(Default)]
struct TarPending {
    long_name: Option<String>,
    pax_path: Option<String>,
    pax_size: Option<u64>,
}

#[expect(
    clippy::too_many_arguments,
    reason = "tar record decoder binds slice, header, typeflag, data offset/size, cap, pending ext state, and record vec"
)]
fn process_tar_entry(
    slice: &VfsSlice,
    hdr: &[u8; 512],
    typeflag: u8,
    data_offset: u64,
    size: u64,
    max_entries: usize,
    pending: &mut TarPending,
    records: &mut Vec<TarRecord>,
) -> Result<(), VfsError> {
    match typeflag {
        b'L' => {
            pending.long_name = Some(read_gnu_long_name(slice, data_offset, size)?);
        }
        b'x' => {
            let (p, sz) = read_pax_header(slice, data_offset, size)?;
            if p.is_some() {
                pending.pax_path = p;
            }
            if sz.is_some() {
                pending.pax_size = sz;
            }
        }
        b'g' => {
            let _ = read_pax_header(slice, data_offset, size)?;
        }
        b'0' | 0 | b'5' => {
            let pax = pending.pax_path.take();
            let long = pending.long_name.take();
            let raw_name = pax.or(long).unwrap_or_else(|| extract_ustar_name(hdr));
            let norm = normalize_vfs_path(&raw_name)?;
            if !norm.is_empty() {
                if records.len() >= max_entries {
                    return Err(VfsError::BudgetExceeded {
                        kind: "max_entries_per_container",
                        limit: max_entries as u64,
                        attempted: (records.len() + 1) as u64,
                    });
                }
                let is_dir = typeflag == b'5' || raw_name.ends_with('/');
                records.push(TarRecord {
                    meta: VfsEntryMeta {
                        path: norm,
                        kind: if is_dir {
                            VfsEntryKind::Directory
                        } else {
                            VfsEntryKind::File
                        },
                        uncompressed_size: if is_dir { 0 } else { size },
                        compressed_size: if is_dir { 0 } else { size },
                        compression: CompressionCodec::Stored,
                        crc32: None,
                        is_zero_copy_eligible: !is_dir,
                    },
                    data_offset,
                });
            }
        }
        _ => {
            pending.long_name = None;
            pending.pax_path = None;
            pending.pax_size = None;
        }
    }
    Ok(())
}

impl VfsMountedContainer for TarView {
    fn format_name(&self) -> &'static str {
        "tar"
    }

    fn list_entries(&self) -> &[VfsEntryMeta] {
        &self.entries
    }

    fn open_entry(
        &self,
        path: &str,
        _hint: AccessHint,
        ctx: &VfsMountContext,
    ) -> Result<VfsSlice, VfsError> {
        let norm = normalize_entry_path(path)?;
        let Some(&idx) = self.by_path.get(&norm) else {
            return Err(VfsError::EntryNotFound { path: norm });
        };
        let rec = &self.records[idx];
        if rec.meta.kind != VfsEntryKind::File {
            return Err(VfsError::NotAFile { path: norm });
        }
        ctx.tracker.record_zero_copy_slice();
        self.backing
            .subslice(rec.data_offset, rec.meta.uncompressed_size)
    }
}

fn tar_err(detail: impl Into<String>) -> VfsError {
    VfsError::CorruptContainer {
        format: "tar",
        detail: detail.into(),
    }
}

fn is_zero_block(hdr: &[u8; 512]) -> bool {
    hdr.iter().all(|&b| b == 0)
}

fn verify_tar_checksum(hdr: &[u8; 512]) -> Result<(), VfsError> {
    let expected = parse_octal(&hdr[148..156])?;
    let mut unsigned_sum = 0u64;
    for (idx, &b) in hdr.iter().enumerate() {
        let val = if (148..156).contains(&idx) { b' ' } else { b };
        unsigned_sum += u64::from(val);
    }
    if unsigned_sum != expected {
        return Err(VfsError::CorruptChecksum {
            entry: extract_ustar_name(hdr),
            expected: expected as u32,
            actual: unsigned_sum as u32,
        });
    }
    Ok(())
}

fn parse_octal(field: &[u8]) -> Result<u64, VfsError> {
    let s = trim_cstr(field);
    let trimmed = s.trim_matches(|c: char| c == ' ' || c == '\0');
    if trimmed.is_empty() {
        return Ok(0);
    }
    u64::from_str_radix(trimmed, 8).map_err(|_| tar_err(format!("invalid octal field `{trimmed}`")))
}

fn parse_tar_size(field: &[u8]) -> Result<u64, VfsError> {
    if let Some(&first) = field.first()
        && (first & 0x80) != 0
    {
        if first != 0x80 || field.len() < 12 || field[1..4] != [0, 0, 0] {
            return Err(tar_err("unsupported or overflowing binary tar size"));
        }
        let mut val = 0u64;
        for &b in &field[4..12] {
            val = (val << 8) | u64::from(b);
        }
        return Ok(val);
    }
    parse_octal(field)
}

fn trim_cstr(bytes: &[u8]) -> String {
    let end = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
    String::from_utf8_lossy(&bytes[..end]).into_owned()
}

fn extract_ustar_name(hdr: &[u8; 512]) -> String {
    let name = trim_cstr(&hdr[0..100]);
    let prefix = trim_cstr(&hdr[345..500]);
    if prefix.is_empty() {
        name
    } else {
        format!("{prefix}/{name}")
    }
}

fn align_up_512(size: u64) -> u64 {
    let rem = size % TAR_BLOCK;
    if rem == 0 {
        size
    } else {
        size.saturating_add(TAR_BLOCK - rem)
    }
}

fn read_gnu_long_name(slice: &VfsSlice, offset: u64, size: u64) -> Result<String, VfsError> {
    if size > MAX_EXT_HEADER_BYTES {
        return Err(tar_err("GNU long name exceeds 1 MiB cap"));
    }
    let sub = slice.subslice(offset, size)?;
    let raw = sub.read_all(MAX_EXT_HEADER_BYTES)?;
    Ok(trim_cstr(&raw))
}

fn read_pax_header(
    slice: &VfsSlice,
    offset: u64,
    size: u64,
) -> Result<(Option<String>, Option<u64>), VfsError> {
    if size > MAX_EXT_HEADER_BYTES {
        return Err(tar_err("PAX extended header exceeds 1 MiB cap"));
    }
    let sub = slice.subslice(offset, size)?;
    let raw = sub.read_all(MAX_EXT_HEADER_BYTES)?;
    let mut path = None;
    let mut pax_size = None;
    let mut rest: &[u8] = &raw;
    while !rest.is_empty() {
        let Some(sp) = rest.iter().position(|&b| b == b' ') else {
            return Err(tar_err("malformed PAX record: missing length delimiter"));
        };
        let Some(rec_len) = std::str::from_utf8(&rest[..sp])
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
        else {
            return Err(tar_err("malformed PAX record: invalid length"));
        };
        let header_prefix = sp + 1;
        if rec_len <= header_prefix || rec_len > rest.len() {
            return Err(tar_err("malformed PAX record: length out of bounds"));
        }
        let body = &rest[header_prefix..rec_len];
        let Some(trimmed) = body.strip_suffix(b"\n") else {
            return Err(tar_err("malformed PAX record: missing trailing newline"));
        };
        let Some(eq) = trimmed.iter().position(|&b| b == b'=') else {
            return Err(tar_err("malformed PAX record: missing `=` separator"));
        };
        let k = &trimmed[..eq];
        let v = &trimmed[eq + 1..];
        if k == b"path" {
            path = Some(String::from_utf8_lossy(v).into_owned());
        } else if k == b"size" {
            let Some(n) = std::str::from_utf8(v)
                .ok()
                .and_then(|s| s.parse::<u64>().ok())
            else {
                return Err(tar_err("invalid PAX size value"));
            };
            pax_size = Some(n);
        }
        rest = &rest[rec_len..];
    }
    Ok((path, pax_size))
}
