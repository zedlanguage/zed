//! Zero-copy + cost-driven `.zip` archive VFS view (`ZipView` & `ZipDriver`)
//! supporting stored entries (`O(1)` zero-copy [`VfsSlice`]), RFC 1951 DEFLATE
//! (streaming / bounded `O(log K)` LRU RAM cache / Perceus-RC temp-file spill),
//! data descriptors, ZIP64 EOCD + extra fields, and pluggable
//! [`super::VfsDecompressor`]s.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use super::budget::MaterializationPlan;
use super::cache::VfsCacheKey;
use super::container::{VfsContainerDriver, VfsMountContext, VfsMountedContainer};
use super::deflate::{Crc32Hasher, inflate_deflate_streaming};
use super::error::{AccessHint, VfsEntryKind, VfsEntryMeta, VfsError};
use super::fd_pool::TrackedSpillFd;
use super::path::normalize_entry_path;
use super::slice::VfsSlice;
use super::zip_parse::{
    MAX_CD_BYTES, SIG_EOCD, SIG_LFH, ZipRecord, find_eocd, parse_central_directory, read_u16,
    read_u32, reject_overlapping_spans, zip_err,
};

/// Built-in container driver recognizing `.zip` / `.jar` / `.whl` archives.
#[derive(Clone, Copy, Debug, Default)]
pub struct ZipDriver;

impl VfsContainerDriver for ZipDriver {
    fn format_name(&self) -> &'static str {
        "zip"
    }

    fn sniff(&self, slice: &VfsSlice) -> bool {
        if slice.len() < 22 {
            return false;
        }
        let mut magic = [0u8; 4];
        if slice.read_exact_at(0, &mut magic).is_ok() {
            let sig = u32::from_le_bytes(magic);
            if sig == SIG_LFH || sig == SIG_EOCD {
                return true;
            }
        }
        find_eocd(slice).is_ok()
    }

    fn open_container(
        &self,
        slice: VfsSlice,
        ctx: &VfsMountContext,
    ) -> Result<Box<dyn VfsMountedContainer>, VfsError> {
        let view = ZipView::open(slice, ctx.allowance.config().max_entries_per_container)?;
        Ok(Box::new(view))
    }
}

/// Read-only `.zip` container view backed by any [`VfsSlice`].
#[derive(Debug)]
pub struct ZipView {
    backing: VfsSlice,
    entries: Vec<VfsEntryMeta>,
    records: Vec<ZipRecord>,
    by_path: BTreeMap<String, usize>,
}

impl ZipView {
    /// Parses the Central Directory directly via `slice.read_at` without touching entry payloads.
    pub fn open(slice: VfsSlice, max_entries: usize) -> Result<Self, VfsError> {
        let eocd = find_eocd(&slice)?;
        if eocd.entry_count > max_entries as u64 {
            return Err(VfsError::BudgetExceeded {
                kind: "max_entries_per_container",
                limit: max_entries as u64,
                attempted: eocd.entry_count,
            });
        }
        let Some(cd_end) = eocd.cd_offset.checked_add(eocd.cd_size) else {
            return Err(zip_err("central directory offset overflow"));
        };
        if cd_end > slice.len() || eocd.cd_size > MAX_CD_BYTES {
            return Err(zip_err("central directory out of bounds or exceeds cap"));
        }
        let cd_slice = slice.subslice(eocd.cd_offset, eocd.cd_size)?;
        let cd_bytes = cd_slice.read_all(MAX_CD_BYTES)?;
        let mut records =
            parse_central_directory(&cd_bytes, eocd.entry_count as usize, max_entries)?;
        records.sort_by(|a, b| a.meta.path.cmp(&b.meta.path));

        let mut entries = Vec::with_capacity(records.len());
        let mut by_path = BTreeMap::new();
        for (idx, rec) in records.iter().enumerate() {
            if by_path.insert(rec.meta.path.clone(), idx).is_some() {
                return Err(zip_err(format!("duplicate entry path `{}`", rec.meta.path)));
            }
            entries.push(rec.meta.clone());
        }
        reject_overlapping_spans(&mut records, eocd.cd_offset)?;
        Ok(Self {
            backing: slice,
            entries,
            records,
            by_path,
        })
    }

    fn locate_entry_data(&self, rec: &ZipRecord) -> Result<VfsSlice, VfsError> {
        let mut lfh = [0u8; 30];
        self.backing.read_exact_at(rec.lfh_offset, &mut lfh)?;
        if read_u32(&lfh, 0) != SIG_LFH {
            return Err(zip_err("invalid local file header signature"));
        }
        let name_len = u64::from(read_u16(&lfh, 26));
        let extra_len = u64::from(read_u16(&lfh, 28));
        let data_offset = rec
            .lfh_offset
            .saturating_add(30)
            .saturating_add(name_len)
            .saturating_add(extra_len);
        let data_end = data_offset.saturating_add(rec.meta.compressed_size);
        if data_end > rec.max_data_end {
            return Err(zip_err(
                "local entry data overlaps next entry or central directory",
            ));
        }
        self.backing.subslice(data_offset, rec.meta.compressed_size)
    }

    fn materialize_compressed(
        &self,
        rec: &ZipRecord,
        compressed: &VfsSlice,
        plan: MaterializationPlan,
        ctx: &VfsMountContext,
    ) -> Result<VfsSlice, VfsError> {
        ctx.allowance
            .check_declared_ratio(rec.meta.uncompressed_size, rec.meta.compressed_size)?;

        let cache_key = VfsCacheKey::new(&self.backing, &rec.meta.path);
        let cacheable = matches!(
            plan,
            MaterializationPlan::TransientMemCache | MaterializationPlan::SpillTempFile
        );
        if cacheable && let Some(hit) = ctx.cache.get(&cache_key, &ctx.tracker) {
            return Ok(hit);
        }
        let slice = match (plan, ctx.policy.temp_dir_cap.as_ref()) {
            (MaterializationPlan::SpillTempFile, Some(cap)) => {
                decompress_to_spill(rec, compressed, cap, ctx)?
            }
            _ => {
                let bytes = decompress_to_vec(rec, compressed, ctx)?;
                ctx.tracker.record_mem_copy(bytes.len() as u64);
                VfsSlice::from_bytes(bytes)
            }
        };
        if cacheable {
            ctx.cache.insert(cache_key, slice.clone(), &ctx.tracker);
        }
        Ok(slice)
    }
    fn lookup_file(&self, path: &str) -> Result<&ZipRecord, VfsError> {
        let norm = normalize_entry_path(path)?;
        let Some(&idx) = self.by_path.get(&norm) else {
            return Err(VfsError::EntryNotFound { path: norm });
        };
        let rec = &self.records[idx];
        if rec.meta.kind != VfsEntryKind::File {
            return Err(VfsError::NotAFile { path: norm });
        }
        if rec.encrypted {
            return Err(VfsError::UnsupportedMethod {
                format: "zip",
                method: "encrypted".to_owned(),
            });
        }
        Ok(rec)
    }
}

impl VfsMountedContainer for ZipView {
    fn format_name(&self) -> &'static str {
        "zip"
    }

    fn list_entries(&self) -> &[VfsEntryMeta] {
        &self.entries
    }

    fn open_entry(
        &self,
        path: &str,
        hint: AccessHint,
        ctx: &VfsMountContext,
    ) -> Result<VfsSlice, VfsError> {
        let rec = self.lookup_file(path)?;
        let raw_slice = self.locate_entry_data(rec)?;
        if rec.method == 0 {
            if rec.meta.compressed_size != rec.meta.uncompressed_size {
                return Err(zip_err(
                    "stored entry compressed/uncompressed length mismatch",
                ));
            }
            // Verify stored entry CRC-32 on every open in O(len) I/O and O(1) stack memory.
            verify_stored_crc(rec, &raw_slice)?;
            ctx.tracker.record_zero_copy_slice();
            return Ok(raw_slice);
        }
        let plan = ctx.policy.decide_materialization(
            &rec.meta.path,
            false,
            rec.meta.uncompressed_size,
            hint,
        )?;
        self.materialize_compressed(rec, &raw_slice, plan, ctx)
    }

    fn stream_entry(
        &self,
        path: &str,
        ctx: &VfsMountContext,
        sink: &mut dyn FnMut(&[u8]) -> Result<(), VfsError>,
    ) -> Result<u64, VfsError> {
        let rec = self.lookup_file(path)?;
        let raw_slice = self.locate_entry_data(rec)?;
        if rec.method == 0 {
            if rec.meta.compressed_size != rec.meta.uncompressed_size {
                return Err(zip_err(
                    "stored entry compressed/uncompressed length mismatch",
                ));
            }
            let emitted = stream_stored_with_crc(rec, &raw_slice, sink)?;
            ctx.tracker.record_zero_copy_slice();
            return Ok(emitted);
        }
        ctx.allowance
            .check_declared_ratio(rec.meta.uncompressed_size, rec.meta.compressed_size)?;
        let mut crc = Crc32Hasher::new();
        let emitted = {
            let mut tee = |chunk: &[u8]| -> Result<(), VfsError> {
                crc.update(chunk);
                sink(chunk)
            };
            decompress_with_method(rec, &raw_slice, ctx, &mut tee)?
        };
        verify_entry_integrity(rec, emitted, crc.finalize())?;
        Ok(emitted)
    }
}

fn verify_stored_crc(rec: &ZipRecord, raw: &VfsSlice) -> Result<(), VfsError> {
    let mut noop = |_: &[u8]| Ok(());
    let _ = stream_stored_with_crc(rec, raw, &mut noop)?;
    Ok(())
}

fn stream_stored_with_crc(
    rec: &ZipRecord,
    raw: &VfsSlice,
    sink: &mut dyn FnMut(&[u8]) -> Result<(), VfsError>,
) -> Result<u64, VfsError> {
    let mut buf = [0u8; 8 * 1024];
    let mut crc = Crc32Hasher::new();
    let mut pos = 0u64;
    while pos < raw.len() {
        let take = (raw.len() - pos).min(buf.len() as u64) as usize;
        raw.read_exact_at(pos, &mut buf[..take])?;
        crc.update(&buf[..take]);
        sink(&buf[..take])?;
        pos += take as u64;
    }
    verify_entry_integrity(rec, pos, crc.finalize())?;
    Ok(pos)
}

fn check_declared_bound(next: u64, declared: u64, entry: &str) -> Result<(), VfsError> {
    if next > declared {
        return Err(zip_err(format!(
            "entry `{entry}` inflated past declared size {declared}"
        )));
    }
    Ok(())
}

fn decompress_with_method(
    rec: &ZipRecord,
    compressed: &VfsSlice,
    ctx: &VfsMountContext,
    sink: &mut dyn FnMut(&[u8]) -> Result<(), VfsError>,
) -> Result<u64, VfsError> {
    ctx.tracker.record_decompression();
    let declared = rec.meta.uncompressed_size;
    if rec.method == 8 {
        let mut emitted = 0u64;
        let mut bounded_sink = |chunk: &[u8]| -> Result<(), VfsError> {
            let next = emitted.saturating_add(chunk.len() as u64);
            check_declared_bound(next, declared, &rec.meta.path)?;
            sink(chunk)?;
            emitted = next;
            Ok(())
        };
        return inflate_deflate_streaming(compressed, &ctx.allowance, &mut bounded_sink);
    }
    let codec_name = format!("zip:method-{}", rec.method);
    let Some(dec) = ctx.registry.decompressor(&codec_name) else {
        return Err(VfsError::UnsupportedMethod {
            format: "zip",
            method: codec_name,
        });
    };
    let mut emitted = 0u64;
    let mut guarded_sink = |chunk: &[u8]| -> Result<(), VfsError> {
        let delta = chunk.len() as u64;
        let next = emitted.saturating_add(delta);
        check_declared_bound(next, declared, &rec.meta.path)?;
        ctx.allowance
            .reserve_inflated_bytes(delta, emitted, compressed.len())?;
        sink(chunk)?;
        emitted = next;
        Ok(())
    };
    let cfg = ctx.allowance.config();
    let rem = cfg
        .max_total_inflated_bytes
        .saturating_sub(ctx.allowance.total_inflated_bytes());
    dec.decompress_stream_bounded(
        compressed,
        rem.min(declared),
        cfg.max_compression_ratio,
        &mut guarded_sink,
    )?;
    Ok(emitted)
}

fn decompress_to_vec(
    rec: &ZipRecord,
    compressed: &VfsSlice,
    ctx: &VfsMountContext,
) -> Result<Vec<u8>, VfsError> {
    let cap_hint = rec.meta.uncompressed_size.min(64 * 1024) as usize;
    let mut out = Vec::with_capacity(cap_hint);
    let mut crc = Crc32Hasher::new();
    let emitted = {
        let mut sink = |chunk: &[u8]| -> Result<(), VfsError> {
            crc.update(chunk);
            out.extend_from_slice(chunk);
            Ok(())
        };
        decompress_with_method(rec, compressed, ctx, &mut sink)?
    };
    verify_entry_integrity(rec, emitted, crc.finalize())?;
    Ok(out)
}

fn decompress_to_spill(
    rec: &ZipRecord,
    compressed: &VfsSlice,
    cap: &super::budget::TempDirCap,
    ctx: &VfsMountContext,
) -> Result<VfsSlice, VfsError> {
    ctx.cache.evict_spill_for(
        rec.meta.uncompressed_size,
        ctx.policy.max_spill_bytes,
        ctx.allowance.config().max_open_fds,
        &ctx.tracker,
    );
    let mut crc = Crc32Hasher::new();
    let mut emitted = 0u64;
    let fd = TrackedSpillFd::create_streaming(
        cap,
        &ctx.tracker,
        ctx.allowance.config().max_open_fds,
        ctx.policy.max_spill_bytes,
        |disk_sink| {
            let mut tee = |chunk: &[u8]| -> Result<(), VfsError> {
                crc.update(chunk);
                disk_sink(chunk)
            };
            emitted = decompress_with_method(rec, compressed, ctx, &mut tee)?;
            verify_entry_integrity(rec, emitted, crc.finalize())
        },
    )?;
    Ok(VfsSlice::from_spill(fd))
}

fn verify_entry_integrity(rec: &ZipRecord, emitted: u64, actual_crc: u32) -> Result<(), VfsError> {
    if emitted != rec.meta.uncompressed_size {
        return Err(zip_err(format!(
            "entry `{}` length mismatch: declared {}, inflated {emitted}",
            rec.meta.path, rec.meta.uncompressed_size
        )));
    }
    if actual_crc != rec.crc32 {
        return Err(VfsError::CorruptChecksum {
            entry: rec.meta.path.clone(),
            expected: rec.crc32,
            actual: actual_crc,
        });
    }
    Ok(())
}
