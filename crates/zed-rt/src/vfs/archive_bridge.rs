//! Built-in VFS container & decompressor bridges connecting `crate::codec_archive`
//! (`bzip2` for ZIP method 12, `.tar.gz`/`.tar.bz2`/`.tar.xz`, and `.rar` v4/v5)
//! to [`VfsDriverRegistry`] under cumulative [`NestedInflationAllowance`] budgets.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::sync::Arc;

use crate::codec_archive::{
    ArchiveError, ArchiveLimits, EntryKind, RAR4_MAGIC, RAR5_MAGIC, bzip2_decode, rar_decode,
    unwrap_compressed,
};

use super::container::{
    VfsContainerDriver, VfsDecompressor, VfsDriverRegistry, VfsMountContext, VfsMountedContainer,
};
use super::error::{AccessHint, CompressionCodec, VfsEntryKind, VfsEntryMeta, VfsError};
use super::path::normalize_entry_path;
use super::slice::VfsSlice;
use super::tar_view::{TarDriver, TarView};

const MAX_ZIP_BZIP2_IN: u64 = 64 * 1024 * 1024;
const MAX_ZIP_BZIP2_OUT: u64 = 256 * 1024 * 1024;

pub(super) fn register_codec_bridges(reg: &mut VfsDriverRegistry) {
    reg.register_decompressor(Arc::new(ZipBzip2Decompressor));
    reg.register_driver(Arc::new(CompressedTarDriver(CompressedTarKind::Gzip)));
    reg.register_driver(Arc::new(CompressedTarDriver(CompressedTarKind::Bzip2)));
    reg.register_driver(Arc::new(CompressedTarDriver(CompressedTarKind::Xz)));
    reg.register_driver(Arc::new(RarDriver));
}

pub(super) fn map_archive_err(codec: &'static str, err: ArchiveError) -> VfsError {
    match err {
        ArchiveError::OutputLimitExceeded { limit, .. } => VfsError::BudgetExceeded {
            kind: "max_total_inflated_bytes",
            limit,
            attempted: limit.saturating_add(1),
        },
        ArchiveError::CompressionRatioExceeded {
            ratio, max_ratio, ..
        } => VfsError::BudgetExceeded {
            kind: "max_compression_ratio",
            limit: u64::from(max_ratio),
            attempted: ratio,
        },
        ArchiveError::EntryCountExceeded { limit, .. } => VfsError::BudgetExceeded {
            kind: "max_entries_per_container",
            limit: limit as u64,
            attempted: (limit as u64).saturating_add(1),
        },
        ArchiveError::CorruptChecksum {
            layer,
            expected,
            actual,
        } => VfsError::CorruptChecksum {
            entry: layer.to_owned(),
            expected: expected as u32,
            actual: actual as u32,
        },
        ArchiveError::UnsafeArchivePath { path } => VfsError::UnsafePath {
            path,
            reason: "unsafe archive entry path".to_owned(),
        },
        ArchiveError::EncryptedArchive { layer } => VfsError::UnsupportedMethod {
            format: layer,
            method: "encrypted".to_owned(),
        },
        other => VfsError::DecompressFailed {
            codec: codec.to_owned(),
            detail: other.to_string(),
        },
    }
}

fn archive_limits_for(ctx: &VfsMountContext) -> ArchiveLimits {
    let cfg = ctx.allowance.config();
    let rem = cfg
        .max_total_inflated_bytes
        .saturating_sub(ctx.allowance.total_inflated_bytes());
    let ratio = u32::try_from(cfg.max_compression_ratio).unwrap_or(u32::MAX);
    ArchiveLimits {
        max_uncompressed_bytes: rem,
        max_entry_count: cfg.max_entries_per_container,
        max_compression_ratio: ratio,
    }
}

/// Built-in ZIP method 12 (`bzip2`) stream decompressor.
struct ZipBzip2Decompressor;

impl VfsDecompressor for ZipBzip2Decompressor {
    fn name(&self) -> &str {
        "zip:method-12"
    }

    fn decompress_stream(
        &self,
        src: &VfsSlice,
        sink: &mut dyn FnMut(&[u8]) -> Result<(), VfsError>,
    ) -> Result<(), VfsError> {
        self.decompress_stream_bounded(src, MAX_ZIP_BZIP2_OUT, 1000, sink)
    }

    fn decompress_stream_bounded(
        &self,
        src: &VfsSlice,
        max_out_bytes: u64,
        max_ratio: u64,
        sink: &mut dyn FnMut(&[u8]) -> Result<(), VfsError>,
    ) -> Result<(), VfsError> {
        let raw = src.read_all(MAX_ZIP_BZIP2_IN)?;
        let limits = ArchiveLimits {
            max_uncompressed_bytes: max_out_bytes.min(MAX_ZIP_BZIP2_OUT),
            max_compression_ratio: u32::try_from(max_ratio).unwrap_or(u32::MAX),
            ..ArchiveLimits::default()
        };
        let decoded = bzip2_decode(&raw, &limits).map_err(|e| map_archive_err("bzip2", e))?;
        sink(&decoded)
    }
}

struct FormattedTarView {
    format: &'static str,
    inner: TarView,
}

impl VfsMountedContainer for FormattedTarView {
    fn format_name(&self) -> &'static str {
        self.format
    }

    fn list_entries(&self) -> &[VfsEntryMeta] {
        self.inner.list_entries()
    }

    fn open_entry(
        &self,
        path: &str,
        hint: AccessHint,
        ctx: &VfsMountContext,
    ) -> Result<VfsSlice, VfsError> {
        self.inner.open_entry(path, hint, ctx)
    }
}

fn open_compressed_tar(
    format: &'static str,
    slice: &VfsSlice,
    ctx: &VfsMountContext,
) -> Result<Box<dyn VfsMountedContainer>, VfsError> {
    let cfg = ctx.allowance.config();
    let limits = archive_limits_for(ctx);
    let raw = slice.read_all(cfg.max_total_inflated_bytes)?;
    ctx.tracker.record_decompression();
    let out = unwrap_compressed(&raw, &limits).map_err(|e| map_archive_err(format, e))?;
    ctx.allowance
        .reserve_inflated_bytes(out.len() as u64, 0, raw.len() as u64)?;
    ctx.tracker.record_mem_copy(out.len() as u64);
    let out_slice = VfsSlice::from_bytes(out);
    if !TarDriver.sniff(&out_slice) {
        return Err(VfsError::NotAContainer {
            detail: format!("{format} decompressed stream is not a tar archive"),
        });
    }
    let inner = TarView::open(out_slice, cfg.max_entries_per_container)?;
    Ok(Box::new(FormattedTarView { format, inner }))
}

enum CompressedTarKind {
    Gzip,
    Bzip2,
    Xz,
}

struct CompressedTarDriver(CompressedTarKind);

impl VfsContainerDriver for CompressedTarDriver {
    fn format_name(&self) -> &'static str {
        match self.0 {
            CompressedTarKind::Gzip => "tar.gz",
            CompressedTarKind::Bzip2 => "tar.bz2",
            CompressedTarKind::Xz => "tar.xz",
        }
    }

    fn sniff(&self, slice: &VfsSlice) -> bool {
        match self.0 {
            CompressedTarKind::Gzip => {
                let mut hdr = [0u8; 2];
                slice.read_exact_at(0, &mut hdr).is_ok() && hdr == [0x1f, 0x8b]
            }
            CompressedTarKind::Bzip2 => {
                let mut hdr = [0u8; 4];
                slice.read_exact_at(0, &mut hdr).is_ok()
                    && &hdr[0..3] == b"BZh"
                    && (b'1'..=b'9').contains(&hdr[3])
            }
            CompressedTarKind::Xz => {
                let mut hdr = [0u8; 6];
                slice.read_exact_at(0, &mut hdr).is_ok()
                    && hdr == [0xfd, 0x37, 0x7a, 0x58, 0x5a, 0x00]
            }
        }
    }

    fn open_container(
        &self,
        slice: VfsSlice,
        ctx: &VfsMountContext,
    ) -> Result<Box<dyn VfsMountedContainer>, VfsError> {
        open_compressed_tar(self.format_name(), &slice, ctx)
    }
}

struct MemArchiveView {
    format: &'static str,
    entries: Vec<VfsEntryMeta>,
    slices: Vec<Option<VfsSlice>>,
    by_path: BTreeMap<String, usize>,
}

impl VfsMountedContainer for MemArchiveView {
    fn format_name(&self) -> &'static str {
        self.format
    }

    fn list_entries(&self) -> &[VfsEntryMeta] {
        &self.entries
    }

    fn open_entry(
        &self,
        path: &str,
        _hint: AccessHint,
        _ctx: &VfsMountContext,
    ) -> Result<VfsSlice, VfsError> {
        let norm = normalize_entry_path(path)?;
        let Some(&idx) = self.by_path.get(&norm) else {
            return Err(VfsError::EntryNotFound { path: norm });
        };
        let Some(slice) = &self.slices[idx] else {
            return Err(VfsError::NotAFile { path: norm });
        };
        Ok(slice.clone())
    }
}

struct RarDriver;
impl VfsContainerDriver for RarDriver {
    fn format_name(&self) -> &'static str {
        "rar"
    }

    fn sniff(&self, slice: &VfsSlice) -> bool {
        let mut hdr = [0u8; 8];
        if slice.len() >= 8 && slice.read_exact_at(0, &mut hdr).is_ok() {
            return hdr == RAR5_MAGIC || hdr[..7] == RAR4_MAGIC;
        }
        false
    }

    fn open_container(
        &self,
        slice: VfsSlice,
        ctx: &VfsMountContext,
    ) -> Result<Box<dyn VfsMountedContainer>, VfsError> {
        let cfg = ctx.allowance.config();
        let limits = archive_limits_for(ctx);
        let raw = slice.read_all(cfg.max_total_inflated_bytes)?;
        ctx.tracker.record_decompression();
        let mut decoded = rar_decode(&raw, &limits).map_err(|e| map_archive_err("rar", e))?;
        let total_out: u64 = decoded.iter().map(|e| e.data.len() as u64).sum();
        ctx.allowance
            .reserve_inflated_bytes(total_out, 0, raw.len() as u64)?;
        ctx.tracker.record_mem_copy(total_out);
        decoded.sort_by(|a, b| a.path.cmp(&b.path));

        let mut entries = Vec::with_capacity(decoded.len());
        let mut slices = Vec::with_capacity(decoded.len());
        let mut by_path = BTreeMap::new();
        for (idx, item) in decoded.into_iter().enumerate() {
            if by_path.insert(item.path.clone(), idx).is_some() {
                return Err(VfsError::CorruptContainer {
                    format: "rar",
                    detail: format!("duplicate entry path `{}`", item.path),
                });
            }
            let is_dir = item.kind == EntryKind::Directory;
            let len = item.data.len() as u64;
            entries.push(VfsEntryMeta {
                path: item.path,
                kind: if is_dir {
                    VfsEntryKind::Directory
                } else {
                    VfsEntryKind::File
                },
                uncompressed_size: if is_dir { 0 } else { len },
                compressed_size: if is_dir { 0 } else { len },
                compression: CompressionCodec::Named("rar".to_owned()),
                crc32: None,
                is_zero_copy_eligible: false,
            });
            slices.push((!is_dir).then(|| VfsSlice::from_bytes(item.data)));
        }
        Ok(Box::new(MemArchiveView {
            format: "rar",
            entries,
            slices,
            by_path,
        }))
    }
}
