//! Pure safe-Rust wrapping compression codecs (`gzip`, `bzip2`, `xz`) and
//! container archive codecs (`tar`, `.tar.gz`/`.tar.bz2`/`.tar.xz`, `zip`,
//! `rar` v4/v5).
//!
//! Follows Postel's Law (liberal accept of multi-member streams, optional
//! headers, PAX/GNU/ustar/V7 tar variants, ZIP64 & data descriptors, and
//! RAR4/RAR5 headers; strict canonical deterministic emit) with fail-closed
//! anti-zip-bomb [`ArchiveLimits`], strict checksum verification, and
//! anti-ZipSlip path normalization.

#![forbid(unsafe_code)]

pub mod bzip2;
pub mod bzip2_enc;
pub mod crc;
pub mod deflate;
pub mod deflate_enc;
pub mod gzip;
pub mod limits;
pub mod lzma;
pub mod lzma_enc;
pub mod rar;
mod rar5_lzss;
pub mod tar;
#[cfg(test)]
mod tests_container;
#[cfg(test)]
mod tests_security;
#[cfg(test)]
mod tests_stream;
pub mod wrap;
pub mod xz;
pub mod zip;

pub use bzip2::bzip2_decode;
pub use bzip2_enc::bzip2_encode;
pub use crc::{crc32_bzip2, crc32_ieee, crc64_xz, sha256};
pub use deflate::{deflate_raw, inflate_raw, inflate_raw_with_consumed};
pub use gzip::{gzip_decode, gzip_encode};
pub use limits::{ArchiveError, ArchiveLimits, fnv1a_64_str, normalize_archive_path};
pub use lzma::lzma2_decode_with_consumed;
pub use lzma_enc::lzma2_encode;
pub use rar::{RAR4_MAGIC, RAR5_MAGIC, RarMethod, rar_decode, rar5_encode};
pub use tar::{tar_decode_auto, tar_decode_raw, tar_encode};
pub use wrap::{
    ArchiveKind, Bzip2Codec, CompressionCodec, CompressionKind, GzipCodec, IdentityCodec,
    InnerCodec, TarArchiveCodec, ThenCodec, Utf8TextCodec, XzCodec, detect_archive,
    detect_compression, unwrap_compressed,
};
pub use xz::{xz_decode, xz_encode};
pub use zip::{ZipMethod, zip_decode, zip_encode};

/// Kind of entry stored inside a container archive.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EntryKind {
    /// Regular byte-payload file.
    File,
    /// Directory node.
    Directory,
}

/// Normalized entry decoded from or encoded into a `tar`, `zip`, or `rar` container.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArchiveEntry {
    /// Normalized relative POSIX path (validated against traversal attacks).
    pub path: String,
    /// Regular file or directory marker.
    pub kind: EntryKind,
    /// Raw file bytes (empty for directories).
    pub data: Vec<u8>,
}

impl ArchiveEntry {
    /// Creates a regular file entry with raw `data`.
    #[must_use]
    pub fn file(path: impl Into<String>, data: impl Into<Vec<u8>>) -> Self {
        Self {
            path: path.into(),
            kind: EntryKind::File,
            data: data.into(),
        }
    }

    /// Creates a directory entry.
    #[must_use]
    pub fn dir(path: impl Into<String>) -> Self {
        Self {
            path: path.into(),
            kind: EntryKind::Directory,
            data: Vec::new(),
        }
    }
}

/// Deterministic open-addressed `O(1)` zero-allocation archive entry index.
#[derive(Clone, Debug)]
pub struct ArchiveIndex {
    entries: Vec<ArchiveEntry>,
    slots: Vec<u32>,
    mask: usize,
}

impl ArchiveIndex {
    /// Builds an `O(1)` lookup index over `entries` using deterministic FNV-1a hashing.
    #[must_use]
    pub fn from_entries(entries: Vec<ArchiveEntry>) -> Self {
        let cap = (entries.len().saturating_mul(2)).next_power_of_two().max(4);
        let mask = cap - 1;
        let mut slots = vec![u32::MAX; cap];
        for (idx, ent) in entries.iter().enumerate() {
            let mut pos = (fnv1a_64_str(&ent.path) as usize) & mask;
            while slots[pos] != u32::MAX {
                let existing = slots[pos] as usize;
                if entries[existing].path == ent.path {
                    break;
                }
                pos = (pos + 1) & mask;
            }
            slots[pos] = idx as u32;
        }
        Self {
            entries,
            slots,
            mask,
        }
    }

    /// Returns all entries in archive order.
    #[must_use]
    pub fn entries(&self) -> &[ArchiveEntry] {
        &self.entries
    }

    /// Returns the number of indexed entries.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when the index contains zero entries.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Zero-allocation `O(1)` lookup by exact normalized path (no allocations on hit or miss).
    #[must_use]
    pub fn get_exact(&self, normalized_path: &str) -> Option<&ArchiveEntry> {
        let mut pos = (fnv1a_64_str(normalized_path) as usize) & self.mask;
        loop {
            let slot = self.slots[pos];
            if slot == u32::MAX {
                return None;
            }
            let ent = &self.entries[slot as usize];
            if ent.path == normalized_path {
                return Some(ent);
            }
            pos = (pos + 1) & self.mask;
        }
    }

    /// Normalizes `path` (enforcing ZipSlip checks) and performs an `O(1)` lookup.
    pub fn fetch(&self, path: &str) -> Result<&ArchiveEntry, ArchiveError> {
        let norm = normalize_archive_path(path)?;
        self.get_exact(&norm)
            .ok_or(ArchiveError::EntryNotFound { path: norm })
    }
}

/// Auto-detects container format (`tar`, `.tar.{gz,bz2,xz}`, `zip`, `rar` v4/v5)
/// and extracts all entries into an `O(1)` [`ArchiveIndex`].
pub fn extract_archive(data: &[u8], limits: &ArchiveLimits) -> Result<ArchiveIndex, ArchiveError> {
    let entries = match detect_archive(data) {
        ArchiveKind::Zip => zip_decode(data, limits)?,
        ArchiveKind::Rar4 | ArchiveKind::Rar5 => rar_decode(data, limits)?,
        ArchiveKind::Tar | ArchiveKind::TarGzip | ArchiveKind::TarBzip2 | ArchiveKind::TarXz => {
            tar_decode_auto(data, limits)?
        }
        ArchiveKind::Unknown => {
            // Liberally attempt raw TAR parsing for legacy V7 tarballs lacking "ustar" magic.
            if data.len() >= 512 {
                tar_decode_raw(data, limits)?
            } else {
                return Err(ArchiveError::CorruptData {
                    layer: "archive",
                    at: 0,
                    why: "unrecognized archive container format",
                });
            }
        }
    };
    Ok(ArchiveIndex::from_entries(entries))
}

/// Lists normalized entry paths in an archive container (auto-detecting format).
pub fn list_archive(data: &[u8], limits: &ArchiveLimits) -> Result<Vec<String>, ArchiveError> {
    let idx = extract_archive(data, limits)?;
    Ok(idx.entries().iter().map(|e| e.path.clone()).collect())
}

/// Extracts a single file's bytes from any supported archive container by path.
pub fn fetch_archive_entry(
    data: &[u8],
    path: &str,
    limits: &ArchiveLimits,
) -> Result<Vec<u8>, ArchiveError> {
    let idx = extract_archive(data, limits)?;
    Ok(idx.fetch(path)?.data.clone())
}
