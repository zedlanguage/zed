//! Fail-closed safety limits, error taxonomy, and ZipSlip path normalization
//! shared across all compression and container archive codecs.

#![forbid(unsafe_code)]

use thiserror::Error;

/// Fail-closed resource and anti-zip-bomb limits for archive extraction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ArchiveLimits {
    /// Maximum total uncompressed bytes permitted across a stream or archive.
    pub max_uncompressed_bytes: u64,
    /// Maximum number of entries permitted in a container archive.
    pub max_entry_count: usize,
    /// Maximum permitted output-to-input expansion ratio (applied once output exceeds 16,384 bytes).
    pub max_compression_ratio: u32,
}

impl Default for ArchiveLimits {
    fn default() -> Self {
        Self {
            max_uncompressed_bytes: 64 * 1024 * 1024,
            max_entry_count: 65_536,
            max_compression_ratio: 100,
        }
    }
}

impl ArchiveLimits {
    /// Checks output byte budget and anti-zip-bomb expansion ratio.
    pub fn check_output(
        &self,
        layer: &'static str,
        compressed_len: u64,
        uncompressed_len: u64,
    ) -> Result<(), ArchiveError> {
        if uncompressed_len > self.max_uncompressed_bytes {
            return Err(ArchiveError::OutputLimitExceeded {
                layer,
                limit: self.max_uncompressed_bytes,
            });
        }
        if self.max_compression_ratio > 0 && uncompressed_len > 16_384 {
            let max_allowed = compressed_len
                .max(1)
                .saturating_mul(u64::from(self.max_compression_ratio));
            if uncompressed_len > max_allowed {
                return Err(ArchiveError::CompressionRatioExceeded {
                    layer,
                    ratio: uncompressed_len / compressed_len.max(1),
                    max_ratio: self.max_compression_ratio,
                });
            }
        }
        Ok(())
    }

    /// Checks container entry-count budget.
    pub const fn check_entries(
        &self,
        layer: &'static str,
        count: usize,
    ) -> Result<(), ArchiveError> {
        if count > self.max_entry_count {
            return Err(ArchiveError::EntryCountExceeded {
                layer,
                limit: self.max_entry_count,
            });
        }
        Ok(())
    }
}

/// Fail-closed error taxonomy for wrapping compression and container archive codecs.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ArchiveError {
    /// Wire stream or header structure violates format invariants.
    #[error("[{layer}] corrupt data at byte {at}: {why}")]
    CorruptData {
        /// Codec layer emitting the failure.
        layer: &'static str,
        /// Byte offset where corruption was detected.
        at: u64,
        /// Short diagnostic reason.
        why: &'static str,
    },
    /// Input ended before completing a required header, block, or trailer.
    #[error("[{layer}] truncated input at byte {at}")]
    Truncated {
        /// Codec layer emitting the failure.
        layer: &'static str,
        /// Byte offset where additional bytes were needed.
        at: u64,
    },
    /// Integrity checksum (CRC-32, CRC-64, SHA-256, or header sum) mismatch.
    #[error("[{layer}] checksum mismatch: expected {expected:#x}, actual {actual:#x}")]
    CorruptChecksum {
        /// Codec layer emitting the failure.
        layer: &'static str,
        /// Expected digest value (truncated to low 64 bits for SHA-256).
        expected: u64,
        /// Actual computed digest value.
        actual: u64,
    },
    /// Decompressed byte total exceeded [`ArchiveLimits::max_uncompressed_bytes`].
    #[error("[{layer}] uncompressed output exceeded limit of {limit} bytes")]
    OutputLimitExceeded {
        /// Codec layer emitting the failure.
        layer: &'static str,
        /// Configured byte ceiling.
        limit: u64,
    },
    /// Entry count exceeded [`ArchiveLimits::max_entry_count`].
    #[error("[{layer}] entry count exceeded limit of {limit}")]
    EntryCountExceeded {
        /// Codec layer emitting the failure.
        layer: &'static str,
        /// Configured entry ceiling.
        limit: usize,
    },
    /// Compression expansion ratio exceeded [`ArchiveLimits::max_compression_ratio`].
    #[error("[{layer}] expansion ratio {ratio}x exceeded max {max_ratio}x")]
    CompressionRatioExceeded {
        /// Codec layer emitting the failure.
        layer: &'static str,
        /// Observed expansion ratio.
        ratio: u64,
        /// Configured ratio ceiling.
        max_ratio: u32,
    },
    /// Archive entry path attempted directory traversal or used forbidden path syntax.
    #[error("unsafe archive path rejected: `{path}`")]
    UnsafeArchivePath {
        /// Original rejected entry path.
        path: String,
    },
    /// Archive or entry is encrypted and cannot be extracted without credentials.
    #[error("[{layer}] encrypted archive or entry rejected")]
    EncryptedArchive {
        /// Codec layer emitting the failure.
        layer: &'static str,
    },
    /// Container uses an unsupported compression method or filter.
    #[error("[{layer}] unsupported compression method {method}")]
    UnsupportedMethod {
        /// Codec layer emitting the failure.
        layer: &'static str,
        /// Numeric method or filter identifier.
        method: u32,
    },
    /// Requested entry path does not exist in the archive.
    #[error("archive entry not found: `{path}`")]
    EntryNotFound {
        /// Normalized path queried.
        path: String,
    },
}

impl ArchiveError {
    pub(crate) const fn corrupt(layer: &'static str, at: u64, why: &'static str) -> Self {
        Self::CorruptData { layer, at, why }
    }

    pub(crate) const fn truncated(layer: &'static str, at: u64) -> Self {
        Self::Truncated { layer, at }
    }

    pub(crate) const fn bad_crc(layer: &'static str, expected: u64, actual: u64) -> Self {
        Self::CorruptChecksum {
            layer,
            expected,
            actual,
        }
    }
}

/// Normalizes and validates an archive entry path against ZipSlip traversal attacks.
///
/// Rejects empty paths, NUL bytes, backslashes, leading `/` (absolute paths),
/// Windows drive prefixes (`C:`), and any `..` segment. Strips benign leading `./`
/// prefixes and trailing `/` delimiters.
pub fn normalize_archive_path(raw: &str) -> Result<String, ArchiveError> {
    if raw.is_empty() || raw.bytes().any(|b| b == 0 || b == b'\\') || raw.starts_with('/') {
        return Err(ArchiveError::UnsafeArchivePath {
            path: raw.to_owned(),
        });
    }
    let mut parts = Vec::new();
    for seg in raw.split('/') {
        if seg.is_empty() || seg == "." {
            continue;
        }
        if seg == ".." {
            return Err(ArchiveError::UnsafeArchivePath {
                path: raw.to_owned(),
            });
        }
        let sb = seg.as_bytes();
        if parts.is_empty() && sb.len() >= 2 && sb[0].is_ascii_alphabetic() && sb[1] == b':' {
            return Err(ArchiveError::UnsafeArchivePath {
                path: raw.to_owned(),
            });
        }
        parts.push(seg);
    }
    if parts.is_empty() {
        return Err(ArchiveError::UnsafeArchivePath {
            path: raw.to_owned(),
        });
    }
    Ok(parts.join("/"))
}

/// Deterministic 64-bit FNV-1a hash for `O(1)` archive index lookup tables.
#[must_use]
pub fn fnv1a_64_str(s: &str) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in s.as_bytes() {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    h
}

/// Reads a little-endian `u16` from an already-bounds-checked slice at `off`.
pub(crate) const fn u16_le(s: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([s[off], s[off + 1]])
}

/// Reads a little-endian `u32` from an already-bounds-checked slice at `off`.
pub(crate) const fn u32_le(s: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([s[off], s[off + 1], s[off + 2], s[off + 3]])
}

/// Reads a little-endian `u64` from an already-bounds-checked slice at `off`.
pub(crate) const fn u64_le(s: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        s[off],
        s[off + 1],
        s[off + 2],
        s[off + 3],
        s[off + 4],
        s[off + 5],
        s[off + 6],
        s[off + 7],
    ])
}

/// Reads a little-endian `u16` at `off`, returning [`ArchiveError::Truncated`] on OOB.
pub fn read_u16_le(data: &[u8], off: usize, layer: &'static str) -> Result<u16, ArchiveError> {
    let slice = data
        .get(off..off.saturating_add(2))
        .ok_or(ArchiveError::Truncated {
            layer,
            at: off as u64,
        })?;
    Ok(u16::from_le_bytes([slice[0], slice[1]]))
}

/// Reads a little-endian `u32` at `off`, returning [`ArchiveError::Truncated`] on OOB.
pub fn read_u32_le(data: &[u8], off: usize, layer: &'static str) -> Result<u32, ArchiveError> {
    let slice = data
        .get(off..off.saturating_add(4))
        .ok_or(ArchiveError::Truncated {
            layer,
            at: off as u64,
        })?;
    Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

/// Reads a little-endian `u64` at `off`, returning [`ArchiveError::Truncated`] on OOB.
pub fn read_u64_le(data: &[u8], off: usize, layer: &'static str) -> Result<u64, ArchiveError> {
    let slice = data
        .get(off..off.saturating_add(8))
        .ok_or(ArchiveError::Truncated {
            layer,
            at: off as u64,
        })?;
    Ok(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}
