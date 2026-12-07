//! Composable wrapping compression codecs (`CompressionCodec` + `.then(...)`),
//! zero-allocation `O(1)` magic detection, and automatic decompression unwrapping.

#![forbid(unsafe_code)]

use super::ArchiveEntry;
use super::bzip2::bzip2_decode;
use super::bzip2_enc::bzip2_encode;
use super::gzip::{gzip_decode, gzip_encode};
use super::limits::{ArchiveError, ArchiveLimits};
use super::rar::{RAR4_MAGIC, RAR5_MAGIC};
use super::tar::{tar_decode_raw, tar_encode};
use super::xz::{xz_decode, xz_encode};

/// Detected wrapping compression format from stream magic bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CompressionKind {
    /// Uncompressed raw byte stream.
    None,
    /// RFC 1952 `gzip` stream (`1F 8B`).
    Gzip,
    /// `bzip2` stream (`BZh1`..`BZh9`).
    Bzip2,
    /// `.xz` Stream Format v1.0.4 (`FD 37 7A 58 5A 00`).
    Xz,
}

/// Detected container archive format (including compressed tarballs).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ArchiveKind {
    /// Uncompressed TAR archive (`ustar` magic at offset 257).
    Tar,
    /// Gzip-wrapped TAR archive (`.tar.gz` / `.tgz`).
    TarGzip,
    /// Bzip2-wrapped TAR archive (`.tar.bz2` / `.tbz2`).
    TarBzip2,
    /// XZ-wrapped TAR archive (`.tar.xz` / `.txz`).
    TarXz,
    /// PKZIP container (`PK\x03\x04` or empty archive `PK\x05\x06`).
    Zip,
    /// RAR4 container (`Rar!\x1a\x07\x00`).
    Rar4,
    /// RAR5 container (`Rar!\x1a\x07\x01\x00`).
    Rar5,
    /// Unrecognized byte stream.
    Unknown,
}

/// `O(1)` zero-allocation magic byte detector for wrapping compression formats.
#[must_use]
pub fn detect_compression(data: &[u8]) -> CompressionKind {
    if data.len() >= 2 && data[0] == 0x1f && data[1] == 0x8b {
        CompressionKind::Gzip
    } else if data.len() >= 4 && &data[0..3] == b"BZh" && (b'1'..=b'9').contains(&data[3]) {
        CompressionKind::Bzip2
    } else if data.len() >= 6 && data[0..6] == [0xfd, b'7', b'z', b'X', b'Z', 0x00] {
        CompressionKind::Xz
    } else {
        CompressionKind::None
    }
}

/// `O(1)` zero-allocation magic byte detector for archive containers.
#[must_use]
pub fn detect_archive(data: &[u8]) -> ArchiveKind {
    if data.starts_with(&RAR5_MAGIC) {
        return ArchiveKind::Rar5;
    }
    if data.starts_with(&RAR4_MAGIC) {
        return ArchiveKind::Rar4;
    }
    if data.len() >= 4
        && (data[0..4] == [0x50, 0x4b, 0x03, 0x04] || data[0..4] == [0x50, 0x4b, 0x05, 0x06])
    {
        return ArchiveKind::Zip;
    }
    match detect_compression(data) {
        CompressionKind::Gzip => ArchiveKind::TarGzip,
        CompressionKind::Bzip2 => ArchiveKind::TarBzip2,
        CompressionKind::Xz => ArchiveKind::TarXz,
        CompressionKind::None => {
            if data.len() >= 512 && &data[257..262] == b"ustar" {
                ArchiveKind::Tar
            } else {
                ArchiveKind::Unknown
            }
        }
    }
}

/// Auto-detects and unwraps `gzip`, `bzip2`, or `xz` compression (returning raw
/// bytes unchanged when `detect_compression(data) == CompressionKind::None`).
pub fn unwrap_compressed(data: &[u8], limits: &ArchiveLimits) -> Result<Vec<u8>, ArchiveError> {
    match detect_compression(data) {
        CompressionKind::None => {
            limits.check_output("raw", data.len() as u64, data.len() as u64)?;
            Ok(data.to_vec())
        }
        CompressionKind::Gzip => gzip_decode(data, limits),
        CompressionKind::Bzip2 => bzip2_decode(data, limits),
        CompressionKind::Xz => xz_decode(data, limits),
    }
}

/// Trait implemented by wrapping compression codecs (`gzip`, `bzip2`, `xz`, identity).
pub trait CompressionCodec: Sized {
    /// Returns the compression kind implemented by this codec.
    fn kind(&self) -> CompressionKind;

    /// Compresses `raw` into a canonical deterministic wire stream.
    fn compress(&self, raw: &[u8]) -> Vec<u8>;

    /// Decompresses `compressed` under fail-closed `limits`.
    fn decompress(
        &self,
        compressed: &[u8],
        limits: &ArchiveLimits,
    ) -> Result<Vec<u8>, ArchiveError>;

    /// Composes this outer compression codec with an inner [`InnerCodec`] (`outer.then(inner)`).
    fn then<I: InnerCodec>(self, inner: I) -> ThenCodec<Self, I> {
        ThenCodec { outer: self, inner }
    }
}

/// Trait implemented by inner codecs composed beneath a [`CompressionCodec`].
pub trait InnerCodec {
    /// Decoded value type produced by this inner codec.
    type Value;

    /// Encodes `value` into uncompressed bytes.
    fn encode_inner(&self, value: &Self::Value) -> Result<Vec<u8>, ArchiveError>;

    /// Decodes uncompressed `bytes` under `limits`.
    fn decode_inner(
        &self,
        bytes: &[u8],
        limits: &ArchiveLimits,
    ) -> Result<Self::Value, ArchiveError>;
}

/// Composed outer-compression + inner-format codec (`outer.then(inner)`).
#[derive(Clone, Copy, Debug)]
pub struct ThenCodec<O, I> {
    outer: O,
    inner: I,
}

impl<O: CompressionCodec, I: InnerCodec> ThenCodec<O, I> {
    /// Encodes `value` via the inner codec and wraps the result with the outer compressor.
    pub fn wrap_encode(&self, value: &I::Value) -> Result<Vec<u8>, ArchiveError> {
        let raw = self.inner.encode_inner(value)?;
        Ok(self.outer.compress(&raw))
    }

    /// Decompresses `bytes` via the outer codec and decodes the inner format under `limits`.
    pub fn wrap_decode(
        &self,
        bytes: &[u8],
        limits: &ArchiveLimits,
    ) -> Result<I::Value, ArchiveError> {
        let raw = self.outer.decompress(bytes, limits)?;
        self.inner.decode_inner(&raw, limits)
    }
}

/// RFC 1952 `gzip` wrapping compression codec.
#[derive(Clone, Copy, Debug, Default)]
pub struct GzipCodec;

impl CompressionCodec for GzipCodec {
    fn kind(&self) -> CompressionKind {
        CompressionKind::Gzip
    }

    fn compress(&self, raw: &[u8]) -> Vec<u8> {
        gzip_encode(raw)
    }

    fn decompress(
        &self,
        compressed: &[u8],
        limits: &ArchiveLimits,
    ) -> Result<Vec<u8>, ArchiveError> {
        gzip_decode(compressed, limits)
    }
}

/// `bzip2` (`BZh9`) wrapping compression codec.
#[derive(Clone, Copy, Debug, Default)]
pub struct Bzip2Codec;

impl CompressionCodec for Bzip2Codec {
    fn kind(&self) -> CompressionKind {
        CompressionKind::Bzip2
    }

    fn compress(&self, raw: &[u8]) -> Vec<u8> {
        bzip2_encode(raw)
    }

    fn decompress(
        &self,
        compressed: &[u8],
        limits: &ArchiveLimits,
    ) -> Result<Vec<u8>, ArchiveError> {
        bzip2_decode(compressed, limits)
    }
}

/// `.xz` Stream Format v1.0.4 (LZMA2 + CRC-64) wrapping compression codec.
#[derive(Clone, Copy, Debug, Default)]
pub struct XzCodec;

impl CompressionCodec for XzCodec {
    fn kind(&self) -> CompressionKind {
        CompressionKind::Xz
    }

    fn compress(&self, raw: &[u8]) -> Vec<u8> {
        xz_encode(raw)
    }

    fn decompress(
        &self,
        compressed: &[u8],
        limits: &ArchiveLimits,
    ) -> Result<Vec<u8>, ArchiveError> {
        xz_decode(compressed, limits)
    }
}

/// Identity pass-through compression codec.
#[derive(Clone, Copy, Debug, Default)]
pub struct IdentityCodec;

impl CompressionCodec for IdentityCodec {
    fn kind(&self) -> CompressionKind {
        CompressionKind::None
    }

    fn compress(&self, raw: &[u8]) -> Vec<u8> {
        raw.to_vec()
    }

    fn decompress(
        &self,
        compressed: &[u8],
        limits: &ArchiveLimits,
    ) -> Result<Vec<u8>, ArchiveError> {
        limits.check_output("identity", compressed.len() as u64, compressed.len() as u64)?;
        Ok(compressed.to_vec())
    }
}

/// Inner UTF-8 text codec composable under `gzip().then(Utf8TextCodec)` etc.
#[derive(Clone, Copy, Debug, Default)]
pub struct Utf8TextCodec;

impl InnerCodec for Utf8TextCodec {
    type Value = String;

    fn encode_inner(&self, value: &Self::Value) -> Result<Vec<u8>, ArchiveError> {
        Ok(value.as_bytes().to_vec())
    }

    fn decode_inner(
        &self,
        bytes: &[u8],
        _limits: &ArchiveLimits,
    ) -> Result<Self::Value, ArchiveError> {
        String::from_utf8(bytes.to_vec()).map_err(|_| ArchiveError::CorruptData {
            layer: "utf8",
            at: 0,
            why: "invalid UTF-8 payload inside compressed stream",
        })
    }
}

/// Inner POSIX TAR container codec composable under `GzipCodec.then(TarArchiveCodec)` etc.
#[derive(Clone, Copy, Debug, Default)]
pub struct TarArchiveCodec;

impl InnerCodec for TarArchiveCodec {
    type Value = Vec<ArchiveEntry>;

    fn encode_inner(&self, value: &Self::Value) -> Result<Vec<u8>, ArchiveError> {
        tar_encode(value)
    }

    fn decode_inner(
        &self,
        bytes: &[u8],
        limits: &ArchiveLimits,
    ) -> Result<Self::Value, ArchiveError> {
        tar_decode_raw(bytes, limits)
    }
}
