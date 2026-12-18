//! Compression, archive entries and read-only in-memory mounts for Zed codecs.
#![forbid(unsafe_code)]

use crate::codec_archive::*;
use crate::codec_value::{CodecFailure, CodecValue as V, Output};
use crate::vfs::{AccessHint, VfsMount, VfsMountContext, VfsSlice, normalize_entry_path};

/// Default anti-zip-bomb ceiling for decompressed stream and container archive output (`64 MiB`).
pub const MAX_DECOMPRESSED_BYTES: u64 = 64 * 1024 * 1024;

impl From<ArchiveError> for CodecFailure {
    fn from(err: ArchiveError) -> Self {
        let (at, layer) = match &err {
            ArchiveError::CorruptData { at, layer, .. } | ArchiveError::Truncated { at, layer } => {
                (*at, *layer)
            }
            ArchiveError::CorruptChecksum { layer, .. }
            | ArchiveError::OutputLimitExceeded { layer, .. }
            | ArchiveError::EntryCountExceeded { layer, .. }
            | ArchiveError::CompressionRatioExceeded { layer, .. }
            | ArchiveError::EncryptedArchive { layer }
            | ArchiveError::UnsupportedMethod { layer, .. } => (0, *layer),
            ArchiveError::UnsafeArchivePath { .. } | ArchiveError::EntryNotFound { .. } => {
                (0, "archive")
            }
        };
        Self {
            at,
            layer,
            why: err.to_string(),
        }
    }
}

fn build_archive_limits(encode: bool, param: i64) -> Result<ArchiveLimits, CodecFailure> {
    let mut limits = ArchiveLimits {
        max_uncompressed_bytes: MAX_DECOMPRESSED_BYTES,
        ..ArchiveLimits::default()
    };
    if !encode && param > 0 {
        let bound = param as u64;
        if bound > MAX_DECOMPRESSED_BYTES {
            return Err(CodecFailure::invalid(
                "archive",
                "max decompressed byte limit exceeds MAX_DECOMPRESSED_BYTES",
            ));
        }
        limits.max_uncompressed_bytes = bound;
    }
    Ok(limits)
}

pub(crate) fn apply(id: u64, encode: bool, param: i64, value: V<'_>) -> Output {
    let limits = build_archive_limits(encode, param)?;
    match id {
        31..=33 => apply_stream(id, encode, &limits, value),
        36 | 37 => vfs(id, value, limits.max_uncompressed_bytes),
        34 | 35 | 39 | 40 => apply_container(id, encode, &limits, value),
        _ => Err(CodecFailure::invalid("archive", "unknown archive layer")),
    }
}

fn apply_stream(id: u64, encode: bool, limits: &ArchiveLimits, value: V<'_>) -> Output {
    let data = value.bytes()?;
    let (layer, res) = match (id, encode) {
        (31, true) => ("gzip", Ok(gzip_encode(data))),
        (31, false) => ("gzip", gzip_decode(data, limits)),
        (32, true) => ("bzip2", Ok(bzip2_encode(data))),
        (32, false) => ("bzip2", bzip2_decode(data, limits)),
        (_, true) => ("xz", Ok(xz_encode(data))),
        (_, false) => ("xz", xz_decode(data, limits)),
    };
    let bytes = res.map_err(|err| {
        let mut fail = CodecFailure::from(err);
        fail.layer = layer;
        fail
    })?;
    Ok(V::Bytes(bytes.into()))
}

fn apply_container(id: u64, encode: bool, limits: &ArchiveLimits, value: V<'_>) -> Output {
    if encode {
        let V::List(items) = value else {
            return Err(CodecFailure::invalid("codec", "expected array"));
        };
        let entries = items
            .into_iter()
            .map(read_entry_owned)
            .collect::<Result<Vec<_>, _>>()?;
        let bytes = match id {
            34 => tar_encode(&entries)?,
            35 => zip_encode(&entries, ZipMethod::Stored)?,
            39 => rar5_encode(&entries, RarMethod::Stored)?,
            _ => rar5_encode(&entries, RarMethod::LzssHuffman)?,
        };
        return Ok(V::Bytes(bytes.into()));
    }
    let data = value.bytes()?;
    let entries = match id {
        34 => tar_decode_raw(data, limits)?,
        35 => zip_decode(data, limits)?,
        _ => rar_decode(data, limits)?,
    };
    Ok(V::List(
        entries
            .into_iter()
            .map(|e| {
                V::Tuple(vec![
                    V::Text(e.path),
                    V::Int(i128::from(e.kind == EntryKind::Directory)),
                    V::Bytes(e.data.into()),
                ])
            })
            .collect(),
    ))
}

fn read_entry_owned(value: V<'_>) -> Result<ArchiveEntry, CodecFailure> {
    if let V::Tuple(tuple) = value
        && let Ok([V::Text(path), V::Int(kind), V::Bytes(data)]) = <[V<'_>; 3]>::try_from(tuple)
    {
        let norm = normalize_archive_path(&path)?;
        return match kind {
            0 => Ok(ArchiveEntry::file(norm, data.into_owned())),
            1 if data.is_empty() => Ok(ArchiveEntry::dir(norm)),
            _ => Err(CodecFailure::invalid(
                "archive",
                "invalid entry kind or directory payload",
            )),
        };
    }
    Err(CodecFailure::invalid(
        "archive",
        "expected (path, kind, bytes)",
    ))
}

fn vfs(id: u64, value: V<'_>, max: u64) -> Output {
    let fail = |err: crate::vfs::VfsError| CodecFailure::invalid("vfs", &err.to_string());
    let (bytes, path) = if id == 36 {
        (value.bytes()?, None)
    } else if let V::Tuple(pair) = &value
        && let [wire, V::Text(path)] = pair.as_slice()
    {
        (
            wire.bytes()?,
            Some(normalize_entry_path(path).map_err(fail)?),
        )
    } else {
        return Err(CodecFailure::invalid("vfs", "expected (archive, path)"));
    };
    let ctx = VfsMountContext::new(Default::default(), Default::default());
    let mount = VfsMount::open_slice(VfsSlice::from_bytes(bytes.to_vec()), ctx).map_err(fail)?;
    if let Some(p) = path {
        let entry = mount
            .open_entry(&p, AccessHint::SingleSequential)
            .map_err(fail)?;
        Ok(V::Bytes(entry.read_all(max).map_err(fail)?.into()))
    } else {
        Ok(V::List(
            mount
                .entries()
                .iter()
                .map(|e| V::Text(e.path.clone()))
                .collect(),
        ))
    }
}
