//! Compression, archive entries and read-only in-memory mounts for Zed codecs.
#![forbid(unsafe_code)]

use crate::codec_archive::*;
use crate::codec_value::{CodecFailure, CodecValue as V, Output};
use crate::vfs::{AccessHint, VfsMount, VfsMountContext, VfsSlice, normalize_entry_path};

impl From<ArchiveError> for CodecFailure {
    fn from(err: ArchiveError) -> Self {
        let (at, layer) = match &err {
            ArchiveError::CorruptData { at, layer, .. } | ArchiveError::Truncated { at, layer } => {
                (*at, *layer)
            }
            _ => (0, "archive"),
        };
        Self {
            at,
            layer,
            why: err.to_string(),
        }
    }
}

pub(crate) fn apply(id: u64, encode: bool, value: V<'_>) -> Output {
    let limits = ArchiveLimits::default();
    if id <= 33 {
        let data = value.bytes()?;
        let bytes = match (id, encode) {
            (31, true) => gzip_encode(data),
            (31, false) => gzip_decode(data, &limits)?,
            (32, true) => bzip2_encode(data),
            (32, false) => bzip2_decode(data, &limits)?,
            (_, true) => xz_encode(data),
            (_, false) => xz_decode(data, &limits)?,
        };
        return Ok(V::Bytes(bytes.into()));
    }
    if id >= 36 {
        return vfs(id, value, limits.max_uncompressed_bytes);
    }
    if encode {
        let entries = value
            .items()?
            .iter()
            .map(read_entry)
            .collect::<Result<Vec<_>, _>>()?;
        let bytes = if id == 34 {
            tar_encode(&entries)?
        } else {
            zip_encode(&entries, ZipMethod::Stored)?
        };
        return Ok(V::Bytes(bytes.into()));
    }
    let data = value.bytes()?;
    let entries = if id == 34 {
        tar_decode_raw(data, &limits)?
    } else {
        zip_decode(data, &limits)?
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

fn read_entry(value: &V<'_>) -> Result<ArchiveEntry, CodecFailure> {
    if let V::Tuple(tuple) = value
        && let [V::Text(path), V::Int(kind), V::Bytes(data)] = tuple.as_slice()
    {
        return match kind {
            0 => Ok(ArchiveEntry::file(path, data.to_vec())),
            1 if data.is_empty() => Ok(ArchiveEntry::dir(path)),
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
