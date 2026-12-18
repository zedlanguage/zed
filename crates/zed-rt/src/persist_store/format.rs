//! Canonical binary framing and BLAKE3-256 verification for paged snapshots
//! and hash-chained WAL commit frames (`R7-03b/persist-store`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::store_schema::StoreRow;

use super::error::PersistError;
use super::format_codec::{
    Cursor, decode_row, decode_versioned_schema, encode_row, encode_str, encode_versioned_schema,
    encoded_row_len,
};
use super::schema::VersionedSchema;

pub(crate) use super::format_wal::decode_wal;

pub(crate) const SNAPSHOT_MAGIC: &[u8; 8] = b"ZEDPSNP1";
pub(crate) const WAL_MAGIC: &[u8; 8] = b"ZEDPWAL1";
pub(crate) const FRAME_MAGIC: &[u8; 4] = b"ZFRM";
const PAGE_DOMAIN: &[u8; 8] = b"ZEDPAGE1";
pub(super) const FRAME_KIND_COMMIT: u8 = 1;
pub(super) const WAL_HEADER_LEN: usize = 8 + 8 + 8 + 32 + 32;
pub(super) const FRAME_FIXED_HEADER_LEN: usize = 4 + 1 + 8 + 8 + 32 + 4 + 4;
pub(super) const BLAKE3_LEN: usize = 32;

/// Computes the 4-byte BLAKE3 checksum protecting the 57-byte WAL frame header
/// prefix (`magic | kind | gen | schema_ver | prev_hash | payload_len`) before
/// trusting `payload_len`.
pub(super) fn compute_frame_hdr_check(hdr_prefix: &[u8]) -> [u8; 4] {
    let digest = blake3::hash(hdr_prefix);
    let b = digest.as_bytes();
    [b[0], b[1], b[2], b[3]]
}

/// One committed mutation recorded inside a WAL frame.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum WalOp {
    Put(StoreRow),
    Delete,
}

/// Decoded snapshot metadata and live rows recovered from a verified snapshot blob.
#[derive(Clone, Debug)]
pub(crate) struct DecodedSnapshot {
    pub(crate) schema: VersionedSchema,
    pub(crate) generation: u64,
    pub(crate) rows: Vec<(String, u64, StoreRow)>,
}

/// Decoded WAL header verified by BLAKE3.
#[derive(Clone, Copy, Debug)]
pub(crate) struct DecodedWalHeader {
    pub(crate) schema_version: u64,
    pub(crate) base_generation: u64,
    pub(crate) schema_hash: [u8; 32],
    pub(crate) header_hash: [u8; 32],
}

/// Decoded and BLAKE3-verified commit frame from the WAL.
#[derive(Clone, Debug)]
pub(crate) struct DecodedWalFrame {
    pub(crate) generation: u64,
    pub(crate) schema_version: u64,
    pub(crate) ops: Vec<(String, WalOp)>,
    pub(crate) frame_hash: [u8; 32],
}

/// Result of decoding WAL frames with optional torn-tail truncation.
#[derive(Clone, Debug)]
pub(crate) struct WalReplayDecoded {
    pub(crate) header: DecodedWalHeader,
    pub(crate) frames: Vec<DecodedWalFrame>,
    pub(crate) valid_byte_len: usize,
    pub(crate) truncated_tail: bool,
}

/// Encodes a complete paged snapshot with header BLAKE3 and per-page domain-separated BLAKE3.
pub(crate) fn encode_snapshot(
    schema: &VersionedSchema,
    generation: u64,
    rows: &[(&str, u64, &StoreRow)],
    page_max_rows: usize,
) -> (Vec<u8>, u32) {
    let per_page = page_max_rows.max(1);
    let page_count = if rows.is_empty() {
        0u32
    } else {
        rows.len().div_ceil(per_page) as u32
    };
    let mut schema_blob = Vec::new();
    encode_versioned_schema(schema, &mut schema_blob);

    let mut total_pages_bytes = 0usize;
    let mut max_page_bytes = 0usize;
    for chunk in rows.chunks(per_page) {
        let mut p_len = 4usize;
        for &(key, _, row) in chunk {
            p_len += 4 + key.len() + 8 + encoded_row_len(row);
        }
        max_page_bytes = max_page_bytes.max(p_len);
        total_pages_bytes += 4 + 4 + p_len + BLAKE3_LEN;
    }
    let header_len = 8 + 8 + 8 + 32 + 4 + 8 + 4 + schema_blob.len() + BLAKE3_LEN;
    let mut out = Vec::with_capacity(header_len + total_pages_bytes);
    out.extend_from_slice(SNAPSHOT_MAGIC);
    out.extend_from_slice(&schema.version().to_le_bytes());
    out.extend_from_slice(&generation.to_le_bytes());
    out.extend_from_slice(&schema.schema_hash());
    out.extend_from_slice(&page_count.to_le_bytes());
    out.extend_from_slice(&(rows.len() as u64).to_le_bytes());
    out.extend_from_slice(&(schema_blob.len() as u32).to_le_bytes());
    out.extend_from_slice(&schema_blob);
    let header_hash = *blake3::hash(&out).as_bytes();
    out.extend_from_slice(&header_hash);

    let mut page_buf = Vec::with_capacity(max_page_bytes);
    for (page_idx, chunk) in rows.chunks(per_page).enumerate() {
        page_buf.clear();
        page_buf.extend_from_slice(&(chunk.len() as u32).to_le_bytes());
        for &(key, write_gen, row) in chunk {
            encode_str(key, &mut page_buf);
            page_buf.extend_from_slice(&write_gen.to_le_bytes());
            encode_row(row, &mut page_buf);
        }
        let pid = page_idx as u32;
        let digest = compute_page_hash(schema.version(), generation, pid, &page_buf);
        out.extend_from_slice(&pid.to_le_bytes());
        out.extend_from_slice(&(page_buf.len() as u32).to_le_bytes());
        out.extend_from_slice(&page_buf);
        out.extend_from_slice(&digest);
    }

    (out, page_count)
}

/// Decodes and cryptographically verifies a paged snapshot blob.
pub(crate) fn decode_snapshot(bytes: &[u8]) -> Result<DecodedSnapshot, PersistError> {
    let mut cur = Cursor::new(bytes);
    let magic = cur.take_array::<8>("snapshot magic")?;
    if &magic != SNAPSHOT_MAGIC {
        return Err(PersistError::CorruptHeader {
            detail: "invalid snapshot magic bytes".to_owned(),
        });
    }
    let version = cur.read_u64("snapshot version")?;
    let generation = cur.read_u64("snapshot generation")?;
    let stored_schema_hash = cur.take_array::<32>("snapshot schema hash")?;
    let page_count = cur.read_u32("snapshot page_count")?;
    let row_count = cur.read_u64("snapshot row_count")?;
    let schema_len = cur.read_u32("snapshot schema_len")? as usize;
    let schema_bytes = cur.take_slice(schema_len, "snapshot schema blob")?;
    let header_end = cur.pos();
    let stored_header_hash = cur.take_array::<32>("snapshot header blake3")?;
    let actual_header_hash = *blake3::hash(&bytes[..header_end]).as_bytes();
    if stored_header_hash != actual_header_hash {
        return Err(PersistError::CorruptHeader {
            detail: "snapshot header BLAKE3 checksum mismatch".to_owned(),
        });
    }

    let schema = decode_versioned_schema(schema_bytes)?;
    if schema.version() != version || schema.schema_hash() != stored_schema_hash {
        return Err(PersistError::CorruptHeader {
            detail: "snapshot schema metadata disagrees with header digest".to_owned(),
        });
    }

    let rows = decode_snapshot_pages(&mut cur, version, generation, page_count, row_count)?;
    if cur.remaining() != 0 {
        return Err(PersistError::CorruptHeader {
            detail: format!(
                "unexpected {} trailing bytes after snapshot pages",
                cur.remaining()
            ),
        });
    }
    Ok(DecodedSnapshot {
        schema,
        generation,
        rows,
    })
}

fn decode_snapshot_pages(
    cur: &mut Cursor<'_>,
    version: u64,
    generation: u64,
    page_count: u32,
    expected_rows: u64,
) -> Result<Vec<(String, u64, StoreRow)>, PersistError> {
    let cap = (expected_rows as usize).min(cur.remaining());
    let mut rows = Vec::with_capacity(cap);
    for expected_idx in 0..page_count {
        let pid = cur.read_u32("page_index")?;
        if pid != expected_idx {
            return Err(PersistError::CorruptHeader {
                detail: format!(
                    "snapshot page index mismatch: expected {expected_idx}, found {pid}"
                ),
            });
        }
        let payload_len = cur.read_u32("page payload_len")? as usize;
        let payload = cur.take_slice(payload_len, "page payload")?;
        let stored_hash = cur.take_array::<32>("page blake3")?;
        let actual_hash = compute_page_hash(version, generation, pid, payload);
        if stored_hash != actual_hash {
            return Err(PersistError::CorruptPage {
                page_index: pid,
                expected: stored_hash,
                actual: actual_hash,
            });
        }
        decode_page_rows(payload, pid, &mut rows)?;
    }
    if rows.len() as u64 != expected_rows {
        return Err(PersistError::CorruptHeader {
            detail: format!(
                "snapshot row_count mismatch: header says {expected_rows}, pages contain {}",
                rows.len()
            ),
        });
    }
    Ok(rows)
}

fn decode_page_rows(
    payload: &[u8],
    page_index: u32,
    out: &mut Vec<(String, u64, StoreRow)>,
) -> Result<(), PersistError> {
    let mut pcur = Cursor::new(payload);
    let count = pcur.read_u32("page row count")? as usize;
    if count > pcur.remaining() {
        return Err(PersistError::CorruptHeader {
            detail: format!("snapshot page {page_index} declares impossible row count {count}"),
        });
    }
    for _ in 0..count {
        let key = pcur.read_string("row key")?;
        let write_gen = pcur.read_u64("row write_gen")?;
        let row = decode_row(&mut pcur)?;
        out.push((key, write_gen, row));
    }
    if pcur.remaining() != 0 {
        return Err(PersistError::CorruptHeader {
            detail: format!("snapshot page {page_index} has trailing unparsed bytes"),
        });
    }
    Ok(())
}

/// Encodes a fresh WAL header tied to `(schema_version, base_generation, schema_hash)`.
pub(crate) fn encode_wal_header(
    schema_version: u64,
    base_generation: u64,
    schema_hash: [u8; 32],
) -> (Vec<u8>, [u8; 32]) {
    let mut out = Vec::with_capacity(WAL_HEADER_LEN);
    out.extend_from_slice(WAL_MAGIC);
    out.extend_from_slice(&schema_version.to_le_bytes());
    out.extend_from_slice(&base_generation.to_le_bytes());
    out.extend_from_slice(&schema_hash);
    let digest = *blake3::hash(&out).as_bytes();
    out.extend_from_slice(&digest);
    (out, digest)
}

/// Encodes one hash-chained atomic commit batch frame into a single pre-sized buffer.
pub(crate) fn encode_wal_commit_frame(
    generation: u64,
    schema_version: u64,
    prev_frame_hash: [u8; 32],
    writes: &BTreeMap<String, WalOp>,
) -> (Vec<u8>, [u8; 32]) {
    let mut payload_bytes = 4usize;
    for (key, op) in writes {
        payload_bytes += 1 + 4 + key.len();
        if let WalOp::Put(row) = op {
            payload_bytes += encoded_row_len(row);
        }
    }
    let mut frame = Vec::with_capacity(FRAME_FIXED_HEADER_LEN + payload_bytes + BLAKE3_LEN);
    frame.extend_from_slice(FRAME_MAGIC);
    frame.push(FRAME_KIND_COMMIT);
    frame.extend_from_slice(&generation.to_le_bytes());
    frame.extend_from_slice(&schema_version.to_le_bytes());
    frame.extend_from_slice(&prev_frame_hash);
    frame.extend_from_slice(&0u32.to_le_bytes());
    frame.extend_from_slice(&[0u8; 4]);
    frame.extend_from_slice(&(writes.len() as u32).to_le_bytes());
    for (key, op) in writes {
        match op {
            WalOp::Put(row) => {
                frame.push(1);
                encode_str(key, &mut frame);
                encode_row(row, &mut frame);
            }
            WalOp::Delete => {
                frame.push(2);
                encode_str(key, &mut frame);
            }
        }
    }
    let payload_len = (frame.len() - FRAME_FIXED_HEADER_LEN) as u32;
    frame[53..57].copy_from_slice(&payload_len.to_le_bytes());
    let hdr_check = compute_frame_hdr_check(&frame[0..57]);
    frame[57..61].copy_from_slice(&hdr_check);
    let frame_hash = *blake3::hash(&frame).as_bytes();
    frame.extend_from_slice(&frame_hash);
    (frame, frame_hash)
}

fn compute_page_hash(version: u64, generation: u64, page_index: u32, payload: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(PAGE_DOMAIN);
    h.update(&version.to_le_bytes());
    h.update(&generation.to_le_bytes());
    h.update(&page_index.to_le_bytes());
    h.update(&(payload.len() as u32).to_le_bytes());
    h.update(payload);
    *h.finalize().as_bytes()
}
