//! Canonical binary framing and BLAKE3-256 verification for paged snapshots
//! and hash-chained WAL commit frames (`R7-03b/persist-store`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::store_schema::StoreRow;

use super::error::PersistError;
use super::format_codec::{
    Cursor, decode_row, decode_versioned_schema, encode_row, encode_str, encode_versioned_schema,
};
use super::schema::VersionedSchema;

pub(crate) const SNAPSHOT_MAGIC: &[u8; 8] = b"ZEDPSNP1";
pub(crate) const WAL_MAGIC: &[u8; 8] = b"ZEDPWAL1";
pub(crate) const FRAME_MAGIC: &[u8; 4] = b"ZFRM";
const PAGE_DOMAIN: &[u8; 8] = b"ZEDPAGE1";
const FRAME_KIND_COMMIT: u8 = 1;
const WAL_HEADER_LEN: usize = 8 + 8 + 8 + 32 + 32;
const FRAME_FIXED_HEADER_LEN: usize = 4 + 1 + 8 + 8 + 32 + 4;
const BLAKE3_LEN: usize = 32;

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

    let mut out = Vec::with_capacity(128 + schema_blob.len() + rows.len() * 48);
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

    let mut page_buf = Vec::new();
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
    let mut frame = Vec::with_capacity(FRAME_FIXED_HEADER_LEN + 4 + writes.len() * 64 + BLAKE3_LEN);
    frame.extend_from_slice(FRAME_MAGIC);
    frame.push(FRAME_KIND_COMMIT);
    frame.extend_from_slice(&generation.to_le_bytes());
    frame.extend_from_slice(&schema_version.to_le_bytes());
    frame.extend_from_slice(&prev_frame_hash);
    frame.extend_from_slice(&0u32.to_le_bytes());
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
    let frame_hash = *blake3::hash(&frame).as_bytes();
    frame.extend_from_slice(&frame_hash);
    (frame, frame_hash)
}

/// Decodes and cryptographically verifies the WAL header and all hash-chained frames.
pub(crate) fn decode_wal(
    bytes: &[u8],
    truncate_torn_tail: bool,
) -> Result<WalReplayDecoded, PersistError> {
    if bytes.len() < WAL_HEADER_LEN {
        return Err(PersistError::CorruptHeader {
            detail: format!("WAL header truncated: {} < {WAL_HEADER_LEN}", bytes.len()),
        });
    }
    let mut wal_hdr_arr = [0u8; WAL_HEADER_LEN];
    wal_hdr_arr.copy_from_slice(&bytes[..WAL_HEADER_LEN]);
    let header = decode_wal_header(&wal_hdr_arr)?;
    let mut frames = Vec::new();
    let mut pos = WAL_HEADER_LEN;
    let mut expected_gen = header.base_generation;
    let mut prev_hash = header.header_hash;
    let mut truncated_tail = false;

    while pos < bytes.len() {
        let frame_idx = frames.len();
        let remaining = bytes.len() - pos;
        if remaining < FRAME_FIXED_HEADER_LEN + BLAKE3_LEN {
            if truncate_torn_tail {
                truncated_tail = true;
                break;
            }
            return Err(PersistError::TruncatedWalFrame {
                frame_index: frame_idx,
                offset: pos,
            });
        }
        let mut hdr = [0u8; FRAME_FIXED_HEADER_LEN];
        hdr.copy_from_slice(&bytes[pos..pos + FRAME_FIXED_HEADER_LEN]);
        if &hdr[0..4] != FRAME_MAGIC {
            return Err(PersistError::CorruptWalFrame {
                frame_index: frame_idx,
                detail: "invalid WAL frame magic".to_owned(),
            });
        }
        let payload_len = u32::from_le_bytes([hdr[53], hdr[54], hdr[55], hdr[56]]) as usize;
        let total_len = FRAME_FIXED_HEADER_LEN
            .saturating_add(payload_len)
            .saturating_add(BLAKE3_LEN);
        if total_len > remaining {
            if truncate_torn_tail {
                truncated_tail = true;
                break;
            }
            return Err(PersistError::TruncatedWalFrame {
                frame_index: frame_idx,
                offset: pos,
            });
        }
        let payload_start = pos + FRAME_FIXED_HEADER_LEN;
        let payload_end = payload_start + payload_len;
        let frame = decode_single_wal_frame(
            &hdr,
            &bytes[payload_start..payload_end],
            &bytes[payload_end..pos + total_len],
            frame_idx,
            expected_gen,
            prev_hash,
        )?;
        expected_gen = frame.generation;
        prev_hash = frame.frame_hash;
        frames.push(frame);
        pos += total_len;
    }

    Ok(WalReplayDecoded {
        header,
        frames,
        valid_byte_len: pos,
        truncated_tail,
    })
}

fn decode_wal_header(bytes: &[u8; WAL_HEADER_LEN]) -> Result<DecodedWalHeader, PersistError> {
    if &bytes[0..8] != WAL_MAGIC {
        return Err(PersistError::CorruptHeader {
            detail: "invalid WAL header magic".to_owned(),
        });
    }
    let schema_version = u64::from_le_bytes(read_arr(&bytes[8..16]));
    let base_generation = u64::from_le_bytes(read_arr(&bytes[16..24]));
    let schema_hash = read_arr::<32>(&bytes[24..56]);
    let stored_hash = read_arr::<32>(&bytes[56..88]);
    let actual_hash = *blake3::hash(&bytes[..WAL_HEADER_LEN - BLAKE3_LEN]).as_bytes();
    if stored_hash != actual_hash {
        return Err(PersistError::CorruptHeader {
            detail: "WAL header BLAKE3 checksum mismatch".to_owned(),
        });
    }
    Ok(DecodedWalHeader {
        schema_version,
        base_generation,
        schema_hash,
        header_hash: stored_hash,
    })
}

fn decode_single_wal_frame(
    hdr: &[u8; FRAME_FIXED_HEADER_LEN],
    payload: &[u8],
    stored_hash: &[u8],
    frame_index: usize,
    prev_gen: u64,
    expected_prev_hash: [u8; 32],
) -> Result<DecodedWalFrame, PersistError> {
    let mut hasher = blake3::Hasher::new();
    hasher.update(hdr);
    hasher.update(payload);
    let actual_hash = *hasher.finalize().as_bytes();
    if stored_hash != actual_hash {
        return Err(PersistError::CorruptWalFrame {
            frame_index,
            detail: "WAL frame BLAKE3 checksum mismatch".to_owned(),
        });
    }
    let kind = hdr[4];
    if kind != FRAME_KIND_COMMIT {
        return Err(PersistError::CorruptWalFrame {
            frame_index,
            detail: format!("unknown WAL frame kind {kind}"),
        });
    }
    let generation = u64::from_le_bytes(read_arr(&hdr[5..13]));
    let Some(expected_next_gen) = prev_gen.checked_add(1) else {
        return Err(PersistError::CorruptWalFrame {
            frame_index,
            detail: "WAL generation counter overflow".to_owned(),
        });
    };
    if generation != expected_next_gen {
        return Err(PersistError::CorruptWalFrame {
            frame_index,
            detail: format!(
                "non-contiguous WAL generation: expected {expected_next_gen}, found {generation}"
            ),
        });
    }
    let schema_version = u64::from_le_bytes(read_arr(&hdr[13..21]));
    let prev_hash = read_arr::<32>(&hdr[21..53]);
    if prev_hash != expected_prev_hash {
        return Err(PersistError::CorruptWalFrame {
            frame_index,
            detail: "WAL hash chain broken (prev_frame_hash mismatch)".to_owned(),
        });
    }
    let ops = decode_wal_ops(payload, frame_index)?;
    Ok(DecodedWalFrame {
        generation,
        schema_version,
        ops,
        frame_hash: actual_hash,
    })
}

fn read_arr<const N: usize>(slice: &[u8]) -> [u8; N] {
    let mut arr = [0u8; N];
    arr.copy_from_slice(slice);
    arr
}

fn decode_wal_ops(
    payload: &[u8],
    frame_index: usize,
) -> Result<Vec<(String, WalOp)>, PersistError> {
    let mut cur = Cursor::new(payload);
    let op_count = cur.read_u32("op_count")? as usize;
    if op_count > cur.remaining() {
        return Err(PersistError::CorruptWalFrame {
            frame_index,
            detail: format!("WAL frame declares impossible op_count {op_count}"),
        });
    }
    let mut ops = Vec::with_capacity(op_count);
    for _ in 0..op_count {
        let tag = cur.read_u8("op tag")?;
        let key = cur.read_string("op key")?;
        let op = match tag {
            1 => WalOp::Put(decode_row(&mut cur)?),
            2 => WalOp::Delete,
            other => {
                return Err(PersistError::CorruptWalFrame {
                    frame_index,
                    detail: format!("unknown WAL op tag {other}"),
                });
            }
        };
        ops.push((key, op));
    }
    if cur.remaining() != 0 {
        return Err(PersistError::CorruptWalFrame {
            frame_index,
            detail: "WAL frame payload has trailing bytes".to_owned(),
        });
    }
    Ok(ops)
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
