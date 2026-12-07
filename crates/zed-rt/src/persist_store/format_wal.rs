//! Hash-chained WAL header and frame decoding with 4-byte header BLAKE3
//! pre-validation and zero-filled torn-tail detection.

#![forbid(unsafe_code)]

use super::error::PersistError;
use super::format::{
    BLAKE3_LEN, DecodedWalFrame, DecodedWalHeader, FRAME_FIXED_HEADER_LEN, FRAME_KIND_COMMIT,
    FRAME_MAGIC, WAL_HEADER_LEN, WAL_MAGIC, WalOp, WalReplayDecoded, compute_frame_hdr_check,
};
use super::format_codec::{Cursor, decode_row};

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
        match parse_next_frame_bounds(bytes, pos, frame_idx, truncate_torn_tail)? {
            FrameStep::TruncatedTail => {
                truncated_tail = true;
                break;
            }
            FrameStep::Ready {
                hdr,
                payload_len,
                total_len,
            } => {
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
        }
    }

    Ok(WalReplayDecoded {
        header,
        frames,
        valid_byte_len: pos,
        truncated_tail,
    })
}

enum FrameStep {
    TruncatedTail,
    Ready {
        hdr: [u8; FRAME_FIXED_HEADER_LEN],
        payload_len: usize,
        total_len: usize,
    },
}

fn torn_or_err(
    truncate_torn_tail: bool,
    frame_idx: usize,
    pos: usize,
) -> Result<FrameStep, PersistError> {
    if truncate_torn_tail {
        Ok(FrameStep::TruncatedTail)
    } else {
        Err(PersistError::TruncatedWalFrame {
            frame_index: frame_idx,
            offset: pos,
        })
    }
}

fn parse_next_frame_bounds(
    bytes: &[u8],
    pos: usize,
    frame_idx: usize,
    truncate_torn_tail: bool,
) -> Result<FrameStep, PersistError> {
    if bytes[pos..].iter().all(|&b| b == 0) {
        return torn_or_err(truncate_torn_tail, frame_idx, pos);
    }
    let remaining = bytes.len() - pos;
    if remaining < FRAME_FIXED_HEADER_LEN + BLAKE3_LEN {
        return torn_or_err(truncate_torn_tail, frame_idx, pos);
    }
    let mut hdr = [0u8; FRAME_FIXED_HEADER_LEN];
    hdr.copy_from_slice(&bytes[pos..pos + FRAME_FIXED_HEADER_LEN]);
    if &hdr[0..4] != FRAME_MAGIC {
        return Err(PersistError::CorruptWalFrame {
            frame_index: frame_idx,
            detail: "invalid WAL frame magic".to_owned(),
        });
    }
    let expected_hdr_check = compute_frame_hdr_check(&hdr[0..57]);
    if hdr[57..61] != expected_hdr_check {
        return Err(PersistError::CorruptWalFrame {
            frame_index: frame_idx,
            detail: "frame header checksum mismatch".to_owned(),
        });
    }
    let payload_len = u32::from_le_bytes([hdr[53], hdr[54], hdr[55], hdr[56]]) as usize;
    let total_len = FRAME_FIXED_HEADER_LEN
        .saturating_add(payload_len)
        .saturating_add(BLAKE3_LEN);
    if total_len > remaining {
        return torn_or_err(truncate_torn_tail, frame_idx, pos);
    }
    Ok(FrameStep::Ready {
        hdr,
        payload_len,
        total_len,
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
    let expected_next_gen =
        prev_gen
            .checked_add(1)
            .ok_or_else(|| PersistError::CorruptWalFrame {
                frame_index,
                detail: "WAL generation counter overflow".to_owned(),
            })?;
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::persist_store::format::encode_wal_header;

    fn pack_signed_frame(
        generation: u64,
        schema_version: u64,
        prev_hash: [u8; 32],
        payload: &[u8],
    ) -> Vec<u8> {
        let mut hdr = [0u8; FRAME_FIXED_HEADER_LEN];
        hdr[0..4].copy_from_slice(FRAME_MAGIC);
        hdr[4] = FRAME_KIND_COMMIT;
        hdr[5..13].copy_from_slice(&generation.to_le_bytes());
        hdr[13..21].copy_from_slice(&schema_version.to_le_bytes());
        hdr[21..53].copy_from_slice(&prev_hash);
        hdr[53..57].copy_from_slice(&(payload.len() as u32).to_le_bytes());
        let chk = compute_frame_hdr_check(&hdr[0..57]);
        hdr[57..61].copy_from_slice(&chk);
        let mut h = blake3::Hasher::new();
        h.update(&hdr);
        h.update(payload);
        let digest = *h.finalize().as_bytes();
        let mut out = Vec::with_capacity(FRAME_FIXED_HEADER_LEN + payload.len() + BLAKE3_LEN);
        out.extend_from_slice(&hdr);
        out.extend_from_slice(payload);
        out.extend_from_slice(&digest);
        out
    }

    #[test]
    fn wal_decode_rejects_generation_overflow_and_impossible_op_count() {
        let (mut wal_ovf, prev) = encode_wal_header(1, u64::MAX, [0x11; 32]);
        wal_ovf.extend_from_slice(&pack_signed_frame(0, 1, prev, &0u32.to_le_bytes()));
        assert!(matches!(
            decode_wal(&wal_ovf, false),
            Err(PersistError::CorruptWalFrame { .. })
        ));

        let (mut wal_ops, prev2) = encode_wal_header(1, 0, [0x22; 32]);
        wal_ops.extend_from_slice(&pack_signed_frame(1, 1, prev2, &999u32.to_le_bytes()));
        assert!(matches!(
            decode_wal(&wal_ops, false),
            Err(PersistError::CorruptWalFrame { .. })
        ));
    }
}
