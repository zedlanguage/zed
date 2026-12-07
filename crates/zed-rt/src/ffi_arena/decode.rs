//! Strictly iterative `O(N)` bounds-checked, cycle-rejecting flat-arena decoder
//! reconstructing shared [`OwnedWord`] DAGs on a target [`RtHeap`] with
//! zero-leak error rollback (`design/05-06 §§9.2–9.3`).

#![forbid(unsafe_code)]

use crate::heap::RtHeap;
use crate::heap_coll::{RANGE_FLAG_INCLUSIVE, RANGE_FLAG_OPEN};
use crate::owned::OwnedWord;

use super::codec::{
    ARENA_HEADER_BYTES, ARENA_MAGIC, ARENA_NODE_BYTES, ARENA_VERSION, ArenaKind, ArenaNode,
    FfiArenaError, FfiArenaLimits, compute_arena_digest,
};
use super::decode_keyed::{KeyOrderBudget, decode_pmap_node, decode_pset_node, decode_record_node};

struct DecodedHeader {
    node_count: u32,
    root_id: u32,
    payload_offset: usize,
}

/// Validates and decodes a flat-arena wire buffer into an [`OwnedWord`] DAG on
/// `heap` in a single iterative `O(N)` pass.
///
/// Guarantees:
/// - Rejects truncated buffers, invalid magic/version/flags, BLAKE3 digest mismatches,
///   any cycle or forward edge (`child_id >= parent_id`), invalid UTF-8 or missing
///   trailing NUL, unsorted/duplicate set/map/record keys, and budget violations.
/// - Preserves shared DAG edges on `heap` via refcount retention.
/// - Releases all partially decoded objects on any error (`live_objects() == 0`).
pub fn decode_dag_arena(
    heap: &mut RtHeap,
    bytes: &[u8],
    limits: &FfiArenaLimits,
) -> Result<OwnedWord, FfiArenaError> {
    let hdr = parse_and_verify_header(bytes, limits)?;
    let node_table = &bytes[ARENA_HEADER_BYTES..hdr.payload_offset];
    let payload = &bytes[hdr.payload_offset..];

    let mut nodes: Vec<OwnedWord> = Vec::with_capacity(hdr.node_count as usize);
    let mut meta: Vec<(usize, u64)> = Vec::with_capacity(hdr.node_count as usize);
    let mut key_budget = KeyOrderBudget::new(limits);
    let mut decoded_bytes: usize = ARENA_HEADER_BYTES;
    for cur_id in 0..hdr.node_count {
        let off = (cur_id as usize) * ARENA_NODE_BYTES;
        let step_res =
            ArenaNode::read_le(&node_table[off..off + ARENA_NODE_BYTES]).and_then(|node| {
                let charge = estimate_node_decoded_bytes(node);
                let next_bytes = decoded_bytes.saturating_add(charge);
                if next_bytes > limits.max_bytes {
                    return Err(FfiArenaError::LimitExceeded {
                        kind: "max_bytes",
                        actual: next_bytes,
                        limit: limits.max_bytes,
                    });
                }
                decoded_bytes = next_bytes;
                decode_one_node(
                    heap,
                    cur_id,
                    node,
                    charge as u64,
                    payload,
                    &nodes,
                    &meta,
                    limits,
                    &mut key_budget,
                )
            });
        match step_res {
            Ok((w, d, wt)) => {
                nodes.push(w);
                meta.push((d, wt));
            }
            Err(err) => {
                release_all(heap, nodes);
                return Err(err);
            }
        }
    }

    let root = nodes.swap_remove(hdr.root_id as usize);
    release_all(heap, nodes);
    Ok(root)
}

fn estimate_node_decoded_bytes(node: ArenaNode) -> usize {
    let payload_bytes = match node.kind {
        ArenaKind::Unit | ArenaKind::Bool | ArenaKind::Int | ArenaKind::F64 | ArenaKind::Atom => 0,
        ArenaKind::Str => (node.meta as usize).saturating_add(1),
        ArenaKind::Bytes => node.meta as usize,
        ArenaKind::BigInt => (node.meta as usize).saturating_mul(8),
        ArenaKind::Range => 24,
        ArenaKind::Tuple | ArenaKind::Array | ArenaKind::PVec | ArenaKind::PSet => {
            (node.meta as usize).saturating_mul(4)
        }
        ArenaKind::PMap | ArenaKind::Record => (node.meta as usize).saturating_mul(8),
        ArenaKind::AtomPayload => 0,
    };
    ARENA_NODE_BYTES.saturating_add(payload_bytes)
}

pub(super) fn check_node_depth(
    depth: usize,
    limits: &FfiArenaLimits,
) -> Result<usize, FfiArenaError> {
    if depth > limits.max_depth {
        return Err(FfiArenaError::LimitExceeded {
            kind: "max_depth",
            actual: depth,
            limit: limits.max_depth,
        });
    }
    Ok(depth)
}

fn release_all(heap: &mut RtHeap, nodes: Vec<OwnedWord>) {
    for w in nodes {
        let _ = heap.release(w);
    }
}

fn parse_and_verify_header(
    bytes: &[u8],
    limits: &FfiArenaLimits,
) -> Result<DecodedHeader, FfiArenaError> {
    if bytes.len() > limits.max_bytes {
        return Err(FfiArenaError::LimitExceeded {
            kind: "max_bytes",
            actual: bytes.len(),
            limit: limits.max_bytes,
        });
    }
    if bytes.len() < ARENA_HEADER_BYTES {
        return Err(FfiArenaError::TruncatedBuffer {
            needed: ARENA_HEADER_BYTES,
            actual: bytes.len(),
        });
    }
    if bytes[0..8] != ARENA_MAGIC {
        return Err(FfiArenaError::InvalidMagic);
    }
    let version = u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]);
    if version != ARENA_VERSION {
        return Err(FfiArenaError::UnsupportedVersion(version));
    }
    let flags = u32::from_le_bytes([bytes[12], bytes[13], bytes[14], bytes[15]]);
    if flags != 0 {
        return Err(FfiArenaError::InvalidFlags(flags));
    }
    let node_count = u32::from_le_bytes([bytes[16], bytes[17], bytes[18], bytes[19]]);
    let root_id = u32::from_le_bytes([bytes[20], bytes[21], bytes[22], bytes[23]]);
    let payload_off_u64 = u64::from_le_bytes([
        bytes[24], bytes[25], bytes[26], bytes[27], bytes[28], bytes[29], bytes[30], bytes[31],
    ]);
    if node_count == 0 || root_id >= node_count {
        return Err(FfiArenaError::InvalidRoot {
            root_id,
            node_count,
        });
    }
    if node_count > limits.max_nodes {
        return Err(FfiArenaError::LimitExceeded {
            kind: "max_nodes",
            actual: node_count as usize,
            limit: limits.max_nodes as usize,
        });
    }
    let expected_off =
        ARENA_HEADER_BYTES.saturating_add((node_count as usize).saturating_mul(ARENA_NODE_BYTES));
    if payload_off_u64 != expected_off as u64 || expected_off > bytes.len() {
        return Err(FfiArenaError::InvalidPayloadOffset {
            offset: payload_off_u64,
            node_count,
            buf_len: bytes.len(),
        });
    }
    let expected_hash = compute_arena_digest(&bytes[0..32], &bytes[ARENA_HEADER_BYTES..]);
    if bytes[32..64] != expected_hash {
        return Err(FfiArenaError::DigestMismatch);
    }
    Ok(DecodedHeader {
        node_count,
        root_id,
        payload_offset: expected_off,
    })
}

pub(super) fn payload_slice(payload: &[u8], offset: u64, len: u64) -> Result<&[u8], FfiArenaError> {
    let Some(end) = offset.checked_add(len) else {
        return Err(FfiArenaError::PayloadOutOfBounds {
            offset,
            len,
            payload_len: payload.len(),
        });
    };
    if end > payload.len() as u64 {
        return Err(FfiArenaError::PayloadOutOfBounds {
            offset,
            len,
            payload_len: payload.len(),
        });
    }
    Ok(&payload[offset as usize..end as usize])
}

pub(super) fn check_child_budget(count: u32, limits: &FfiArenaLimits) -> Result<(), FfiArenaError> {
    if count > limits.max_children_per_node {
        return Err(FfiArenaError::LimitExceeded {
            kind: "max_children_per_node",
            actual: count as usize,
            limit: limits.max_children_per_node as usize,
        });
    }
    Ok(())
}

pub(super) fn check_child_id(cur_id: u32, child_id: u32) -> Result<usize, FfiArenaError> {
    if child_id >= cur_id {
        return Err(FfiArenaError::CycleOrForwardRef {
            child_id,
            parent_id: cur_id,
        });
    }
    Ok(child_id as usize)
}

pub(super) fn read_child_indices(
    cur_id: u32,
    node: ArenaNode,
    payload: &[u8],
    meta: &[(usize, u64)],
    limits: &FfiArenaLimits,
) -> Result<(Vec<usize>, usize, u64), FfiArenaError> {
    check_child_budget(node.meta, limits)?;
    let byte_len = u64::from(node.meta) * 4;
    let slice = payload_slice(payload, node.data_a, byte_len)?;
    let mut out = Vec::with_capacity(node.meta as usize);
    let mut max_child_depth = 0usize;
    let mut weight = ARENA_NODE_BYTES as u64;
    for &chunk in slice.as_chunks::<4>().0 {
        let cid = u32::from_le_bytes(chunk);
        let idx = check_child_id(cur_id, cid)?;
        max_child_depth = max_child_depth.max(meta[idx].0);
        weight = weight.saturating_add(meta[idx].1);
        out.push(idx);
    }
    let depth = if out.is_empty() {
        0
    } else {
        check_node_depth(max_child_depth.saturating_add(1), limits)?
    };
    Ok((out, depth, weight))
}

fn read_child_refs<'a>(
    cur_id: u32,
    node: ArenaNode,
    payload: &[u8],
    nodes: &'a [OwnedWord],
    meta: &[(usize, u64)],
    limits: &FfiArenaLimits,
) -> Result<(Vec<&'a OwnedWord>, usize, u64), FfiArenaError> {
    let (indices, depth, weight) = read_child_indices(cur_id, node, payload, meta, limits)?;
    let refs = indices.into_iter().map(|idx| &nodes[idx]).collect();
    Ok((refs, depth, weight))
}

pub(super) fn wrap_rt(
    res: Result<OwnedWord, crate::heap::RtError>,
) -> Result<OwnedWord, FfiArenaError> {
    res.map_err(FfiArenaError::Runtime)
}

#[expect(
    clippy::too_many_arguments,
    reason = "decodes one flat-arena node with heap, id, record, leaf weight, payload, prior nodes/meta, limits, and comparison budget"
)]
fn decode_one_node(
    heap: &mut RtHeap,
    cur_id: u32,
    node: ArenaNode,
    leaf_weight: u64,
    payload: &[u8],
    nodes: &[OwnedWord],
    meta: &[(usize, u64)],
    limits: &FfiArenaLimits,
    key_budget: &mut KeyOrderBudget,
) -> Result<(OwnedWord, usize, u64), FfiArenaError> {
    match node.kind {
        ArenaKind::Unit => Ok((OwnedWord::unit(), 0, leaf_weight)),
        ArenaKind::Bool => match node.flags {
            0 => Ok((OwnedWord::bool(false), 0, leaf_weight)),
            1 => Ok((OwnedWord::bool(true), 0, leaf_weight)),
            _ => Err(FfiArenaError::InvalidNodePayload {
                node_id: cur_id,
                reason: "bool flags must be 0 or 1",
            }),
        },
        ArenaKind::Int => Ok((OwnedWord::int(node.data_a as i64), 0, leaf_weight)),
        ArenaKind::F64 => Ok((OwnedWord::f64(f64::from_bits(node.data_a)), 0, leaf_weight)),
        ArenaKind::Atom => Ok((OwnedWord::atom(node.meta), 0, leaf_weight)),
        ArenaKind::Str => decode_str_node(heap, cur_id, node, payload).map(|w| (w, 0, leaf_weight)),
        ArenaKind::Bytes => {
            let slice = payload_slice(payload, node.data_a, u64::from(node.meta))?;
            wrap_rt(heap.alloc_bytes_owned(slice)).map(|w| (w, 0, leaf_weight))
        }
        ArenaKind::BigInt => {
            decode_bigint_node(heap, cur_id, node, payload, limits).map(|w| (w, 0, leaf_weight))
        }
        ArenaKind::Range => {
            decode_range_node(heap, cur_id, node, payload).map(|w| (w, 0, leaf_weight))
        }
        ArenaKind::Tuple => {
            let (refs, depth, wt) = read_child_refs(cur_id, node, payload, nodes, meta, limits)?;
            wrap_rt(heap.alloc_tuple_owned(&refs)).map(|w| (w, depth, wt))
        }
        ArenaKind::Array => {
            let (refs, depth, wt) = read_child_refs(cur_id, node, payload, nodes, meta, limits)?;
            wrap_rt(heap.alloc_array_owned(&refs)).map(|w| (w, depth, wt))
        }
        ArenaKind::PVec => {
            let (refs, depth, wt) = read_child_refs(cur_id, node, payload, nodes, meta, limits)?;
            wrap_rt(heap.alloc_pvec_owned(&refs)).map(|w| (w, depth, wt))
        }
        ArenaKind::PSet => {
            decode_pset_node(heap, cur_id, node, payload, nodes, meta, limits, key_budget)
        }
        ArenaKind::PMap => {
            decode_pmap_node(heap, cur_id, node, payload, nodes, meta, limits, key_budget)
        }
        ArenaKind::Record => decode_record_node(heap, cur_id, node, payload, nodes, meta, limits),
        ArenaKind::AtomPayload => {
            if node.data_a >= u64::from(cur_id) {
                return Err(FfiArenaError::CycleOrForwardRef {
                    child_id: node.data_a.min(u64::from(u32::MAX)) as u32,
                    parent_id: cur_id,
                });
            }
            let idx = node.data_a as usize;
            let depth = check_node_depth(meta[idx].0.saturating_add(1), limits)?;
            let wt = (ARENA_NODE_BYTES as u64).saturating_add(meta[idx].1);
            wrap_rt(heap.alloc_atom_payload_owned(node.meta, &nodes[idx])).map(|w| (w, depth, wt))
        }
    }
}

fn decode_str_node(
    heap: &mut RtHeap,
    cur_id: u32,
    node: ArenaNode,
    payload: &[u8],
) -> Result<OwnedWord, FfiArenaError> {
    let with_nul = u64::from(node.meta).saturating_add(1);
    let slice = payload_slice(payload, node.data_a, with_nul)?;
    let len = node.meta as usize;
    if slice[len] != 0 {
        return Err(FfiArenaError::InvalidUtf8OrNul(cur_id));
    }
    let Ok(text) = std::str::from_utf8(&slice[..len]) else {
        return Err(FfiArenaError::InvalidUtf8OrNul(cur_id));
    };
    wrap_rt(heap.alloc_rope_str_owned(text))
}

fn decode_bigint_node(
    heap: &mut RtHeap,
    cur_id: u32,
    node: ArenaNode,
    payload: &[u8],
    limits: &FfiArenaLimits,
) -> Result<OwnedWord, FfiArenaError> {
    check_child_budget(node.meta, limits)?;
    let sign = match node.flags {
        0 => 0i8,
        1 => 1i8,
        2 => -1i8,
        _ => {
            return Err(FfiArenaError::InvalidNodePayload {
                node_id: cur_id,
                reason: "bigint sign must be 0, 1, or 2",
            });
        }
    };
    let slice = payload_slice(payload, node.data_a, u64::from(node.meta) * 8)?;
    let mut limbs = Vec::with_capacity(node.meta as usize);
    for &c in slice.as_chunks::<8>().0 {
        limbs.push(u64::from_le_bytes(c));
    }
    if (sign == 0 && !limbs.is_empty()) || (sign != 0 && matches!(limbs.last(), None | Some(0))) {
        return Err(FfiArenaError::InvalidNodePayload {
            node_id: cur_id,
            reason: "non-canonical bigint sign or leading zero limb",
        });
    }
    wrap_rt(heap.alloc_bigint_owned(sign, &limbs))
}

fn decode_range_node(
    heap: &mut RtHeap,
    cur_id: u32,
    node: ArenaNode,
    payload: &[u8],
) -> Result<OwnedWord, FfiArenaError> {
    let flags = u64::from(node.flags);
    let both_open_and_inc = (flags & RANGE_FLAG_OPEN) != 0 && (flags & RANGE_FLAG_INCLUSIVE) != 0;
    if node.meta != 24
        || (flags & !(RANGE_FLAG_INCLUSIVE | RANGE_FLAG_OPEN)) != 0
        || both_open_and_inc
    {
        return Err(FfiArenaError::InvalidNodePayload {
            node_id: cur_id,
            reason: "invalid range metadata or flags",
        });
    }
    let slice = payload_slice(payload, node.data_a, 24)?;
    let start = i64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]);
    let end = i64::from_le_bytes([
        slice[8], slice[9], slice[10], slice[11], slice[12], slice[13], slice[14], slice[15],
    ]);
    let step = i64::from_le_bytes([
        slice[16], slice[17], slice[18], slice[19], slice[20], slice[21], slice[22], slice[23],
    ]);
    if step == 0 {
        return Err(FfiArenaError::InvalidNodePayload {
            node_id: cur_id,
            reason: "range step cannot be zero",
        });
    }
    if (flags & RANGE_FLAG_OPEN) != 0 {
        wrap_rt(heap.alloc_range_open_owned(start, step))
    } else {
        wrap_rt(heap.alloc_range_owned(start, end, step, (flags & RANGE_FLAG_INCLUSIVE) != 0))
    }
}
