//! Strictly iterative `O(N)` bounds-checked, cycle-rejecting flat-arena decoder
//! reconstructing shared [`OwnedWord`] DAGs on a target [`RtHeap`] with
//! zero-leak error rollback (`design/05-06 §§9.2–9.3`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use crate::heap::RtHeap;
use crate::heap_coll::{RANGE_FLAG_INCLUSIVE, RANGE_FLAG_OPEN};
use crate::owned::OwnedWord;

use super::codec::{
    ARENA_HEADER_BYTES, ARENA_MAGIC, ARENA_NODE_BYTES, ARENA_VERSION, ArenaKind, ArenaNode,
    FfiArenaError, FfiArenaLimits, compute_arena_digest,
};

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
    for cur_id in 0..hdr.node_count {
        let off = (cur_id as usize) * ARENA_NODE_BYTES;
        let step_res = ArenaNode::read_le(&node_table[off..off + ARENA_NODE_BYTES])
            .and_then(|node| decode_one_node(heap, cur_id, node, payload, &nodes, limits));
        match step_res {
            Ok(w) => nodes.push(w),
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

fn payload_slice(payload: &[u8], offset: u64, len: u64) -> Result<&[u8], FfiArenaError> {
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

fn check_child_budget(count: u32, limits: &FfiArenaLimits) -> Result<(), FfiArenaError> {
    if count > limits.max_children_per_node {
        return Err(FfiArenaError::LimitExceeded {
            kind: "max_children_per_node",
            actual: count as usize,
            limit: limits.max_children_per_node as usize,
        });
    }
    Ok(())
}

fn check_child_id(cur_id: u32, child_id: u32) -> Result<usize, FfiArenaError> {
    if child_id >= cur_id {
        return Err(FfiArenaError::CycleOrForwardRef {
            child_id,
            parent_id: cur_id,
        });
    }
    Ok(child_id as usize)
}

fn read_child_refs<'a>(
    cur_id: u32,
    node: ArenaNode,
    payload: &[u8],
    nodes: &'a [OwnedWord],
    limits: &FfiArenaLimits,
) -> Result<Vec<&'a OwnedWord>, FfiArenaError> {
    check_child_budget(node.meta, limits)?;
    let byte_len = u64::from(node.meta) * 4;
    let slice = payload_slice(payload, node.data_a, byte_len)?;
    let mut out = Vec::with_capacity(node.meta as usize);
    for &chunk in slice.as_chunks::<4>().0 {
        let cid = u32::from_le_bytes(chunk);
        let idx = check_child_id(cur_id, cid)?;
        out.push(&nodes[idx]);
    }
    Ok(out)
}

fn wrap_rt(res: Result<OwnedWord, crate::heap::RtError>) -> Result<OwnedWord, FfiArenaError> {
    res.map_err(FfiArenaError::Runtime)
}

fn decode_one_node(
    heap: &mut RtHeap,
    cur_id: u32,
    node: ArenaNode,
    payload: &[u8],
    nodes: &[OwnedWord],
    limits: &FfiArenaLimits,
) -> Result<OwnedWord, FfiArenaError> {
    match node.kind {
        ArenaKind::Unit => Ok(OwnedWord::unit()),
        ArenaKind::Bool => match node.flags {
            0 => Ok(OwnedWord::bool(false)),
            1 => Ok(OwnedWord::bool(true)),
            _ => Err(FfiArenaError::InvalidNodePayload {
                node_id: cur_id,
                reason: "bool flags must be 0 or 1",
            }),
        },
        ArenaKind::Int => Ok(OwnedWord::int(node.data_a as i64)),
        ArenaKind::F64 => Ok(OwnedWord::f64(f64::from_bits(node.data_a))),
        ArenaKind::Atom => Ok(OwnedWord::atom(node.meta)),
        ArenaKind::Str => decode_str_node(heap, cur_id, node, payload),
        ArenaKind::Bytes => {
            let slice = payload_slice(payload, node.data_a, u64::from(node.meta))?;
            wrap_rt(heap.alloc_bytes_owned(slice))
        }
        ArenaKind::BigInt => decode_bigint_node(heap, cur_id, node, payload, limits),
        ArenaKind::Range => decode_range_node(heap, cur_id, node, payload),
        ArenaKind::Tuple => {
            let refs = read_child_refs(cur_id, node, payload, nodes, limits)?;
            wrap_rt(heap.alloc_tuple_owned(&refs))
        }
        ArenaKind::Array => {
            let refs = read_child_refs(cur_id, node, payload, nodes, limits)?;
            wrap_rt(heap.alloc_array_owned(&refs))
        }
        ArenaKind::PVec => {
            let refs = read_child_refs(cur_id, node, payload, nodes, limits)?;
            wrap_rt(heap.alloc_pvec_owned(&refs))
        }
        ArenaKind::PSet => decode_pset_node(heap, cur_id, node, payload, nodes, limits),
        ArenaKind::PMap => decode_pmap_node(heap, cur_id, node, payload, nodes, limits),
        ArenaKind::Record => decode_record_node(heap, cur_id, node, payload, nodes, limits),
        ArenaKind::AtomPayload => {
            if node.data_a >= u64::from(cur_id) {
                return Err(FfiArenaError::CycleOrForwardRef {
                    child_id: node.data_a.min(u64::from(u32::MAX)) as u32,
                    parent_id: cur_id,
                });
            }
            wrap_rt(heap.alloc_atom_payload_owned(node.meta, &nodes[node.data_a as usize]))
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

fn decode_pset_node(
    heap: &mut RtHeap,
    cur_id: u32,
    node: ArenaNode,
    payload: &[u8],
    nodes: &[OwnedWord],
    limits: &FfiArenaLimits,
) -> Result<OwnedWord, FfiArenaError> {
    let refs = read_child_refs(cur_id, node, payload, nodes, limits)?;
    for pair in refs.windows(2) {
        if let (Ok(a), Ok(b)) = (pair[0].as_ref(heap), pair[1].as_ref(heap))
            && heap.inspect_cmp_words(a, b) != Ok(Ordering::Less)
        {
            return Err(FfiArenaError::UnsortedOrDuplicateKey(cur_id));
        }
    }
    wrap_rt(heap.alloc_pset_owned(&refs))
}

fn decode_pmap_node(
    heap: &mut RtHeap,
    cur_id: u32,
    node: ArenaNode,
    payload: &[u8],
    nodes: &[OwnedWord],
    limits: &FfiArenaLimits,
) -> Result<OwnedWord, FfiArenaError> {
    check_child_budget(node.meta, limits)?;
    let slice = payload_slice(payload, node.data_a, u64::from(node.meta) * 8)?;
    let mut entries = Vec::with_capacity(node.meta as usize);
    for &c in slice.as_chunks::<8>().0 {
        let kid = u32::from_le_bytes([c[0], c[1], c[2], c[3]]);
        let vid = u32::from_le_bytes([c[4], c[5], c[6], c[7]]);
        let kidx = check_child_id(cur_id, kid)?;
        let vidx = check_child_id(cur_id, vid)?;
        entries.push((&nodes[kidx], &nodes[vidx]));
    }
    for pair in entries.windows(2) {
        if let (Ok(ka), Ok(kb)) = (pair[0].0.as_ref(heap), pair[1].0.as_ref(heap))
            && heap.inspect_cmp_words(ka, kb) != Ok(Ordering::Less)
        {
            return Err(FfiArenaError::UnsortedOrDuplicateKey(cur_id));
        }
    }
    wrap_rt(heap.alloc_pmap_owned(&entries))
}

fn decode_record_node(
    heap: &mut RtHeap,
    cur_id: u32,
    node: ArenaNode,
    payload: &[u8],
    nodes: &[OwnedWord],
    limits: &FfiArenaLimits,
) -> Result<OwnedWord, FfiArenaError> {
    check_child_budget(node.meta, limits)?;
    let slice = payload_slice(payload, node.data_a, u64::from(node.meta) * 8)?;
    let mut fields = Vec::with_capacity(node.meta as usize);
    let mut prev_sym: Option<u32> = None;
    for &c in slice.as_chunks::<8>().0 {
        let sym = u32::from_le_bytes([c[0], c[1], c[2], c[3]]);
        let vid = u32::from_le_bytes([c[4], c[5], c[6], c[7]]);
        if let Some(prev) = prev_sym
            && sym <= prev
        {
            return Err(FfiArenaError::UnsortedOrDuplicateKey(cur_id));
        }
        prev_sym = Some(sym);
        let vidx = check_child_id(cur_id, vid)?;
        fields.push((sym, &nodes[vidx]));
    }
    wrap_rt(heap.alloc_record_owned(&fields))
}
