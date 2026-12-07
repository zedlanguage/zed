//! Keyed-container (`PSet`, `PMap`, `Record`) arena decoding with memoized,
//! byte-budgeted key-order verification (`design/05-06 §§7.1, 9.2–9.3`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use crate::heap::RtHeap;
use crate::owned::OwnedWord;

use super::codec::{ARENA_NODE_BYTES, ArenaNode, FfiArenaError, FfiArenaLimits, U64NodeMap};
use super::decode::{
    check_child_budget, check_child_id, check_node_depth, payload_slice, read_child_indices,
    wrap_rt,
};

/// Tracks per-decode key comparison byte budget and memoizes proven `a < b` pairs
/// so aliased DAGs decode in `O(N)` while distinct-pair adversarial arenas fail closed.
pub(super) struct KeyOrderBudget {
    remaining: u64,
    limit: usize,
    proven: U64NodeMap,
}

impl KeyOrderBudget {
    pub(super) fn new(limits: &FfiArenaLimits) -> Self {
        let limit_u64 = (limits.max_bytes as u64).saturating_mul(4);
        Self {
            remaining: limit_u64,
            limit: limits.max_bytes.saturating_mul(4),
            proven: U64NodeMap::with_capacity(64),
        }
    }

    pub(super) fn check_less(
        &mut self,
        heap: &RtHeap,
        nodes: &[OwnedWord],
        meta: &[(usize, u64)],
        a_idx: usize,
        b_idx: usize,
        cur_id: u32,
    ) -> Result<(), FfiArenaError> {
        if a_idx == b_idx {
            return Err(FfiArenaError::UnsortedOrDuplicateKey(cur_id));
        }
        // `a_idx != b_idx` guarantees `key != 0`, matching `U64NodeMap`'s empty sentinel.
        let key = ((a_idx as u64) << 32) | (b_idx as u64);
        if self.proven.get(key).is_some() {
            return Ok(());
        }
        let cost = meta[a_idx].1.min(meta[b_idx].1).saturating_add(1);
        if cost > self.remaining {
            return Err(FfiArenaError::LimitExceeded {
                kind: "max_compare_bytes",
                actual: cost.min(usize::MAX as u64) as usize,
                limit: self.limit,
            });
        }
        self.remaining -= cost;
        let (Ok(a), Ok(b)) = (nodes[a_idx].as_ref(heap), nodes[b_idx].as_ref(heap)) else {
            return Err(FfiArenaError::UnsortedOrDuplicateKey(cur_id));
        };
        if heap.inspect_cmp_words(a, b) != Ok(Ordering::Less) {
            return Err(FfiArenaError::UnsortedOrDuplicateKey(cur_id));
        }
        self.proven.insert(key, 1);
        Ok(())
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "decodes PSet node with heap, arena payload, prior nodes/meta, limits, and comparison budget"
)]
pub(super) fn decode_pset_node(
    heap: &mut RtHeap,
    cur_id: u32,
    node: ArenaNode,
    payload: &[u8],
    nodes: &[OwnedWord],
    meta: &[(usize, u64)],
    limits: &FfiArenaLimits,
    budget: &mut KeyOrderBudget,
) -> Result<(OwnedWord, usize, u64), FfiArenaError> {
    let (indices, depth, weight) = read_child_indices(cur_id, node, payload, meta, limits)?;
    for pair in indices.windows(2) {
        budget.check_less(heap, nodes, meta, pair[0], pair[1], cur_id)?;
    }
    let refs: Vec<&OwnedWord> = indices.iter().map(|&idx| &nodes[idx]).collect();
    wrap_rt(heap.alloc_pset_owned(&refs)).map(|w| (w, depth, weight))
}

#[expect(
    clippy::too_many_arguments,
    reason = "decodes PMap node with heap, arena payload, prior nodes/meta, limits, and comparison budget"
)]
pub(super) fn decode_pmap_node(
    heap: &mut RtHeap,
    cur_id: u32,
    node: ArenaNode,
    payload: &[u8],
    nodes: &[OwnedWord],
    meta: &[(usize, u64)],
    limits: &FfiArenaLimits,
    budget: &mut KeyOrderBudget,
) -> Result<(OwnedWord, usize, u64), FfiArenaError> {
    check_child_budget(node.meta, limits)?;
    let slice = payload_slice(payload, node.data_a, u64::from(node.meta) * 8)?;
    let mut key_indices = Vec::with_capacity(node.meta as usize);
    let mut entries = Vec::with_capacity(node.meta as usize);
    let mut max_child_depth = 0usize;
    let mut weight = ARENA_NODE_BYTES as u64;
    for &c in slice.as_chunks::<8>().0 {
        let kid = u32::from_le_bytes([c[0], c[1], c[2], c[3]]);
        let vid = u32::from_le_bytes([c[4], c[5], c[6], c[7]]);
        let kidx = check_child_id(cur_id, kid)?;
        let vidx = check_child_id(cur_id, vid)?;
        max_child_depth = max_child_depth.max(meta[kidx].0).max(meta[vidx].0);
        weight = weight
            .saturating_add(meta[kidx].1)
            .saturating_add(meta[vidx].1);
        key_indices.push(kidx);
        entries.push((&nodes[kidx], &nodes[vidx]));
    }
    let depth = if entries.is_empty() {
        0
    } else {
        check_node_depth(max_child_depth.saturating_add(1), limits)?
    };
    for pair in key_indices.windows(2) {
        budget.check_less(heap, nodes, meta, pair[0], pair[1], cur_id)?;
    }
    wrap_rt(heap.alloc_pmap_owned(&entries)).map(|w| (w, depth, weight))
}

pub(super) fn decode_record_node(
    heap: &mut RtHeap,
    cur_id: u32,
    node: ArenaNode,
    payload: &[u8],
    nodes: &[OwnedWord],
    meta: &[(usize, u64)],
    limits: &FfiArenaLimits,
) -> Result<(OwnedWord, usize, u64), FfiArenaError> {
    check_child_budget(node.meta, limits)?;
    let slice = payload_slice(payload, node.data_a, u64::from(node.meta) * 8)?;
    let mut fields = Vec::with_capacity(node.meta as usize);
    let mut prev_sym: Option<u32> = None;
    let mut max_child_depth = 0usize;
    let mut weight = ARENA_NODE_BYTES as u64;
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
        max_child_depth = max_child_depth.max(meta[vidx].0);
        weight = weight.saturating_add(meta[vidx].1);
        fields.push((sym, &nodes[vidx]));
    }
    let depth = if fields.is_empty() {
        0
    } else {
        check_node_depth(max_child_depth.saturating_add(1), limits)?
    };
    wrap_rt(heap.alloc_record_owned(&fields)).map(|w| (w, depth, weight))
}

#[cfg(test)]
#[path = "decode_keyed_tests.rs"]
mod tests;
