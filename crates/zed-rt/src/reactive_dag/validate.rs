//! Fail-closed structural, security, stratum, and Kahn topological validation
//! for [`crate::reactive_dag::ReactiveDag`].

#![forbid(unsafe_code)]

use std::collections::{BTreeSet, VecDeque};

use crate::heap::{ObjTag, RtError, RtHeap};
use crate::heap_raw::object_layout;
use crate::owned::OwnedWord;

use super::model::{ReactiveDagError, RtAction, RtNodeId, RtNodeSpec, RtOp, RtStratum};

pub(super) type TopoBuild = (Vec<RtNodeId>, Vec<u32>, Vec<Vec<RtNodeId>>);

/// Validates dense node IDs, bounds, Axis-4 security ceilings, and stratum monotonicity.
pub(super) fn validate_specs(
    specs: &[RtNodeSpec],
    outputs: &[RtNodeId],
) -> Result<(), ReactiveDagError> {
    let n = specs.len();
    for (idx, s) in specs.iter().enumerate() {
        if s.id.index() != idx {
            return Err(ReactiveDagError::NonDenseNodeId {
                index: idx,
                found: s.id.0,
            });
        }
        if s.is_secret
            && (matches!(
                s.action,
                RtAction::StaticLut | RtAction::MemoCheckpoint { .. }
            ) || matches!(s.op, RtOp::StaticLutLookup { .. }))
        {
            return Err(ReactiveDagError::SecurityViolation {
                node: s.id.0,
                detail: "`@cryptosafe`/`#secret` nodes cannot use StaticLut or MemoCheckpoint",
            });
        }
        if matches!(s.op, RtOp::InputSlot(_)) && matches!(s.action, RtAction::MemoCheckpoint { .. })
        {
            return Err(ReactiveDagError::StratumViolation {
                node: s.id.0,
                detail: "InputSlot nodes cannot use MemoCheckpoint",
            });
        }
        if s.stratum == RtStratum::Static && matches!(s.op, RtOp::InputSlot(_)) {
            return Err(ReactiveDagError::StratumViolation {
                node: s.id.0,
                detail: "Static nodes cannot read dynamic InputSlot values",
            });
        }
        for &inp in &s.inputs {
            let Some(dep) = specs.get(inp.index()) else {
                return Err(ReactiveDagError::NodeOutOfBounds {
                    node: inp.0,
                    count: n,
                });
            };
            if dep.stratum > s.stratum {
                return Err(ReactiveDagError::StratumViolation {
                    node: s.id.0,
                    detail: "node stratum cannot be lower than an input node stratum",
                });
            }
            if dep.is_secret && !s.is_secret {
                return Err(ReactiveDagError::SecurityViolation {
                    node: s.id.0,
                    detail: "node depending on a `#secret` input must also be marked `is_secret`",
                });
            }
            if dep.is_untrusted && !s.is_untrusted {
                return Err(ReactiveDagError::SecurityViolation {
                    node: s.id.0,
                    detail: "node depending on an `#untrusted` input must also be marked `is_untrusted`",
                });
            }
        }
    }
    for &oid in outputs {
        if oid.index() >= n {
            return Err(ReactiveDagError::NodeOutOfBounds {
                node: oid.0,
                count: n,
            });
        }
    }
    Ok(())
}

/// Computes iterative `O(V + E)` Kahn topological order, node ranks, and dependent lists.
pub(super) fn build_topo_and_dependents(
    specs: &[RtNodeSpec],
) -> Result<TopoBuild, ReactiveDagError> {
    let n = specs.len();
    let mut indeg = vec![0usize; n];
    let mut dependents = vec![Vec::new(); n];
    for s in specs {
        indeg[s.id.index()] = s.inputs.len();
        for &inp in &s.inputs {
            dependents[inp.index()].push(s.id);
        }
    }
    let mut queue: VecDeque<RtNodeId> = VecDeque::new();
    for (i, &d) in indeg.iter().enumerate() {
        if d == 0 {
            queue.push_back(RtNodeId(i as u32));
        }
    }
    let mut topo_order = Vec::with_capacity(n);
    let mut topo_rank = vec![0u32; n];
    while let Some(u) = queue.pop_front() {
        topo_rank[u.index()] = topo_order.len() as u32;
        topo_order.push(u);
        for &v in &dependents[u.index()] {
            indeg[v.index()] -= 1;
            if indeg[v.index()] == 0 {
                queue.push_back(v);
            }
        }
    }
    if topo_order.len() != n {
        return Err(ReactiveDagError::CycleDetected);
    }
    Ok((topo_order, topo_rank, dependents))
}

pub(super) fn words_eq(
    heap: &RtHeap,
    a: &OwnedWord,
    b: &OwnedWord,
) -> Result<bool, ReactiveDagError> {
    heap.inspect_words_eq(a.as_ref(heap)?, b.as_ref(heap)?)
        .map_err(ReactiveDagError::HeapError)
}

pub(super) fn store_slot_pair(
    heap: &mut RtHeap,
    primary: &mut Option<OwnedWord>,
    current: &mut Option<OwnedWord>,
    val: OwnedWord,
    err: &mut Option<RtError>,
) -> Result<(), ReactiveDagError> {
    let copy = heap.retain_owned(&val)?;
    replace_slot(heap, primary, val, err);
    replace_slot(heap, current, copy, err);
    Ok(())
}

pub(super) fn replace_slot(
    heap: &mut RtHeap,
    slot: &mut Option<OwnedWord>,
    next: OwnedWord,
    err: &mut Option<RtError>,
) {
    release_opt(heap, slot.replace(next), err);
}

pub(super) fn release_opt(
    heap: &mut RtHeap,
    opt: Option<OwnedWord>,
    first_err: &mut Option<RtError>,
) {
    if let Some(word) = opt {
        release_into(heap, word, first_err);
    }
}

pub(super) fn retain_into(
    heap: &mut RtHeap,
    word: &OwnedWord,
    first_err: &mut Option<RtError>,
) -> Option<OwnedWord> {
    match heap.retain_owned(word) {
        Ok(w) => Some(w),
        Err(e) => {
            first_err.get_or_insert(e);
            None
        }
    }
}

pub(super) fn release_into(heap: &mut RtHeap, word: OwnedWord, first_err: &mut Option<RtError>) {
    if let Err(e) = heap.release(word) {
        first_err.get_or_insert(e.error);
    }
}

pub(super) const fn check_rel_err(err: Option<RtError>) -> Result<(), ReactiveDagError> {
    match err {
        None => Ok(()),
        Some(e) => Err(ReactiveDagError::HeapError(e)),
    }
}

/// Computes iterative heap payload footprint in bytes for `word` (`0` for immediate scalars).
pub(super) fn estimate_owned_word_bytes(heap: &RtHeap, word: &OwnedWord) -> Result<u64, RtError> {
    let root = word.as_ref(heap)?;
    if !root.is_heap_ptr() {
        return Ok(0);
    }
    let mut visited = BTreeSet::new();
    let mut stack = vec![root];
    let mut total = 0u64;
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur.payload_bits()) {
            continue;
        }
        let hdr = heap.inspect_header(cur)?;
        let sz = object_layout(hdr.tag, hdr.cap)?.size() as u64;
        total = total.saturating_add(sz);
        let children = match hdr.tag {
            ObjTag::Tuple => heap.inspect_tuple_items(cur)?,
            ObjTag::Array => heap.inspect_array_items(cur)?,
            _ => Vec::new(),
        };
        for child in children {
            if child.is_heap_ptr() {
                stack.push(child);
            }
        }
    }
    Ok(total)
}
