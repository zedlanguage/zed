//! Rank-level (`PVec`) `patch` and atomic-wave `splice` over [`RtHeap`]
//! (`design/03-04 §4.5`), 100% iterative and OOM-safe (`live_objects() == 0`).

use crate::heap::RtHeap;
use crate::owned::OwnedWord;
use crate::patch::{
    EditRank, HeapEditOp, HeapFoldSlot, HeapIndexEdit, HeapUpdateFn, PatchAtoms, PatchError,
    RankPatchOutcome, SpliceOutcome, fold_heap_edits, wrap_word,
};
use crate::word::Word;

struct IndexGroup<'a, U> {
    index: i64,
    edits: Vec<HeapEditOp<'a, U>>,
}

/// Applies rank-level `patch` to an [`RtHeap`]-backed `PVec` (`int[0..<n] -> V`).
///
/// - Rejects `#insert` and `#delete` with [`PatchError::RankLevelInsertDelete`].
/// - Pre-validates all indices lie in `0..<n`, returning [`RankPatchOutcome::OutOfBounds`]
///   without mutating if any index is out of range.
/// - Updates only touched indices in `O(m log_32 n)` time via persistent `PVec` updates,
///   preserving loose failure atoms in-place and guaranteeing zero leaks on OOM.
pub fn patch_pvec_owned<U: HeapUpdateFn + Copy>(
    heap: &mut RtHeap,
    vec_owned: &OwnedWord,
    edits: &[HeapIndexEdit<'_, U>],
    atoms: PatchAtoms,
) -> Result<RankPatchOutcome<OwnedWord>, PatchError> {
    let vec_w = heap.check_owned(vec_owned)?;
    let len = heap.pvec_len_inner(vec_w)?;
    validate_index_edits_owned(heap, edits)?;
    for e in edits {
        if matches!(e.op, HeapEditOp::Insert(_) | HeapEditOp::Delete) {
            return Err(PatchError::RankLevelInsertDelete);
        }
    }
    let groups = group_index_edits(edits)?;
    for grp in &groups {
        if grp.index < 0 || (grp.index as u64) >= len {
            return Ok(RankPatchOutcome::OutOfBounds(atoms.out_of_bounds));
        }
    }
    if groups.is_empty() {
        return Ok(RankPatchOutcome::Applied(heap.retain_owned(vec_owned)?));
    }
    let mut cur = heap.retain_owned(vec_owned)?.into_raw_word();
    for grp in &groups {
        let idx = grp.index as u64;
        let old_w = match heap.pvec_get_inner(cur, idx) {
            Ok(w) => w,
            Err(err) => {
                heap.release_live(cur);
                return Err(PatchError::Rt(err));
            }
        };
        heap.retain_live(old_w);
        let folded = match fold_heap_edits(heap, Some(old_w), &grp.edits, atoms) {
            Ok(slot) => slot,
            Err(err) => {
                heap.release_live(cur);
                return Err(err);
            }
        };
        let new_val = match folded {
            HeapFoldSlot::Present(w) => w,
            HeapFoldSlot::Failed(id) => Word::atom(id),
            HeapFoldSlot::Absent => Word::atom(atoms.missing),
        };
        match heap.pvec_set_inner(cur, idx, new_val) {
            Ok(next) => {
                heap.release_live(new_val);
                cur = next;
            }
            Err(err) => {
                heap.release_live(new_val);
                heap.release_live(cur);
                return Err(PatchError::Rt(err));
            }
        }
    }
    Ok(RankPatchOutcome::Applied(wrap_word(heap, cur)))
}

/// Applies atomic-wave positional `splice` to an [`RtHeap`]-backed `PVec`
/// (`int[0..<n] -> V`), following `design/03-04 §4.5`:
///
/// - Pre-validates ALL `#insert` keys lie in `0..=n` and ALL entry-edit keys
///   (`#set`/`#update`/`#delete`) lie in `0..<n` BEFORE running any edit;
///   otherwise returns [`SpliceOutcome::OutOfBounds`].
/// - `#insert(v)` lands in the gap BEFORE old entry `i` in `EditRank` order.
/// - `#set`/`#update`/`#delete` fold on old entry `i` independently of inserts at `i`.
/// - Preserves loose failure atoms in-place and guarantees `live_objects() == 0` under OOM.
pub fn splice_pvec_owned<U: HeapUpdateFn + Copy>(
    heap: &mut RtHeap,
    vec_owned: &OwnedWord,
    edits: &[HeapIndexEdit<'_, U>],
    atoms: PatchAtoms,
) -> Result<SpliceOutcome<OwnedWord>, PatchError> {
    let vec_w = heap.check_owned(vec_owned)?;
    let len = heap.pvec_len_inner(vec_w)?;
    validate_index_edits_owned(heap, edits)?;
    let groups = group_index_edits(edits)?;
    for grp in &groups {
        if grp.index < 0 {
            return Ok(SpliceOutcome::OutOfBounds(atoms.out_of_bounds));
        }
        let pos = grp.index as u64;
        for op in &grp.edits {
            let ok = match op {
                HeapEditOp::Insert(_) => pos <= len,
                HeapEditOp::Set(_) | HeapEditOp::Delete | HeapEditOp::Update(_) => pos < len,
            };
            if !ok {
                return Ok(SpliceOutcome::OutOfBounds(atoms.out_of_bounds));
            }
        }
    }
    if groups.is_empty() {
        return Ok(SpliceOutcome::Applied(heap.retain_owned(vec_owned)?));
    }
    let old_items = heap.pvec_to_vec_inner(vec_w)?;
    let out_items = execute_pvec_splice_wave(heap, &old_items, &groups, atoms)?;
    let built = heap.alloc_pvec_inner(&out_items);
    for w in out_items {
        heap.release_live(w);
    }
    let new_vec = built?;
    Ok(SpliceOutcome::Applied(wrap_word(heap, new_vec)))
}

fn execute_pvec_splice_wave<U: HeapUpdateFn + Copy>(
    heap: &mut RtHeap,
    old_items: &[Word],
    groups: &[IndexGroup<'_, U>],
    atoms: PatchAtoms,
) -> Result<Vec<Word>, PatchError> {
    let len = old_items.len();
    let mut out: Vec<Word> = Vec::with_capacity(len);
    let mut entry_ops: Vec<HeapEditOp<'_, U>> = Vec::new();
    let mut cursor = 0usize;

    for pos in 0..=len {
        let maybe_grp = if cursor < groups.len() && groups[cursor].index as usize == pos {
            let g = &groups[cursor];
            cursor += 1;
            Some(g)
        } else {
            None
        };
        if let Some(grp) = maybe_grp {
            entry_ops.clear();
            for &op in &grp.edits {
                if let HeapEditOp::Insert(v) = op {
                    let vw = v.as_raw_word();
                    heap.retain_live(vw);
                    out.push(vw);
                } else {
                    entry_ops.push(op);
                }
            }
            if let Some(&orig) = old_items.get(pos) {
                heap.retain_live(orig);
                if entry_ops.is_empty() {
                    out.push(orig);
                } else {
                    match fold_heap_edits(heap, Some(orig), &entry_ops, atoms) {
                        Ok(HeapFoldSlot::Absent) => {}
                        Ok(HeapFoldSlot::Present(w)) => out.push(w),
                        Ok(HeapFoldSlot::Failed(id)) => out.push(Word::atom(id)),
                        Err(err) => {
                            for w in out {
                                heap.release_live(w);
                            }
                            return Err(err);
                        }
                    }
                }
            }
        } else if let Some(&orig) = old_items.get(pos) {
            heap.retain_live(orig);
            out.push(orig);
        }
    }
    Ok(out)
}

fn validate_index_edits_owned<U>(
    heap: &RtHeap,
    edits: &[HeapIndexEdit<'_, U>],
) -> Result<(), PatchError> {
    for e in edits {
        match e.op {
            HeapEditOp::Set(v) | HeapEditOp::Insert(v) => {
                heap.check_owned(v)?;
            }
            HeapEditOp::Delete | HeapEditOp::Update(_) => {}
        }
    }
    Ok(())
}

fn group_index_edits<'a, U: Copy>(
    edits: &[HeapIndexEdit<'a, U>],
) -> Result<Vec<IndexGroup<'a, U>>, PatchError> {
    if edits.is_empty() {
        return Ok(Vec::new());
    }
    let mut order: Vec<usize> = (0..edits.len()).collect();
    order.sort_by(|&a, &b| {
        edits[a]
            .index
            .cmp(&edits[b].index)
            .then_with(|| edits[a].rank.cmp(&edits[b].rank))
    });
    let mut groups: Vec<IndexGroup<'a, U>> = Vec::new();
    let mut prev_rank = EditRank(0);
    for idx in order {
        let e = &edits[idx];
        if let Some(last) = groups.last_mut()
            && last.index == e.index
        {
            if e.rank == prev_rank {
                return Err(PatchError::DuplicateEditRank);
            }
            last.edits.push(e.op);
            prev_rank = e.rank;
        } else {
            groups.push(IndexGroup {
                index: e.index,
                edits: vec![e.op],
            });
            prev_rank = e.rank;
        }
    }
    Ok(groups)
}
