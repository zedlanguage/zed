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

enum DcSpliceTask {
    Split(DcRange),
    Ready(Word),
    Join,
}

struct DcRange {
    tree: Word,
    base: u64,
    lo: usize,
    hi: usize,
}

struct DcCtx<'a, U> {
    len: u64,
    groups: &'a [IndexGroup<'a, U>],
    atoms: PatchAtoms,
}

/// Applies rank-level `patch` to an [`RtHeap`]-backed `PVec` (`int[0..<n] -> V`).
///
/// - Rejects `#insert` and `#delete` with [`PatchError::RankLevelInsertDelete`].
/// - Pre-validates all indices lie in `0..<n`, returning [`RankPatchOutcome::OutOfBounds`]
///   without mutating if any index is out of range.
/// - Updates only touched indices in `O(m log n)` time via persistent `PVec` updates,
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
        heap.retain_live(vec_w);
        return Ok(RankPatchOutcome::Applied(wrap_word(heap, vec_w)));
    }
    let cur = apply_point_groups(heap, vec_w, &groups, atoms)?;
    Ok(RankPatchOutcome::Applied(wrap_word(heap, cur)))
}

fn apply_point_groups<U: HeapUpdateFn + Copy>(
    heap: &mut RtHeap,
    vec_w: Word,
    groups: &[IndexGroup<'_, U>],
    atoms: PatchAtoms,
) -> Result<Word, PatchError> {
    heap.retain_live(vec_w);
    let mut cur = vec_w;
    for grp in groups {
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
    Ok(cur)
}

/// Applies atomic-wave positional `splice` to an [`RtHeap`]-backed `PVec`
/// (`int[0..<n] -> V`), following `design/03-04 §4.5`:
///
/// - Pre-validates ALL `#insert` keys lie in `0..=n` and ALL entry-edit keys
///   (`#set`/`#update`/`#delete`) lie in `0..<n` BEFORE running any edit;
///   otherwise returns [`SpliceOutcome::OutOfBounds`].
/// - `#insert(v)` lands in the gap BEFORE old entry `i` in `EditRank` order.
/// - `#set`/`#update`/`#delete` fold on old entry `i` independently of inserts at `i`.
/// - Runs in `O(k + q log(n / q + 1))` using the persistent `WB(3, 2)` chunk-tree on
///   sparse waves (avoiding full-vector copies) and compacts dense waves in `O(q + k)`.
pub fn splice_pvec_owned<U: HeapUpdateFn + Copy>(
    heap: &mut RtHeap,
    vec_owned: &OwnedWord,
    edits: &[HeapIndexEdit<'_, U>],
    atoms: PatchAtoms,
) -> Result<SpliceOutcome<OwnedWord>, PatchError> {
    let vec_w = heap.check_owned(vec_owned)?;
    let (_, body) = heap.pvec_root_body(vec_w)?;
    let len = body.len;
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
        heap.retain_live(vec_w);
        return Ok(SpliceOutcome::Applied(wrap_word(heap, vec_w)));
    }
    let has_structural = groups.iter().any(|g| {
        g.edits
            .iter()
            .any(|op| matches!(op, HeapEditOp::Insert(_) | HeapEditOp::Delete))
    });
    if !has_structural {
        let cur = apply_point_groups(heap, vec_w, &groups, atoms)?;
        return Ok(SpliceOutcome::Applied(wrap_word(heap, cur)));
    }
    // Dense edit waves touching >= 1/16 of elements satisfy n <= 16*q, so rebuilding a
    // compact radix-32 trie runs in O(q + k) while compacting any prior chunk-tree nodes.
    if (groups.len() as u64).saturating_mul(16) >= len {
        let old_items = heap.pvec_to_vec_inner(vec_w)?;
        let out_items = execute_pvec_splice_wave(heap, &old_items, &groups, atoms)?;
        let built = heap.alloc_pvec_inner(&out_items);
        for w in out_items {
            heap.release_live(w);
        }
        let new_vec = built?;
        return Ok(SpliceOutcome::Applied(wrap_word(heap, new_vec)));
    }
    let root = heap.pvec_to_chunk_tree_root(body)?;
    let spliced_root = execute_pvec_chunk_splice_dc(heap, root, len, &groups, atoms)?;
    let new_vec = heap.wrap_chunk_tree_pvec(spliced_root)?;
    Ok(SpliceOutcome::Applied(wrap_word(heap, new_vec)))
}

fn execute_pvec_chunk_splice_dc<U: HeapUpdateFn + Copy>(
    heap: &mut RtHeap,
    root: Word,
    len: u64,
    groups: &[IndexGroup<'_, U>],
    atoms: PatchAtoms,
) -> Result<Word, PatchError> {
    let ctx = DcCtx { len, groups, atoms };
    let mut tasks = vec![DcSpliceTask::Split(DcRange {
        tree: root,
        base: 0,
        lo: 0,
        hi: groups.len(),
    })];
    let mut vals: Vec<Word> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            DcSpliceTask::Ready(w) => vals.push(w),
            DcSpliceTask::Join => {
                let r = vals.pop().unwrap_or_else(Word::unit);
                let l = vals.pop().unwrap_or_else(Word::unit);
                match heap.chunk_tree_join2_owned(l, r) {
                    Ok(joined) => vals.push(joined),
                    Err(err) => return fail_dc_splice(heap, tasks, vals, PatchError::Rt(err)),
                }
            }
            DcSpliceTask::Split(range) => {
                if range.lo == range.hi {
                    vals.push(range.tree);
                    continue;
                }
                if let Err(err) = step_dc_split(heap, &ctx, range, &mut tasks) {
                    return fail_dc_splice(heap, tasks, vals, err);
                }
            }
        }
    }
    Ok(vals.pop().unwrap_or_else(Word::unit))
}

fn step_dc_split<U: HeapUpdateFn + Copy>(
    heap: &mut RtHeap,
    ctx: &DcCtx<'_, U>,
    range: DcRange,
    tasks: &mut Vec<DcSpliceTask>,
) -> Result<(), PatchError> {
    let DcRange { tree, base, lo, hi } = range;
    let mid = lo + (hi - lo) / 2;
    let grp = &ctx.groups[mid];
    let pos = grp.index as u64;
    if pos == ctx.len {
        let ins_tree = match build_group_chunk_tree(heap, None, &grp.edits, ctx.atoms) {
            Ok(w) => w,
            Err(err) => {
                heap.release_live(tree);
                return Err(err);
            }
        };
        tasks.push(DcSpliceTask::Join);
        tasks.push(DcSpliceTask::Ready(ins_tree));
        tasks.push(DcSpliceTask::Split(DcRange {
            tree,
            base,
            lo,
            hi: mid,
        }));
        return Ok(());
    }
    let rel = pos - base;
    let (left_tree, rest) = match heap.chunk_tree_split_at(tree, rel) {
        Ok(pair) => {
            heap.release_live(tree);
            pair
        }
        Err(err) => {
            heap.release_live(tree);
            return Err(PatchError::Rt(err));
        }
    };
    let (elem_tree, right_tree) = match heap.chunk_tree_split_at(rest, 1) {
        Ok(pair) => {
            heap.release_live(rest);
            pair
        }
        Err(err) => {
            heap.release_live(rest);
            heap.release_live(left_tree);
            return Err(PatchError::Rt(err));
        }
    };
    let orig = heap.chunk_tree_get(elem_tree, 0);
    heap.retain_live(orig);
    heap.release_live(elem_tree);
    let mid_tree = match build_group_chunk_tree(heap, Some(orig), &grp.edits, ctx.atoms) {
        Ok(w) => w,
        Err(err) => {
            heap.release_live(left_tree);
            heap.release_live(right_tree);
            return Err(err);
        }
    };
    tasks.push(DcSpliceTask::Join);
    tasks.push(DcSpliceTask::Split(DcRange {
        tree: right_tree,
        base: pos + 1,
        lo: mid + 1,
        hi,
    }));
    tasks.push(DcSpliceTask::Join);
    tasks.push(DcSpliceTask::Ready(mid_tree));
    tasks.push(DcSpliceTask::Split(DcRange {
        tree: left_tree,
        base,
        lo,
        hi: mid,
    }));
    Ok(())
}

/// Evaluates one index group's `#insert`s + optional entry fold on owned `orig`
/// (consuming `orig` on both `Ok` and `Err`) and packs the resulting elements into a chunk tree.
fn build_group_chunk_tree<U: HeapUpdateFn + Copy>(
    heap: &mut RtHeap,
    orig: Option<Word>,
    edits: &[HeapEditOp<'_, U>],
    atoms: PatchAtoms,
) -> Result<Word, PatchError> {
    let mut out = Vec::new();
    let mut entry_ops = Vec::new();
    for &op in edits {
        if let HeapEditOp::Insert(v) = op {
            let vw = v.as_raw_word();
            heap.retain_live(vw);
            out.push(vw);
        } else {
            entry_ops.push(op);
        }
    }
    if let Some(orig_w) = orig {
        if entry_ops.is_empty() {
            out.push(orig_w);
        } else {
            match fold_heap_edits(heap, Some(orig_w), &entry_ops, atoms) {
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
    let tree = heap.chunk_tree_from_slice(&out);
    for w in out {
        heap.release_live(w);
    }
    tree.map_err(PatchError::Rt)
}

fn fail_dc_splice(
    heap: &mut RtHeap,
    tasks: Vec<DcSpliceTask>,
    vals: Vec<Word>,
    err: PatchError,
) -> Result<Word, PatchError> {
    for t in tasks {
        match t {
            DcSpliceTask::Split(r) => heap.release_live(r.tree),
            DcSpliceTask::Ready(tree) => heap.release_live(tree),
            DcSpliceTask::Join => {}
        }
    }
    for v in vals {
        heap.release_live(v);
    }
    Err(err)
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fail_dc_splice_releases_tasks_and_vals() {
        let mut h = RtHeap::new();
        let (b1, b2, b3) = (
            h.alloc_bytes(b"a").unwrap(),
            h.alloc_bytes(b"b").unwrap(),
            h.alloc_bytes(b"c").unwrap(),
        );
        let tasks = vec![
            DcSpliceTask::Split(DcRange {
                tree: b1,
                base: 0,
                lo: 0,
                hi: 0,
            }),
            DcSpliceTask::Ready(b2),
            DcSpliceTask::Join,
        ];
        assert!(matches!(
            fail_dc_splice(&mut h, tasks, vec![b3], PatchError::DuplicateEditRank),
            Err(PatchError::DuplicateEditRank)
        ));
        assert_eq!(h.live_objects(), 0);
    }
}
