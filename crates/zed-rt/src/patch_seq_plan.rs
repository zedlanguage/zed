//! Validation, origin-key resolution, grouping, and per-rank edit folding for
//! [`crate::patch_seq::HeapOriginSeq`] `patch` and `splice`.

use std::cmp::Ordering;

use crate::heap::RtHeap;
use crate::owned::OwnedWord;
use crate::patch::{
    EditRank, HeapEditOp, HeapFoldSlot, HeapKeyedEdit, HeapUpdateFn, PatchAtoms, PatchError,
    fold_heap_edits,
};
use crate::patch_seq::{HeapSeqSpliceEdit, HeapSpliceKey};
use crate::patch_seq_apply::{RankAction, RankReplace, release_kv_pairs, release_rank_actions};
use crate::word::Word;

pub(crate) struct SeqKeyGroup<'a, U> {
    pub(crate) key: Word,
    pub(crate) edits: Vec<HeapEditOp<'a, U>>,
}

pub(crate) struct SpliceRankGroup<'a, U> {
    pub(crate) rank: u64,
    pub(crate) edits: Vec<(HeapEditOp<'a, U>, Option<Word>)>,
}

pub(crate) fn validate_seq_patch_edits<U>(
    heap: &RtHeap,
    edits: &[HeapKeyedEdit<'_, U>],
) -> Result<(), PatchError> {
    for e in edits {
        let kw = heap.check_owned(e.key)?;
        heap.validate_orderable_key(kw)?;
        match e.op {
            HeapEditOp::Insert(_) => return Err(PatchError::SeqPatchInsertRejected),
            HeapEditOp::Set(v) => {
                heap.check_owned(v)?;
            }
            HeapEditOp::Delete | HeapEditOp::Update(_) => {}
        }
    }
    Ok(())
}

pub(crate) fn group_seq_patch_edits<'a, U: Copy>(
    heap: &RtHeap,
    edits: &[HeapKeyedEdit<'a, U>],
) -> Result<Vec<SeqKeyGroup<'a, U>>, PatchError> {
    let keys: Vec<Word> = edits.iter().map(|e| e.key.as_raw_word()).collect();
    let mut order: Vec<usize> = (0..edits.len()).collect();
    order.sort_by(|&a, &b| {
        heap.cmp_words_inner(keys[a], keys[b])
            .unwrap_or(Ordering::Equal)
            .then_with(|| edits[a].rank.cmp(&edits[b].rank))
    });
    let mut groups: Vec<SeqKeyGroup<'a, U>> = Vec::new();
    let mut prev_rank = EditRank(0);
    for idx in order {
        let kw = keys[idx];
        let e = &edits[idx];
        if let Some(last) = groups.last_mut()
            && heap.cmp_words_inner(last.key, kw) == Ok(Ordering::Equal)
        {
            if e.rank == prev_rank {
                return Err(PatchError::DuplicateEditRank);
            }
            last.edits.push(e.op);
            prev_rank = e.rank;
        } else {
            groups.push(SeqKeyGroup {
                key: kw,
                edits: vec![e.op],
            });
            prev_rank = e.rank;
        }
    }
    Ok(groups)
}

pub(crate) type ResolvedSeqPatch = (Vec<RankAction>, Vec<(Word, Word)>);

pub(crate) fn resolve_seq_patch_groups<U: HeapUpdateFn>(
    heap: &mut RtHeap,
    entries_w: Word,
    index_w: Word,
    groups: &[SeqKeyGroup<'_, U>],
    atoms: PatchAtoms,
) -> Result<ResolvedSeqPatch, PatchError> {
    let mut actions: Vec<RankAction> = Vec::new();
    let mut appends: Vec<(Word, Word)> = Vec::new();
    for grp in groups {
        let res = resolve_one_seq_patch_group(
            heap,
            entries_w,
            index_w,
            grp,
            atoms,
            &mut actions,
            &mut appends,
        );
        if let Err(err) = res {
            release_rank_actions(heap, actions);
            release_kv_pairs(heap, appends);
            return Err(err);
        }
    }
    Ok((actions, appends))
}

fn resolve_one_seq_patch_group<U: HeapUpdateFn>(
    heap: &mut RtHeap,
    entries_w: Word,
    index_w: Word,
    grp: &SeqKeyGroup<'_, U>,
    atoms: PatchAtoms,
    actions: &mut Vec<RankAction>,
    appends: &mut Vec<(Word, Word)>,
) -> Result<(), PatchError> {
    let rank_opt = heap
        .pmap_get_inner(index_w, grp.key)?
        .and_then(Word::as_int)
        .and_then(|r| u64::try_from(r).ok());
    if let Some(rank) = rank_opt {
        let tup = heap.pam_seq_get_inner(entries_w, rank)?;
        let old_v = heap.tuple_items_inner(tup)?[1];
        heap.retain_live(old_v);
        let slot = fold_heap_edits(heap, Some(old_v), &grp.edits, atoms)?;
        let repl = match slot {
            HeapFoldSlot::Absent => RankReplace::Delete,
            HeapFoldSlot::Present(v) => RankReplace::Replace(alloc_kv_tuple(heap, grp.key, v)?),
            HeapFoldSlot::Failed(id) => {
                RankReplace::Replace(alloc_kv_tuple(heap, grp.key, Word::atom(id))?)
            }
        };
        actions.push(RankAction {
            rank,
            inserts: Vec::new(),
            replacement: repl,
        });
    } else {
        let slot = fold_heap_edits(heap, None, &grp.edits, atoms)?;
        match slot {
            HeapFoldSlot::Absent => {}
            HeapFoldSlot::Present(v) => {
                let tup = alloc_kv_tuple(heap, grp.key, v)?;
                heap.retain_live(grp.key);
                appends.push((grp.key, tup));
            }
            HeapFoldSlot::Failed(id) => {
                let tup = alloc_kv_tuple(heap, grp.key, Word::atom(id))?;
                heap.retain_live(grp.key);
                appends.push((grp.key, tup));
            }
        }
    }
    Ok(())
}

fn alloc_kv_tuple(heap: &mut RtHeap, key: Word, owned_val: Word) -> Result<Word, PatchError> {
    let res = heap.alloc_tuple_inner(&[key, owned_val]);
    heap.release_live(owned_val);
    Ok(res?)
}

pub(crate) fn validate_seq_splice_edits<U>(
    heap: &RtHeap,
    edits: &[HeapSeqSpliceEdit<'_, U>],
) -> Result<(), PatchError> {
    for e in edits {
        if let HeapSpliceKey::Origin(k) = e.target {
            let kw = heap.check_owned(k)?;
            heap.validate_orderable_key(kw)?;
        }
        match e.op {
            HeapEditOp::Insert(v) => {
                heap.check_owned(v)?;
                let Some(ins_k) = e.insert_origin_key else {
                    return Err(PatchError::MissingInsertOriginKey);
                };
                let ikw = heap.check_owned(ins_k)?;
                heap.validate_orderable_key(ikw)?;
            }
            HeapEditOp::Set(v) => {
                heap.check_owned(v)?;
            }
            HeapEditOp::Delete | HeapEditOp::Update(_) => {}
        }
    }
    Ok(())
}

pub(crate) fn resolve_and_group_splice<'a, U: Copy>(
    heap: &RtHeap,
    index_w: Word,
    len: u64,
    edits: &[HeapSeqSpliceEdit<'a, U>],
) -> Result<Option<Vec<SpliceRankGroup<'a, U>>>, PatchError> {
    let mut resolved: Vec<(u64, EditRank, usize)> = Vec::with_capacity(edits.len());
    for (i, e) in edits.iter().enumerate() {
        let rank = match e.target {
            HeapSpliceKey::End => len,
            HeapSpliceKey::Origin(k) => {
                let kw = k.as_raw_word();
                let Some(r) = heap
                    .pmap_get_inner(index_w, kw)?
                    .and_then(Word::as_int)
                    .and_then(|v| u64::try_from(v).ok())
                else {
                    return Ok(None);
                };
                r
            }
        };
        resolved.push((rank, e.rank, i));
    }
    resolved.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    let mut groups: Vec<SpliceRankGroup<'a, U>> = Vec::new();
    let mut prev_rank = EditRank(0);
    for (rank, erank, idx) in resolved {
        let e = &edits[idx];
        let ins_k = e.insert_origin_key.map(OwnedWord::as_raw_word);
        if let Some(last) = groups.last_mut()
            && last.rank == rank
        {
            if erank == prev_rank {
                return Err(PatchError::DuplicateEditRank);
            }
            last.edits.push((e.op, ins_k));
            prev_rank = erank;
        } else {
            groups.push(SpliceRankGroup {
                rank,
                edits: vec![(e.op, ins_k)],
            });
            prev_rank = erank;
        }
    }
    Ok(Some(groups))
}

pub(crate) fn build_splice_rank_actions<U: HeapUpdateFn + Copy>(
    heap: &mut RtHeap,
    entries_w: Word,
    len: u64,
    groups: &[SpliceRankGroup<'_, U>],
    atoms: PatchAtoms,
) -> Result<Vec<RankAction>, PatchError> {
    let mut actions: Vec<RankAction> = Vec::with_capacity(groups.len());
    let mut entry_ops: Vec<HeapEditOp<'_, U>> = Vec::new();
    for grp in groups {
        match build_one_splice_action(heap, entries_w, len, grp, atoms, &mut entry_ops) {
            Ok(act) => actions.push(act),
            Err(err) => {
                release_rank_actions(heap, actions);
                return Err(err);
            }
        }
    }
    Ok(actions)
}

fn build_one_splice_action<'a, U: HeapUpdateFn + Copy>(
    heap: &mut RtHeap,
    entries_w: Word,
    len: u64,
    grp: &SpliceRankGroup<'a, U>,
    atoms: PatchAtoms,
    entry_ops: &mut Vec<HeapEditOp<'a, U>>,
) -> Result<RankAction, PatchError> {
    let mut inserts: Vec<(Word, Word)> = Vec::new();
    entry_ops.clear();
    for &(op, ins_k) in &grp.edits {
        if let HeapEditOp::Insert(v) = op {
            let ik = ins_k.unwrap_or_else(Word::unit);
            match heap.alloc_tuple_inner(&[ik, v.as_raw_word()]) {
                Ok(tup) => {
                    heap.retain_live(ik);
                    inserts.push((ik, tup));
                }
                Err(err) => {
                    release_kv_pairs(heap, inserts);
                    return Err(PatchError::Rt(err));
                }
            }
        } else {
            entry_ops.push(op);
        }
    }
    let replacement = if grp.rank < len && !entry_ops.is_empty() {
        match fold_splice_entry_at_rank(heap, entries_w, grp.rank, entry_ops, atoms) {
            Ok(r) => r,
            Err(err) => {
                release_kv_pairs(heap, inserts);
                return Err(err);
            }
        }
    } else {
        RankReplace::Keep
    };
    Ok(RankAction {
        rank: grp.rank,
        inserts,
        replacement,
    })
}

fn fold_splice_entry_at_rank<U: HeapUpdateFn>(
    heap: &mut RtHeap,
    entries_w: Word,
    rank: u64,
    entry_ops: &[HeapEditOp<'_, U>],
    atoms: PatchAtoms,
) -> Result<RankReplace, PatchError> {
    let tup = heap.pam_seq_get_inner(entries_w, rank)?;
    let parts = heap.tuple_items_inner(tup)?;
    let (orig_k, orig_v) = (parts[0], parts[1]);
    heap.retain_live(orig_v);
    let slot = fold_heap_edits(heap, Some(orig_v), entry_ops, atoms)?;
    match slot {
        HeapFoldSlot::Absent => Ok(RankReplace::Delete),
        HeapFoldSlot::Present(v) => Ok(RankReplace::Replace(alloc_kv_tuple(heap, orig_k, v)?)),
        HeapFoldSlot::Failed(id) => Ok(RankReplace::Replace(alloc_kv_tuple(
            heap,
            orig_k,
            Word::atom(id),
        )?)),
    }
}
