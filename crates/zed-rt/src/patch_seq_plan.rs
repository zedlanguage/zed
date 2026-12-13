//! Validation, origin-key resolution via dense order keys, grouping, and
//! per-rank edit folding for [`crate::patch_seq::HeapOriginSeq`] `patch` and `splice`.

use std::cmp::Ordering;

use crate::heap::RtHeap;
use crate::owned::OwnedWord;
use crate::patch::{
    EditRank, HeapEditOp, HeapFoldSlot, HeapKeyedEdit, HeapUpdateFn, PatchAtoms, PatchError,
    fold_heap_edits,
};
use crate::patch_seq::order_key::{
    mint_order_keys_between, order_key_at_rank, resolve_origin_rank,
};
use crate::patch_seq::{HeapSeqSpliceEdit, HeapSpliceKey};
use crate::patch_seq_apply::{
    InsertTriple, RankAction, RankReplace, release_insert_triples, release_rank_actions,
    release_words,
};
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

pub(crate) type ResolvedSeqPatch = (Vec<RankAction>, Vec<InsertTriple>);

pub(crate) fn resolve_seq_patch_groups<U: HeapUpdateFn>(
    heap: &mut RtHeap,
    entries_w: Word,
    index_w: Word,
    old_len: u64,
    groups: &[SeqKeyGroup<'_, U>],
    atoms: PatchAtoms,
) -> Result<ResolvedSeqPatch, PatchError> {
    let mut actions: Vec<RankAction> = Vec::new();
    let mut pending_appends: Vec<(Word, Word)> = Vec::new();
    for grp in groups {
        let res = resolve_one_seq_patch_group(
            heap,
            entries_w,
            index_w,
            grp,
            atoms,
            &mut actions,
            &mut pending_appends,
        );
        if let Err(err) = res {
            release_rank_actions(heap, actions);
            release_pending_pairs(heap, pending_appends);
            return Err(err);
        }
    }
    let appends = match finalize_patch_appends(heap, entries_w, old_len, pending_appends) {
        Ok(a) => a,
        Err(err) => {
            release_rank_actions(heap, actions);
            return Err(err);
        }
    };
    Ok((actions, appends))
}

fn release_pending_pairs(heap: &mut RtHeap, pairs: Vec<(Word, Word)>) {
    for (k, v) in pairs {
        heap.release_live(k);
        heap.release_live(v);
    }
}

fn resolve_one_seq_patch_group<U: HeapUpdateFn>(
    heap: &mut RtHeap,
    entries_w: Word,
    index_w: Word,
    grp: &SeqKeyGroup<'_, U>,
    atoms: PatchAtoms,
    actions: &mut Vec<RankAction>,
    pending_appends: &mut Vec<(Word, Word)>,
) -> Result<(), PatchError> {
    let rank_opt = resolve_origin_rank(heap, entries_w, index_w, grp.key)?;
    if let Some(rank) = rank_opt {
        let tup = heap.pam_seq_get_inner(entries_w, rank)?;
        let parts = heap.tuple_items_inner(tup)?;
        let (orig_k, old_v, orig_ok) = (parts[0], parts[1], parts[2]);
        heap.retain_live(old_v);
        let slot = fold_heap_edits(heap, Some(old_v), &grp.edits, atoms)?;
        let repl = match slot {
            HeapFoldSlot::Absent => {
                heap.retain_live(orig_k);
                RankReplace::Delete(orig_k)
            }
            HeapFoldSlot::Present(v) => {
                RankReplace::Replace(alloc_kvo_tuple(heap, orig_k, v, orig_ok)?)
            }
            HeapFoldSlot::Failed(id) => {
                RankReplace::Replace(alloc_kvo_tuple(heap, orig_k, Word::atom(id), orig_ok)?)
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
                heap.retain_live(grp.key);
                pending_appends.push((grp.key, v));
            }
            HeapFoldSlot::Failed(id) => {
                heap.retain_live(grp.key);
                pending_appends.push((grp.key, Word::atom(id)));
            }
        }
    }
    Ok(())
}

fn finalize_patch_appends(
    heap: &mut RtHeap,
    entries_w: Word,
    old_len: u64,
    pending: Vec<(Word, Word)>,
) -> Result<Vec<InsertTriple>, PatchError> {
    if pending.is_empty() {
        return Ok(Vec::new());
    }
    let lo_ok = if old_len > 0 {
        match order_key_at_rank(heap, entries_w, old_len - 1) {
            Ok(w) => Some(w),
            Err(err) => {
                release_pending_pairs(heap, pending);
                return Err(PatchError::Rt(err));
            }
        }
    } else {
        None
    };
    let order_keys = match mint_order_keys_between(heap, lo_ok, None, pending.len()) {
        Ok(ks) => ks,
        Err(err) => {
            release_pending_pairs(heap, pending);
            return Err(PatchError::Rt(err));
        }
    };
    let mut out = Vec::with_capacity(pending.len());
    let mut pending_iter = pending.into_iter();
    let mut ok_iter = order_keys.into_iter();
    while let (Some((k, v)), Some(ok)) = (pending_iter.next(), ok_iter.next()) {
        match heap.alloc_tuple_inner(&[k, v, ok]) {
            Ok(tup) => {
                heap.release_live(v);
                out.push((k, ok, tup));
            }
            Err(err) => {
                heap.release_live(k);
                heap.release_live(v);
                heap.release_live(ok);
                for (rk, rv) in pending_iter {
                    heap.release_live(rk);
                    heap.release_live(rv);
                }
                release_words(heap, ok_iter.collect());
                release_insert_triples(heap, out);
                return Err(PatchError::Rt(err));
            }
        }
    }
    Ok(out)
}

fn alloc_kvo_tuple(
    heap: &mut RtHeap,
    key: Word,
    owned_val: Word,
    order_key: Word,
) -> Result<Word, PatchError> {
    let res = heap.alloc_tuple_inner(&[key, owned_val, order_key]);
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
    entries_w: Word,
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
                let Some(r) = resolve_origin_rank(heap, entries_w, index_w, kw)? else {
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
    let mut raw_inserts: Vec<(Word, Word)> = Vec::new();
    entry_ops.clear();
    for &(op, ins_k) in &grp.edits {
        if let HeapEditOp::Insert(v) = op {
            raw_inserts.push((ins_k.unwrap_or_else(Word::unit), v.as_raw_word()));
        } else {
            entry_ops.push(op);
        }
    }
    let inserts = build_splice_insert_triples(heap, entries_w, len, grp.rank, &raw_inserts)?;
    let replacement = if grp.rank < len && !entry_ops.is_empty() {
        match fold_splice_entry_at_rank(heap, entries_w, grp.rank, entry_ops, atoms) {
            Ok(r) => r,
            Err(err) => {
                release_insert_triples(heap, inserts);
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

fn build_splice_insert_triples(
    heap: &mut RtHeap,
    entries_w: Word,
    len: u64,
    rank: u64,
    raw_inserts: &[(Word, Word)],
) -> Result<Vec<InsertTriple>, PatchError> {
    if raw_inserts.is_empty() {
        return Ok(Vec::new());
    }
    let lo_ok = if rank > 0 {
        Some(order_key_at_rank(heap, entries_w, rank - 1)?)
    } else {
        None
    };
    let hi_ok = if rank < len {
        Some(order_key_at_rank(heap, entries_w, rank)?)
    } else {
        None
    };
    let order_keys = mint_order_keys_between(heap, lo_ok, hi_ok, raw_inserts.len())?;
    let mut inserts = Vec::with_capacity(raw_inserts.len());
    let mut ok_iter = order_keys.into_iter();
    for &(ik, val_w) in raw_inserts {
        let ok = ok_iter.next().unwrap_or_else(Word::unit);
        match heap.alloc_tuple_inner(&[ik, val_w, ok]) {
            Ok(tup) => {
                heap.retain_live(ik);
                inserts.push((ik, ok, tup));
            }
            Err(err) => {
                heap.release_live(ok);
                release_words(heap, ok_iter.collect());
                release_insert_triples(heap, inserts);
                return Err(PatchError::Rt(err));
            }
        }
    }
    Ok(inserts)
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
    let (orig_k, orig_v, orig_ok) = (parts[0], parts[1], parts[2]);
    heap.retain_live(orig_v);
    let slot = fold_heap_edits(heap, Some(orig_v), entry_ops, atoms)?;
    match slot {
        HeapFoldSlot::Absent => {
            heap.retain_live(orig_k);
            Ok(RankReplace::Delete(orig_k))
        }
        HeapFoldSlot::Present(v) => Ok(RankReplace::Replace(alloc_kvo_tuple(
            heap, orig_k, v, orig_ok,
        )?)),
        HeapFoldSlot::Failed(id) => Ok(RankReplace::Replace(alloc_kvo_tuple(
            heap,
            orig_k,
            Word::atom(id),
            orig_ok,
        )?)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::heap::RtError;

    #[test]
    fn plan_error_and_oom_cleanup_paths() {
        let mut h = RtHeap::with_memory_limit(16 * 1024);
        let tup = h
            .alloc_tuple_inner(&[Word::int(0), Word::int(0), Word::int(i64::MAX - 1)])
            .unwrap();
        let entries = h.alloc_pam_seq_inner(&[tup]).unwrap();
        h.release_live(tup);
        let (p1, v1) = (h.alloc_bytes(b"k1").unwrap(), h.alloc_bytes(b"v1").unwrap());
        assert!(finalize_patch_appends(&mut h, Word::unit(), 1, vec![(p1, v1)]).is_err());
        let (p2, v2) = (h.alloc_bytes(b"k2").unwrap(), h.alloc_bytes(b"v2").unwrap());
        let mut pads = Vec::new();
        while let Ok(w) = h.alloc_bytes(&[0u8; 32]) {
            pads.push(w);
        }
        assert!(matches!(
            finalize_patch_appends(&mut h, entries, 1, vec![(p2, v2)]),
            Err(PatchError::Rt(RtError::OutOfMemory { .. }))
        ));
        for p in pads {
            h.release_live(p);
        }
        h.release_live(entries);
        type FnUpd = fn(&mut RtHeap, &OwnedWord) -> Result<OwnedWord, RtError>;
        let fail_u: FnUpd = |_, _| Err(RtError::OutOfMemory { bytes: 8 });
        let (atoms, v_in) = (PatchAtoms::canonical(), OwnedWord::int(7));
        let g1 = SeqKeyGroup {
            key: Word::int(99),
            edits: vec![HeapEditOp::Set(&v_in), HeapEditOp::Update(fail_u)],
        };
        let empty_idx = h.alloc_pmap_owned(&[]).unwrap();
        let empty_seq = h.alloc_pam_seq_inner(&[]).unwrap();
        let r1 =
            resolve_seq_patch_groups(&mut h, empty_seq, empty_idx.as_raw_word(), 0, &[g1], atoms);
        assert!(r1.is_err());
        let g2 = SeqKeyGroup {
            key: Word::int(1),
            edits: vec![HeapEditOp::Set::<FnUpd>(&v_in)],
        };
        let bad_idx = h
            .alloc_pmap_owned(&[(&OwnedWord::int(1), &OwnedWord::int(0))])
            .unwrap();
        let r2 =
            resolve_seq_patch_groups(&mut h, Word::unit(), bad_idx.as_raw_word(), 1, &[g2], atoms);
        assert!(r2.is_err());
        h.release(empty_idx).unwrap();
        h.release(bad_idx).unwrap();
        h.release_live(empty_seq);
        assert_eq!(h.live_objects(), 0);
    }
}
