//! Origin-keyed persistent `WB(3, 2)` sequence ([`HeapOriginSeq`]) backed by
//! `ObjTag::PamSeq` + an `O(log n)` `ObjTag::PMap` origin index on [`RtHeap`],
//! supporting `patch` (rejecting `#insert`) and atomic-wave `splice` over
//! `(origin_key | #end)` with exact `WB(3, 2)` invariants and OOM-safe rollback.

use crate::heap::{ObjTag, RtError, RtHeap};
use crate::owned::{OwnedWord, WordRef};
use crate::pam_types::is_wb_balanced;
use crate::patch::{
    EditRank, HeapEditOp, HeapKeyedEdit, HeapUpdateFn, PatchAtoms, PatchError, SpliceOutcome,
    wrap_word,
};
use crate::patch_pmap::build_avl_from_owned_sorted;
use crate::patch_seq_apply::{
    RankAction, RankReplace, apply_rank_actions_to_pam_seq, rebuild_origin_index,
    release_rank_actions, release_words, sort_and_check_unique_keys,
};
use crate::patch_seq_plan::{
    build_splice_rank_actions, group_seq_patch_edits, resolve_and_group_splice,
    resolve_seq_patch_groups, validate_seq_patch_edits, validate_seq_splice_edits,
};
use crate::word::Word;

/// Target position key for `Seq::splice` (`design/03-04 §4.5`).
#[derive(Clone, Copy, Debug)]
pub enum HeapSpliceKey<'a> {
    /// Existing entry identified by its origin key (`O(log n)` lookup via origin index).
    Origin(&'a OwnedWord),
    /// Tail gap `#end` after the last entry (legal only for `#insert`).
    End,
}

/// Single edit entry for [`HeapOriginSeq::splice`].
#[derive(Clone, Copy, Debug)]
pub struct HeapSeqSpliceEdit<'a, U> {
    /// Target origin key or `#end` tail gap.
    pub target: HeapSpliceKey<'a>,
    /// Order within `target`'s edit sequence.
    pub rank: EditRank,
    /// Edit instruction (`#insert`, `#set`, `#update`, `#delete`).
    pub op: HeapEditOp<'a, U>,
    /// Required origin key assigned to newly inserted entries (`Some(k)` for `#insert`).
    pub insert_origin_key: Option<&'a OwnedWord>,
}

/// Persistent origin-keyed `WB(3, 2)` sequence on [`RtHeap`].
///
/// Stores `(origin_key, value)` tuples inside an `ObjTag::PamSeq` (`WB(3, 2)`
/// balanced tree) paired with an `ObjTag::PMap` (`origin_key -> rank`) providing
/// `O(log n)` origin-key lookup.
#[derive(Debug)]
pub struct HeapOriginSeq {
    entries: OwnedWord,
    origin_index: OwnedWord,
}

impl HeapOriginSeq {
    /// Allocates an empty origin-keyed `PamSeq`.
    pub fn empty(heap: &mut RtHeap) -> Result<Self, PatchError> {
        let entries_w = heap.alloc_pam_seq_empty()?;
        let index_w = match heap.alloc_pmap_empty() {
            Ok(w) => w,
            Err(err) => {
                heap.release_live(entries_w);
                return Err(PatchError::Rt(err));
            }
        };
        Ok(Self {
            entries: wrap_word(heap, entries_w),
            origin_index: wrap_word(heap, index_w),
        })
    }

    /// Builds a balanced `WB(3, 2)` `HeapOriginSeq` from `(origin_key, value)` pairs,
    /// rejecting duplicate origin keys with [`PatchError::DuplicateOriginKey`].
    pub fn from_entries(
        heap: &mut RtHeap,
        items: &[(&OwnedWord, &OwnedWord)],
    ) -> Result<Self, PatchError> {
        if items.is_empty() {
            return Self::empty(heap);
        }
        let (raw_pairs, mut idx_pairs) = collect_validated_origin_items(heap, items)?;
        sort_and_check_unique_keys(heap, &mut idx_pairs)?;
        let entries_w = alloc_origin_pam_seq(heap, &raw_pairs)?;
        let index_w = match alloc_origin_index_map(heap, idx_pairs) {
            Ok(w) => w,
            Err(err) => {
                heap.release_live(entries_w);
                return Err(PatchError::Rt(err));
            }
        };
        Ok(Self {
            entries: wrap_word(heap, entries_w),
            origin_index: wrap_word(heap, index_w),
        })
    }

    /// Releases both backing `PamSeq` and `PMap` structures on `heap`.
    pub fn release(self, heap: &mut RtHeap) -> Result<(), RtError> {
        let r1 = heap.release(self.entries);
        let r2 = heap.release(self.origin_index);
        match (r1, r2) {
            (Ok(()), Ok(())) => Ok(()),
            (Err(e), _) | (_, Err(e)) => Err(e.error),
        }
    }

    /// Returns the number of entries in `O(1)`.
    pub fn len(&self, heap: &RtHeap) -> Result<u64, PatchError> {
        let w = heap.check_owned(&self.entries)?;
        Ok(heap.pam_seq_len_inner(w)?)
    }

    /// Returns `true` iff this sequence is empty in `O(1)`.
    pub fn is_empty(&self, heap: &RtHeap) -> Result<bool, PatchError> {
        Ok(self.len(heap)? == 0)
    }

    /// Looks up the current 0-based rank of `origin_key` in `O(log n)`.
    pub fn rank_of_origin(
        &self,
        heap: &RtHeap,
        origin_key: &OwnedWord,
    ) -> Result<Option<u64>, PatchError> {
        let idx_w = heap.check_owned(&self.origin_index)?;
        let kw = heap.check_owned(origin_key)?;
        Ok(heap
            .pmap_get_inner(idx_w, kw)?
            .and_then(Word::as_int)
            .and_then(|r| u64::try_from(r).ok()))
    }

    /// Looks up the `(origin_key, val)` pair at `rank` in `O(log n)`.
    pub fn get_by_rank<'a>(
        &'a self,
        heap: &'a RtHeap,
        rank: u64,
    ) -> Result<(WordRef<'a>, WordRef<'a>), PatchError> {
        let w = heap.check_owned(&self.entries)?;
        let tup = heap.pam_seq_get_inner(w, rank)?;
        let items = heap.tuple_items_inner(tup)?;
        let hid = heap.heap_id();
        Ok((
            WordRef::from_heap_child(hid, items[0]),
            WordRef::from_heap_child(hid, items[1]),
        ))
    }

    /// Looks up the value associated with `origin_key` in `O(log n)`.
    pub fn get_by_origin<'a>(
        &'a self,
        heap: &'a RtHeap,
        origin_key: &OwnedWord,
    ) -> Result<Option<WordRef<'a>>, PatchError> {
        let Some(rank) = self.rank_of_origin(heap, origin_key)? else {
            return Ok(None);
        };
        let (_, val) = self.get_by_rank(heap, rank)?;
        Ok(Some(val))
    }

    /// Materializes all `(origin_key, val)` pairs in sequence order (`O(n)`).
    pub fn to_vec<'a>(
        &'a self,
        heap: &'a RtHeap,
    ) -> Result<Vec<(WordRef<'a>, WordRef<'a>)>, PatchError> {
        let w = heap.check_owned(&self.entries)?;
        let raw = heap.pam_seq_to_vec_inner(w)?;
        let hid = heap.heap_id();
        let mut out = Vec::with_capacity(raw.len());
        for tup in raw {
            let items = heap.tuple_items_inner(tup)?;
            out.push((
                WordRef::from_heap_child(hid, items[0]),
                WordRef::from_heap_child(hid, items[1]),
            ));
        }
        Ok(out)
    }

    /// Iteratively verifies `WB(3, 2)` balance at every `PamSeqNode` and exact
    /// consistency between `entries` and `origin_index`.
    pub fn verify_wb_invariants(&self, heap: &RtHeap) -> Result<(), &'static str> {
        let (Ok(entries_w), Ok(index_w)) = (
            heap.check_owned(&self.entries),
            heap.check_owned(&self.origin_index),
        ) else {
            return Err("HeapOriginSeq heap mismatch");
        };
        let Ok(root) = heap.pam_seq_root_inner(entries_w) else {
            return Err("invalid PamSeq");
        };
        let total = verify_pam_seq_wb_nodes(heap, root)?;
        let idx_len = heap.pmap_len_inner(index_w).unwrap_or(u64::MAX);
        let items = heap.pam_seq_to_vec_inner(entries_w).unwrap_or_default();
        let all_match = total == idx_len
            && items.len() as u64 == total
            && items.iter().enumerate().all(|(rank, tup)| {
                heap.tuple_items_inner(*tup).ok().is_some_and(|parts| {
                    heap.pmap_get_inner(index_w, parts[0]).ok().flatten()
                        == Some(Word::int(rank as i64))
                })
            });
        if !all_match {
            return Err("origin_index consistency mismatch");
        }
        Ok(())
    }

    /// Applies keyed `patch` to this `Seq`, rejecting `#insert` with
    /// [`PatchError::SeqPatchInsertRejected`] while preserving existing order
    /// across `#set`/`#update`/`#delete`.
    pub fn patch<U: HeapUpdateFn + Copy>(
        &self,
        heap: &mut RtHeap,
        edits: &[HeapKeyedEdit<'_, U>],
        atoms: PatchAtoms,
    ) -> Result<Self, PatchError> {
        let entries_w = heap.check_owned(&self.entries)?;
        let index_w = heap.check_owned(&self.origin_index)?;
        let len = heap.pam_seq_len_inner(entries_w)?;
        validate_seq_patch_edits(heap, edits)?;
        if edits.is_empty() {
            return Ok(Self::share_validated(heap, entries_w, index_w));
        }
        let grouped = group_seq_patch_edits(heap, edits)?;
        let (mut actions, appends) =
            resolve_seq_patch_groups(heap, entries_w, index_w, &grouped, atoms)?;
        actions.sort_unstable_by_key(|a| a.rank);
        let has_deletes = actions
            .iter()
            .any(|a| matches!(a.replacement, RankReplace::Delete));
        let has_appends = !appends.is_empty();
        if has_appends {
            actions.push(RankAction {
                rank: len,
                inserts: appends,
                replacement: RankReplace::Keep,
            });
        }
        let old_root = heap.pam_seq_root_inner(entries_w)?;
        self.commit_rank_actions(
            heap,
            old_root,
            index_w,
            len,
            actions,
            has_deletes || has_appends,
        )
    }

    /// Applies atomic-wave `splice` keyed by existing origin keys and `#end`.
    pub fn splice<U: HeapUpdateFn + Copy>(
        &self,
        heap: &mut RtHeap,
        edits: &[HeapSeqSpliceEdit<'_, U>],
        atoms: PatchAtoms,
    ) -> Result<SpliceOutcome<Self>, PatchError> {
        let entries_w = heap.check_owned(&self.entries)?;
        let index_w = heap.check_owned(&self.origin_index)?;
        let len = heap.pam_seq_len_inner(entries_w)?;
        validate_seq_splice_edits(heap, edits)?;
        if edits.is_empty() {
            return Ok(SpliceOutcome::Applied(Self::share_validated(
                heap, entries_w, index_w,
            )));
        }
        let Some(grouped) = resolve_and_group_splice(heap, index_w, len, edits)? else {
            return Ok(SpliceOutcome::MissingOrigin(atoms.missing));
        };
        for grp in &grouped {
            if grp.rank == len
                && grp
                    .edits
                    .iter()
                    .any(|(op, _)| !matches!(op, HeapEditOp::Insert(_)))
            {
                return Ok(SpliceOutcome::OutOfBounds(atoms.out_of_bounds));
            }
        }
        let actions = build_splice_rank_actions(heap, entries_w, len, &grouped, atoms)?;
        let structural = actions
            .iter()
            .any(|a| !a.inserts.is_empty() || matches!(a.replacement, RankReplace::Delete));
        let old_root = heap.pam_seq_root_inner(entries_w)?;
        let updated =
            self.commit_rank_actions(heap, old_root, index_w, len, actions, structural)?;
        Ok(SpliceOutcome::Applied(updated))
    }

    fn share_validated(heap: &mut RtHeap, entries_w: Word, index_w: Word) -> Self {
        heap.retain_live(entries_w);
        heap.retain_live(index_w);
        Self {
            entries: wrap_word(heap, entries_w),
            origin_index: wrap_word(heap, index_w),
        }
    }

    fn commit_rank_actions(
        &self,
        heap: &mut RtHeap,
        old_root: Word,
        index_w: Word,
        old_len: u64,
        actions: Vec<RankAction>,
        rebuild_index: bool,
    ) -> Result<Self, PatchError> {
        let new_index_w = if rebuild_index {
            match rebuild_origin_index(heap, index_w, old_len, &actions) {
                Ok(w) => w,
                Err(err) => {
                    release_rank_actions(heap, actions);
                    return Err(err);
                }
            }
        } else {
            heap.retain_live(index_w);
            index_w
        };
        let new_root = match apply_rank_actions_to_pam_seq(heap, old_root, actions) {
            Ok(r) => r,
            Err(err) => {
                heap.release_live(new_index_w);
                return Err(err);
            }
        };
        let new_entries_w = match heap.alloc_tree_wrapper(ObjTag::PamSeq, new_root) {
            Ok(w) => w,
            Err(err) => {
                heap.release_live(new_index_w);
                return Err(PatchError::Rt(err));
            }
        };
        Ok(Self {
            entries: wrap_word(heap, new_entries_w),
            origin_index: wrap_word(heap, new_index_w),
        })
    }
}

type WordPairVec = Vec<(Word, Word)>;

fn collect_validated_origin_items(
    heap: &RtHeap,
    items: &[(&OwnedWord, &OwnedWord)],
) -> Result<(WordPairVec, WordPairVec), PatchError> {
    let mut raw_pairs = Vec::with_capacity(items.len());
    let mut idx_pairs = Vec::with_capacity(items.len());
    for (rank, &(k, v)) in items.iter().enumerate() {
        let kw = heap.check_owned(k)?;
        let vw = heap.check_owned(v)?;
        heap.validate_orderable_key(kw)?;
        raw_pairs.push((kw, vw));
        idx_pairs.push((kw, Word::int(rank as i64)));
    }
    Ok((raw_pairs, idx_pairs))
}

fn alloc_origin_pam_seq(heap: &mut RtHeap, raw_pairs: &[(Word, Word)]) -> Result<Word, PatchError> {
    let mut tuples = Vec::with_capacity(raw_pairs.len());
    for &(kw, vw) in raw_pairs {
        match heap.alloc_tuple_inner(&[kw, vw]) {
            Ok(t) => tuples.push(t),
            Err(err) => {
                release_words(heap, tuples);
                return Err(PatchError::Rt(err));
            }
        }
    }
    let seq_res = heap.alloc_pam_seq_inner(&tuples);
    release_words(heap, tuples);
    Ok(seq_res?)
}

fn alloc_origin_index_map(
    heap: &mut RtHeap,
    idx_pairs: Vec<(Word, Word)>,
) -> Result<Word, RtError> {
    let owned_idx: Vec<(Word, Word)> = idx_pairs
        .into_iter()
        .map(|(k, r)| {
            heap.retain_live(k);
            (k, r)
        })
        .collect();
    let idx_root = build_avl_from_owned_sorted(heap, owned_idx)?;
    heap.alloc_tree_wrapper(ObjTag::PMap, idx_root)
}

fn verify_pam_seq_wb_nodes(heap: &RtHeap, root: Word) -> Result<u64, &'static str> {
    if root.is_unit() {
        return Ok(0);
    }
    let mut stack = vec![root];
    let mut count = 0u64;
    while let Some(node) = stack.pop() {
        let Some((_, left, right, left_len)) = heap.pam_seq_step_inner(node) else {
            continue;
        };
        let right_len = heap.pam_seq_node_meta(right).0;
        if !is_wb_balanced(left_len, right_len) {
            return Err("PamSeq WB(3,2) balance violated");
        }
        count += 1;
        if !right.is_unit() {
            stack.push(right);
        }
        if !left.is_unit() {
            stack.push(left);
        }
    }
    Ok(count)
}
