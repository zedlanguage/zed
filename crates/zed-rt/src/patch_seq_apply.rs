//! Iterative `WB(3, 2)` rank-split/join application and `O(n)` bottom-up
//! origin-index rebuilding for [`crate::patch_seq::HeapOriginSeq`].

use std::cmp::Ordering;

use crate::heap::{ObjTag, RtError, RtHeap};
use crate::patch::PatchError;
use crate::patch_pmap::build_avl_from_owned_sorted;
use crate::word::Word;

pub(crate) struct RankAction {
    pub(crate) rank: u64,
    pub(crate) inserts: Vec<(Word, Word)>,
    pub(crate) replacement: RankReplace,
}

pub(crate) enum RankReplace {
    Keep,
    Replace(Word),
    Delete,
}

enum SeqPatchTask {
    Run {
        root: Word,
        base_rank: u64,
        lo: usize,
        hi: usize,
    },
    JoinMid {
        inserts_root: Word,
        mid_elem: Option<Word>,
    },
}

pub(crate) fn rebuild_origin_index(
    heap: &mut RtHeap,
    old_index_w: Word,
    old_len: u64,
    actions: &[RankAction],
) -> Result<Word, PatchError> {
    let (new_rank_of, mut inserted_pairs) = compute_origin_shifts(old_len, actions);
    sort_and_check_unique_keys(heap, &mut inserted_pairs)?;
    let old_entries = heap.pmap_entries_inner(old_index_w)?;
    let merged = merge_shifted_origin_entries(heap, &old_entries, &new_rank_of, &inserted_pairs)?;
    let owned_merged: Vec<(Word, Word)> = merged
        .into_iter()
        .map(|(k, r)| {
            heap.retain_live(k);
            (k, r)
        })
        .collect();
    let root = build_avl_from_owned_sorted(heap, owned_merged)?;
    Ok(heap.alloc_tree_wrapper(ObjTag::PMap, root)?)
}

fn compute_origin_shifts(
    old_len: u64,
    actions: &[RankAction],
) -> (Vec<Option<u64>>, Vec<(Word, Word)>) {
    let n = usize::try_from(old_len).unwrap_or(0);
    let mut new_rank_of: Vec<Option<u64>> = vec![None; n];
    let mut inserted_pairs: Vec<(Word, Word)> = Vec::new();
    let (mut cum_ins, mut cum_del, mut cur) = (0u64, 0u64, 0usize);
    for pos in 0..=old_len {
        let act = if cur < actions.len() && actions[cur].rank == pos {
            let a = &actions[cur];
            cur += 1;
            Some(a)
        } else {
            None
        };
        if let Some(a) = act {
            for (q, &(ik, _)) in a.inserts.iter().enumerate() {
                let nr = pos + cum_ins + q as u64 - cum_del;
                inserted_pairs.push((ik, Word::int(nr as i64)));
            }
            cum_ins += a.inserts.len() as u64;
        }
        if pos < old_len {
            if act.is_some_and(|a| matches!(a.replacement, RankReplace::Delete)) {
                cum_del += 1;
            } else {
                new_rank_of[pos as usize] = Some(pos + cum_ins - cum_del);
            }
        }
    }
    (new_rank_of, inserted_pairs)
}

fn merge_shifted_origin_entries(
    heap: &RtHeap,
    old_entries: &[(Word, Word)],
    new_rank_of: &[Option<u64>],
    inserted_pairs: &[(Word, Word)],
) -> Result<Vec<(Word, Word)>, PatchError> {
    let mut merged: Vec<(Word, Word)> =
        Vec::with_capacity(old_entries.len() + inserted_pairs.len());
    let (mut i_old, mut i_ins) = (0usize, 0usize);
    while i_old < old_entries.len() {
        let (ok, or_w) = old_entries[i_old];
        let old_r = or_w.as_int().unwrap_or(0) as usize;
        let Some(new_r) = new_rank_of.get(old_r).copied().flatten() else {
            i_old += 1;
            continue;
        };
        while i_ins < inserted_pairs.len() {
            match heap.cmp_words_inner(inserted_pairs[i_ins].0, ok)? {
                Ordering::Less => {
                    merged.push(inserted_pairs[i_ins]);
                    i_ins += 1;
                }
                Ordering::Equal => return Err(PatchError::DuplicateOriginKey),
                Ordering::Greater => break,
            }
        }
        merged.push((ok, Word::int(new_r as i64)));
        i_old += 1;
    }
    merged.extend_from_slice(&inserted_pairs[i_ins..]);
    Ok(merged)
}

pub(crate) fn apply_rank_actions_to_pam_seq(
    heap: &mut RtHeap,
    old_root: Word,
    mut actions: Vec<RankAction>,
) -> Result<Word, PatchError> {
    heap.retain_live(old_root);
    let mut tasks = vec![SeqPatchTask::Run {
        root: old_root,
        base_rank: 0,
        lo: 0,
        hi: actions.len(),
    }];
    let mut results: Vec<Word> = Vec::new();
    while let Some(task) = tasks.pop() {
        let step = match task {
            SeqPatchTask::Run {
                root,
                base_rank,
                lo,
                hi,
            } => step_seq_rank_patch(
                heap,
                root,
                base_rank,
                lo,
                hi,
                &mut actions,
                &mut tasks,
                &mut results,
            ),
            SeqPatchTask::JoinMid {
                inserts_root,
                mid_elem,
            } => finish_seq_join_mid(heap, inserts_root, mid_elem, &mut results),
        };
        if let Err(err) = step {
            cleanup_seq_patch(heap, tasks, results, actions);
            return Err(err);
        }
    }
    Ok(results.pop().unwrap_or_else(Word::unit))
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative WB(3,2) PamSeq rank-split patch step threads heap, subtree, offset, range, actions, and stacks"
)]
fn step_seq_rank_patch(
    heap: &mut RtHeap,
    root: Word,
    base_rank: u64,
    lo: usize,
    hi: usize,
    actions: &mut [RankAction],
    tasks: &mut Vec<SeqPatchTask>,
    results: &mut Vec<Word>,
) -> Result<(), PatchError> {
    if lo == hi {
        results.push(root);
        return Ok(());
    }
    let mid = lo + (hi - lo) / 2;
    let target_rank = actions[mid].rank;
    let rel = target_rank - base_rank;
    let sub_len = heap.pam_seq_node_meta(root).0;
    let (left_part, mid_old, right_part) = split_seq_at_rel_rank(heap, root, rel, sub_len)?;
    let inserts = std::mem::take(&mut actions[mid].inserts);
    let repl = std::mem::replace(&mut actions[mid].replacement, RankReplace::Keep);
    let mid_elem = resolve_mid_elem(heap, mid_old, repl);
    let ins_root = match build_pam_seq_from_owned_inserts(heap, inserts) {
        Ok(r) => r,
        Err(err) => {
            heap.release_live(left_part);
            heap.release_live(right_part);
            if let Some(m) = mid_elem {
                heap.release_live(m);
            }
            return Err(PatchError::Rt(err));
        }
    };
    tasks.push(SeqPatchTask::JoinMid {
        inserts_root: ins_root,
        mid_elem,
    });
    tasks.push(SeqPatchTask::Run {
        root: right_part,
        base_rank: target_rank + u64::from(rel < sub_len),
        lo: mid + 1,
        hi,
    });
    tasks.push(SeqPatchTask::Run {
        root: left_part,
        base_rank,
        lo,
        hi: mid,
    });
    Ok(())
}

fn split_seq_at_rel_rank(
    heap: &mut RtHeap,
    root: Word,
    rel: u64,
    sub_len: u64,
) -> Result<(Word, Word, Word), PatchError> {
    let split1 = heap.pam_seq_split_rank(root, rel);
    heap.release_live(root);
    let (left_part, at_and_right) = split1?;
    if rel < sub_len {
        let split2 = heap.pam_seq_split_rank(at_and_right, 1);
        heap.release_live(at_and_right);
        match split2 {
            Ok((one, rest)) => Ok((left_part, one, rest)),
            Err(err) => {
                heap.release_live(left_part);
                Err(PatchError::Rt(err))
            }
        }
    } else {
        Ok((left_part, Word::unit(), at_and_right))
    }
}

fn resolve_mid_elem(heap: &mut RtHeap, mid_old: Word, repl: RankReplace) -> Option<Word> {
    match repl {
        RankReplace::Keep => {
            if mid_old.is_unit() {
                None
            } else {
                let elem = heap.pam_seq_step_inner(mid_old).map(|t| t.0);
                if let Some(w) = elem {
                    heap.retain_live(w);
                }
                heap.release_live(mid_old);
                elem
            }
        }
        RankReplace::Replace(w) => {
            heap.release_live(mid_old);
            Some(w)
        }
        RankReplace::Delete => {
            heap.release_live(mid_old);
            None
        }
    }
}

fn finish_seq_join_mid(
    heap: &mut RtHeap,
    inserts_root: Word,
    mid_elem: Option<Word>,
    results: &mut Vec<Word>,
) -> Result<(), PatchError> {
    let right = results.pop().unwrap_or_else(Word::unit);
    let left = results.pop().unwrap_or_else(Word::unit);
    let left_with_ins = match heap.pam_seq_join2_owned(left, inserts_root) {
        Ok(w) => w,
        Err(err) => {
            heap.release_live(right);
            if let Some(m) = mid_elem {
                heap.release_live(m);
            }
            return Err(PatchError::Rt(err));
        }
    };
    let merged = match mid_elem {
        Some(m) => heap.pam_seq_join_owned(left_with_ins, m, right)?,
        None => heap.pam_seq_join2_owned(left_with_ins, right)?,
    };
    results.push(merged);
    Ok(())
}

fn build_pam_seq_from_owned_inserts(
    heap: &mut RtHeap,
    inserts: Vec<(Word, Word)>,
) -> Result<Word, RtError> {
    if inserts.is_empty() {
        return Ok(Word::unit());
    }
    let mut vals: Vec<Word> = Vec::with_capacity(inserts.len());
    for (k, tup) in inserts {
        heap.release_live(k);
        vals.push(tup);
    }
    let mut acc = Word::unit();
    for idx in 0..vals.len() {
        let v = std::mem::replace(&mut vals[idx], Word::unit());
        match heap.pam_seq_join_owned(acc, v, Word::unit()) {
            Ok(next) => acc = next,
            Err(err) => {
                release_words(heap, vals);
                return Err(err);
            }
        }
    }
    Ok(acc)
}

pub(crate) fn sort_and_check_unique_keys(
    heap: &RtHeap,
    pairs: &mut [(Word, Word)],
) -> Result<(), PatchError> {
    if pairs.len() <= 1 {
        return Ok(());
    }
    let mut sorted = true;
    for w in pairs.windows(2) {
        match heap
            .cmp_words_inner(w[0].0, w[1].0)
            .unwrap_or(Ordering::Equal)
        {
            Ordering::Less => {}
            Ordering::Equal => return Err(PatchError::DuplicateOriginKey),
            Ordering::Greater => {
                sorted = false;
                break;
            }
        }
    }
    if sorted {
        return Ok(());
    }
    pairs.sort_by(|a, b| heap.cmp_words_inner(a.0, b.0).unwrap_or(Ordering::Equal));
    for w in pairs.windows(2) {
        if heap.cmp_words_inner(w[0].0, w[1].0) == Ok(Ordering::Equal) {
            return Err(PatchError::DuplicateOriginKey);
        }
    }
    Ok(())
}

pub(crate) fn release_words(heap: &mut RtHeap, words: Vec<Word>) {
    for w in words {
        heap.release_live(w);
    }
}

pub(crate) fn release_kv_pairs(heap: &mut RtHeap, pairs: Vec<(Word, Word)>) {
    for (k, v) in pairs {
        heap.release_live(k);
        heap.release_live(v);
    }
}

pub(crate) fn release_rank_actions(heap: &mut RtHeap, actions: Vec<RankAction>) {
    for a in actions {
        release_kv_pairs(heap, a.inserts);
        if let RankReplace::Replace(w) = a.replacement {
            heap.release_live(w);
        }
    }
}

fn cleanup_seq_patch(
    heap: &mut RtHeap,
    tasks: Vec<SeqPatchTask>,
    results: Vec<Word>,
    actions: Vec<RankAction>,
) {
    release_words(heap, results);
    for t in tasks {
        match t {
            SeqPatchTask::Run { root, .. } => heap.release_live(root),
            SeqPatchTask::JoinMid {
                inserts_root,
                mid_elem,
            } => {
                heap.release_live(inserts_root);
                if let Some(m) = mid_elem {
                    heap.release_live(m);
                }
            }
        }
    }
    release_rank_actions(heap, actions);
}
