//! Iterative `WB(3, 2)` rank-split/join application and `O((k + d) log n)`
//! incremental origin-index maintenance for [`crate::patch_seq::HeapOriginSeq`].

use std::cmp::Ordering;

use crate::heap::{RtError, RtHeap};
use crate::patch::PatchError;
use crate::word::Word;

/// Owned `(origin_key, order_key, entry_3tuple)` inserted during `Seq` `splice`/`patch`.
pub(crate) type InsertTriple = (Word, Word, Word);

pub(crate) struct RankAction {
    pub(crate) rank: u64,
    pub(crate) inserts: Vec<InsertTriple>,
    pub(crate) replacement: RankReplace,
}

pub(crate) enum RankReplace {
    Keep,
    Replace(Word),
    Delete(Word),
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

/// Incrementally updates the persistent `origin_key -> order_key` `PMap` in
/// `O((k + d) log n)` time, touching only deleted and newly inserted origin
/// keys with zero full-map scan or rebuild.
pub(crate) fn update_origin_index_incremental(
    heap: &mut RtHeap,
    old_index_w: Word,
    actions: &[RankAction],
) -> Result<Word, PatchError> {
    let mut inserted_pairs: Vec<(Word, Word)> = Vec::new();
    let mut deleted_keys: Vec<Word> = Vec::new();
    for act in actions {
        for &(ik, ok, _) in &act.inserts {
            inserted_pairs.push((ik, ok));
        }
        if let RankReplace::Delete(dk) = act.replacement {
            deleted_keys.push(dk);
        }
    }
    sort_and_check_unique_keys(heap, &mut inserted_pairs)?;

    let mut cur = old_index_w;
    heap.retain_live(cur);
    for dk in deleted_keys {
        match heap.pmap_remove_inner(cur, dk) {
            Ok((next, removed_opt)) => {
                if let Some(rem) = removed_opt {
                    heap.release_live(rem);
                }
                cur = next;
            }
            Err(err) => {
                heap.release_live(cur);
                return Err(PatchError::Rt(err));
            }
        }
    }
    for &(ik, _) in &inserted_pairs {
        match heap.pmap_contains_inner(cur, ik) {
            Ok(true) => {
                heap.release_live(cur);
                return Err(PatchError::DuplicateOriginKey);
            }
            Ok(false) => {}
            Err(err) => {
                heap.release_live(cur);
                return Err(PatchError::Rt(err));
            }
        }
    }
    for (ik, ok) in inserted_pairs {
        match heap.pmap_insert_inner(cur, ik, ok) {
            Ok(next) => cur = next,
            Err(err) => {
                heap.release_live(cur);
                return Err(PatchError::Rt(err));
            }
        }
    }
    Ok(cur)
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
    reason = "iterative WB(3,2) PamSeq patch step threads heap, subtree, offset, range, actions, stacks"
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
        RankReplace::Delete(dk) => {
            heap.release_live(dk);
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
    inserts: Vec<InsertTriple>,
) -> Result<Word, RtError> {
    if inserts.is_empty() {
        return Ok(Word::unit());
    }
    let mut vals: Vec<Word> = Vec::with_capacity(inserts.len());
    for (k, ok, tup) in inserts {
        heap.release_live(k);
        heap.release_live(ok);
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

pub(crate) fn release_insert_triples(heap: &mut RtHeap, triples: Vec<InsertTriple>) {
    for (k, ok, tup) in triples {
        heap.release_live(k);
        heap.release_live(ok);
        heap.release_live(tup);
    }
}

pub(crate) fn release_rank_actions(heap: &mut RtHeap, actions: Vec<RankAction>) {
    for a in actions {
        release_insert_triples(heap, a.inserts);
        match a.replacement {
            RankReplace::Keep => {}
            RankReplace::Replace(w) | RankReplace::Delete(w) => {
                heap.release_live(w);
            }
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

#[cfg(test)]
#[path = "patch_seq/cov_tests.rs"]
mod cov_tests;
#[cfg(test)]
#[path = "patch_seq/cov_tests_ext.rs"]
mod cov_tests_ext;
