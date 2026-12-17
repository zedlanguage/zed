//! Iterative `O(m log(n/m + 1))` persistent bulk `patch` over [`RtHeap`]-backed
//! `ObjTag::PMap` (AVL) plus bottom-up `O(n)` balanced AVL construction,
//! sharing unmodified subtrees and guaranteeing `live_objects() == 0` on OOM.

use std::cmp::Ordering;

use crate::heap::{ObjTag, RtError, RtHeap};
use crate::owned::OwnedWord;
use crate::patch::{
    EditRank, HeapEditOp, HeapFoldSlot, HeapKeyedEdit, HeapUpdateFn, PatchAtoms, PatchError,
    fold_heap_edits, wrap_word,
};
use crate::word::Word;

struct HeapKeyGroup<'a, U> {
    key: Word,
    edits: Vec<HeapEditOp<'a, U>>,
}

enum HeapPmapTask {
    Run { base: Word, lo: usize, hi: usize },
    JoinWith { key: Word, val: Word },
    Join2,
}

/// Applies keyed, ranked bulk `edits` to an [`RtHeap`]-backed `PMap` in
/// `O(m log(n/m + 1))` time via iterative AVL split/join, sharing unmodified
/// subtrees and preserving failure atoms in-place with zero leaks under OOM.
pub fn patch_pmap_owned<U: HeapUpdateFn + Copy>(
    heap: &mut RtHeap,
    map: &OwnedWord,
    edits: &[HeapKeyedEdit<'_, U>],
    atoms: PatchAtoms,
) -> Result<OwnedWord, PatchError> {
    let raw_w = heap.check_owned(map)?;
    let (map_w, mat_owned) = if heap.is_flat_map_word(raw_w) {
        (heap.flat_map_to_pmap_inner(raw_w)?, true)
    } else {
        (raw_w, false)
    };
    let res = patch_pmap_word_inner(heap, map, map_w, edits, atoms);
    if mat_owned {
        heap.release_live(map_w);
    }
    res
}

fn patch_pmap_word_inner<U: HeapUpdateFn + Copy>(
    heap: &mut RtHeap,
    orig_map: &OwnedWord,
    map_w: Word,
    edits: &[HeapKeyedEdit<'_, U>],
    atoms: PatchAtoms,
) -> Result<OwnedWord, PatchError> {
    let (_, root) = heap.tree_wrapper_root(map_w, ObjTag::PMap)?;
    let groups = group_heap_pmap_edits(heap, edits)?;
    if groups.is_empty() {
        return Ok(heap.retain_owned(orig_map)?);
    }
    heap.retain_live(root);
    let mut tasks = vec![HeapPmapTask::Run {
        base: root,
        lo: 0,
        hi: groups.len(),
    }];
    let mut results: Vec<Word> = Vec::new();
    while let Some(task) = tasks.pop() {
        let step = match task {
            HeapPmapTask::Run { base, lo, hi } => {
                step_heap_pmap_patch(heap, base, &groups, lo, hi, atoms, &mut tasks, &mut results)
            }
            HeapPmapTask::JoinWith { key, val } => {
                let right = results.pop().unwrap_or_else(Word::unit);
                let left = results.pop().unwrap_or_else(Word::unit);
                heap.avl_join_owned(left, key, val, right)
                    .map(|w| results.push(w))
                    .map_err(PatchError::Rt)
            }
            HeapPmapTask::Join2 => {
                let right = results.pop().unwrap_or_else(Word::unit);
                let left = results.pop().unwrap_or_else(Word::unit);
                heap.avl_join2_owned(left, right)
                    .map(|w| results.push(w))
                    .map_err(PatchError::Rt)
            }
        };
        if let Err(err) = step {
            cleanup_heap_pmap_tasks(heap, tasks, results);
            return Err(err);
        }
    }
    let out_root = results.pop().unwrap_or_else(Word::unit);
    let wrapper = heap.alloc_tree_wrapper(ObjTag::PMap, out_root)?;
    Ok(wrap_word(heap, wrapper))
}

fn group_heap_pmap_edits<'a, U: Copy>(
    heap: &RtHeap,
    edits: &[HeapKeyedEdit<'a, U>],
) -> Result<Vec<HeapKeyGroup<'a, U>>, PatchError> {
    let mut keys = Vec::with_capacity(edits.len());
    for e in edits {
        let kw = heap.check_owned(e.key)?;
        heap.validate_orderable_key(kw)?;
        match e.op {
            HeapEditOp::Set(v) | HeapEditOp::Insert(v) => {
                heap.check_owned(v)?;
            }
            HeapEditOp::Delete | HeapEditOp::Update(_) => {}
        }
        keys.push(kw);
    }
    let mut order: Vec<usize> = (0..edits.len()).collect();
    order.sort_by(|&a, &b| {
        heap.cmp_words_inner(keys[a], keys[b])
            .unwrap_or(Ordering::Equal)
            .then_with(|| edits[a].rank.cmp(&edits[b].rank))
    });
    let mut groups: Vec<HeapKeyGroup<'a, U>> = Vec::new();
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
            groups.push(HeapKeyGroup {
                key: kw,
                edits: vec![e.op],
            });
            prev_rank = e.rank;
        }
    }
    Ok(groups)
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative PMap patch step threads heap, subtree, edits, bounds, atoms, and stacks"
)]
fn step_heap_pmap_patch<U: HeapUpdateFn>(
    heap: &mut RtHeap,
    base: Word,
    groups: &[HeapKeyGroup<'_, U>],
    lo: usize,
    hi: usize,
    atoms: PatchAtoms,
    tasks: &mut Vec<HeapPmapTask>,
    results: &mut Vec<Word>,
) -> Result<(), PatchError> {
    if lo == hi {
        results.push(base);
        return Ok(());
    }
    if base.is_unit() {
        let built = build_heap_pmap_from_absent(heap, &groups[lo..hi], atoms)?;
        results.push(built);
        return Ok(());
    }
    let mid = lo + (hi - lo) / 2;
    let pivot = &groups[mid];
    let split = heap.avl_split_kv(base, pivot.key);
    heap.release_live(base);
    let (base_l, opt_old_kv, base_r) = split?;
    let init_val = opt_old_kv.map(|(old_k, old_v)| {
        heap.release_live(old_k);
        old_v
    });
    let folded = match fold_heap_edits(heap, init_val, &pivot.edits, atoms) {
        Ok(slot) => slot,
        Err(err) => {
            heap.release_live(base_l);
            heap.release_live(base_r);
            return Err(err);
        }
    };
    match folded {
        HeapFoldSlot::Absent => tasks.push(HeapPmapTask::Join2),
        HeapFoldSlot::Present(val_w) => {
            heap.retain_live(pivot.key);
            tasks.push(HeapPmapTask::JoinWith {
                key: pivot.key,
                val: val_w,
            });
        }
        HeapFoldSlot::Failed(atom_id) => {
            heap.retain_live(pivot.key);
            tasks.push(HeapPmapTask::JoinWith {
                key: pivot.key,
                val: Word::atom(atom_id),
            });
        }
    }
    tasks.push(HeapPmapTask::Run {
        base: base_r,
        lo: mid + 1,
        hi,
    });
    tasks.push(HeapPmapTask::Run {
        base: base_l,
        lo,
        hi: mid,
    });
    Ok(())
}

fn build_heap_pmap_from_absent<U: HeapUpdateFn>(
    heap: &mut RtHeap,
    groups: &[HeapKeyGroup<'_, U>],
    atoms: PatchAtoms,
) -> Result<Word, PatchError> {
    let mut owned_pairs: Vec<(Word, Word)> = Vec::new();
    for grp in groups {
        match fold_heap_edits(heap, None, &grp.edits, atoms) {
            Ok(HeapFoldSlot::Absent) => {}
            Ok(HeapFoldSlot::Present(val_w)) => {
                heap.retain_live(grp.key);
                owned_pairs.push((grp.key, val_w));
            }
            Ok(HeapFoldSlot::Failed(atom_id)) => {
                heap.retain_live(grp.key);
                owned_pairs.push((grp.key, Word::atom(atom_id)));
            }
            Err(err) => {
                for (k, v) in owned_pairs {
                    heap.release_live(k);
                    heap.release_live(v);
                }
                return Err(err);
            }
        }
    }
    build_avl_from_owned_sorted(heap, owned_pairs).map_err(PatchError::Rt)
}

/// Builds a minimum-height AVL `PMapNode` tree bottom-up in `O(n)` time,
/// consuming ownership of every `(key, val)` in `pairs` (releasing all on OOM).
pub(crate) fn build_avl_from_owned_sorted(
    heap: &mut RtHeap,
    mut pairs: Vec<(Word, Word)>,
) -> Result<Word, RtError> {
    if pairs.is_empty() {
        return Ok(Word::unit());
    }
    enum BuildTask {
        Split(usize, usize),
        Combine(usize),
    }
    let mut stack = vec![BuildTask::Split(0, pairs.len())];
    let mut built: Vec<Word> = Vec::new();
    while let Some(task) = stack.pop() {
        match task {
            BuildTask::Split(lo, hi) => {
                if lo >= hi {
                    built.push(Word::unit());
                } else {
                    let mid = lo + (hi - lo) / 2;
                    stack.push(BuildTask::Combine(mid));
                    stack.push(BuildTask::Split(mid + 1, hi));
                    stack.push(BuildTask::Split(lo, mid));
                }
            }
            BuildTask::Combine(mid) => {
                let right = built.pop().unwrap_or_else(Word::unit);
                let left = built.pop().unwrap_or_else(Word::unit);
                let (k, v) = std::mem::replace(&mut pairs[mid], (Word::unit(), Word::unit()));
                match heap.alloc_pmap_node_owned(k, v, left, right) {
                    Ok(node) => built.push(node),
                    Err(err) => {
                        for w in built {
                            heap.release_live(w);
                        }
                        for (rk, rv) in pairs {
                            heap.release_live(rk);
                            heap.release_live(rv);
                        }
                        return Err(err);
                    }
                }
            }
        }
    }
    Ok(built.pop().unwrap_or_else(Word::unit))
}

fn cleanup_heap_pmap_tasks(heap: &mut RtHeap, tasks: Vec<HeapPmapTask>, results: Vec<Word>) {
    for w in results {
        heap.release_live(w);
    }
    for task in tasks {
        match task {
            HeapPmapTask::Run { base, .. } => heap.release_live(base),
            HeapPmapTask::JoinWith { key, val } => {
                heap.release_live(key);
                heap.release_live(val);
            }
            HeapPmapTask::Join2 => {}
        }
    }
}

#[cfg(test)]
mod cov_tests {
    use super::*;
    use crate::heap::RtHeap;
    use crate::patch::{EditRank, HeapEditOp, HeapKeyedEdit, PatchAtoms, PatchError};

    fn noop_up(_h: &mut RtHeap, o: &OwnedWord) -> Result<OwnedWord, RtError> {
        Ok(OwnedWord::int(o.as_int().unwrap_or(0) + 1))
    }

    fn err_up(_h: &mut RtHeap, _o: &OwnedWord) -> Result<OwnedWord, RtError> {
        Err(RtError::InvalidRange { reason: "boom" })
    }

    #[test]
    fn patch_pmap_flatmap_empty_dup_rank_atoms_and_oom_paths() {
        let mut heap = RtHeap::new();
        let atoms = PatchAtoms::canonical();
        let k1 = OwnedWord::int(1);
        let k2 = OwnedWord::int(2);
        let k3 = OwnedWord::int(3);
        let v10 = OwnedWord::int(10);
        let v20 = OwnedWord::int(20);
        let flat = heap
            .alloc_flat_map_owned(&[(&k1, &v10), (&k2, &v20)])
            .expect("flat_map");

        // Empty edits -> retain_owned
        let same = patch_pmap_owned::<fn(&mut RtHeap, &OwnedWord) -> Result<OwnedWord, RtError>>(
            &mut heap,
            &flat,
            &[],
            atoms,
        )
        .expect("empty");
        heap.release(same).expect("rel same");

        // DuplicateEditRank
        let dup_edits = [
            HeapKeyedEdit {
                key: &k1,
                rank: EditRank(1),
                op: HeapEditOp::Set(&v20),
            },
            HeapKeyedEdit {
                key: &k1,
                rank: EditRank(1),
                op: HeapEditOp::Delete,
            },
        ];
        assert_eq!(
            patch_pmap_owned::<fn(&mut RtHeap, &OwnedWord) -> Result<OwnedWord, RtError>>(
                &mut heap, &flat, &dup_edits, atoms,
            )
            .unwrap_err(),
            PatchError::DuplicateEditRank
        );

        // Patching FlatMap + failure atom on existing key + Delete + absent Failed + absent Absent
        let edits = [
            HeapKeyedEdit {
                key: &k1,
                rank: EditRank(0),
                op: HeapEditOp::Insert(&v20),
            },
            HeapKeyedEdit {
                key: &k2,
                rank: EditRank(0),
                op: HeapEditOp::Delete,
            },
            HeapKeyedEdit {
                key: &k3,
                rank: EditRank(0),
                op: HeapEditOp::Delete,
            },
        ];
        let patched =
            patch_pmap_owned::<fn(&mut RtHeap, &OwnedWord) -> Result<OwnedWord, RtError>>(
                &mut heap, &flat, &edits, atoms,
            )
            .expect("patched");
        heap.release(patched).expect("rel patched");

        // Updater error on existing key triggers base_l/base_r cleanup
        let bad_up = [HeapKeyedEdit {
            key: &k1,
            rank: EditRank(0),
            op: HeapEditOp::Update(
                err_up as fn(&mut RtHeap, &OwnedWord) -> Result<OwnedWord, RtError>,
            ),
        }];
        assert!(patch_pmap_owned(&mut heap, &flat, &bad_up, atoms).is_err());

        // Empty base -> build_heap_pmap_from_absent with Absent + Present + Failed + error
        let empty_pm = heap.alloc_pmap_owned(&[]).expect("empty pm");
        let absent_edits = [
            HeapKeyedEdit {
                key: &k1,
                rank: EditRank(0),
                op: HeapEditOp::Set(&v10),
            },
            HeapKeyedEdit {
                key: &k1,
                rank: EditRank(1),
                op: HeapEditOp::Delete,
            },
            HeapKeyedEdit {
                key: &k2,
                rank: EditRank(0),
                op: HeapEditOp::Delete,
            },
            HeapKeyedEdit {
                key: &k3,
                rank: EditRank(0),
                op: HeapEditOp::Set(&v20),
            },
        ];
        let built = patch_pmap_owned::<fn(&mut RtHeap, &OwnedWord) -> Result<OwnedWord, RtError>>(
            &mut heap,
            &empty_pm,
            &absent_edits,
            atoms,
        )
        .expect("from absent");
        heap.release(built).expect("rel built");

        // Tight-budget OOM sweep on existing map and empty map
        let base_bytes = heap.stats().live_bytes;
        for cap in (0..=512).step_by(32) {
            let mut h2 = RtHeap::with_memory_limit(base_bytes + cap);
            if let Ok(f2) = h2.alloc_flat_map_owned(&[(&k1, &v10), (&k2, &v20)]) {
                if let Ok(m) = patch_pmap_owned(
                    &mut h2,
                    &f2,
                    &[
                        HeapKeyedEdit {
                            key: &k1,
                            rank: EditRank(0),
                            op: HeapEditOp::Update(
                                noop_up
                                    as fn(&mut RtHeap, &OwnedWord) -> Result<OwnedWord, RtError>,
                            ),
                        },
                        HeapKeyedEdit {
                            key: &k2,
                            rank: EditRank(0),
                            op: HeapEditOp::Delete,
                        },
                        HeapKeyedEdit {
                            key: &k3,
                            rank: EditRank(0),
                            op: HeapEditOp::Set(&v20),
                        },
                    ],
                    atoms,
                ) {
                    h2.release(m).expect("rel oom");
                }
                h2.release(f2).expect("rel f2");
            }
            assert_eq!(h2.live_objects(), 0);
            let mut h3 = RtHeap::with_memory_limit(cap);
            if let Ok(e3) = h3.alloc_pmap_owned(&[]) {
                if let Ok(m) = patch_pmap_owned::<
                    fn(&mut RtHeap, &OwnedWord) -> Result<OwnedWord, RtError>,
                >(&mut h3, &e3, &absent_edits, atoms)
                {
                    h3.release(m).expect("rel oom2");
                }
                h3.release(e3).expect("rel e3");
            }
            assert_eq!(h3.live_objects(), 0);
        }
        heap.release(empty_pm).expect("rel empty_pm");
        heap.release(flat).expect("rel flat");
        assert_eq!(heap.live_objects(), 0);
    }
}
