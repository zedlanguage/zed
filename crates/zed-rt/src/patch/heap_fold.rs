//! Heap-backed per-key ranked edit folding (`fold_heap_edits`) cleanly
//! separating ordinary bare user data atoms (`#ok`, `#red`, etc.) from sticky
//! loose failure atoms and preserving cross-heap callback outputs for caller recovery.

use crate::heap::{RtError, RtHeap};
use crate::owned::OwnedWord;
use crate::patch::{HeapEditOp, PatchAtoms, PatchError, wrap_word};
use crate::word::Word;

/// Tagged outcome returned by [`HeapUpdateFn::apply_heap_update_outcome`],
/// cleanly distinguishing ordinary bare user data atoms (`#ok`, `#red`, etc.)
/// from sticky loose failure atoms emitted by an updater.
#[derive(Debug)]
pub enum HeapUpdateOutcome {
    /// Normal updated value (may be any [`OwnedWord`], including bare user data atoms).
    Value(OwnedWord),
    /// Sticky loose failure atom that persists across subsequent edits until `#set`.
    FailureAtom(u32),
}

/// Heap-aware `#update` callback operating on a live [`OwnedWord`] and returning a fresh [`OwnedWord`].
pub trait HeapUpdateFn {
    /// Evaluates the update on `old`.
    fn apply_heap_update(&self, heap: &mut RtHeap, old: &OwnedWord) -> Result<OwnedWord, RtError>;

    /// Evaluates the update on `old`, classifying structural patch failure atoms
    /// (`atoms.is_failure_atom`) as [`HeapUpdateOutcome::FailureAtom`] while treating
    /// ordinary bare user data atoms (`#ok`, `#red`, etc.) as [`HeapUpdateOutcome::Value`].
    ///
    /// Custom updaters that emit domain-specific sticky failure atoms (e.g., `#insufficient`)
    /// may override this method to return [`HeapUpdateOutcome::FailureAtom`] explicitly.
    #[inline]
    fn apply_heap_update_outcome(
        &self,
        heap: &mut RtHeap,
        old: &OwnedWord,
        atoms: PatchAtoms,
    ) -> Result<HeapUpdateOutcome, RtError> {
        let next = self.apply_heap_update(heap, old)?;
        if let Some(id) = next.as_atom()
            && atoms.is_failure_atom(id)
        {
            return Ok(HeapUpdateOutcome::FailureAtom(id));
        }
        Ok(HeapUpdateOutcome::Value(next))
    }

    /// Invoked when an update returns an [`OwnedWord`] belonging to a different [`RtHeap`].
    ///
    /// The default implementation returns `Some(rejected)` so `fold_heap_edits` surfaces
    /// [`PatchError::ForeignOutput`] to the caller (enabling leak-free recovery even for plain
    /// closure updaters). Custom updaters that immediately release `rejected` on its true
    /// owning heap may override this to return `None`.
    #[inline]
    fn on_rejected_output(&self, rejected: OwnedWord) -> Option<OwnedWord> {
        Some(rejected)
    }
}

impl<F> HeapUpdateFn for F
where
    F: Fn(&mut RtHeap, &OwnedWord) -> Result<OwnedWord, RtError>,
{
    #[inline]
    fn apply_heap_update(&self, heap: &mut RtHeap, old: &OwnedWord) -> Result<OwnedWord, RtError> {
        self(heap, old)
    }
}

pub(crate) enum HeapFoldSlot {
    Absent,
    Present(Word),
    Failed(u32),
}

impl HeapFoldSlot {
    pub(crate) fn release(self, heap: &mut RtHeap) {
        if let Self::Present(w) = self {
            heap.release_live(w);
        }
    }
}

pub(crate) fn fold_heap_edits<U: HeapUpdateFn>(
    heap: &mut RtHeap,
    initial: Option<Word>,
    edits: &[HeapEditOp<'_, U>],
    atoms: PatchAtoms,
) -> Result<HeapFoldSlot, PatchError> {
    let mut state = match initial {
        Some(w) => match w.as_atom() {
            Some(id) if atoms.is_failure_atom(id) => HeapFoldSlot::Failed(id),
            _ => HeapFoldSlot::Present(w),
        },
        None => HeapFoldSlot::Absent,
    };
    for op in edits {
        match op {
            HeapEditOp::Set(val_owned) => {
                let vw = val_owned.as_raw_word();
                state.release(heap);
                heap.retain_live(vw);
                state = HeapFoldSlot::Present(vw);
            }
            HeapEditOp::Insert(val_owned) => match state {
                HeapFoldSlot::Absent => {
                    let vw = val_owned.as_raw_word();
                    heap.retain_live(vw);
                    state = HeapFoldSlot::Present(vw);
                }
                HeapFoldSlot::Present(prev) => {
                    heap.release_live(prev);
                    state = HeapFoldSlot::Failed(atoms.exists);
                }
                HeapFoldSlot::Failed(id) => state = HeapFoldSlot::Failed(id),
            },
            HeapEditOp::Delete => match state {
                HeapFoldSlot::Present(prev) => {
                    heap.release_live(prev);
                    state = HeapFoldSlot::Absent;
                }
                HeapFoldSlot::Absent => state = HeapFoldSlot::Failed(atoms.missing),
                HeapFoldSlot::Failed(id) => state = HeapFoldSlot::Failed(id),
            },
            HeapEditOp::Update(u) => match state {
                HeapFoldSlot::Present(prev) => {
                    let prev_owned = wrap_word(heap, prev);
                    let res = u.apply_heap_update_outcome(heap, &prev_owned, atoms);
                    let prev_raw = prev_owned.into_raw_word();
                    heap.release_live(prev_raw);
                    match res? {
                        HeapUpdateOutcome::Value(next_owned) => {
                            let next_w = match heap.check_owned(&next_owned) {
                                Ok(w) => w,
                                Err(error) => {
                                    return Err(match u.on_rejected_output(next_owned) {
                                        Some(rejected) => {
                                            PatchError::ForeignOutput { error, rejected }
                                        }
                                        None => PatchError::Rt(error),
                                    });
                                }
                            };
                            let _ = next_owned.into_raw_word();
                            state = HeapFoldSlot::Present(next_w);
                        }
                        HeapUpdateOutcome::FailureAtom(id) => {
                            state = HeapFoldSlot::Failed(id);
                        }
                    }
                }
                HeapFoldSlot::Absent => state = HeapFoldSlot::Failed(atoms.missing),
                HeapFoldSlot::Failed(id) => state = HeapFoldSlot::Failed(id),
            },
        }
    }
    Ok(state)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bump_one(_heap: &mut RtHeap, old: &OwnedWord) -> Result<OwnedWord, RtError> {
        Ok(OwnedWord::int(old.as_int().unwrap_or(0) + 1))
    }

    #[test]
    fn fold_heap_edits_fn_pointer_and_debug_paths() {
        let mut heap = RtHeap::new();
        let atoms = PatchAtoms::canonical();
        let fptr: fn(&mut RtHeap, &OwnedWord) -> Result<OwnedWord, RtError> = bump_one;
        let v1 = OwnedWord::int(10);
        let edits = [HeapEditOp::Set(&v1), HeapEditOp::Update(fptr)];
        let slot = fold_heap_edits(&mut heap, None, &edits, atoms).unwrap();
        slot.release(&mut heap);
        let out_v = HeapUpdateOutcome::Value(OwnedWord::int(1));
        let out_f = HeapUpdateOutcome::FailureAtom(atoms.missing);
        assert!(!format!("{out_v:?} {out_f:?}").is_empty());
        assert_eq!(heap.live_objects(), 0);
    }

    #[test]
    fn patch_error_clone_eq_and_fold_slot_exhaustive() {
        use crate::pam::PamError;
        use crate::patch::{
            EditOp, FoldSlot, PatchValue, SplicePosSummary, compute_splice_shifts,
            fold_ranked_edits,
        };

        let mut h_other = RtHeap::new();
        let foreign_w = h_other.alloc_rope_str_owned("foreign").expect("str");
        let rt_err = RtError::InvalidRange { reason: "test" };
        let errs = [
            PatchError::RankLevelInsertDelete,
            PatchError::SeqPatchInsertRejected,
            PatchError::DuplicateEditRank,
            PatchError::DuplicateOriginKey,
            PatchError::MissingInsertOriginKey,
            PatchError::Pam(PamError::OutOfMemory { bytes: 8 }),
            PatchError::Rt(rt_err.clone()),
        ];
        for e in &errs {
            assert_eq!(e.clone(), *e);
            assert!(e.clone().into_foreign_output().is_err());
        }
        assert_ne!(errs[0], errs[1]);
        let fe1 = PatchError::ForeignOutput {
            error: rt_err.clone(),
            rejected: foreign_w,
        };
        let fe_clone = fe1.clone();
        assert_eq!(fe_clone, PatchError::Rt(rt_err.clone()));
        let foreign_w2 = h_other.alloc_rope_str_owned("foreign2").expect("str2");
        let fe2 = PatchError::ForeignOutput {
            error: rt_err,
            rejected: foreign_w2,
        };
        assert_ne!(fe1, fe2);
        let (_, rej1) = fe1.into_foreign_output().expect("foreign1");
        let (_, rej2) = fe2.into_foreign_output().expect("foreign2");
        h_other.release(rej1).expect("rel1");
        h_other.release(rej2).expect("rel2");
        assert_eq!(h_other.live_objects(), 0);

        let atoms = PatchAtoms::canonical();
        assert_eq!(
            FoldSlot::<i64>::from_existing(Some(PatchValue::Atom(atoms.missing))),
            FoldSlot::Failed(atoms.missing)
        );
        assert_eq!(FoldSlot::<i64>::from_existing(None), FoldSlot::Absent);
        assert_eq!(
            FoldSlot::<i64>::Failed(atoms.exists).into_patch_value(),
            Some(PatchValue::Atom(atoms.exists))
        );
        let fail_up = |_v: &i64| PatchValue::Atom(atoms.missing);
        let ops = [
            EditOp::Insert(10),
            EditOp::Insert(20),
            EditOp::Delete,
            EditOp::Set(30),
            EditOp::Delete,
            EditOp::Delete,
            EditOp::Set(40),
            EditOp::Update(fail_up),
        ];
        let refs: Vec<&_> = ops.iter().collect();
        let res = fold_ranked_edits(FoldSlot::Absent, &refs, atoms);
        assert_eq!(res, FoldSlot::Failed(atoms.missing));
        let (nlen, _) = compute_splice_shifts(
            1,
            &[SplicePosSummary {
                old_pos: 0,
                insert_count: 2,
                deleted: true,
            }],
        );
        assert_eq!(nlen, 2);
    }

    #[test]
    fn fold_heap_edits_failure_atoms_and_foreign_output() {
        let mut heap = RtHeap::new();
        let mut other = RtHeap::new();
        let atoms = PatchAtoms::canonical();

        let emit_fail = |_h: &mut RtHeap, _o: &OwnedWord| Ok(OwnedWord::atom(atoms.missing));
        let v1 = OwnedWord::int(5);
        let edits = [
            HeapEditOp::Insert(&v1),
            HeapEditOp::Insert(&v1),
            HeapEditOp::Delete,
            HeapEditOp::Update(emit_fail),
            HeapEditOp::Set(&v1),
            HeapEditOp::Update(emit_fail),
            HeapEditOp::Insert(&v1),
            HeapEditOp::Delete,
            HeapEditOp::Update(emit_fail),
        ];
        let s1 = fold_heap_edits(&mut heap, Some(Word::atom(atoms.exists)), &edits, atoms)
            .expect("fold");
        assert!(matches!(s1, HeapFoldSlot::Failed(id) if id == atoms.missing));
        let s2 = fold_heap_edits(
            &mut heap,
            None,
            &[HeapEditOp::<fn(&mut RtHeap, &OwnedWord) -> Result<OwnedWord, RtError>>::Delete],
            atoms,
        )
        .expect("del absent");
        assert!(matches!(s2, HeapFoldSlot::Failed(id) if id == atoms.missing));
        let s3 = fold_heap_edits(&mut heap, None, &[HeapEditOp::Update(emit_fail)], atoms)
            .expect("upd absent");
        assert!(matches!(s3, HeapFoldSlot::Failed(id) if id == atoms.missing));

        let fw = other
            .alloc_rope_str_owned("cross_heap_allocated_long_string_value_1")
            .expect("str");
        let fw_raw = fw.as_raw_word();
        let fw_hid = other.heap_id();
        let ret_foreign =
            move |_h: &mut RtHeap, _o: &OwnedWord| Ok(OwnedWord::heap_word(fw_hid, fw_raw));
        let err = fold_heap_edits(
            &mut heap,
            Some(Word::int(1)),
            &[HeapEditOp::Update(ret_foreign)],
            atoms,
        )
        .err()
        .expect("foreign err");
        let (_, rejected) = err.into_foreign_output().expect("foreign");
        other.release(rejected).expect("rel");

        struct CustomForeign(u64, Word);
        impl HeapUpdateFn for CustomForeign {
            fn apply_heap_update(
                &self,
                _heap: &mut RtHeap,
                _old: &OwnedWord,
            ) -> Result<OwnedWord, RtError> {
                Ok(OwnedWord::heap_word(self.0, self.1))
            }
            fn on_rejected_output(&self, rejected: OwnedWord) -> Option<OwnedWord> {
                let _ = rejected.into_raw_word();
                None
            }
        }
        let fw2 = other
            .alloc_rope_str_owned("cross_heap_allocated_long_string_value_2")
            .expect("str2");
        let cf = CustomForeign(other.heap_id(), fw2.as_raw_word());
        let err2 = fold_heap_edits(
            &mut heap,
            Some(Word::int(1)),
            &[HeapEditOp::Update(cf)],
            atoms,
        )
        .err()
        .expect("rt err");
        assert!(matches!(err2, PatchError::Rt(_)));
        other.release(fw2).expect("rel2");
        assert_eq!(heap.live_objects(), 0);
        assert_eq!(other.live_objects(), 0);
    }
}
