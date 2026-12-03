//! Persistent batch mutation (`patch`) and positional/origin atomic edits
//! (`splice`) over Zed's shared edit algebra (`design/03-04 §4.5`).
//!
//! # Architecture
//! - Shared edit algebra: [`EditOp`], [`EditRank`], [`PatchValue`], [`PatchAtoms`],
//!   [`fold_ranked_edits`], and the derived triple-key shift table [`compute_splice_shifts`].
//! - Persistent maps ([`patch_pam_tree`], [`patch_pmap_owned`]): `O(m log(n/m + 1))`
//!   iterative split/join bulk `patch` for both generic [`crate::PamTree`] and
//!   [`RtHeap`]-backed `PMap`s with full unmodified-subtree sharing and OOM-safe rollback.
//! - Rank arrays ([`patch_pvec_owned`], [`splice_pvec_owned`]): `PVec` `patch` (rejecting
//!   `#insert`/`#delete`) and atomic-wave `splice` with pre-validation, independent gap vs
//!   entry folds, and exact triple-key shift order.
//! - Origin-keyed sequences ([`HeapOriginSeq`]): `ObjTag::PamSeq` `WB(3, 2)` sequence +
//!   `O(log n)` `PMap` origin index supporting `patch` (rejecting `#insert`) and `splice`
//!   over `(origin_key | #end)` with OOM-safe rollback.
//! - Function overlays ([`FunctionPatchOverlay`]): values, tombstones, and lazy deferred
//!   ranked folds over possibly-divergent base functions.

use thiserror::Error;

use crate::heap::{RtError, RtHeap};
use crate::owned::OwnedWord;
use crate::pam_types::PamError;
use crate::word::{Word, builtin_atom};

pub use crate::patch_fn::{DeferredEdit, FunctionOverrideSlot, FunctionPatchOverlay};
pub use crate::patch_map::{patch_pam_tree, patch_pam_tree_budgeted, patch_pam_tree_by_budgeted};
pub use crate::patch_pmap::patch_pmap_owned;
pub use crate::patch_seq::{HeapOriginSeq, HeapSeqSpliceEdit, HeapSpliceKey};
pub use crate::patch_vec::{patch_pvec_owned, splice_pvec_owned};

/// Canonical atom ID for `#exists` (`#insert` targeting an already-present key).
pub const PATCH_ATOM_EXISTS: u32 = 0x1001;

/// Canonical atom ID for `#missing` (`#delete`/`#update` on an absent key, or unknown `Seq` origin).
pub const PATCH_ATOM_MISSING: u32 = 0x1002;

/// Canonical atom ID for `#outOfBounds` (reusing [`builtin_atom::OUT_OF_BOUNDS`]).
pub const PATCH_ATOM_OUT_OF_BOUNDS: u32 = builtin_atom::OUT_OF_BOUNDS;

/// Atom identifiers emitted as loose failure data by `patch` and `splice`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PatchAtoms {
    /// Loose failure atom for duplicate `#insert` (`#exists`).
    pub exists: u32,
    /// Loose failure atom for absent `#delete`/`#update` or missing `Seq` origin (`#missing`).
    pub missing: u32,
    /// Loose failure atom for out-of-range rank indices or `#end` entry edits (`#outOfBounds`).
    pub out_of_bounds: u32,
}

impl Default for PatchAtoms {
    #[inline]
    fn default() -> Self {
        Self::canonical()
    }
}

impl PatchAtoms {
    /// Returns the default canonical atom identifiers.
    #[inline]
    #[must_use]
    pub const fn canonical() -> Self {
        Self {
            exists: PATCH_ATOM_EXISTS,
            missing: PATCH_ATOM_MISSING,
            out_of_bounds: PATCH_ATOM_OUT_OF_BOUNDS,
        }
    }
}

/// Rank ordering multiple edits targeting the same key within one atomic wave.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EditRank(pub i64);

/// Entry stored in a generic patched collection so failure atoms stay data.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PatchValue<V> {
    /// Normal present value.
    Ok(V),
    /// Loose failure atom stored in-place (`#exists`, `#missing`, `#outOfBounds`, or updater atom).
    Atom(u32),
}

impl<V> PatchValue<V> {
    /// Returns `Some(&V)` if this entry is a normal value.
    #[inline]
    #[must_use]
    pub const fn as_ok(&self) -> Option<&V> {
        match self {
            Self::Ok(v) => Some(v),
            Self::Atom(_) => None,
        }
    }

    /// Returns `Some(atom_id)` if this entry carries a loose failure atom.
    #[inline]
    #[must_use]
    pub const fn as_atom(&self) -> Option<u32> {
        match self {
            Self::Ok(_) => None,
            Self::Atom(id) => Some(*id),
        }
    }
}

/// Shared edit algebra (`Edit(V) = #set(V) | #insert(V) | #delete | #update(V -> V)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EditOp<V, U = fn(&V) -> PatchValue<V>> {
    /// `#set(v)` — unconditionally lands `v`, repairing any prior failure in the key's sequence.
    Set(V),
    /// `#insert(v)` — requires absence (or inserts into gap in `splice`), else `#exists`.
    Insert(V),
    /// `#delete` — requires presence, else `#missing`.
    Delete,
    /// `#update(u)` — requires presence and applies `u`, else `#missing`.
    Update(U),
}

/// Pure updater strategy for generic `patch` / `splice` `#update` operations.
pub trait UpdateFn<V> {
    /// Applies the update to `old`, returning either a replacement value or a loose failure atom.
    fn apply_update(&self, old: &V) -> PatchValue<V>;
}

impl<V, F: Fn(&V) -> PatchValue<V>> UpdateFn<V> for F {
    #[inline]
    fn apply_update(&self, old: &V) -> PatchValue<V> {
        self(old)
    }
}

/// Borrowed heap edit instruction for [`RtHeap`]-backed `PMap`, `PVec`, and `PamSeq`.
#[derive(Clone, Copy, Debug)]
pub enum HeapEditOp<'a, U> {
    /// `#set(v)` — unconditionally lands `v`, repairing any prior failure.
    Set(&'a OwnedWord),
    /// `#insert(v)` — requires absence (or gap insert in `splice`), else `#exists`.
    Insert(&'a OwnedWord),
    /// `#delete` — requires presence, else `#missing`.
    Delete,
    /// `#update(u)` — requires presence and applies `u`, else `#missing`.
    Update(U),
}

/// Heap-aware `#update` callback operating on a live [`OwnedWord`] and returning a fresh [`OwnedWord`].
pub trait HeapUpdateFn {
    /// Evaluates the update on `old`. Returning a bare atom `OwnedWord::atom(id)` keeps
    /// that loose failure atom in-place inside the updated collection.
    fn apply_heap_update(&self, heap: &mut RtHeap, old: &OwnedWord) -> Result<OwnedWord, RtError>;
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

/// Single ranked edit targeting an implicit key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RankedEdit<V, U = fn(&V) -> PatchValue<V>> {
    /// Order within the key's edit sequence.
    pub rank: EditRank,
    /// Edit instruction.
    pub op: EditOp<V, U>,
}

/// Single keyed & ranked edit entry for generic `patch` operations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeyedEdit<K, V, U = fn(&V) -> PatchValue<V>> {
    /// Target key.
    pub key: K,
    /// Rank within `key`'s edit sequence (`EditRank(0)` for singleton `K ->? Edit(V)`).
    pub rank: EditRank,
    /// Edit instruction.
    pub op: EditOp<V, U>,
}

/// Single keyed & ranked edit entry for [`RtHeap`]-backed `PMap` `patch`.
#[derive(Clone, Copy, Debug)]
pub struct HeapKeyedEdit<'a, U> {
    /// Target key owned on the same [`RtHeap`].
    pub key: &'a OwnedWord,
    /// Rank within `key`'s edit sequence.
    pub rank: EditRank,
    /// Edit instruction.
    pub op: HeapEditOp<'a, U>,
}

/// Single indexed & ranked edit entry for [`RtHeap`]-backed `PVec` `patch` / `splice`.
#[derive(Clone, Copy, Debug)]
pub struct HeapIndexEdit<'a, U> {
    /// Target rank index in the old vector (`0..<n` for entry edits, `0..=n` for `splice` inserts).
    pub index: i64,
    /// Rank within `index`'s edit sequence.
    pub rank: EditRank,
    /// Edit instruction.
    pub op: HeapEditOp<'a, U>,
}

/// Errors returned by checked `patch` and `splice` operations.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum PatchError {
    /// Calling `patch` with `#insert` or `#delete` on a rank level (`PVec`) is forbidden.
    #[error("rank-level patch rejects #insert and #delete; use splice instead")]
    RankLevelInsertDelete,
    /// Calling `patch` with `#insert` on a `Seq` is forbidden.
    #[error("Seq patch rejects #insert; use splice instead")]
    SeqPatchInsertRejected,
    /// Delta contained two edits with identical `(key, EditRank)`.
    #[error("delta contains duplicate (key, EditRank) entry")]
    DuplicateEditRank,
    /// `Seq` construction or `splice` insert collided on an origin key.
    #[error("Seq origin key collision detected")]
    DuplicateOriginKey,
    /// `Seq` `splice` `#insert` omitted the required delta origin key.
    #[error("Seq splice #insert requires a delta origin key")]
    MissingInsertOriginKey,
    /// Underlying PAM tree allocation, balance, or comparator failure.
    #[error("PAM patch error: {0}")]
    Pam(#[from] PamError),
    /// Underlying `RtHeap` allocation, tag, ownership, or comparator failure.
    #[error("runtime heap patch error: {0}")]
    Rt(#[from] RtError),
}

/// Result of a rank-level (`PVec`) `patch`: either the updated vector or `#outOfBounds`.
#[derive(Debug, PartialEq, Eq)]
pub enum RankPatchOutcome<T> {
    /// All indices were in `0..<n` and the edits applied cleanly.
    Applied(T),
    /// At least one index lay outside `0..<n`; carries `#outOfBounds` atom ID.
    OutOfBounds(u32),
}

/// Result of an atomic-wave `splice` on `PVec` or `Seq`.
#[derive(Debug, PartialEq, Eq)]
pub enum SpliceOutcome<T> {
    /// Pre-validation succeeded and the atomic wave produced the updated collection.
    Applied(T),
    /// Pre-validation rejected an out-of-range index or `#end` entry edit before any edit ran.
    OutOfBounds(u32),
    /// Pre-validation rejected an unknown `Seq` origin key before any edit ran.
    MissingOrigin(u32),
}

/// Internal per-key fold state across an `EditRank`-ordered sequence.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FoldSlot<V> {
    /// Key is currently absent.
    Absent,
    /// Key is present with value `V`.
    Present(V),
    /// An edit failed with a loose atom; sticky until repaired by `#set`.
    Failed(u32),
}

impl<V> FoldSlot<V> {
    /// Initializes fold state from an existing optional entry (`Option<&PatchValue<V>>`).
    #[must_use]
    pub fn from_existing(existing: Option<PatchValue<V>>) -> Self {
        match existing {
            Some(PatchValue::Ok(v)) => Self::Present(v),
            Some(PatchValue::Atom(id)) => Self::Failed(id),
            None => Self::Absent,
        }
    }

    /// Converts the final fold state into the stored map/slot entry (`None` = omit/delete).
    #[must_use]
    pub fn into_patch_value(self) -> Option<PatchValue<V>> {
        match self {
            Self::Absent => None,
            Self::Present(v) => Some(PatchValue::Ok(v)),
            Self::Failed(id) => Some(PatchValue::Atom(id)),
        }
    }
}

/// Executes the normative per-key left fold over `EditRank`-ordered `edits`.
///
/// - `#set(v)` unconditionally lands `v`, repairing any prior failure atom.
/// - `#insert(v)` requires `Absent`, else produces `Failed(atoms.exists)`.
/// - `#delete` requires `Present`, else produces `Failed(atoms.missing)`.
/// - `#update(u)` requires `Present` and applies `u`, else produces `Failed(atoms.missing)`.
pub fn fold_ranked_edits<V: Clone, U: UpdateFn<V>>(
    initial: FoldSlot<V>,
    edits: &[&EditOp<V, U>],
    atoms: PatchAtoms,
) -> FoldSlot<V> {
    let mut state = initial;
    for edit in edits {
        state = match (state, edit) {
            (_, EditOp::Set(v)) => FoldSlot::Present(v.clone()),
            (FoldSlot::Absent, EditOp::Insert(v)) => FoldSlot::Present(v.clone()),
            (FoldSlot::Present(_), EditOp::Insert(_)) => FoldSlot::Failed(atoms.exists),
            (FoldSlot::Failed(a), EditOp::Insert(_) | EditOp::Delete | EditOp::Update(_)) => {
                FoldSlot::Failed(a)
            }
            (FoldSlot::Present(_), EditOp::Delete) => FoldSlot::Absent,
            (FoldSlot::Absent, EditOp::Delete | EditOp::Update(_)) => {
                FoldSlot::Failed(atoms.missing)
            }
            (FoldSlot::Present(old), EditOp::Update(u)) => match u.apply_update(&old) {
                PatchValue::Ok(next) => FoldSlot::Present(next),
                PatchValue::Atom(id) => FoldSlot::Failed(id),
            },
        };
    }
    state
}

/// One entry in the derived triple-key splice shift table (`design/03-04 §4.5`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SpliceShiftEntry {
    /// Position in the old sequence (`0..=old_len`).
    pub old_pos: u64,
    /// Triple-key discriminator: `0` for gap inserts before `old_pos`, `1` for old entry `old_pos`.
    pub kind: u8,
    /// Ordinal among inserts at `old_pos` (`0` for kept old entries).
    pub insert_ordinal: u64,
    /// Exact derived destination index in the resulting sequence (`0..new_len`).
    pub new_pos: u64,
}

/// Summary of edits at one old position for [`compute_splice_shifts`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SplicePosSummary {
    /// Old index (`0..=old_len`).
    pub old_pos: u64,
    /// Number of `#insert` edits landing in the gap before `old_pos`.
    pub insert_count: u64,
    /// `true` iff old entry `old_pos` folded to `Absent` (`#delete`).
    pub deleted: bool,
}

/// Computes the derived triple-key shift table `(old_pos, kind 0|1, insert_ordinal) -> new_pos`
/// and resulting length `n + I - D` in `O(n + I)` time (`design/03-04 §4.5`).
///
/// Expects `summaries` to be sorted strictly ascending by `old_pos`.
#[must_use]
pub fn compute_splice_shifts(
    old_len: u64,
    summaries: &[SplicePosSummary],
) -> (u64, Vec<SpliceShiftEntry>) {
    let total_inserts: u64 = summaries
        .iter()
        .filter(|s| s.old_pos <= old_len)
        .map(|s| s.insert_count)
        .sum();
    let total_deletes: u64 = summaries
        .iter()
        .filter(|s| s.deleted && s.old_pos < old_len)
        .count() as u64;
    let new_len = old_len + total_inserts - total_deletes;
    let mut table = Vec::with_capacity(usize::try_from(new_len).unwrap_or(0));
    let mut cum_inserts = 0u64;
    let mut cum_deletes = 0u64;
    let mut cursor = 0usize;

    for pos in 0..=old_len {
        let summary = if cursor < summaries.len() && summaries[cursor].old_pos == pos {
            let s = summaries[cursor];
            cursor += 1;
            Some(s)
        } else {
            None
        };
        let ins_here = summary.map_or(0, |s| s.insert_count);
        for q in 0..ins_here {
            table.push(SpliceShiftEntry {
                old_pos: pos,
                kind: 0,
                insert_ordinal: q,
                new_pos: pos + cum_inserts + q - cum_deletes,
            });
        }
        cum_inserts += ins_here;
        if pos < old_len {
            if summary.is_some_and(|s| s.deleted) {
                cum_deletes += 1;
            } else {
                table.push(SpliceShiftEntry {
                    old_pos: pos,
                    kind: 1,
                    insert_ordinal: 0,
                    new_pos: pos + cum_inserts - cum_deletes,
                });
            }
        }
    }
    (new_len, table)
}

#[inline]
pub(crate) fn wrap_word(heap: &RtHeap, word: Word) -> OwnedWord {
    if word.is_heap_ptr() {
        OwnedWord::heap_word(heap.heap_id(), word)
    } else {
        OwnedWord::scalar_unchecked(word)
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
        Some(w) if w.is_atom() => HeapFoldSlot::Failed(w.as_atom().unwrap_or(atoms.missing)),
        Some(w) => HeapFoldSlot::Present(w),
        None => HeapFoldSlot::Absent,
    };
    for op in edits {
        match op {
            HeapEditOp::Set(val_owned) => {
                let vw = val_owned.as_raw_word();
                state.release(heap);
                if vw.is_atom() {
                    state = HeapFoldSlot::Failed(vw.as_atom().unwrap_or(atoms.missing));
                } else {
                    heap.retain_live(vw);
                    state = HeapFoldSlot::Present(vw);
                }
            }
            HeapEditOp::Insert(val_owned) => match state {
                HeapFoldSlot::Absent => {
                    let vw = val_owned.as_raw_word();
                    if vw.is_atom() {
                        state = HeapFoldSlot::Failed(vw.as_atom().unwrap_or(atoms.exists));
                    } else {
                        heap.retain_live(vw);
                        state = HeapFoldSlot::Present(vw);
                    }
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
                    let res = u.apply_heap_update(heap, &prev_owned);
                    let prev_raw = prev_owned.into_raw_word();
                    heap.release_live(prev_raw);
                    let next_owned = res?;
                    let next_w = match heap.check_owned(&next_owned) {
                        Ok(w) => w,
                        Err(err) => {
                            let _ = heap.release(next_owned);
                            return Err(PatchError::Rt(err));
                        }
                    };
                    let _ = next_owned.into_raw_word();
                    if next_w.is_atom() {
                        state = HeapFoldSlot::Failed(next_w.as_atom().unwrap_or(atoms.missing));
                    } else {
                        state = HeapFoldSlot::Present(next_w);
                    }
                }
                HeapFoldSlot::Absent => state = HeapFoldSlot::Failed(atoms.missing),
                HeapFoldSlot::Failed(id) => state = HeapFoldSlot::Failed(id),
            },
        }
    }
    Ok(state)
}
