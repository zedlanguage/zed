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

mod heap_fold;

pub(crate) use heap_fold::{HeapFoldSlot, fold_heap_edits};
pub use heap_fold::{HeapUpdateFn, HeapUpdateOutcome};

pub use crate::patch_fn::{
    DeferredEdit, DeferredEditChain, FunctionOverrideSlot, FunctionPatchOverlay,
};
pub use crate::patch_map::{patch_pam_tree, patch_pam_tree_budgeted, patch_pam_tree_by_budgeted};
pub use crate::patch_pmap::patch_pmap_owned;
pub use crate::patch_seq::{HeapOriginSeq, HeapSeqSpliceEdit, HeapSpliceKey, SeqReleaseError};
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

    /// Returns `true` iff `atom_id` is one of this configuration's structural
    /// patch/splice failure atoms (`exists`, `missing`, or `out_of_bounds`).
    #[inline]
    #[must_use]
    pub const fn is_failure_atom(self, atom_id: u32) -> bool {
        atom_id == self.exists || atom_id == self.missing || atom_id == self.out_of_bounds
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
#[derive(Debug, Error)]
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
    /// An `#update` callback returned an [`OwnedWord`] belonging to a different [`RtHeap`].
    ///
    /// Carries the rejected [`OwnedWord`] back to the caller so it can be released on its true
    /// owning heap without leaking (`live_objects() == 0`), including for plain closure updaters.
    #[error("runtime heap patch error: {error}")]
    ForeignOutput {
        /// Underlying cross-heap ownership error from `RtHeap::check_owned`.
        #[source]
        error: RtError,
        /// Rejected output word returned by the `#update` callback for caller-side recovery.
        rejected: OwnedWord,
    },
}

impl PatchError {
    /// Extracts `(RtError, OwnedWord)` when an `#update` callback returned a foreign-heap
    /// output, or returns `Err(self)` for any other patch error.
    pub fn into_foreign_output(self) -> Result<(RtError, OwnedWord), Self> {
        match self {
            Self::ForeignOutput { error, rejected } => Ok((error, rejected)),
            other => Err(other),
        }
    }
}

impl Clone for PatchError {
    fn clone(&self) -> Self {
        match self {
            Self::RankLevelInsertDelete => Self::RankLevelInsertDelete,
            Self::SeqPatchInsertRejected => Self::SeqPatchInsertRejected,
            Self::DuplicateEditRank => Self::DuplicateEditRank,
            Self::DuplicateOriginKey => Self::DuplicateOriginKey,
            Self::MissingInsertOriginKey => Self::MissingInsertOriginKey,
            Self::Pam(e) => Self::Pam(e.clone()),
            Self::Rt(e) => Self::Rt(e.clone()),
            // Linear `OwnedWord` ownership belongs to a foreign `RtHeap` and cannot be
            // duplicated without `&mut RtHeap`; clones preserve the underlying `RtError`.
            Self::ForeignOutput { error, .. } => Self::Rt(error.clone()),
        }
    }
}

impl PartialEq for PatchError {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::RankLevelInsertDelete, Self::RankLevelInsertDelete)
            | (Self::SeqPatchInsertRejected, Self::SeqPatchInsertRejected)
            | (Self::DuplicateEditRank, Self::DuplicateEditRank)
            | (Self::DuplicateOriginKey, Self::DuplicateOriginKey)
            | (Self::MissingInsertOriginKey, Self::MissingInsertOriginKey) => true,
            (Self::Pam(a), Self::Pam(b)) => a == b,
            (Self::Rt(a), Self::Rt(b)) => a == b,
            (
                Self::ForeignOutput {
                    error: e1,
                    rejected: r1,
                },
                Self::ForeignOutput {
                    error: e2,
                    rejected: r2,
                },
            ) => e1 == e2 && r1.as_raw_word() == r2.as_raw_word(),
            _ => false,
        }
    }
}

impl Eq for PatchError {}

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
    fold_ranked_edits_iter(initial, edits.iter().copied(), atoms)
}

/// Zero-allocation iterator form of [`fold_ranked_edits`].
pub fn fold_ranked_edits_iter<'a, V, U, I>(
    initial: FoldSlot<V>,
    edits: I,
    atoms: PatchAtoms,
) -> FoldSlot<V>
where
    V: Clone + 'a,
    U: UpdateFn<V> + 'a,
    I: IntoIterator<Item = &'a EditOp<V, U>>,
{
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
        .fold(0u64, |acc, s| acc.saturating_add(s.insert_count));
    let total_deletes: u64 = summaries
        .iter()
        .filter(|s| s.deleted && s.old_pos < old_len)
        .count() as u64;
    let new_len = old_len
        .saturating_add(total_inserts)
        .saturating_sub(total_deletes);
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
