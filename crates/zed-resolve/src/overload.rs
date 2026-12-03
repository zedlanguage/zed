//! Append-only prefix-sharing [`CandidateSlice`] and `O(1)` amortized
//! [`OverloadInterner`] for overload and UFCS candidate sets.

use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::Deref;
use std::sync::Arc;

use zed_ds::Arena;
use zed_hash::FastHashMap;
use zed_intern::SymId;

use crate::model::{DefId, OverloadSet, OverloadSetId};

const HASH_SEED: u64 = 0xcbf2_9ce4_8422_2325;
const HASH_PRIME: u64 = 0x0000_0100_0000_01b3;
const HASH_MIX: u64 = 0x9e37_79b9_7f4a_7c15;

#[inline]
const fn mix_def_hash(acc: u64, def: DefId) -> u64 {
    let x = acc ^ (def.0 as u64).wrapping_mul(HASH_MIX);
    x.wrapping_mul(HASH_PRIME).rotate_left(13)
}

fn hash_def_slice(defs: &[DefId]) -> u64 {
    defs.iter()
        .fold(HASH_SEED, |acc, &def| mix_def_hash(acc, def))
}

/// Shared immutable slice of sorted, deduplicated candidate [`DefId`]s.
///
/// Prefixes along a monotonically growing local-overload chain share one
/// `Arc<[DefId]>` backing buffer in `O(1)` time and `O(1)` memory per prefix
/// while dereferencing transparently to `&[DefId]`.
#[derive(Clone)]
pub struct CandidateSlice {
    backing: Arc<[DefId]>,
    len: u32,
}

impl CandidateSlice {
    /// Creates a slice viewing the first `len` elements of `backing`.
    #[must_use]
    pub(crate) fn from_shared(backing: Arc<[DefId]>, len: u32) -> Self {
        let clamped = u32::try_from((len as usize).min(backing.len())).unwrap_or(u32::MAX);
        Self {
            backing,
            len: clamped,
        }
    }

    /// Borrows the candidate definitions as a plain slice.
    #[must_use]
    pub fn as_slice(&self) -> &[DefId] {
        let end = (self.len as usize).min(self.backing.len());
        &self.backing[..end]
    }
}

impl Default for CandidateSlice {
    fn default() -> Self {
        Self {
            backing: Arc::from([] as [DefId; 0]),
            len: 0,
        }
    }
}

impl Deref for CandidateSlice {
    type Target = [DefId];

    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

impl AsRef<[DefId]> for CandidateSlice {
    fn as_ref(&self) -> &[DefId] {
        self.as_slice()
    }
}

impl fmt::Debug for CandidateSlice {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_slice(), f)
    }
}

impl PartialEq for CandidateSlice {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for CandidateSlice {}

impl PartialEq<Vec<DefId>> for CandidateSlice {
    fn eq(&self, other: &Vec<DefId>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Hash for CandidateSlice {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state);
    }
}

impl<'a> IntoIterator for &'a CandidateSlice {
    type Item = &'a DefId;
    type IntoIter = std::slice::Iter<'a, DefId>;

    fn into_iter(self) -> Self::IntoIter {
        self.as_slice().iter()
    }
}

impl From<Vec<DefId>> for CandidateSlice {
    fn from(defs: Vec<DefId>) -> Self {
        let len = u32::try_from(defs.len()).unwrap_or(u32::MAX);
        Self {
            backing: Arc::from(defs),
            len,
        }
    }
}

#[derive(Clone, Debug)]
struct CandidateChain {
    defs: Vec<DefId>,
    hashes: Vec<u64>,
}

#[derive(Clone, Copy, Debug)]
struct InternedEntry {
    name: SymId,
    list: u32,
    len: u32,
    next_same_hash: Option<OverloadSetId>,
}

/// Canonical deduplicating arena of [`OverloadSet`] values backed by
/// append-only sorted candidate chains.
///
/// Monotonic tail extensions within a scope (or across Tiers 2-4) append in
/// `O(1)` amortized time and intern prefixes in `O(1)` amortized time via
/// rolling hashes without cloning earlier candidates; out-of-order insertions
/// or diverging chain suffixes fork a sorted copy to preserve exact canonical
/// deduplication across distinct candidate sets.
#[derive(Clone, Debug, Default)]
pub struct OverloadInterner {
    /// Append-only sorted, deduplicated candidate chains with rolling hashes.
    chains: Vec<CandidateChain>,
    /// Interned overload set descriptors indexed by `OverloadSetId`.
    entries: Vec<InternedEntry>,
    /// Fast exact hit table for already-interned `(name, list_id, len)` prefixes.
    prefix_dedup: FastHashMap<(SymId, u32, u32), OverloadSetId>,
    /// Collision-chained deduplication table keyed by `(name, len, prefix_hash)`.
    hash_dedup: FastHashMap<(SymId, u32, u64), OverloadSetId>,
}

impl OverloadInterner {
    /// Creates an empty overload interner.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    fn push_chain(&mut self, defs: Vec<DefId>) -> u32 {
        let mut hashes = Vec::with_capacity(defs.len());
        let mut acc = HASH_SEED;
        for &def in &defs {
            acc = mix_def_hash(acc, def);
            hashes.push(acc);
        }
        let id = u32::try_from(self.chains.len()).unwrap_or(u32::MAX);
        self.chains.push(CandidateChain { defs, hashes });
        id
    }

    /// Allocates a new single-element append-only candidate chain.
    pub(crate) fn new_list(&mut self, def_id: DefId) -> (u32, u32) {
        let id = self.push_chain(vec![def_id]);
        (id, 1)
    }

    /// Allocates a new append-only chain from an already-sorted, deduplicated slice.
    pub(crate) fn push_sorted_chain(&mut self, defs: Vec<DefId>) -> (u32, u32) {
        let len = u32::try_from(defs.len()).unwrap_or(u32::MAX);
        let id = self.push_chain(defs);
        (id, len)
    }

    /// Appends `def_id` to the sorted prefix `(list_id, cur_len)`, mutating
    /// in place in `O(1)` when extending monotonically at the chain tail and
    /// forking only when diverging from an existing suffix or inserting out of order.
    pub(crate) fn append_or_fork(
        &mut self,
        list_id: u32,
        cur_len: u32,
        def_id: DefId,
    ) -> (u32, u32) {
        let len = cur_len as usize;
        let Some(chain) = self.chains.get_mut(list_id as usize) else {
            return self.new_list(def_id);
        };
        if len == chain.defs.len() && chain.defs.last().is_none_or(|&last| def_id > last) {
            let prev = chain.hashes.last().copied().unwrap_or(HASH_SEED);
            chain.defs.push(def_id);
            chain.hashes.push(mix_def_hash(prev, def_id));
            return (list_id, cur_len.saturating_add(1));
        }
        if len < chain.defs.len()
            && chain.defs.get(len).copied() == Some(def_id)
            && (len == 0 || chain.defs.get(len - 1).is_some_and(|&prev| def_id > prev))
        {
            return (list_id, cur_len.saturating_add(1));
        }
        let bounded = len.min(chain.defs.len());
        let prefix = &chain.defs[..bounded];
        if prefix.last().copied() == Some(def_id) {
            return (list_id, cur_len);
        }
        let Err(pos) = prefix.binary_search(&def_id) else {
            return (list_id, cur_len);
        };
        let mut forked = Vec::with_capacity(bounded + 1);
        forked.extend_from_slice(&prefix[..pos]);
        forked.push(def_id);
        forked.extend_from_slice(&prefix[pos..]);
        let new_len = u32::try_from(forked.len()).unwrap_or(u32::MAX);
        let new_id = self.push_chain(forked);
        (new_id, new_len)
    }

    /// Borrows the immutable sorted prefix `(list_id, len)`.
    #[must_use]
    pub(crate) fn list_slice(&self, list_id: u32, len: u32) -> &[DefId] {
        self.chains.get(list_id as usize).map_or(&[], |chain| {
            let end = (len as usize).min(chain.defs.len());
            &chain.defs[..end]
        })
    }

    fn prefix_hash(&self, list_id: u32, len: u32) -> u64 {
        (len as usize)
            .checked_sub(1)
            .and_then(|pos| self.chains.get(list_id as usize)?.hashes.get(pos))
            .copied()
            .unwrap_or(HASH_SEED)
    }

    fn find_by_hash(&self, key: (SymId, u32, u64), target: &[DefId]) -> Option<OverloadSetId> {
        let mut cur = self.hash_dedup.get(&key).copied();
        while let Some(existing) = cur {
            let entry = self.entries.get(existing.index())?;
            if self.list_slice(entry.list, entry.len) == target {
                return Some(existing);
            }
            cur = entry.next_same_hash;
        }
        None
    }

    fn alloc_entry(&mut self, name: SymId, list: u32, len: u32, hash: u64) -> OverloadSetId {
        let id = OverloadSetId(u32::try_from(self.entries.len()).unwrap_or(u32::MAX));
        let prev_head = self.hash_dedup.insert((name, len, hash), id);
        self.entries.push(InternedEntry {
            name,
            list,
            len,
            next_same_hash: prev_head,
        });
        let _ = self.prefix_dedup.insert((name, list, len), id);
        id
    }

    /// Interns the already-sorted prefix `(list_id, len)` under `name` in `O(1)`
    /// amortized time (scanning candidates only on cross-chain deduplication matches).
    pub(crate) fn intern_prefix(&mut self, name: SymId, list_id: u32, len: u32) -> OverloadSetId {
        if let Some(&existing) = self.prefix_dedup.get(&(name, list_id, len)) {
            return existing;
        }
        let hash = self.prefix_hash(list_id, len);
        let key = (name, len, hash);
        if self.hash_dedup.contains_key(&key) {
            let target = self.list_slice(list_id, len);
            if let Some(existing) = self.find_by_hash(key, target) {
                let _ = self.prefix_dedup.insert((name, list_id, len), existing);
                return existing;
            }
        }
        self.alloc_entry(name, list_id, len, hash)
    }

    /// Interns `(name, candidates)` after canonically sorting and deduplicating `candidates`.
    pub fn intern(&mut self, name: SymId, mut candidates: Vec<DefId>) -> OverloadSetId {
        candidates.sort_unstable();
        candidates.dedup();
        let len = u32::try_from(candidates.len()).unwrap_or(u32::MAX);
        let hash = hash_def_slice(&candidates);
        let key = (name, len, hash);
        if let Some(existing) = self.find_by_hash(key, &candidates) {
            return existing;
        }
        let list_id = self.push_chain(candidates);
        self.alloc_entry(name, list_id, len, hash)
    }

    /// Returns `(list_id, candidates)` for an interned [`OverloadSetId`] in `O(1)`.
    #[must_use]
    pub(crate) fn entry_list_and_slice(&self, id: OverloadSetId) -> Option<(u32, &[DefId])> {
        let entry = self.entries.get(id.index())?;
        Some((entry.list, self.list_slice(entry.list, entry.len)))
    }

    /// Borrows the candidate slice of an interned [`OverloadSetId`] in `O(1)`.
    #[must_use]
    pub fn candidates_of(&self, id: OverloadSetId) -> Option<&[DefId]> {
        self.entry_list_and_slice(id).map(|(_, slice)| slice)
    }

    /// Materializes an [`OverloadSet`] snapshot by handle.
    #[must_use]
    pub fn get(&self, id: OverloadSetId) -> Option<OverloadSet> {
        let entry = self.entries.get(id.index())?;
        let slice = self.list_slice(entry.list, entry.len);
        Some(OverloadSet {
            name: entry.name,
            candidates: CandidateSlice::from(slice.to_vec()),
        })
    }

    /// Consumes the interner and returns a flat arena where all prefixes of
    /// each append-only chain share a single immutable `Arc<[DefId]>` buffer.
    #[must_use]
    pub fn into_arena(self) -> Arena<OverloadSetId, OverloadSet> {
        let frozen: Vec<Arc<[DefId]>> = self
            .chains
            .into_iter()
            .map(|chain| Arc::<[DefId]>::from(chain.defs))
            .collect();
        let mut arena = Arena::with_capacity(self.entries.len());
        for entry in self.entries {
            let backing = frozen
                .get(entry.list as usize)
                .map_or_else(|| Arc::from([] as [DefId; 0]), Arc::clone);
            let _ = arena.push(OverloadSet {
                name: entry.name,
                candidates: CandidateSlice::from_shared(backing, entry.len),
            });
        }
        arena
    }
}
