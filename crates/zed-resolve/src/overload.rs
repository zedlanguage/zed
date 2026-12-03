//! Append-only prefix-sharing [`CandidateSlice`], zero-copy two-chain
//! [`CandidateView`], and `O(1)` amortized [`OverloadInterner`] for overload
//! and UFCS candidate sets.

mod slice;

pub use self::slice::{CandidateIter, CandidateSlice, CandidateView};

use zed_hash::FastHashMap;
use zed_intern::SymId;

use crate::model::{DefId, OverloadSet, OverloadSetId};

/// Borrowed `(chain_list_id, prefix_slice)` descriptor inside an
/// [`OverloadInterner`] or [`OverloadArena`].
pub type ChainSlice<'a> = (u32, &'a [DefId]);

/// Zero-copy borrowed view of an interned overload set inside [`OverloadArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OverloadSetView<'a> {
    /// Shared overload name.
    pub name: SymId,
    /// Zero-copy sorted, deduplicated candidate view.
    pub candidates: CandidateView<'a>,
}

#[derive(Clone, Copy, Debug)]
struct ArenaEntry {
    name: SymId,
    list: u32,
    len: u32,
    second_list: Option<u32>,
    second_len: u32,
}

/// Flat value-owned arena of interned overload sets backed by append-only
/// `Vec<DefId>` candidate chains (`O(1)` time and `O(1)` memory per set).
#[derive(Clone, Debug, Default)]
pub struct OverloadArena {
    chains: Vec<Vec<DefId>>,
    entries: Vec<ArenaEntry>,
}

impl OverloadArena {
    fn chain_slice(&self, list_id: u32, len: u32) -> &[DefId] {
        self.chains.get(list_id as usize).map_or(&[], |defs| {
            let end = (len as usize).min(defs.len());
            &defs[..end]
        })
    }

    fn view_entry(&self, entry: ArenaEntry) -> OverloadSetView<'_> {
        let first = self.chain_slice(entry.list, entry.len);
        let second = entry
            .second_list
            .map_or(&[][..], |l| self.chain_slice(l, entry.second_len));
        OverloadSetView {
            name: entry.name,
            candidates: CandidateView::new(first, second),
        }
    }

    /// Returns the number of interned overload sets in this arena.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when the arena contains no overload sets.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Borrows a zero-copy [`OverloadSetView`] by handle in `O(1)`.
    #[must_use]
    pub fn get(&self, id: OverloadSetId) -> Option<OverloadSetView<'_>> {
        self.entries.get(id.index()).map(|&e| self.view_entry(e))
    }

    /// Borrows a zero-copy [`CandidateView`] by handle in `O(1)` (empty if missing).
    #[must_use]
    pub fn candidates_of(&self, id: OverloadSetId) -> CandidateView<'_> {
        self.get(id).map_or(CandidateView::EMPTY, |v| v.candidates)
    }

    /// Returns up to two `(chain_id, prefix_slice)` descriptors for `id` in `O(1)`.
    #[must_use]
    pub fn entry_chains(
        &self,
        id: OverloadSetId,
    ) -> Option<(ChainSlice<'_>, Option<ChainSlice<'_>>)> {
        let entry = *self.entries.get(id.index())?;
        let first = (entry.list, self.chain_slice(entry.list, entry.len));
        let second = entry
            .second_list
            .map(|l| (l, self.chain_slice(l, entry.second_len)));
        Some((first, second))
    }

    /// Appends an owned [`OverloadSet`] snapshot into the arena and returns its handle.
    pub fn push(&mut self, set: OverloadSet) -> OverloadSetId {
        let defs = set.candidates.into_vec();
        let len = u32::try_from(defs.len()).unwrap_or(u32::MAX);
        let list = u32::try_from(self.chains.len()).unwrap_or(u32::MAX);
        self.chains.push(defs);
        let id = OverloadSetId(u32::try_from(self.entries.len()).unwrap_or(u32::MAX));
        self.entries.push(ArenaEntry {
            name: set.name,
            list,
            len,
            second_list: None,
            second_len: 0,
        });
        id
    }

    /// Iterates over zero-copy [`OverloadSetView`] handles for every stored set.
    pub fn values(&self) -> impl Iterator<Item = OverloadSetView<'_>> {
        self.entries.iter().map(|&e| self.view_entry(e))
    }
}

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
    second_list: Option<u32>,
    second_len: u32,
    next_same_hash: Option<OverloadSetId>,
}

/// Canonical deduplicating arena of [`OverloadSet`] values backed by
/// append-only sorted candidate chains and zero-copy two-chain UFCS pairs.
#[derive(Clone, Debug, Default)]
pub struct OverloadInterner {
    chains: Vec<CandidateChain>,
    entries: Vec<InternedEntry>,
    prefix_dedup: FastHashMap<(SymId, u32, u32), OverloadSetId>,
    pair_dedup: FastHashMap<(SymId, u32, u32, u32, u32), OverloadSetId>,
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

    /// Appends `def_id` to `(list_id, cur_len)` in `O(1)` on monotonic tail growth.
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
            if entry.second_list.is_none() && self.list_slice(entry.list, entry.len) == target {
                return Some(existing);
            }
            cur = entry.next_same_hash;
        }
        None
    }

    fn alloc_single(&mut self, name: SymId, list: u32, len: u32, hash: u64) -> OverloadSetId {
        let id = OverloadSetId(u32::try_from(self.entries.len()).unwrap_or(u32::MAX));
        let prev_head = self.hash_dedup.insert((name, len, hash), id);
        self.entries.push(InternedEntry {
            name,
            list,
            len,
            second_list: None,
            second_len: 0,
            next_same_hash: prev_head,
        });
        let _ = self.prefix_dedup.insert((name, list, len), id);
        id
    }

    /// Interns the sorted prefix `(list_id, len)` under `name` in `O(1)` amortized time.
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
        self.alloc_single(name, list_id, len, hash)
    }

    /// Interns a lazy two-chain union `(a, b)` under `name` in `O(1)` time and
    /// `O(1)` memory without copying either candidate chain.
    pub(crate) fn intern_pair(
        &mut self,
        name: SymId,
        a: (u32, u32),
        b: (u32, u32),
    ) -> OverloadSetId {
        let (p1, p2) = if a <= b { (a, b) } else { (b, a) };
        let key = (name, p1.0, p1.1, p2.0, p2.1);
        if let Some(&existing) = self.pair_dedup.get(&key) {
            return existing;
        }
        let id = OverloadSetId(u32::try_from(self.entries.len()).unwrap_or(u32::MAX));
        self.entries.push(InternedEntry {
            name,
            list: p1.0,
            len: p1.1,
            second_list: Some(p2.0),
            second_len: p2.1,
            next_same_hash: None,
        });
        let _ = self.pair_dedup.insert(key, id);
        id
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
        self.alloc_single(name, list_id, len, hash)
    }

    /// Returns up to two `(list_id, slice)` chain descriptors for `id` in `O(1)`.
    #[must_use]
    pub(crate) fn entry_chains(
        &self,
        id: OverloadSetId,
    ) -> Option<(ChainSlice<'_>, Option<ChainSlice<'_>>)> {
        let entry = self.entries.get(id.index())?;
        let first = (entry.list, self.list_slice(entry.list, entry.len));
        let second = entry
            .second_list
            .map(|l| (l, self.list_slice(l, entry.second_len)));
        Some((first, second))
    }

    /// Borrows a zero-copy [`CandidateView`] for an interned [`OverloadSetId`] in `O(1)`.
    #[must_use]
    pub fn candidates_of(&self, id: OverloadSetId) -> Option<CandidateView<'_>> {
        let ((_, a), b) = self.entry_chains(id)?;
        Some(CandidateView::new(a, b.map_or(&[], |(_, s)| s)))
    }

    /// Materializes an [`OverloadSet`] snapshot by handle.
    #[must_use]
    pub fn get(&self, id: OverloadSetId) -> Option<OverloadSet> {
        let entry = self.entries.get(id.index())?;
        let view = self.candidates_of(id)?;
        Some(OverloadSet {
            name: entry.name,
            candidates: CandidateSlice::from(view.to_vec()),
        })
    }

    /// Consumes the interner and moves its flat `Vec<DefId>` chains directly
    /// into an [`OverloadArena`] in `O(1)` per interned set.
    #[must_use]
    pub fn into_arena(self) -> OverloadArena {
        let chains = self.chains.into_iter().map(|chain| chain.defs).collect();
        let entries = self
            .entries
            .into_iter()
            .map(|entry| ArenaEntry {
                name: entry.name,
                list: entry.list,
                len: entry.len,
                second_list: entry.second_list,
                second_len: entry.second_len,
            })
            .collect();
        OverloadArena { chains, entries }
    }
}
