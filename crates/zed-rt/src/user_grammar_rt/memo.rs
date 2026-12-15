//! Arena-backed `Copy` [`LazyVal`] syntax representation, iterative post-order
//! materializer, iterative [`Drop`] for [`RtGrammarVal`], and `O(1)`-invalidated
//! open-addressed [`RtMemoTable`] for linear-time left-recursive PEG parsing.

#![forbid(unsafe_code)]

use super::RtGrammarVal;

/// Compact `Copy` syntax value handle avoiding deep tree clones and intermediate
/// `String` allocations during packrat and left-recursive seed expansion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum LazyVal {
    NoneAtom,
    Span { start: u32, end: u32 },
    List(u32),
    Record(u32),
}

/// Compact `Copy` match result stored in [`RtMemoTable`] and worklist frames.
#[derive(Clone, Copy, Debug)]
pub(super) struct MatchRes {
    pub(super) end: usize,
    pub(super) val: LazyVal,
    pub(super) fields_id: Option<u32>,
}

/// Memoization state for `(rule_idx, byte_pos)`.
#[derive(Clone, Copy, Debug)]
pub(super) enum MemoEntry {
    Active,
    Done(Option<MatchRes>),
}

/// Flat arena storing list elements and captured record/sequence fields by `u32` ID.
pub(super) struct ValArena {
    lists: Vec<Vec<LazyVal>>,
    records: Vec<Vec<(u32, LazyVal)>>,
}

enum MatTask {
    Eval(LazyVal),
    FinishList(usize),
    FinishRecord(usize, Vec<u32>),
}

impl ValArena {
    pub(super) fn with_capacity(input_len: usize) -> Self {
        let cap = (input_len / 2).max(16);
        Self {
            lists: Vec::new(),
            records: Vec::with_capacity(cap),
        }
    }

    pub(super) fn push_list(&mut self, items: Vec<LazyVal>) -> u32 {
        let id = self.lists.len() as u32;
        self.lists.push(items);
        id
    }

    pub(super) fn intern_fields(&mut self, fields: Vec<(u32, LazyVal)>) -> Option<u32> {
        if fields.is_empty() {
            return None;
        }
        let id = self.records.len() as u32;
        self.records.push(fields);
        Some(id)
    }

    pub(super) fn intern_single_field(&mut self, sym: u32, val: LazyVal) -> Option<u32> {
        let id = self.records.len() as u32;
        self.records.push(vec![(sym, val)]);
        Some(id)
    }

    pub(super) fn append_fields_into(&self, fields_id: Option<u32>, dst: &mut Vec<(u32, LazyVal)>) {
        if let Some(id) = fields_id
            && let Some(src) = self.records.get(id as usize)
        {
            dst.extend_from_slice(src);
        }
    }

    pub(super) fn build_sorted_record(&mut self, fields_id: Option<u32>) -> u32 {
        let mut sorted = fields_id
            .and_then(|id| self.records.get(id as usize))
            .cloned()
            .unwrap_or_default();
        sorted.sort_by_key(|(k, _)| *k);
        sorted.dedup_by_key(|(k, _)| *k);
        let id = self.records.len() as u32;
        self.records.push(sorted);
        id
    }

    /// Materializes `root` into a public [`RtGrammarVal`] using an explicit work
    /// stack (`O(1)` native call stack regardless of left-recursive tree depth).
    pub(super) fn materialize(&self, input: &str, root: LazyVal) -> RtGrammarVal {
        let mut tasks = vec![MatTask::Eval(root)];
        let mut out: Vec<RtGrammarVal> = Vec::new();
        while let Some(task) = tasks.pop() {
            match task {
                MatTask::Eval(LazyVal::NoneAtom) => out.push(RtGrammarVal::NoneAtom),
                MatTask::Eval(LazyVal::Span { start, end }) => {
                    let s = input
                        .get(start as usize..end as usize)
                        .unwrap_or("")
                        .to_owned();
                    out.push(RtGrammarVal::Str(s));
                }
                MatTask::Eval(LazyVal::List(id)) => {
                    let items = &self.lists[id as usize];
                    tasks.push(MatTask::FinishList(items.len()));
                    for &child in items.iter().rev() {
                        tasks.push(MatTask::Eval(child));
                    }
                }
                MatTask::FinishList(len) => {
                    let elems = out.split_off(out.len() - len);
                    out.push(RtGrammarVal::List(elems));
                }
                MatTask::Eval(LazyVal::Record(id)) => {
                    let fields = &self.records[id as usize];
                    let keys: Vec<u32> = fields.iter().map(|(k, _)| *k).collect();
                    tasks.push(MatTask::FinishRecord(fields.len(), keys));
                    for &(_, v) in fields.iter().rev() {
                        tasks.push(MatTask::Eval(v));
                    }
                }
                MatTask::FinishRecord(len, keys) => {
                    let vals = out.split_off(out.len() - len);
                    let pairs = keys.into_iter().zip(vals).collect();
                    out.push(RtGrammarVal::Record(pairs));
                }
            }
        }
        out.pop().unwrap_or(RtGrammarVal::NoneAtom)
    }
}

const IMMORTAL_GEN: u32 = u32::MAX;
const ACTIVE_GEN: u32 = u32::MAX - 1;

#[derive(Clone, Copy)]
struct MemoSlot {
    pos: usize,
    rule_plus1: u32,
    gen_tag: u32,
    entry: MemoEntry,
}

impl MemoSlot {
    const EMPTY: Self = Self {
        pos: 0,
        rule_plus1: 0,
        gen_tag: 0,
        entry: MemoEntry::Active,
    };
}

/// Deterministic open-addressed packrat memo table with `O(1)` per-position
/// left-recursion generation invalidation (`bump_lr_gen`).
pub(super) struct RtMemoTable {
    slots: Vec<MemoSlot>,
    mask: usize,
    occupied: usize,
    lr_gen: Vec<u32>,
}

impl RtMemoTable {
    pub(super) fn new(input_len: usize) -> Self {
        let cap = ((input_len.saturating_add(1)).saturating_mul(2))
            .next_power_of_two()
            .clamp(64, 1 << 20);
        Self {
            slots: vec![MemoSlot::EMPTY; cap],
            mask: cap - 1,
            occupied: 0,
            lr_gen: vec![0; input_len.saturating_add(1)],
        }
    }

    #[inline]
    fn hash_key(rule_idx: u32, pos: usize) -> usize {
        let mixed = (pos as u64)
            .wrapping_mul(0x9E37_79B9_7F4A_7C15)
            .wrapping_add((u64::from(rule_idx)).wrapping_mul(0xBF58_476D_1CE4_E5B9));
        (mixed ^ (mixed >> 32)) as usize
    }

    #[inline]
    pub(super) fn bump_lr_gen(&mut self, pos: usize) {
        if let Some(g) = self.lr_gen.get_mut(pos) {
            let next = g.wrapping_add(1);
            *g = if next >= ACTIVE_GEN { 0 } else { next };
        }
    }

    pub(super) fn get(&self, rule_idx: u32, pos: usize) -> Option<MemoEntry> {
        let rp1 = rule_idx.saturating_add(1);
        let cur_gen = self.lr_gen.get(pos).copied().unwrap_or(0);
        let mut idx = Self::hash_key(rule_idx, pos) & self.mask;
        loop {
            let slot = &self.slots[idx];
            if slot.rule_plus1 == 0 {
                return None;
            }
            if slot.rule_plus1 == rp1 && slot.pos == pos {
                if slot.gen_tag == IMMORTAL_GEN
                    || slot.gen_tag == ACTIVE_GEN
                    || slot.gen_tag == cur_gen
                {
                    return Some(slot.entry);
                }
                return None;
            }
            idx = (idx + 1) & self.mask;
        }
    }

    pub(super) fn insert_active(&mut self, rule_idx: u32, pos: usize, entry: MemoEntry) {
        if (self.occupied + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        self.insert_raw(rule_idx.saturating_add(1), pos, ACTIVE_GEN, entry);
    }

    pub(super) fn insert(&mut self, rule_idx: u32, pos: usize, is_lr: bool, entry: MemoEntry) {
        if (self.occupied + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let gen_tag = if is_lr {
            self.lr_gen.get(pos).copied().unwrap_or(0)
        } else {
            IMMORTAL_GEN
        };
        self.insert_raw(rule_idx.saturating_add(1), pos, gen_tag, entry);
    }

    fn insert_raw(&mut self, rp1: u32, pos: usize, gen_tag: u32, entry: MemoEntry) {
        let mut idx = Self::hash_key(rp1 - 1, pos) & self.mask;
        loop {
            let slot = &mut self.slots[idx];
            if slot.rule_plus1 == 0 {
                *slot = MemoSlot {
                    pos,
                    rule_plus1: rp1,
                    gen_tag,
                    entry,
                };
                self.occupied += 1;
                return;
            }
            if slot.rule_plus1 == rp1 && slot.pos == pos {
                slot.gen_tag = gen_tag;
                slot.entry = entry;
                return;
            }
            idx = (idx + 1) & self.mask;
        }
    }

    fn grow(&mut self) {
        let new_cap = self.slots.len().saturating_mul(2);
        let old_slots = std::mem::replace(&mut self.slots, vec![MemoSlot::EMPTY; new_cap]);
        self.mask = new_cap - 1;
        self.occupied = 0;
        for slot in old_slots {
            if slot.rule_plus1 != 0 {
                let valid = slot.gen_tag == IMMORTAL_GEN
                    || slot.gen_tag == ACTIVE_GEN
                    || self.lr_gen.get(slot.pos).copied() == Some(slot.gen_tag);
                if valid {
                    self.insert_raw(slot.rule_plus1, slot.pos, slot.gen_tag, slot.entry);
                }
            }
        }
    }
}

impl RtGrammarVal {
    fn has_nested(&self) -> bool {
        matches!(self, Self::List(v) if !v.is_empty())
            || matches!(self, Self::Record(r) if !r.is_empty())
    }

    fn drain_children(&mut self, stack: &mut Vec<Self>) {
        match self {
            Self::List(v) => stack.extend(std::mem::take(v).into_iter().filter(Self::has_nested)),
            Self::Record(r) => stack.extend(
                std::mem::take(r)
                    .into_iter()
                    .map(|(_, val)| val)
                    .filter(Self::has_nested),
            ),
            Self::Str(_)
            | Self::Bytes(_)
            | Self::Int(_)
            | Self::F64(_)
            | Self::Bool(_)
            | Self::NoneAtom => {}
        }
    }
}

impl Drop for RtGrammarVal {
    fn drop(&mut self) {
        if !self.has_nested() {
            return;
        }
        let mut stack = Vec::new();
        self.drain_children(&mut stack);
        while let Some(mut child) = stack.pop() {
            child.drain_children(&mut stack);
        }
    }
}

#[cfg(test)]
#[path = "memo_tests.rs"]
mod tests;
