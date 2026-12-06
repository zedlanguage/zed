//! Zero-allocation active `@fuel(n)` SCC scope stack (`R4-R6-U2`, `0` `unsafe`).
//!
//! Tracks the currently active fueled strongly-connected-component stack frame
//! counters on [`crate::RtContext`] so re-entering a fueled SCC through an
//! out-of-line closure, callback parameter, first-class function value, or
//! external helper shares the outermost active `[rem: u64, tripped: u64]`
//! counter bit-for-bit with `zed-kernel::eval_fuel`.

#![forbid(unsafe_code)]

/// Inline active `@fuel(n)` SCC nesting depth before spilling to `Vec`.
pub const INLINE_FUEL_DEPTH: usize = 64;

/// Active `@fuel(n)` SCC runtime scope bound to its outermost native frame's
/// 16-byte `[rem: u64, tripped: u64]` stack counter.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FuelScope {
    /// Dense SCC ID shared by mutually recursive peers in the compiled module.
    pub scc_id: u32,
    /// Aligned stack address of the outermost trampoline's `[rem, tripped]` slot.
    pub counter_ptr: usize,
}

/// Compact `O(1)` open-addressed power-of-two index mapping `scc_id -> stack_idx`.
///
/// Stores `stack_idx + 1` (`0` marks an empty slot) so every `u32` SCC ID and
/// every `counter_ptr` value is valid, and uses backward-shift deletion to avoid
/// tombstone accumulation without pulling hash-crate dependencies into `zed-rt`.
#[derive(Clone, Debug)]
struct OverflowIndex {
    slots: Vec<(u32, usize)>,
    len: usize,
}

impl OverflowIndex {
    const fn new() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
        }
    }

    fn hash_slot(key: u32, mask: usize) -> usize {
        (((key as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 32) as usize) & mask
    }

    fn clear(&mut self) {
        self.slots.clear();
        self.len = 0;
    }

    fn grow(&mut self, min_cap: usize) {
        let new_cap = (self.slots.len() * 2).max(min_cap).next_power_of_two();
        let mask = new_cap - 1;
        let mut next = vec![(0u32, 0usize); new_cap];
        for &(k, v) in &self.slots {
            if v != 0 {
                let mut i = Self::hash_slot(k, mask);
                while next[i].1 != 0 {
                    i = (i + 1) & mask;
                }
                next[i] = (k, v);
            }
        }
        self.slots = next;
    }

    fn get(&self, key: u32) -> Option<usize> {
        let mask = self.slots.len().checked_sub(1)?;
        let mut i = Self::hash_slot(key, mask);
        loop {
            let (k, v) = self.slots[i];
            if v == 0 {
                return None;
            }
            if k == key {
                return Some(v - 1);
            }
            i = (i + 1) & mask;
        }
    }

    fn insert(&mut self, key: u32, idx: usize) {
        if (self.len + 1) * 2 > self.slots.len() {
            self.grow(256);
        }
        let mask = self.slots.len() - 1;
        let mut i = Self::hash_slot(key, mask);
        loop {
            let (k, v) = self.slots[i];
            if v == 0 {
                self.slots[i] = (key, idx + 1);
                self.len += 1;
                return;
            }
            if k == key {
                self.slots[i].1 = idx + 1;
                return;
            }
            i = (i + 1) & mask;
        }
    }

    fn remove(&mut self, key: u32) {
        let Some(mask) = self.slots.len().checked_sub(1) else {
            return;
        };
        let mut hole = Self::hash_slot(key, mask);
        loop {
            let (k, v) = self.slots[hole];
            if v == 0 {
                return;
            }
            if k == key {
                break;
            }
            hole = (hole + 1) & mask;
        }
        self.slots[hole] = (0, 0);
        self.len -= 1;
        let mut cur = (hole + 1) & mask;
        loop {
            let (k, v) = self.slots[cur];
            if v == 0 {
                break;
            }
            let home = Self::hash_slot(k, mask);
            if (cur.wrapping_sub(home) & mask) >= (cur.wrapping_sub(hole) & mask) {
                self.slots[hole] = (k, v);
                self.slots[cur] = (0, 0);
                hole = cur;
            }
            cur = (cur + 1) & mask;
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct FuelEntry {
    scope: FuelScope,
    live_slot: bool,
}

/// Fixed-inline (up to [`INLINE_FUEL_DEPTH`] nested SCCs) active fuel scope stack
/// with zero heap allocation on construction and in steady-state execution, plus
/// an `O(1)` open-addressed overflow index so deep nesting (`D > 64`) scales `O(D)`.
#[derive(Clone, Debug)]
pub struct FuelScopeStack {
    inline: [FuelEntry; INLINE_FUEL_DEPTH],
    inline_len: usize,
    overflow: Vec<FuelEntry>,
    overflow_idx: OverflowIndex,
}

impl Default for FuelScopeStack {
    fn default() -> Self {
        Self::new()
    }
}

impl FuelScopeStack {
    /// Creates an empty fuel scope stack with zero heap allocations.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            inline: [FuelEntry {
                scope: FuelScope {
                    scc_id: 0,
                    counter_ptr: 0,
                },
                live_slot: false,
            }; INLINE_FUEL_DEPTH],
            inline_len: 0,
            overflow: Vec::new(),
            overflow_idx: OverflowIndex::new(),
        }
    }

    /// Returns the current active SCC nesting depth.
    #[must_use]
    pub fn len(&self) -> usize {
        self.inline_len + self.overflow.len()
    }

    /// Returns `true` when no fueled SCC scope is currently active.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.inline_len == 0 && self.overflow.is_empty()
    }

    /// Returns the innermost active [`FuelScope`], if any.
    #[must_use]
    pub fn top(&self) -> Option<FuelScope> {
        if let Some(&last) = self.overflow.last() {
            Some(last.scope)
        } else if self.inline_len > 0 {
            Some(self.inline[self.inline_len - 1].scope)
        } else {
            None
        }
    }

    /// Iterates over every currently active [`FuelScope`] from outermost to innermost.
    pub fn active_scopes(&self) -> impl Iterator<Item = FuelScope> + '_ {
        self.inline[..self.inline_len]
            .iter()
            .chain(self.overflow.iter())
            .map(|e| e.scope)
    }

    /// Iterates over every active C-ABI-registered live `[rem, tripped]` stack slot pointer.
    pub(crate) fn active_live_slots(&self) -> impl Iterator<Item = usize> + '_ {
        self.inline[..self.inline_len]
            .iter()
            .chain(self.overflow.iter())
            .filter(|e| e.live_slot && e.scope.counter_ptr != 0)
            .map(|e| e.scope.counter_ptr)
    }

    /// Enters a fueled SCC trampoline with its local `stack_slot_ptr`.
    ///
    /// Matches `zed-kernel::eval_fuel` 1-to-1:
    /// - Searches all active scopes for `scc_id` (zero heap allocation for depth
    ///   `<= INLINE_FUEL_DEPTH`, `O(1)` via `overflow_idx` beyond `INLINE_FUEL_DEPTH`).
    /// - If `scc_id` is already active, reuses it without pushing and returns
    ///   its existing `counter_ptr` (`!= stack_slot_ptr`).
    /// - Otherwise pushes `(scc_id, stack_slot_ptr)` and returns `stack_slot_ptr`.
    pub fn enter(&mut self, scc_id: u32, stack_slot_ptr: usize) -> usize {
        self.enter_inner(scc_id, stack_slot_ptr, false)
    }

    /// Enters a C-ABI-validated live `[rem: u64, tripped: u64]` stack counter slot
    /// (called exclusively by `unsafe extern "C" fn zed_rt_fuel_enter`).
    pub(crate) fn enter_live_slot(&mut self, scc_id: u32, stack_slot_ptr: usize) -> usize {
        self.enter_inner(scc_id, stack_slot_ptr, true)
    }

    fn enter_inner(&mut self, scc_id: u32, stack_slot_ptr: usize, live_slot: bool) -> usize {
        if let Some(counter_ptr) = self.find_active(scc_id) {
            return counter_ptr;
        }
        let entry = FuelEntry {
            scope: FuelScope {
                scc_id,
                counter_ptr: stack_slot_ptr,
            },
            live_slot,
        };
        if self.inline_len < INLINE_FUEL_DEPTH {
            self.inline[self.inline_len] = entry;
            self.inline_len += 1;
        } else {
            if self.overflow.is_empty() {
                for (i, e) in self.inline.iter().enumerate() {
                    self.overflow_idx.insert(e.scope.scc_id, i);
                }
            }
            let pos = INLINE_FUEL_DEPTH + self.overflow.len();
            self.overflow.push(entry);
            self.overflow_idx.insert(scc_id, pos);
        }
        stack_slot_ptr
    }

    fn scope_ptr_at(&self, pos: usize) -> usize {
        if pos < INLINE_FUEL_DEPTH {
            self.inline[pos].scope.counter_ptr
        } else {
            self.overflow[pos - INLINE_FUEL_DEPTH].scope.counter_ptr
        }
    }

    fn find_active(&self, scc_id: u32) -> Option<usize> {
        if !self.overflow.is_empty() {
            return self
                .overflow_idx
                .get(scc_id)
                .map(|pos| self.scope_ptr_at(pos));
        }
        self.inline[..self.inline_len]
            .iter()
            .rev()
            .find(|e| e.scope.scc_id == scc_id)
            .map(|e| e.scope.counter_ptr)
    }

    /// Pops the top active fuel scope if it matches `scc_id`.
    pub fn exit(&mut self, scc_id: u32) {
        if let Some(last) = self.overflow.last() {
            if last.scope.scc_id == scc_id {
                self.overflow.pop();
                if self.overflow.is_empty() {
                    self.overflow_idx.clear();
                } else {
                    self.overflow_idx.remove(scc_id);
                }
            }
            return;
        }
        if self.inline_len > 0 && self.inline[self.inline_len - 1].scope.scc_id == scc_id {
            self.inline_len -= 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fuel_scope_stack_inline_reentry_nesting_and_overflow() {
        let mut st = FuelScopeStack::default();
        assert!(st.is_empty());
        assert_eq!(st.len(), 0);
        assert_eq!(st.top(), None);

        // Popping empty or mismatched SCC is a safe no-op.
        st.exit(7);
        assert!(st.is_empty());

        // Fresh entry pushes; re-entry on same top SCC returns original pointer without pushing.
        assert_eq!(st.enter(1, 0x1000), 0x1000);
        assert_eq!(st.len(), 1);
        assert_eq!(st.enter(1, 0x2000), 0x1000);
        assert_eq!(st.len(), 1);

        // Nested distinct SCC pushes above; interleaved A -> B -> A reuses A's active counter!
        assert_eq!(st.enter(2, 0x3000), 0x3000);
        assert_eq!(st.len(), 2);
        assert_eq!(st.enter(1, 0x3800), 0x1000);
        assert_eq!(st.len(), 2);
        assert_eq!(
            st.top(),
            Some(FuelScope {
                scc_id: 2,
                counter_ptr: 0x3000,
            })
        );
        st.exit(1);
        assert_eq!(st.len(), 2);
        st.exit(2);
        assert_eq!(st.len(), 1);
        st.exit(1);
        assert!(st.is_empty());

        // Deep nesting beyond INLINE_FUEL_DEPTH spills cleanly, finds both inline and
        // overflow active scopes in O(1), triggers hash table resize, and unwinds cleanly.
        let total = INLINE_FUEL_DEPTH + 180;
        for i in 0..total {
            let scc = u32::try_from(i).unwrap_or(0);
            let ptr = 0x1_0000 + i * 16;
            assert_eq!(st.enter(scc, ptr), ptr);
            assert_eq!(st.enter(scc, ptr + 8), ptr);
        }
        assert_eq!(st.len(), total);
        // Re-enter earliest inline SCC (0) and overflow SCCs while deeper scopes are active.
        assert_eq!(st.enter(0, 0x9_0000), 0x1_0000);
        let ovf_idx = INLINE_FUEL_DEPTH + 1;
        let ovf_scc = u32::try_from(ovf_idx).unwrap_or(0);
        assert_eq!(st.enter(ovf_scc, 0x9_0010), 0x1_0000 + ovf_idx * 16);
        assert_eq!(st.len(), total);
        st.exit(999);
        assert_eq!(st.len(), total);
        for i in (0..total).rev() {
            let scc = u32::try_from(i).unwrap_or(0);
            st.exit(scc);
        }
        assert!(st.is_empty());

        // Direct OverflowIndex unit checks: empty remove/get, overwrite, collision shift, missing remove.
        let mut idx = OverflowIndex::new();
        assert_eq!(idx.get(1), None);
        idx.remove(1);
        idx.grow(8);
        for k in 0u32..24 {
            idx.insert(k, k as usize);
        }
        idx.insert(5, 99);
        assert_eq!(idx.get(5), Some(99));
        idx.remove(9999);
        for k in 0u32..24 {
            idx.remove(k);
            assert_eq!(idx.get(k), None);
        }
        idx.clear();
        assert_eq!(idx.get(0), None);
    }

    #[test]
    fn overflow_index_backward_shift_preserves_colliding_and_wraparound_clusters() {
        let mask = 15usize;
        let find_keys = |target: usize, count: usize| -> Vec<u32> {
            (1u32..100_000)
                .filter(|&k| OverflowIndex::hash_slot(k, mask) == target)
                .take(count)
                .collect()
        };

        // 1. Interior colliding cluster at slot 3: remove head & middle, surviving keys stay reachable.
        let mid_keys = find_keys(3, 4);
        assert_eq!(mid_keys.len(), 4);
        let mut idx = OverflowIndex::new();
        idx.grow(16);
        for (i, &k) in mid_keys.iter().enumerate() {
            idx.insert(k, 100 + i);
        }
        idx.remove(mid_keys[1]);
        assert_eq!(idx.get(mid_keys[1]), None);
        assert_eq!(idx.get(mid_keys[0]), Some(100));
        assert_eq!(idx.get(mid_keys[2]), Some(102));
        assert_eq!(idx.get(mid_keys[3]), Some(103));
        idx.remove(mid_keys[0]);
        assert_eq!(idx.get(mid_keys[0]), None);
        assert_eq!(idx.get(mid_keys[2]), Some(102));
        assert_eq!(idx.get(mid_keys[3]), Some(103));

        // 2. Wrap-around cluster starting at slot 15 -> 0 -> 1 interleaved with a slot-0 key.
        let wrap_keys = find_keys(15, 3);
        let zero_keys = find_keys(0, 2);
        assert_eq!(wrap_keys.len(), 3);
        assert_eq!(zero_keys.len(), 2);
        let mut widx = OverflowIndex::new();
        widx.grow(16);
        widx.insert(wrap_keys[0], 10);
        widx.insert(wrap_keys[1], 11);
        widx.insert(zero_keys[0], 20);
        widx.insert(wrap_keys[2], 12);
        widx.insert(zero_keys[1], 21);

        // Removing the first wrap-around key (slot 15) must shift `wrap_keys[1]` back
        // without stranding `zero_keys[0]`, `wrap_keys[2]`, or `zero_keys[1]`.
        widx.remove(wrap_keys[0]);
        assert_eq!(widx.get(wrap_keys[0]), None);
        assert_eq!(widx.get(wrap_keys[1]), Some(11));
        assert_eq!(widx.get(zero_keys[0]), Some(20));
        assert_eq!(widx.get(wrap_keys[2]), Some(12));
        assert_eq!(widx.get(zero_keys[1]), Some(21));

        widx.remove(zero_keys[0]);
        assert_eq!(widx.get(zero_keys[0]), None);
        assert_eq!(widx.get(wrap_keys[1]), Some(11));
        assert_eq!(widx.get(wrap_keys[2]), Some(12));
        assert_eq!(widx.get(zero_keys[1]), Some(21));
    }

    #[test]
    fn active_scopes_covers_inline_and_overflow_entries() {
        let mut stack = FuelScopeStack::new();
        assert_eq!(stack.active_scopes().count(), 0);
        let total = INLINE_FUEL_DEPTH + 3;
        for i in 0..total {
            let scc = (i as u32) + 1;
            let ptr = 0x1000 + i * 16;
            assert_eq!(stack.enter(scc, ptr), ptr);
        }
        let collected: Vec<(u32, usize)> = stack
            .active_scopes()
            .map(|s| (s.scc_id, s.counter_ptr))
            .collect();
        assert_eq!(collected.len(), total);
        for (i, &(scc, ptr)) in collected.iter().enumerate() {
            assert_eq!(scc, (i as u32) + 1);
            assert_eq!(ptr, 0x1000 + i * 16);
        }
        // Safe `enter` entries are never marked dereferenceable; `enter_live_slot` entries are.
        assert_eq!(stack.active_live_slots().count(), 0);
        let mut live = FuelScopeStack::new();
        assert_eq!(live.enter_live_slot(9, 0x2000), 0x2000);
        assert_eq!(live.active_live_slots().collect::<Vec<_>>(), vec![0x2000]);
    }
}
