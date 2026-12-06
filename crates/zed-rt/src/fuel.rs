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

/// Fixed-inline (up to [`INLINE_FUEL_DEPTH`] nested SCCs) active fuel scope stack
/// with zero heap allocation on construction and in steady-state execution.
#[derive(Clone, Debug)]
pub struct FuelScopeStack {
    inline: [FuelScope; INLINE_FUEL_DEPTH],
    inline_len: usize,
    overflow: Vec<FuelScope>,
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
            inline: [FuelScope {
                scc_id: 0,
                counter_ptr: 0,
            }; INLINE_FUEL_DEPTH],
            inline_len: 0,
            overflow: Vec::new(),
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
            Some(last)
        } else if self.inline_len > 0 {
            Some(self.inline[self.inline_len - 1])
        } else {
            None
        }
    }

    /// Enters a fueled SCC trampoline with its local `stack_slot_ptr`.
    ///
    /// Matches `zed-kernel::eval_fuel` 1-to-1:
    /// - If the top active scope already belongs to `scc_id`, reuses it without
    ///   pushing and returns its existing `counter_ptr` (`!= stack_slot_ptr`).
    /// - Otherwise pushes `(scc_id, stack_slot_ptr)` and returns `stack_slot_ptr`.
    pub fn enter(&mut self, scc_id: u32, stack_slot_ptr: usize) -> usize {
        if let Some(top) = self.top()
            && top.scc_id == scc_id
        {
            return top.counter_ptr;
        }
        let scope = FuelScope {
            scc_id,
            counter_ptr: stack_slot_ptr,
        };
        if self.inline_len < INLINE_FUEL_DEPTH {
            self.inline[self.inline_len] = scope;
            self.inline_len += 1;
        } else {
            self.overflow.push(scope);
        }
        stack_slot_ptr
    }

    /// Pops the top active fuel scope if it matches `scc_id`.
    pub fn exit(&mut self, scc_id: u32) {
        if let Some(last) = self.overflow.last() {
            if last.scc_id == scc_id {
                self.overflow.pop();
            }
            return;
        }
        if self.inline_len > 0 && self.inline[self.inline_len - 1].scc_id == scc_id {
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

        // Nested distinct SCC pushes above; mismatched exit leaves it intact.
        assert_eq!(st.enter(2, 0x3000), 0x3000);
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

        // Deep nesting beyond INLINE_FUEL_DEPTH spills cleanly to Vec and unwinds.
        let total = INLINE_FUEL_DEPTH + 5;
        for i in 0..total {
            let scc = u32::try_from(i).unwrap_or(0);
            let ptr = 0x1_0000 + i * 16;
            assert_eq!(st.enter(scc, ptr), ptr);
            assert_eq!(st.enter(scc, ptr + 8), ptr);
        }
        assert_eq!(st.len(), total);
        st.exit(999);
        assert_eq!(st.len(), total);
        for i in (0..total).rev() {
            let scc = u32::try_from(i).unwrap_or(0);
            st.exit(scc);
        }
        assert!(st.is_empty());
    }
}
