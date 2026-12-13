//! Scoped `@memoizationArena` lifecycle manager attached to [`crate::RtContext`]
//! (`R5-02b/fact-cache`, `design/05-05 §4.2`).
//!
//! Zero heap allocation on construction and zero cost when `@memoized` is unused.
//! Supports nested scopes so top-level `zed_entry_*` wrappers automatically
//! reclaim cached heap values before `live_objects() == 0` checks while callers
//! holding an explicit outer scope can keep entries warm across calls.

use std::fmt;

use crate::heap::RtHeap;
use crate::memo::{ArenaPolicy, MemoArena, MemoError, MemoLimits, MemoStats};

/// Per-execution scoped `@memoizationArena` attached to [`crate::RtContext`].
#[derive(Default)]
pub struct MemoScopeStack {
    arena: MemoArena,
    depth: u32,
    epoch: u64,
}

impl fmt::Debug for MemoScopeStack {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MemoScopeStack")
            .field("depth", &self.depth)
            .field("epoch", &self.epoch)
            .field("stats", &self.arena.stats())
            .finish()
    }
}

impl MemoScopeStack {
    /// Creates an inactive, zero-allocation memo scope stack.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            arena: MemoArena::new(),
            depth: 0,
            epoch: 0,
        }
    }

    /// Creates an inactive memo scope stack with explicit limits and drop policy.
    #[must_use]
    pub const fn with_config(limits: MemoLimits, policy: ArenaPolicy) -> Self {
        Self {
            arena: MemoArena::with_config(limits, policy),
            depth: 0,
            epoch: 0,
        }
    }

    /// Enters one `@memoizationArena` scope (nesting depth `depth += 1`).
    #[inline]
    pub fn enter_scope(&mut self) {
        self.depth = self.depth.saturating_add(1);
    }

    /// Exits one `@memoizationArena` scope, reclaiming all cached heap values
    /// into `heap` when the outermost scope closes (`depth` reaches `0`).
    pub fn exit_scope(&mut self, heap: &mut RtHeap) -> Result<usize, MemoError> {
        if self.depth == 0 {
            return Ok(0);
        }
        self.depth -= 1;
        if self.depth == 0 {
            let released = self.arena.release_all(heap)?;
            self.epoch = self.epoch.saturating_add(1);
            return Ok(released);
        }
        Ok(0)
    }

    /// Returns the active scope nesting depth (`0` when inactive).
    #[inline]
    #[must_use]
    pub const fn depth(&self) -> u32 {
        self.depth
    }

    /// Returns `true` iff at least one `@memoizationArena` scope is open.
    #[inline]
    #[must_use]
    pub const fn is_active(&self) -> bool {
        self.depth > 0
    }

    /// Returns the monotonic scope epoch counter.
    #[inline]
    #[must_use]
    pub const fn epoch(&self) -> u64 {
        self.epoch
    }

    /// Borrows the backing [`MemoArena`].
    #[inline]
    #[must_use]
    pub const fn arena(&self) -> &MemoArena {
        &self.arena
    }

    /// Mutably borrows the backing [`MemoArena`].
    #[inline]
    #[must_use]
    pub fn arena_mut(&mut self) -> &mut MemoArena {
        &mut self.arena
    }

    /// Returns cumulative telemetry counters (preserved across scope teardown).
    #[inline]
    #[must_use]
    pub const fn stats(&self) -> MemoStats {
        self.arena.stats()
    }

    /// Unconditionally clears all cached entries and resets nesting depth to `0`.
    pub fn release_all(&mut self, heap: &mut RtHeap) -> Result<usize, MemoError> {
        let released = self.arena.release_all(heap)?;
        self.depth = 0;
        self.epoch = self.epoch.saturating_add(1);
        Ok(released)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::memo::{FactAddr, FactDomain, FactHasher};

    #[test]
    fn memo_scope_stack_nested_lifecycle_and_zero_leak_teardown() {
        let mut heap = RtHeap::new();
        let mut stack = MemoScopeStack::with_config(
            MemoLimits::unbounded().with_max_entries(16),
            ArenaPolicy::CryptoWipeOnDrop,
        );
        assert!(!stack.is_active());
        assert_eq!(stack.depth(), 0);
        assert_eq!(stack.epoch(), 0);
        assert_eq!(stack.exit_scope(&mut heap), Ok(0));
        assert!(format!("{stack:?}").contains("MemoScopeStack"));

        stack.enter_scope();
        stack.enter_scope();
        assert!(stack.is_active());
        assert_eq!(stack.depth(), 2);

        let mut h = FactHasher::new(FactDomain::FactAddr);
        h.write_u64(42);
        let key = h.finish();
        let val = heap
            .alloc_rope_str_owned("cached-heap-entry-value")
            .expect("alloc rope");
        let ep = stack.epoch();
        assert!(stack.arena_mut().insert(&heap, key, val, ep).is_ok());
        assert_eq!(heap.live_objects(), 1);
        assert_eq!(stack.arena().len(), 1);

        // Inner scope exit keeps entries warm for outer scope.
        assert_eq!(stack.exit_scope(&mut heap), Ok(0));
        assert_eq!(stack.depth(), 1);
        assert_eq!(heap.live_objects(), 1);

        // Outer scope exit reclaims everything deterministically.
        assert_eq!(stack.exit_scope(&mut heap), Ok(1));
        assert_eq!(stack.depth(), 0);
        assert!(!stack.is_active());
        assert_eq!(stack.epoch(), 1);
        assert_eq!(heap.live_objects(), 0);
        assert_eq!(stack.stats().inserts, 1);
        assert_eq!(stack.stats().entries, 0);

        // Explicit release_all resets depth even when nested.
        stack.enter_scope();
        let val2 = heap.alloc_rope_str_owned("again").expect("alloc rope 2");
        assert!(
            stack
                .arena_mut()
                .insert(&heap, FactAddr::ZERO, val2, 1)
                .is_ok()
        );
        assert_eq!(stack.release_all(&mut heap), Ok(1));
        assert_eq!(stack.depth(), 0);
        assert_eq!(heap.live_objects(), 0);
    }
}
