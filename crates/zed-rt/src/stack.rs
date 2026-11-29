//! Explicit recursion depth guard and runtime execution context.
//!
//! Native Zed code passes an explicit `*mut RtContext` to runtime entrypoints
//! rather than touching hidden global or thread-local mutable state.

use crate::heap::RtHeap;
use crate::word::{Word, builtin_atom};

/// Default maximum call-frame nesting depth before returning `#stackOverflow`.
pub const DEFAULT_STACK_LIMIT: u32 = 4_096;

/// Explicit recursion depth guard returning `#stackOverflow` instead of crashing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StackGuard {
    depth: u32,
    limit: u32,
    peak: u32,
}

impl Default for StackGuard {
    fn default() -> Self {
        Self::new(DEFAULT_STACK_LIMIT)
    }
}

impl StackGuard {
    /// Creates a new stack guard with the given maximum call depth.
    #[must_use]
    pub const fn new(limit: u32) -> Self {
        Self {
            depth: 0,
            limit,
            peak: 0,
        }
    }

    /// Current active call depth.
    #[must_use]
    pub const fn depth(&self) -> u32 {
        self.depth
    }

    /// Configured maximum call depth.
    #[must_use]
    pub const fn limit(&self) -> u32 {
        self.limit
    }

    /// Peak depth reached during this context's lifetime.
    #[must_use]
    pub const fn peak(&self) -> u32 {
        self.peak
    }

    /// Updates the maximum allowed depth.
    pub fn set_limit(&mut self, limit: u32) {
        self.limit = limit;
    }

    /// Enters one call frame, returning `Err(Word::atom(STACK_OVERFLOW))` if the
    /// configured depth limit would be exceeded.
    pub fn enter(&mut self) -> Result<(), Word> {
        let Some(next) = self.depth.checked_add(1) else {
            return Err(Word::atom(builtin_atom::STACK_OVERFLOW));
        };
        if next > self.limit {
            return Err(Word::atom(builtin_atom::STACK_OVERFLOW));
        }
        self.depth = next;
        if next > self.peak {
            self.peak = next;
        }
        Ok(())
    }

    /// Leaves one call frame (saturating at zero).
    pub fn leave(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    /// Executes `f` inside a guarded frame, ensuring [`Self::leave`] runs on exit.
    pub fn with_frame<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> Result<T, Word> {
        self.enter()?;
        let out = f(self);
        self.leave();
        Ok(out)
    }
}

/// Explicit per-execution runtime context passed to C-ABI `zed_rt_*` functions.
///
/// Contains the precise RC [`RtHeap`] and guarded [`StackGuard`] with zero
/// hidden process-global or thread-local state.
#[derive(Debug, Default)]
pub struct RtContext {
    /// Precise RC heap with Perceus reuse accounting.
    pub heap: RtHeap,
    /// Recursion depth guard.
    pub stack: StackGuard,
}

impl RtContext {
    /// Creates a fresh runtime context with the given recursion depth limit.
    #[must_use]
    pub fn new(stack_limit: u32) -> Self {
        Self {
            heap: RtHeap::new(),
            stack: StackGuard::new(stack_limit),
        }
    }

    /// Creates a fresh runtime context with both a stack limit and heap byte cap.
    #[must_use]
    pub fn with_limits(stack_limit: u32, max_live_bytes: u64) -> Self {
        Self {
            heap: RtHeap::with_memory_limit(max_live_bytes),
            stack: StackGuard::new(stack_limit),
        }
    }
}
