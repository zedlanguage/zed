//! Explicit recursion depth guard and per-execution runtime context.
//!
//! Native Zed code passes an explicit `*mut RtContext` to runtime entrypoints
//! rather than touching hidden global or thread-local mutable state.

use std::fmt;

use crate::heap::RtHeap;
use crate::limits::{LimitTracker, MainLimits};
use crate::ports::RtPortHost;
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
/// Contains the precise RC [`RtHeap`], guarded [`StackGuard`], [`LimitTracker`],
/// and optional capability-enforcing [`RtPortHost`] with zero hidden global or
/// thread-local state.
pub struct RtContext {
    /// Precise RC heap with Perceus reuse accounting.
    pub heap: RtHeap,
    /// Recursion depth guard.
    pub stack: StackGuard,
    /// Deterministic resource limit tracker (`MainLimits`).
    pub limits: LimitTracker,
    ports: Option<Box<dyn RtPortHost>>,
}

impl Default for RtContext {
    fn default() -> Self {
        Self::new(DEFAULT_STACK_LIMIT)
    }
}

impl fmt::Debug for RtContext {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RtContext")
            .field("heap", &self.heap)
            .field("stack", &self.stack)
            .field("limits", &self.limits)
            .field("has_ports", &self.ports.is_some())
            .finish()
    }
}

impl RtContext {
    /// Creates a fresh runtime context with the given recursion depth limit.
    #[must_use]
    pub fn new(stack_limit: u32) -> Self {
        Self {
            heap: RtHeap::new(),
            stack: StackGuard::new(stack_limit),
            limits: LimitTracker::new(MainLimits::unbounded().with_stack_depth(stack_limit)),
            ports: None,
        }
    }

    /// Creates a fresh runtime context with both a stack limit and heap byte cap.
    #[must_use]
    pub fn with_limits(stack_limit: u32, max_live_bytes: u64) -> Self {
        let mut limits = MainLimits::unbounded().with_stack_depth(stack_limit);
        if let Ok(bytes) = usize::try_from(max_live_bytes) {
            limits = limits.with_heap_bytes(bytes);
        }
        Self {
            heap: RtHeap::with_memory_limit(max_live_bytes),
            stack: StackGuard::new(stack_limit),
            limits: LimitTracker::new(limits),
            ports: None,
        }
    }

    /// Creates a fresh runtime context configured from [`MainLimits`].
    #[must_use]
    pub fn with_main_limits(limits: MainLimits) -> Self {
        let heap = match limits.max_heap_bytes {
            Some(bytes) => RtHeap::with_memory_limit(bytes as u64),
            None => RtHeap::new(),
        };
        let stack_limit = limits.max_stack_depth.unwrap_or(DEFAULT_STACK_LIMIT);
        Self {
            heap,
            stack: StackGuard::new(stack_limit),
            limits: LimitTracker::new(limits),
            ports: None,
        }
    }

    /// Attaches a capability-enforcing port host and anchors wall-clock limit tracking.
    #[must_use]
    pub fn with_ports(mut self, host: Box<dyn RtPortHost>) -> Self {
        self.set_ports(host);
        self
    }

    /// Replaces the attached port host and anchors wall-clock tracking at its current clock.
    pub fn set_ports(&mut self, host: Box<dyn RtPortHost>) {
        self.limits.set_start_ns(host.monotonic_ns_unchecked());
        self.ports = Some(host);
    }

    /// Borrowed view of the attached port host, if any.
    #[must_use]
    pub fn ports(&self) -> Option<&dyn RtPortHost> {
        self.ports.as_deref()
    }

    /// Exclusive view of the attached port host, if any.
    #[must_use]
    pub fn ports_mut(&mut self) -> Option<&mut (dyn RtPortHost + 'static)> {
        self.ports.as_deref_mut()
    }

    /// Detaches and returns the attached port host, if any.
    pub fn take_ports(&mut self) -> Option<Box<dyn RtPortHost>> {
        self.ports.take()
    }

    /// Advances step tracking by `delta_steps` and checks all configured [`MainLimits`].
    pub fn check_limits(&mut self, delta_steps: u64) -> Result<(), Word> {
        let now_ns = self.ports.as_ref().map(|h| h.monotonic_ns_unchecked());
        self.limits.tick(
            delta_steps,
            now_ns,
            self.heap.stats().live_bytes,
            self.stack.depth(),
        )
    }
}
