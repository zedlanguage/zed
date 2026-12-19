//! Explicit recursion depth guard and per-execution `*mut RtContext` (no global state).

use std::fmt;
use std::sync::atomic::AtomicBool;
use std::time::Instant;

use crate::cancel_group::CancelToken;
use crate::fuel::FuelScopeStack;
use crate::heap::RtHeap;
use crate::heartbeat::{HeartbeatConfig, HeartbeatError, HeartbeatScheduler};
use crate::limits::{LimitTracker, MainLimits};
use crate::memo::MemoScopeStack;
use crate::persist_store_host::PersistStoreRegistry;
use crate::pmu_port::{PmuError, PmuReading, PmuRegistry};
use crate::ports::RtPortHost;
use crate::rt_compile_hook::RtCompileHost;
use crate::rt_state_ext::{RtPolicyTable, RtStoreTable};
use crate::word::{Word, builtin_atom};

static NEVER_CANCELLED_FLAG: AtomicBool = AtomicBool::new(false);

/// Default maximum call-frame nesting depth before returning `#stackOverflow`.
pub const DEFAULT_STACK_LIMIT: u32 = 4_096;

/// Byte offset of `StackGuard::depth` inside [`RtContext`].
pub const STACK_DEPTH_OFF: usize = 0;
/// Byte offset of `StackGuard::fast_limit` inside [`RtContext`].
pub const STACK_FAST_LIMIT_OFF: usize = 4;
/// Byte offset of `StackGuard::peak` inside [`RtContext`].
pub const STACK_PEAK_OFF: usize = 12;

/// Explicit recursion depth guard returning `#stackOverflow` instead of crashing.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StackGuard {
    depth: u32,
    fast_limit: u32,
    limit: u32,
    peak: u32,
    fast_disabled: bool,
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
            fast_limit: limit,
            limit,
            peak: 0,
            fast_disabled: false,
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
        self.fast_limit = if self.fast_disabled { 0 } else { limit };
    }
    pub(crate) fn set_fast_disabled(&mut self, disabled: bool) {
        self.fast_disabled = disabled;
        self.fast_limit = if disabled { 0 } else { self.limit };
    }
    /// Enters one call frame, returning `Err(Word::atom(STACK_OVERFLOW))` if the
    /// configured depth limit would be exceeded.
    pub fn enter(&mut self) -> Result<(), Word> {
        let next = self
            .depth
            .checked_add(1)
            .filter(|&n| n <= self.limit)
            .ok_or_else(|| Word::atom(builtin_atom::STACK_OVERFLOW))?;
        self.depth = next;
        self.peak = self.peak.max(next);
        Ok(())
    }
    /// Leaves one call frame (saturating at zero).
    pub fn leave(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    /// Executes `f` inside a guarded frame, ensuring [`Self::leave`] runs even if `f`
    /// panics.
    pub fn with_frame<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> Result<T, Word> {
        struct FrameLeaveGuard<'a>(&'a mut StackGuard);
        impl Drop for FrameLeaveGuard<'_> {
            fn drop(&mut self) {
                self.0.leave();
            }
        }
        self.enter()?;
        let guard = FrameLeaveGuard(self);
        let out = f(guard.0);
        drop(guard);
        Ok(out)
    }
}

/// Type-erased subsystem slot so [`RtContext`]'s `Drop` does not statically
/// anchor unused optional subsystems into AOT binaries under `--gc-sections`.
pub(crate) trait ErasedSubsystem<T> {
    fn as_ref_val(&self) -> &T;
    fn as_mut_val(&mut self) -> &mut T;
}
struct SubsystemBox<T>(T);
impl<T> ErasedSubsystem<T> for SubsystemBox<T> {
    fn as_ref_val(&self) -> &T {
        &self.0
    }
    fn as_mut_val(&mut self) -> &mut T {
        &mut self.0
    }
}
pub(crate) type ParFoldSchedSlot = Option<Box<dyn ErasedSubsystem<(usize, HeartbeatScheduler)>>>;

/// Explicit per-execution runtime context passed to C-ABI `zed_rt_*` functions.
///
/// Contains the precise RC [`RtHeap`], guarded [`StackGuard`], [`LimitTracker`],
/// and optional capability-enforcing [`RtPortHost`] with zero hidden global or
/// thread-local state.
#[repr(C)]
pub struct RtContext {
    /// Recursion depth guard (pinned at offset `0` for inline `stack_enter`/`stack_leave`).
    pub stack: StackGuard,
    /// Precise RC heap with Perceus reuse accounting.
    pub heap: RtHeap,
    /// Deterministic resource limit tracker (`MainLimits`).
    pub limits: LimitTracker,
    /// Active `@fuel(n)` SCC scope stack for re-entrant closure/callback calls.
    pub fuel: FuelScopeStack,
    /// Per-context capability-gated hardware PMU handle registry (zero global state).
    pub pmu: PmuRegistry,
    /// Scoped `@memoizationArena` stack for compiled `@memoized` functions.
    pub memo: MemoScopeStack,
    cancel_token: Option<CancelToken>,
    ports: Option<Box<dyn RtPortHost>>,
    stores: Option<Box<dyn ErasedSubsystem<RtStoreTable>>>,
    policies: Option<Box<dyn ErasedSubsystem<RtPolicyTable>>>,
    ffi: Option<Box<dyn ErasedSubsystem<crate::ffi_runtime::FfiRuntimeState>>>,
    dbsp: Option<Box<dyn ErasedSubsystem<crate::abi_dbsp_ops::DbspRegistry>>>,
    persist_stores: Option<Box<dyn ErasedSubsystem<PersistStoreRegistry>>>,
    rpc_client: Option<Box<dyn crate::abi_rpc_split::RtRpcClient>>,
    rt_compile_host: Option<Box<dyn RtCompileHost>>,
    started: Instant,
    par_fold_workers: Option<u32>,
    pub(crate) par_fold_sched: ParFoldSchedSlot,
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
            .field("pmu", &self.pmu)
            .field("has_cancel_token", &self.cancel_token.is_some())
            .field("has_ports", &self.ports.is_some())
            .field("par_fold_workers", &self.par_fold_workers)
            .field("has_ffi", &self.ffi.is_some())
            .field("has_rt_compile_host", &self.rt_compile_host.is_some())
            .field("has_persist_stores", &self.persist_stores.is_some())
            .finish()
    }
}

impl RtContext {
    /// Creates a fresh runtime context with the given recursion depth limit.
    #[must_use]
    pub fn new(stack_limit: u32) -> Self {
        Self::with_main_limits(MainLimits::unbounded().with_stack_depth(stack_limit))
    }

    /// Creates a fresh runtime context with both a stack limit and heap byte cap.
    #[must_use]
    pub fn with_limits(stack_limit: u32, max_live_bytes: u64) -> Self {
        let mut main_limits = MainLimits::unbounded().with_stack_depth(stack_limit);
        if let Ok(bytes) = usize::try_from(max_live_bytes) {
            main_limits = main_limits.with_heap_bytes(bytes);
        }
        let mut ctx = Self::with_main_limits(main_limits);
        let poison = ctx.heap.assert_unique_poison();
        ctx.heap = RtHeap::with_memory_limit(max_live_bytes);
        ctx.heap.set_assert_unique_poison(poison);
        ctx
    }

    /// Creates a fresh runtime context configured from [`MainLimits`].
    #[must_use]
    pub fn with_main_limits(main_limits: MainLimits) -> Self {
        let mut heap = main_limits
            .max_heap_bytes
            .map_or_else(RtHeap::new, |b| RtHeap::with_memory_limit(b as u64));
        heap.set_assert_unique_poison(crate::heap::heap_unique_drop::env_assert_unique_enabled());
        let stack_limit = main_limits.max_stack_depth.unwrap_or(DEFAULT_STACK_LIMIT);
        let mut limits = LimitTracker::new(main_limits);
        limits.set_start_ns(0);
        Self {
            heap,
            stack: StackGuard::new(stack_limit),
            limits,
            fuel: FuelScopeStack::new(),
            pmu: PmuRegistry::new(),
            memo: MemoScopeStack::new(),
            cancel_token: None,
            ports: None,
            stores: None,
            policies: None,
            ffi: None,
            dbsp: None,
            persist_stores: None,
            rpc_client: None,
            rt_compile_host: None,
            started: Instant::now(),
            par_fold_workers: None,
            par_fold_sched: None,
        }
    }

    /// Returns the explicit parallel-fold worker override configured on this context, if any.
    #[must_use]
    pub const fn par_fold_workers(&self) -> Option<u32> {
        self.par_fold_workers
    }

    /// Configures an explicit parallel-fold worker count on this context (`None` restores
    /// `ZED_RT_WORKERS` / bounded automatic selection) and returns the previous override.
    pub fn set_par_fold_workers(&mut self, workers: Option<u32>) -> Option<u32> {
        std::mem::replace(&mut self.par_fold_workers, workers)
    }

    /// Returns a reusable [`HeartbeatScheduler`] configured for `workers` threads,
    /// shutting down any differently-sized cached pool cleanly (zero process globals).
    pub(crate) fn ensure_par_fold_scheduler(
        cache: &mut ParFoldSchedSlot,
        workers: usize,
    ) -> Result<&HeartbeatScheduler, HeartbeatError> {
        if cache
            .as_deref()
            .is_some_and(|s| s.as_ref_val().0 != workers)
        {
            *cache = None;
        }
        match cache {
            Some(slot) => Ok(&slot.as_ref_val().1),
            slot @ None => {
                let sched = HeartbeatScheduler::new(HeartbeatConfig::with_workers(workers))?;
                let boxed: Box<dyn ErasedSubsystem<(usize, HeartbeatScheduler)>> =
                    Box::new(SubsystemBox((workers, sched)));
                Ok(&slot.insert(boxed).as_ref_val().1)
            }
        }
    }

    /// Lazily initializes and mutably borrows the per-context DBSP handle table.
    pub(crate) fn dbsp_mut(&mut self) -> &mut crate::abi_dbsp_ops::DbspRegistry {
        self.dbsp
            .get_or_insert_with(|| Box::new(SubsystemBox(crate::abi_dbsp_ops::DbspRegistry::new())))
            .as_mut_val()
    }

    /// Borrows the per-context DBSP handle table if any DBSP handle was allocated.
    #[inline]
    #[must_use]
    pub(crate) fn dbsp_ref(&self) -> Option<&crate::abi_dbsp_ops::DbspRegistry> {
        self.dbsp.as_deref().map(ErasedSubsystem::as_ref_val)
    }

    /// Lazily initializes and mutably borrows the per-context persistent store registry.
    pub(crate) fn persist_stores_mut(&mut self) -> &mut PersistStoreRegistry {
        self.persist_stores
            .get_or_insert_with(|| Box::new(SubsystemBox(PersistStoreRegistry::new())))
            .as_mut_val()
    }

    /// Attaches a capability-gated runtime `compile(...)` host (`R7-01/rt-compile`).
    pub fn set_rt_compile_host(&mut self, host: Box<dyn RtCompileHost>) {
        self.rt_compile_host = Some(host);
    }

    /// Detaches and returns the attached runtime `compile(...)` host, if any.
    pub fn take_rt_compile_host(&mut self) -> Option<Box<dyn RtCompileHost>> {
        self.rt_compile_host.take()
    }
    /// Returns the active cooperative [`CancelToken`] attached to this context, if any.
    #[must_use]
    pub fn cancel_token(&self) -> Option<&CancelToken> {
        self.cancel_token.as_ref()
    }

    /// Replaces the active cooperative [`CancelToken`] attached to this context,
    /// returning the previous token (if any).
    pub fn set_cancel_token(&mut self, token: Option<CancelToken>) -> Option<CancelToken> {
        self.stack.set_fast_disabled(token.is_some());
        std::mem::replace(&mut self.cancel_token, token)
    }

    /// Returns `true` iff an attached [`CancelToken`] has been cancelled (`O(1)`, lock-free).
    #[inline]
    #[must_use]
    pub fn is_cancelled(&self) -> bool {
        self.cancel_token
            .as_ref()
            .is_some_and(CancelToken::is_cancelled)
    }

    /// Returns a pointer to the active `AtomicBool` cancellation flag (`u8`),
    /// or a static `false` flag when no cancel token is attached.
    #[inline]
    #[must_use]
    pub(crate) fn cancel_flag_ptr(&self) -> *const u8 {
        let flag = self
            .cancel_token
            .as_ref()
            .map_or(&NEVER_CANCELLED_FLAG, CancelToken::atomic_flag);
        std::ptr::from_ref(flag).cast::<u8>()
    }

    /// Attaches a capability-enforcing port host and anchors wall-clock limit tracking.
    #[must_use]
    pub fn with_ports(mut self, host: Box<dyn RtPortHost>) -> Self {
        self.set_ports(host);
        self
    }

    /// Replaces the attached port host and anchors wall-clock tracking cleanly.
    ///
    /// Preserves already-accumulated elapsed time when swapping away from an active
    /// port host.
    pub fn set_ports(&mut self, host: Box<dyn RtPortHost>) {
        let next_start = host.monotonic_ns_unchecked();
        if let Some(prev) = &self.ports {
            self.limits
                .reanchor_clock(next_start, prev.monotonic_ns_unchecked());
        } else {
            self.limits.set_start_ns(next_start);
        }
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

    /// Returns a mutable reference to the lazily initialized transactional store table.
    pub fn stores_mut(&mut self) -> &mut RtStoreTable {
        self.stores
            .get_or_insert_with(|| Box::new(SubsystemBox(RtStoreTable::default())))
            .as_mut_val()
    }

    /// Returns a mutable reference to the lazily initialized port resilience policy table.
    pub fn policies_mut(&mut self) -> &mut RtPolicyTable {
        self.policies
            .get_or_insert_with(|| Box::new(SubsystemBox(RtPolicyTable::default())))
            .as_mut_val()
    }

    /// Detaches and returns the attached port host, if any, carrying over its elapsed
    /// wall-clock budget into the fallback monotonic clock.
    ///
    /// No-op when no port host is attached (never resets fallback elapsed time).
    pub fn take_ports(&mut self) -> Option<Box<dyn RtPortHost>> {
        let old = self.ports.take()?;
        let prior_now = old.monotonic_ns_unchecked();
        self.started = Instant::now();
        self.limits.reanchor_clock(0, prior_now);
        Some(old)
    }

    /// Borrowed view of lazily initialized FFI runtime state, if any FFI calls ran.
    #[must_use]
    pub fn ffi(&self) -> Option<&crate::ffi_runtime::FfiRuntimeState> {
        self.ffi.as_deref().map(ErasedSubsystem::as_ref_val)
    }

    /// Lazily initializes and returns mutable access to per-context FFI runtime state.
    pub fn ffi_mut(&mut self) -> &mut crate::ffi_runtime::FfiRuntimeState {
        self.ffi
            .get_or_insert_with(|| {
                Box::new(SubsystemBox(crate::ffi_runtime::FfiRuntimeState::new()))
            })
            .as_mut_val()
    }

    /// Attaches an explicit auto-split RPC client transport (loopback TCP or pipe).
    pub fn set_rpc_client(&mut self, client: Box<dyn crate::abi_rpc_split::RtRpcClient>) {
        self.rpc_client = Some(client);
    }
    /// Exclusive view of the attached auto-split RPC client transport, if any.
    #[must_use]
    pub fn rpc_client_mut(
        &mut self,
    ) -> Option<&mut (dyn crate::abi_rpc_split::RtRpcClient + 'static)> {
        self.rpc_client.as_deref_mut()
    }
    /// Detaches and returns the attached auto-split RPC client transport, if any.
    pub fn take_rpc_client(&mut self) -> Option<Box<dyn crate::abi_rpc_split::RtRpcClient>> {
        self.rpc_client.take()
    }
    /// Advances step tracking by `delta_steps` and checks all configured [`MainLimits`].
    pub fn check_limits(&mut self, delta_steps: u64) -> Result<(), Word> {
        let now_ns = Some(match &self.ports {
            Some(h) => h.monotonic_ns_unchecked(),
            None => u64::try_from(self.started.elapsed().as_nanos()).unwrap_or(u64::MAX),
        });
        self.limits.tick(
            delta_steps,
            now_ns,
            self.heap.stats().live_bytes,
            self.stack.depth(),
        )
    }

    /// Returns `true` iff this context's attached port host explicitly grants `PortCaps::pmu`.
    #[inline]
    #[must_use]
    pub fn has_pmu_cap(&self) -> bool {
        self.ports.as_ref().is_some_and(|h| h.caps().pmu)
    }
    fn require_pmu_cap(&self) -> Result<(), PmuError> {
        self.has_pmu_cap()
            .then_some(())
            .ok_or(PmuError::Unavailable)
    }
    /// Opens a capability-gated hardware PMU instruction counter on this context.
    pub fn pmu_open(&mut self) -> Result<i64, PmuError> {
        self.require_pmu_cap()?;
        self.pmu.open()
    }
    /// Resets and enables PMU counter `handle` after verifying `PortCaps::pmu`.
    pub fn pmu_start(&mut self, handle: i64) -> Result<(), PmuError> {
        self.require_pmu_cap()?;
        self.pmu.start(handle)
    }
    /// Disables and reads validated `(count, time_enabled, time_running)` from `handle`.
    pub fn pmu_stop_read(&mut self, handle: i64) -> Result<PmuReading, PmuError> {
        self.require_pmu_cap()?;
        self.pmu.stop_read(handle)
    }
    /// Closes PMU counter `handle` idempotently after verifying `PortCaps::pmu`.
    pub fn pmu_close(&mut self, handle: i64) -> Result<(), PmuError> {
        self.require_pmu_cap()?;
        self.pmu.close(handle)
    }
    /// Returns cumulative allocated heap bytes after verifying `PortCaps::pmu`.
    pub fn heap_alloc_bytes(&self) -> Result<u64, PmuError> {
        self.require_pmu_cap()?;
        Ok(self.heap.total_alloc_bytes())
    }
    /// Returns live RC heap object count after verifying `PortCaps::pmu`.
    pub fn heap_live_objects(&self) -> Result<u64, PmuError> {
        self.require_pmu_cap()?;
        Ok(self.heap.live_objects())
    }
}

const _: () = {
    assert!(
        std::mem::offset_of!(RtContext, stack) == 0
            && std::mem::offset_of!(StackGuard, depth) == STACK_DEPTH_OFF
            && std::mem::offset_of!(StackGuard, fast_limit) == STACK_FAST_LIMIT_OFF
            && std::mem::offset_of!(StackGuard, peak) == STACK_PEAK_OFF
    );
};
