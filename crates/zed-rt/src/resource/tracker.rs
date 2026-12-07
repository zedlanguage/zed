//! Lock-free conservation accounting (`ResourceTracker`) and factory registry
//! (`ResourceRegistry`) for Perceus-managed resources (`design/05-09 §1.1`).

#![forbid(unsafe_code)]

use std::fmt;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, PoisonError};

use crate::resource::drop_queue::ErasedManagedHandle;
use crate::resource::{FailureAtom, ManagedResource, ManagedResourceId, ResourceSpec};

/// Lifecycle event recorded when [`ResourceTracker::with_event_log`] is enabled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceEventKind {
    /// Resource was initialized via [`ResourceSpec::init`].
    Init,
    /// Resource received an error notification via [`ResourceSpec::on_error`].
    OnError(FailureAtom),
    /// Physical [`ResourceSpec::close`] ran exactly once.
    PhysicalClose,
    /// Subsequent idempotent `close()` was suppressed by the `closed` latch.
    IdempotentNoopClose,
}

/// Ordered telemetry event recorded by [`ResourceTracker::with_event_log`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ResourceEvent {
    /// Identifier of the resource instance.
    pub id: ManagedResourceId,
    /// Static resource type name from [`ResourceSpec::TYPE_NAME`].
    pub type_name: &'static str,
    /// Lifecycle transition kind.
    pub kind: ResourceEventKind,
}

struct TrackerInner {
    next_id: AtomicU64,
    init_count: AtomicU64,
    open_resources: AtomicU64,
    physical_close_count: AtomicU64,
    noop_close_count: AtomicU64,
    on_error_count: AtomicU64,
    on_error_close_count: AtomicU64,
    events: Option<Mutex<Vec<ResourceEvent>>>,
}

/// Cloneable zero-leak conservation tracker for Perceus-managed resources.
///
/// Default counter-only instances perform strictly `O(1)` lock-free atomic
/// updates with zero heap allocations on every hot-path hook.
#[derive(Clone)]
pub struct ResourceTracker {
    inner: Arc<TrackerInner>,
}

impl Default for ResourceTracker {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for ResourceTracker {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ResourceTracker")
            .field("init_count", &self.init_count())
            .field("open_resources", &self.open_resources())
            .field("physical_close_count", &self.physical_close_count())
            .field(
                "idempotent_noop_close_count",
                &self.idempotent_noop_close_count(),
            )
            .field("on_error_count", &self.on_error_count())
            .field("on_error_close_count", &self.on_error_close_count())
            .finish()
    }
}

impl ResourceTracker {
    /// Creates a fast zero-allocation counter-only conservation tracker.
    #[must_use]
    pub fn new() -> Self {
        Self::build(false)
    }

    /// Creates a conservation tracker that also captures an ordered event log
    /// for verifying reverse-dependency teardown and non-closing `on_error`.
    #[must_use]
    pub fn with_event_log() -> Self {
        Self::build(true)
    }

    fn build(record_events: bool) -> Self {
        Self {
            inner: Arc::new(TrackerInner {
                next_id: AtomicU64::new(1),
                init_count: AtomicU64::new(0),
                open_resources: AtomicU64::new(0),
                physical_close_count: AtomicU64::new(0),
                noop_close_count: AtomicU64::new(0),
                on_error_count: AtomicU64::new(0),
                on_error_close_count: AtomicU64::new(0),
                events: record_events.then(|| Mutex::new(Vec::new())),
            }),
        }
    }

    /// Total resources initialized through this tracker.
    #[must_use]
    pub fn init_count(&self) -> u64 {
        self.inner.init_count.load(Ordering::Acquire)
    }

    /// Number of resources currently open (initialized and not yet physically closed).
    #[must_use]
    pub fn open_resources(&self) -> u64 {
        self.inner.open_resources.load(Ordering::Acquire)
    }

    /// Total number of physical [`ResourceSpec::close`] executions observed.
    #[must_use]
    pub fn physical_close_count(&self) -> u64 {
        self.inner.physical_close_count.load(Ordering::Acquire)
    }

    /// Total number of idempotent duplicate `close` calls suppressed by the latch.
    #[must_use]
    pub fn idempotent_noop_close_count(&self) -> u64 {
        self.inner.noop_close_count.load(Ordering::Acquire)
    }

    /// Total number of [`ResourceSpec::on_error`] invocations observed.
    #[must_use]
    pub fn on_error_count(&self) -> u64 {
        self.inner.on_error_count.load(Ordering::Acquire)
    }

    /// Number of `on_error` invocations that triggered a custom early physical close.
    #[must_use]
    pub fn on_error_close_count(&self) -> u64 {
        self.inner.on_error_close_count.load(Ordering::Acquire)
    }

    /// Returns `true` iff every initialized resource has been closed exactly once
    /// (`open_resources() == 0 && physical_close_count() == init_count()`).
    #[must_use]
    pub fn is_conserved(&self) -> bool {
        self.open_resources() == 0 && self.physical_close_count() == self.init_count()
    }

    /// Returns a cloned snapshot of recorded lifecycle events (empty unless
    /// created with [`Self::with_event_log`]).
    #[must_use]
    pub fn events(&self) -> Vec<ResourceEvent> {
        match &self.inner.events {
            Some(log) => log.lock().unwrap_or_else(PoisonError::into_inner).clone(),
            None => Vec::new(),
        }
    }

    pub(crate) fn record_init(&self, type_name: &'static str) -> ManagedResourceId {
        let id = ManagedResourceId(self.inner.next_id.fetch_add(1, Ordering::Relaxed));
        self.inner.init_count.fetch_add(1, Ordering::AcqRel);
        self.inner.open_resources.fetch_add(1, Ordering::AcqRel);
        self.push_event(id, type_name, ResourceEventKind::Init);
        id
    }

    pub(crate) fn record_on_error(
        &self,
        id: ManagedResourceId,
        type_name: &'static str,
        err: FailureAtom,
    ) {
        self.inner.on_error_count.fetch_add(1, Ordering::AcqRel);
        self.push_event(id, type_name, ResourceEventKind::OnError(err));
    }

    pub(crate) fn record_on_error_close(&self) {
        self.inner
            .on_error_close_count
            .fetch_add(1, Ordering::AcqRel);
    }

    pub(crate) fn record_physical_close(&self, id: ManagedResourceId, type_name: &'static str) {
        self.inner.open_resources.fetch_sub(1, Ordering::AcqRel);
        self.inner
            .physical_close_count
            .fetch_add(1, Ordering::AcqRel);
        self.push_event(id, type_name, ResourceEventKind::PhysicalClose);
    }

    pub(crate) fn record_noop_close(&self, id: ManagedResourceId, type_name: &'static str) {
        self.inner.noop_close_count.fetch_add(1, Ordering::AcqRel);
        self.push_event(id, type_name, ResourceEventKind::IdempotentNoopClose);
    }

    #[inline]
    fn push_event(&self, id: ManagedResourceId, type_name: &'static str, kind: ResourceEventKind) {
        if let Some(log) = &self.inner.events {
            log.lock()
                .unwrap_or_else(PoisonError::into_inner)
                .push(ResourceEvent {
                    id,
                    type_name,
                    kind,
                });
        }
    }
}

/// High-level Perceus resource factory pairing [`ResourceSpec`] acquisition
/// with a shared [`ResourceTracker`].
#[derive(Clone, Debug, Default)]
pub struct ResourceRegistry {
    tracker: ResourceTracker,
}

impl ResourceRegistry {
    /// Creates a registry with a fast counter-only [`ResourceTracker`].
    #[must_use]
    pub fn new() -> Self {
        Self {
            tracker: ResourceTracker::new(),
        }
    }

    /// Creates a registry backed by an event-logging [`ResourceTracker`].
    #[must_use]
    pub fn with_event_log() -> Self {
        Self {
            tracker: ResourceTracker::with_event_log(),
        }
    }

    /// Returns the shared [`ResourceTracker`].
    #[must_use]
    pub const fn tracker(&self) -> &ResourceTracker {
        &self.tracker
    }

    /// Current number of open managed resources.
    #[must_use]
    pub fn open_resources(&self) -> u64 {
        self.tracker.open_resources()
    }

    /// Returns `true` iff every acquired resource has been closed exactly once.
    #[must_use]
    pub fn is_conserved(&self) -> bool {
        self.tracker.is_conserved()
    }

    /// Acquires a new managed resource via [`ResourceSpec::init`].
    pub fn acquire<R, Cfg, E, S>(&self, cfg: Cfg) -> Result<ManagedResource<R>, E>
    where
        R: Send + Sync + 'static,
        S: ResourceSpec<R, Cfg, E>,
    {
        ManagedResource::acquire_with_deps::<Cfg, E, S>(cfg, Vec::new(), Some(self.tracker.clone()))
    }

    /// Acquires a new managed resource retaining parent dependency handles `deps`.
    ///
    /// Because dependencies must already exist at acquisition time, the resource
    /// dependency graph is acyclic by construction and closes in strict reverse
    /// dependency order via the iterative `ResourceDropQueue`.
    pub fn acquire_with_deps<R, Cfg, E, S>(
        &self,
        cfg: Cfg,
        deps: Vec<ErasedManagedHandle>,
    ) -> Result<ManagedResource<R>, E>
    where
        R: Send + Sync + 'static,
        S: ResourceSpec<R, Cfg, E>,
    {
        ManagedResource::acquire_with_deps::<Cfg, E, S>(cfg, deps, Some(self.tracker.clone()))
    }
}
