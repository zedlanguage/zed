//! Universal Perceus-managed resource lifecycles (`PerceusResource`,
//! `ResourceSpec`, `ManagedResource`, `ResourceTracker`, `ResourceRegistry`)
//! (`design/05-09 §1`).
//!
//! Any built-in or user-defined resource type `R` participates in exact Perceus
//! reference counting by supplying a [`ResourceSpec`]:
//! - `init(cfg) -> Result<R, E>` acquires the handle.
//! - `on_error(&R, FailureAtom)` performs error-path annotation/rollback and
//!   **does NOT close by default** (`ON_ERROR_CLOSES == false`), keeping shared
//!   and nested holders safe.
//! - `close(R)` is **`idempotentWrite == true` by default** wrapped in an atomic
//!   `closed` latch (`close_once`), so explicit early `close()`, custom closing
//!   `on_error`, and final Perceus `rc == 0` drops always invoke physical close
//!   strictly once (`physical_close_count == init_count`).

#![forbid(unsafe_code)]

pub mod drop_queue;
pub mod tracker;

use std::fmt;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, PoisonError, RwLock};

use thiserror::Error;

pub use crate::resource::drop_queue::{
    ErasedManagedHandle, ErasedResourceNode, ResourceDropQueueStats, drop_queue_stats,
};
pub use crate::resource::tracker::{
    ResourceEvent, ResourceEventKind, ResourceRegistry, ResourceTracker,
};
use crate::word::{Word, builtin_atom};

static UNTRACKED_NEXT_ID: AtomicU64 = AtomicU64::new(1);

/// Unique identifier for a Perceus-managed resource instance.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ManagedResourceId(pub u64);

/// Failure atom delivered to [`ResourceSpec::on_error`] during error unwinding.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FailureAtom {
    /// Canonical atom name without leading `#` (e.g. `"timeout"`, `"ioError"`).
    pub tag: &'static str,
    /// Optional built-in atom code aligned with [`crate::word::builtin_atom`].
    pub code: u32,
}

impl FailureAtom {
    /// Canonical `#timeout` failure atom.
    #[must_use]
    pub const fn timeout() -> Self {
        Self {
            tag: "timeout",
            code: builtin_atom::TIMEOUT,
        }
    }

    /// Canonical `#ioLost` / I/O failure atom.
    #[must_use]
    pub const fn io_lost() -> Self {
        Self {
            tag: "ioLost",
            code: builtin_atom::IO_LOST,
        }
    }

    /// Canonical `#contractMismatch` failure atom.
    #[must_use]
    pub const fn contract_mismatch() -> Self {
        Self {
            tag: "contractMismatch",
            code: builtin_atom::CONTRACT_MISMATCH,
        }
    }

    /// User-defined failure atom tag and numeric code.
    #[must_use]
    pub const fn custom(tag: &'static str, code: u32) -> Self {
        Self { tag, code }
    }

    /// Encodes this atom's code as an inline runtime [`Word`].
    #[must_use]
    pub const fn to_word(self) -> Word {
        Word::atom(self.code)
    }
}

/// Static contract metadata for a [`ResourceSpec`] implementation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ResourceHookMeta {
    /// Static resource type name (e.g. `"TrackedFd"`, `"SpillFileSlice"`, `"DbTxn"`).
    pub type_name: &'static str,
    /// Whether `on_error` requests early resource closure (normative default: `false`).
    pub on_error_closes: bool,
    /// Whether `close` is idempotent (`idempotentWrite == true`; normative default: `true`).
    pub close_idempotent_write: bool,
}

impl ResourceHookMeta {
    pub(crate) const DEFAULT_EMPTY: Self = Self {
        type_name: "<released>",
        on_error_closes: false,
        close_idempotent_write: true,
    };

    /// Extracts metadata from a concrete [`ResourceSpec`] implementation.
    #[must_use]
    pub const fn from_spec<R, Cfg, E, S: ResourceSpec<R, Cfg, E>>() -> Self {
        Self {
            type_name: S::TYPE_NAME,
            on_error_closes: S::ON_ERROR_CLOSES,
            close_idempotent_write: S::CLOSE_IDEMPOTENT_WRITE,
        }
    }
}

/// Error returned when accessing a resource whose `closed` latch is already set.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum ResourceAccessError {
    /// Attempted to borrow a resource after explicit or custom early closure.
    #[error("managed resource `{type_name}` ({id:?}) is already closed")]
    Closed {
        /// Closed resource instance ID.
        id: ManagedResourceId,
        /// Resource type name.
        type_name: &'static str,
    },
}

/// Universal three-hook Perceus lifecycle contract (`design/05-09 §1.1`).
///
/// Any built-in or user-defined resource type `R` implements this trait to join
/// deterministic Perceus RC lifecycle management without `try-with-resources`,
/// `finally`, or manual `close()` boilerplate.
pub trait ResourceSpec<R, Cfg, E>: 'static {
    /// Human-readable static resource type name.
    const TYPE_NAME: &'static str;

    /// Normative default: `on_error` does **NOT** close the resource so sibling
    /// and nested holders never observe use-after-close (`design/05-09 §1.1 Rule 1.2`).
    const ON_ERROR_CLOSES: bool = false;

    /// Normative default: `close` carries `idempotentWrite == true` wrapped in
    /// the box's atomic `closed` latch (`design/05-09 §1.1 Rule 1.3`).
    const CLOSE_IDEMPOTENT_WRITE: bool = true;

    /// Acquires a fresh resource instance from `cfg`.
    fn init(cfg: Cfg) -> Result<R, E>;

    /// Optional error-path hook (default: non-closing no-op).
    fn on_error(_resource: &R, _err: FailureAtom) {}

    /// Deterministic physical release hook invoked strictly once at `close_once`.
    fn close(resource: R);
}

struct ResourceNode<R: Send + Sync + 'static> {
    id: ManagedResourceId,
    meta: ResourceHookMeta,
    closed: AtomicBool,
    physical_closed: AtomicBool,
    active_borrows: AtomicUsize,
    payload: RwLock<Option<R>>,
    deps: Mutex<Vec<ErasedManagedHandle>>,
    on_error_fn: fn(&R, FailureAtom),
    close_fn: fn(R),
    tracker: Option<ResourceTracker>,
}

struct BorrowGuard<'a, R: Send + Sync + 'static> {
    node: &'a ResourceNode<R>,
}

impl<R: Send + Sync + 'static> Drop for BorrowGuard<'_, R> {
    fn drop(&mut self) {
        if self.node.active_borrows.fetch_sub(1, Ordering::SeqCst) == 1
            && self.node.closed.load(Ordering::SeqCst)
        {
            self.node.try_finalize_physical();
        }
    }
}

impl<R: Send + Sync + 'static> ResourceNode<R> {
    #[inline]
    fn is_closed_fast(&self) -> bool {
        self.closed.load(Ordering::Acquire)
    }

    fn try_finalize_physical(&self) {
        if self.active_borrows.load(Ordering::SeqCst) != 0 {
            return;
        }
        let Ok(mut guard) = self.payload.try_write() else {
            return;
        };
        if let Some(val) = guard.take()
            && !self.physical_closed.swap(true, Ordering::AcqRel)
        {
            drop(guard);
            (self.close_fn)(val);
            if let Some(t) = &self.tracker {
                t.record_physical_close(self.id, self.meta.type_name);
            }
        }
    }

    fn with_live_ref<T>(&self, f: impl FnOnce(&R) -> T) -> Option<T> {
        self.active_borrows.fetch_add(1, Ordering::SeqCst);
        let _borrow = BorrowGuard { node: self };
        if self.closed.load(Ordering::SeqCst) {
            return None;
        }
        let guard = self.payload.read().unwrap_or_else(PoisonError::into_inner);
        guard.as_ref().map(f)
    }

    fn close_once_internal(&self) -> bool {
        if self.closed.swap(true, Ordering::SeqCst) {
            if let Some(t) = &self.tracker {
                t.record_noop_close(self.id, self.meta.type_name);
            }
            return false;
        }
        self.try_finalize_physical();
        true
    }

    fn notify_error_internal(&self, err: FailureAtom) -> bool {
        let ran = self
            .with_live_ref(|res| (self.on_error_fn)(res, err))
            .is_some();
        if !ran {
            return false;
        }
        if let Some(t) = &self.tracker {
            t.record_on_error(self.id, self.meta.type_name, err);
        }
        if self.meta.on_error_closes {
            let closed_now = self.close_once_internal();
            if closed_now && let Some(t) = &self.tracker {
                t.record_on_error_close();
            }
            return closed_now;
        }
        false
    }
}

impl<R: Send + Sync + 'static> Drop for ResourceNode<R> {
    fn drop(&mut self) {
        if !self.physical_closed.load(Ordering::Acquire) {
            self.closed.store(true, Ordering::SeqCst);
            self.try_finalize_physical();
        }
    }
}

impl<R: Send + Sync + 'static> ErasedResourceNode for ResourceNode<R> {
    fn id(&self) -> ManagedResourceId {
        self.id
    }

    fn meta(&self) -> ResourceHookMeta {
        self.meta
    }

    fn is_closed(&self) -> bool {
        self.is_closed_fast()
    }

    fn notify_error_erased(&self, err: FailureAtom) -> bool {
        self.notify_error_internal(err)
    }

    fn close_once_erased(&self) -> bool {
        self.close_once_internal()
    }

    fn take_deps_erased(&self) -> Vec<ErasedManagedHandle> {
        std::mem::take(&mut *self.deps.lock().unwrap_or_else(PoisonError::into_inner))
    }
}

/// Perceus-counted handle owning a shared resource box (`ManagedResource(R)`).
///
/// Cloning increments the reference count; dropping the final handle runs
/// idempotent `close_once` and releases parent dependency chains iteratively in
/// constant stack space via `ResourceDropQueue`.
pub struct ManagedResource<R: Send + Sync + 'static> {
    inner: Option<Arc<ResourceNode<R>>>,
}

impl<R: Send + Sync + 'static> ManagedResource<R> {
    /// Acquires a standalone managed resource via [`ResourceSpec::init`].
    pub fn acquire<Cfg, E, S>(cfg: Cfg) -> Result<Self, E>
    where
        S: ResourceSpec<R, Cfg, E>,
    {
        Self::acquire_with_deps::<Cfg, E, S>(cfg, Vec::new(), None)
    }

    /// Acquires a managed resource with optional parent dependencies and tracker.
    pub fn acquire_with_deps<Cfg, E, S>(
        cfg: Cfg,
        deps: Vec<ErasedManagedHandle>,
        tracker: Option<ResourceTracker>,
    ) -> Result<Self, E>
    where
        S: ResourceSpec<R, Cfg, E>,
    {
        let value = S::init(cfg)?;
        let meta = ResourceHookMeta::from_spec::<R, Cfg, E, S>();
        let id = match &tracker {
            Some(t) => t.record_init(meta.type_name),
            None => ManagedResourceId(UNTRACKED_NEXT_ID.fetch_add(1, Ordering::Relaxed)),
        };
        let node = Arc::new(ResourceNode {
            id,
            meta,
            closed: AtomicBool::new(false),
            physical_closed: AtomicBool::new(false),
            active_borrows: AtomicUsize::new(0),
            payload: RwLock::new(Some(value)),
            deps: Mutex::new(deps),
            on_error_fn: S::on_error,
            close_fn: S::close,
            tracker,
        });
        Ok(Self { inner: Some(node) })
    }

    /// Unique monotonic resource instance identifier.
    #[must_use]
    pub fn id(&self) -> ManagedResourceId {
        self.inner
            .as_ref()
            .map_or(ManagedResourceId(0), |node| node.id)
    }

    /// Static hook contract metadata (`type_name`, `on_error_closes`, `close_idempotent_write`).
    #[must_use]
    pub fn meta(&self) -> ResourceHookMeta {
        self.inner
            .as_ref()
            .map_or(ResourceHookMeta::DEFAULT_EMPTY, |node| node.meta)
    }

    /// Current Perceus strong reference count.
    #[must_use]
    pub fn rc(&self) -> usize {
        self.inner.as_ref().map_or(0, Arc::strong_count)
    }

    /// Returns `true` in `O(1)` (zero allocation) iff the `closed` latch is set.
    #[must_use]
    pub fn is_closed(&self) -> bool {
        self.inner.as_ref().is_none_or(|n| n.is_closed_fast())
    }

    /// Borrows the live resource payload `&R` iff still open, else returns
    /// [`ResourceAccessError::Closed`].
    pub fn with_ref<T>(&self, f: impl FnOnce(&R) -> T) -> Result<T, ResourceAccessError> {
        let node = self.inner.as_ref().ok_or(ResourceAccessError::Closed {
            id: ManagedResourceId(0),
            type_name: "<released>",
        })?;
        node.with_live_ref(f).ok_or(ResourceAccessError::Closed {
            id: node.id,
            type_name: node.meta.type_name,
        })
    }

    /// Invokes [`ResourceSpec::on_error`] for `err`.
    ///
    /// By default (`ON_ERROR_CLOSES == false`), this leaves the resource open
    /// so shared and nested holders continue operating safely. Returns `true`
    /// iff a custom closing `on_error` performed the single physical close.
    pub fn notify_error(&self, err: FailureAtom) -> bool {
        self.inner
            .as_ref()
            .is_some_and(|n| n.notify_error_internal(err))
    }

    /// Explicitly invokes idempotent `close_once` through the atomic `closed` latch.
    ///
    /// Returns `true` iff this call performed the single physical close; every
    /// subsequent call and the final Perceus `rc == 0` drop are `O(1)` no-ops.
    pub fn close(&self) -> bool {
        self.inner.as_ref().is_some_and(|n| n.close_once_internal())
    }

    /// Creates a type-erased Perceus handle (incrementing RC by 1) suitable for
    /// heterogeneous parent dependency chains.
    #[must_use]
    pub fn erase(&self) -> ErasedManagedHandle {
        ErasedManagedHandle::from_opt(self.inner.as_ref().map(|arc| {
            let cloned = Arc::clone(arc);
            let erased: Arc<dyn ErasedResourceNode> = cloned;
            erased
        }))
    }
}

impl<R: Send + Sync + 'static> Clone for ManagedResource<R> {
    fn clone(&self) -> Self {
        Self {
            inner: self.inner.clone(),
        }
    }
}

impl<R: Send + Sync + 'static> fmt::Debug for ManagedResource<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ManagedResource")
            .field("id", &self.id())
            .field("type_name", &self.meta().type_name)
            .field("rc", &self.rc())
            .field("closed", &self.is_closed())
            .finish()
    }
}

impl<R: Send + Sync + 'static> Drop for ManagedResource<R> {
    fn drop(&mut self) {
        if let Some(arc) = self.inner.take() {
            let erased: Arc<dyn ErasedResourceNode> = arc;
            drop_queue::release_erased_arc(erased);
        }
    }
}
