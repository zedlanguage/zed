//! Constant-stack iterative Perceus teardown queue (`ResourceDropQueue`) and
//! type-erased managed resource handles (`ErasedManagedHandle`) for deeply
//! nested resource dependency chains (`design/05-09 §1.1`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::fmt;
use std::sync::Arc;

use crate::resource::{FailureAtom, ManagedResourceId, ResourceHookMeta};

/// Object-safe runtime interface implemented by every Perceus-counted resource
/// box so heterogeneous dependency chains (`SpillFileSlice -> NestedMount ->
/// SharedFd`) tear down iteratively in constant stack space.
pub trait ErasedResourceNode: Send + Sync + 'static {
    /// Unique monotonic identifier assigned to this resource instance.
    fn id(&self) -> ManagedResourceId;

    /// Hook contract metadata (`type_name`, `on_error_closes`, `close_idempotent_write`).
    fn meta(&self) -> ResourceHookMeta;

    /// Returns `true` in `O(1)` iff the `closed` latch is already set.
    fn is_closed(&self) -> bool;

    /// Invokes `on_error` for `err`, returning `true` iff this call closed the resource.
    fn notify_error_erased(&self, err: FailureAtom) -> bool;

    /// Idempotent `close_once` latch: runs physical `close` at most once and
    /// returns `true` iff this call performed the physical close.
    fn close_once_erased(&self) -> bool;

    /// Drains and returns all parent dependency handles retained by this node.
    fn take_deps_erased(&self) -> Vec<ErasedManagedHandle>;
}

/// Cloneable type-erased Perceus handle to any managed resource.
///
/// Cloning increments the Perceus reference count; dropping the final handle
/// enqueues teardown onto the thread-local iterative `ResourceDropQueue` so
/// arbitrarily deep chains (`>= 100,000` nodes) release in `O(1)` stack space.
pub struct ErasedManagedHandle {
    inner: Option<Arc<dyn ErasedResourceNode>>,
}

impl ErasedManagedHandle {
    /// Wraps an optional boxed resource node in a type-erased handle.
    #[must_use]
    pub(crate) fn from_opt(inner: Option<Arc<dyn ErasedResourceNode>>) -> Self {
        Self { inner }
    }

    /// Unique resource identifier.
    #[must_use]
    pub fn id(&self) -> ManagedResourceId {
        self.inner
            .as_ref()
            .map_or(ManagedResourceId(0), |node| node.id())
    }

    /// Hook contract metadata.
    #[must_use]
    pub fn meta(&self) -> ResourceHookMeta {
        self.inner
            .as_ref()
            .map_or(ResourceHookMeta::DEFAULT_EMPTY, |node| node.meta())
    }

    /// Current Perceus strong reference count.
    #[must_use]
    pub fn rc(&self) -> usize {
        self.inner.as_ref().map_or(0, Arc::strong_count)
    }

    /// Returns `true` in `O(1)` iff this resource has already been closed.
    #[must_use]
    pub fn is_closed(&self) -> bool {
        self.inner.as_ref().is_none_or(|n| n.is_closed())
    }

    /// Invokes `on_error` on the underlying resource without closing by default.
    pub fn notify_error(&self, err: FailureAtom) -> bool {
        self.inner
            .as_ref()
            .is_some_and(|n| n.notify_error_erased(err))
    }

    /// Invokes idempotent `close_once` on the underlying resource.
    ///
    /// Returns `true` iff this call performed the single physical close.
    pub fn close(&self) -> bool {
        self.inner.as_ref().is_some_and(|n| n.close_once_erased())
    }

    #[inline]
    pub(crate) fn take_inner(&mut self) -> Option<Arc<dyn ErasedResourceNode>> {
        self.inner.take()
    }
}

impl Clone for ErasedManagedHandle {
    fn clone(&self) -> Self {
        Self {
            inner: self.inner.clone(),
        }
    }
}

impl fmt::Debug for ErasedManagedHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ErasedManagedHandle")
            .field("id", &self.id())
            .field("type_name", &self.meta().type_name)
            .field("rc", &self.rc())
            .field("closed", &self.is_closed())
            .finish()
    }
}

impl Drop for ErasedManagedHandle {
    fn drop(&mut self) {
        if let Some(arc) = self.inner.take() {
            release_erased_arc(arc);
        }
    }
}

/// Telemetry counters observed on the current thread's iterative `ResourceDropQueue`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ResourceDropQueueStats {
    /// Total resource nodes drained iteratively on this thread.
    pub total_drained: u64,
    /// Peak pending queue length observed during iterative drains.
    pub max_queue_depth: usize,
}

#[derive(Default)]
struct ThreadDropQueue {
    draining: bool,
    pending: Vec<Arc<dyn ErasedResourceNode>>,
    stats: ResourceDropQueueStats,
}

thread_local! {
    static DROP_QUEUE: RefCell<ThreadDropQueue> = RefCell::new(ThreadDropQueue::default());
}

/// Returns a snapshot of iterative teardown statistics for the current thread.
#[must_use]
pub fn drop_queue_stats() -> ResourceDropQueueStats {
    DROP_QUEUE
        .try_with(|q| q.borrow().stats)
        .unwrap_or_default()
}

/// Releases an [`Arc<dyn ErasedResourceNode>`], routing final `rc == 0` teardown
/// through the thread-local iterative queue so arbitrarily deep dependency
/// chains release in strictly `O(1)` call stack space without panicking on TLS teardown.
pub(crate) fn release_erased_arc(arc: Arc<dyn ErasedResourceNode>) {
    if Arc::strong_count(&arc) > 1 {
        drop(arc);
        return;
    }
    enqueue_and_drain(arc);
}

fn drain_local_iterative(first: Arc<dyn ErasedResourceNode>) {
    let mut stack = vec![first];
    while let Some(node) = stack.pop() {
        let _ = node.close_once_erased();
        let deps = node.take_deps_erased();
        drop(node);
        let mut non_last: Vec<Arc<dyn ErasedResourceNode>> = Vec::new();
        for mut dep in deps.into_iter().rev() {
            if let Some(dep_arc) = dep.take_inner() {
                if Arc::strong_count(&dep_arc) == 1 {
                    stack.push(dep_arc);
                } else {
                    non_last.push(dep_arc);
                }
            }
        }
        drop(non_last);
    }
}

fn enqueue_and_drain(first: Arc<dyn ErasedResourceNode>) {
    let mut slot = Some(first);
    let entered = DROP_QUEUE.try_with(|cell| {
        let mut q = cell.borrow_mut();
        if let Some(node) = slot.take() {
            q.pending.push(node);
        }
        let depth = q.pending.len();
        if depth > q.stats.max_queue_depth {
            q.stats.max_queue_depth = depth;
        }
        if q.draining {
            false
        } else {
            q.draining = true;
            true
        }
    });
    match entered {
        Ok(false) => return,
        Err(_) => {
            if let Some(node) = slot.take() {
                drain_local_iterative(node);
            }
            return;
        }
        Ok(true) => {}
    }
    let _guard = DrainGuard;
    loop {
        let next = DROP_QUEUE
            .try_with(|cell| cell.borrow_mut().pending.pop())
            .ok()
            .flatten();
        let Some(node) = next else {
            break;
        };
        let _ = node.close_once_erased();
        let deps = node.take_deps_erased();
        drop(node);
        let mut non_last: Vec<Arc<dyn ErasedResourceNode>> = Vec::new();
        let _ = DROP_QUEUE.try_with(|cell| {
            let mut q = cell.borrow_mut();
            q.stats.total_drained = q.stats.total_drained.saturating_add(1);
            for mut dep in deps.into_iter().rev() {
                if let Some(dep_arc) = dep.take_inner() {
                    if Arc::strong_count(&dep_arc) == 1 {
                        q.pending.push(dep_arc);
                        let depth = q.pending.len();
                        if depth > q.stats.max_queue_depth {
                            q.stats.max_queue_depth = depth;
                        }
                    } else {
                        non_last.push(dep_arc);
                    }
                }
            }
        });
        drop(non_last);
    }
}

struct DrainGuard;

impl Drop for DrainGuard {
    fn drop(&mut self) {
        let _ = DROP_QUEUE.try_with(|cell| {
            cell.borrow_mut().draining = false;
        });
    }
}
