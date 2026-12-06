//! Unified scoped structured cancellation, priority dispatch, and `ParBool`
//! coordination over [`crate::HeartbeatScheduler`] and [`crate::SerialScheduler`]
//! (`design/05-05 §3.4(3)`).
//!
//! Serves both parallel temporal short-circuit boolean operators (`&&&` / `|||`)
//! and speculative multi-arm execution:
//! - Lock-free `O(1)` [`CancelToken::is_cancelled`] with iterative recursive
//!   parent-to-child propagation (zero native recursion, zero `unsafe`).
//! - Per-lane [`TaskPriority`] (`Mandatory` strictly prioritized over
//!   `Speculative`) with live in-place [`CancelGroup::promote_to_mandatory`]
//!   preserving head-start progress.
//! - Linearizable atomic first-winner [`CancelGroup::claim_winner`] (`AcqRel`
//!   CAS from `PENDING` to winning lane index), selective [`CancelGroup::cancel_lane`],
//!   [`CancelGroup::cancel_all_except`], and [`CancelGroup::cancel_all`].
//! - Structured join teardown guaranteeing zero dangling tasks and deterministic
//!   cooperation under both multi-worker [`crate::HeartbeatScheduler`] and
//!   single-threaded [`crate::SerialScheduler`].

#![forbid(unsafe_code)]

use std::sync::atomic::{AtomicBool, AtomicU8, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError, Weak};

use crate::cancel_group_par::LaneDispatchState;
pub use crate::cancel_group_par::{
    eval_par_bool_parallel, eval_par_bool_serial, eval_par_bool_with_group,
};
use crate::heartbeat::WorkerCtx;

const PRIO_MANDATORY: u8 = 0;
const PRIO_SPECULATIVE: u8 = 1;
const WINNER_PENDING: usize = usize::MAX;
const INITIAL_COMPACT_THRESHOLD: usize = 64;

#[inline]
pub(crate) fn lock_unpoison<T>(mu: &Mutex<T>) -> MutexGuard<'_, T> {
    mu.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Dispatch priority for scoped tasks managed by [`CancelGroup`] and the
/// heartbeat work-stealing scheduler (`design/05-05 §3.4(3)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TaskPriority {
    /// Critical-path mandatory work (strictly prioritized over [`Self::Speculative`]).
    Mandatory,
    /// Speculative work eligible for spare workers and in-place promotion to [`Self::Mandatory`].
    Speculative,
}

impl TaskPriority {
    #[inline]
    pub(crate) const fn to_u8(self) -> u8 {
        match self {
            Self::Mandatory => PRIO_MANDATORY,
            Self::Speculative => PRIO_SPECULATIVE,
        }
    }

    #[inline]
    pub(crate) const fn from_u8(raw: u8) -> Self {
        if raw == PRIO_MANDATORY {
            Self::Mandatory
        } else {
            Self::Speculative
        }
    }
}

/// Parallel boolean operator kind executed by [`CancelGroup`] (`&&&` / `|||`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RtParBoolOp {
    /// Parallel temporal short-circuit conjunction (`&&&`).
    And,
    /// Parallel temporal short-circuit disjunction (`|||`).
    Or,
}

impl RtParBoolOp {
    /// Absorbing boolean that short-circuits and cancels sibling lanes.
    #[inline]
    #[must_use]
    pub const fn absorbing(self) -> bool {
        matches!(self, Self::Or)
    }

    /// Identity boolean returned when all lanes complete without absorbing or failing.
    #[inline]
    #[must_use]
    pub const fn identity(self) -> bool {
        matches!(self, Self::And)
    }
}

/// Result produced by one lane inside [`eval_par_bool_parallel`] or [`eval_par_bool_serial`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParBoolLaneResult<E> {
    /// Lane completed with a boolean value.
    Bool(bool),
    /// Lane failed with a loose failure atom / payload value.
    Failure(E),
    /// Lane observed cooperative cancellation before producing a final outcome.
    Cancelled,
}

/// Final structured outcome of evaluating a parallel boolean expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParBoolOutcome<E> {
    /// All lanes completed or a lane short-circuited with a boolean result.
    Bool(bool),
    /// A lane raised a failure value that bubbled out of the group.
    Failure(E),
    /// The enclosing parent [`CancelToken`] cancelled the entire group.
    Cancelled,
}

#[derive(Debug)]
struct ChildrenList {
    entries: Vec<Weak<CancelNode>>,
    compact_threshold: usize,
}

impl ChildrenList {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
            compact_threshold: INITIAL_COMPACT_THRESHOLD,
        }
    }

    fn push_and_compact(&mut self, child: Weak<CancelNode>) {
        if self.entries.len() >= self.compact_threshold {
            self.entries.retain(|w| w.strong_count() > 0);
            let next = self
                .entries
                .len()
                .saturating_mul(2)
                .max(INITIAL_COMPACT_THRESHOLD);
            self.compact_threshold = next;
            if self.entries.capacity() > next.saturating_mul(4) {
                self.entries.shrink_to(next.saturating_mul(2));
            }
        }
        self.entries.push(child);
    }
}

#[derive(Debug)]
struct CancelNode {
    cancelled: AtomicBool,
    priority: AtomicU8,
    parent: Option<Arc<CancelNode>>,
    children: Mutex<ChildrenList>,
}

impl CancelNode {
    fn new(priority: TaskPriority, cancelled: bool, parent: Option<Arc<CancelNode>>) -> Arc<Self> {
        Arc::new(Self {
            cancelled: AtomicBool::new(cancelled),
            priority: AtomicU8::new(priority.to_u8()),
            parent,
            children: Mutex::new(ChildrenList::new()),
        })
    }
}

impl Drop for CancelNode {
    fn drop(&mut self) {
        let mut cur = self.parent.take();
        while let Some(mut inner) = cur.and_then(Arc::into_inner) {
            cur = inner.parent.take();
        }
    }
}

/// Lock-free cooperative cancellation token with recursive parent-to-child
/// propagation (`design/05-05 §3.4(3)`).
///
/// Cloning a `CancelToken` shares the same underlying atomic flag (`O(1)`).
/// Calling [`Self::is_cancelled`] executes a single `Acquire` atomic load with
/// zero locks and zero heap allocations.
#[derive(Clone, Debug)]
pub struct CancelToken {
    node: Arc<CancelNode>,
}

impl Default for CancelToken {
    fn default() -> Self {
        Self::new()
    }
}

impl CancelToken {
    /// Creates a fresh uncancelled root token with [`TaskPriority::Mandatory`].
    #[must_use]
    pub fn new() -> Self {
        Self::with_priority(TaskPriority::Mandatory)
    }

    /// Creates a fresh uncancelled root token with explicit `priority`.
    #[must_use]
    pub fn with_priority(priority: TaskPriority) -> Self {
        Self {
            node: CancelNode::new(priority, false, None),
        }
    }

    /// Creates a child token inheriting cancellation from `self` with [`TaskPriority::Mandatory`].
    #[must_use]
    pub fn child(&self) -> Self {
        self.child_with_priority(TaskPriority::Mandatory)
    }

    /// Creates a child token inheriting cancellation from `self` with explicit `priority`.
    ///
    /// Race-free against concurrent [`Self::cancel`]: registers the child under the
    /// parent's child list and re-checks the parent's `Acquire` flag afterward.
    #[must_use]
    pub fn child_with_priority(&self, priority: TaskPriority) -> Self {
        let already = self.node.cancelled.load(Ordering::Acquire);
        let child = CancelNode::new(priority, already, Some(Arc::clone(&self.node)));
        {
            let mut kids = lock_unpoison(&self.node.children);
            kids.push_and_compact(Arc::downgrade(&child));
        }
        if self.node.cancelled.load(Ordering::Acquire) {
            child.cancelled.store(true, Ordering::Release);
        }
        Self { node: child }
    }

    /// Returns the current number of weak child slots tracked by this token
    /// (bounded to `O(live_children)` via amortized `O(1)` lazy compaction).
    #[must_use]
    pub fn tracked_children_len(&self) -> usize {
        lock_unpoison(&self.node.children).entries.len()
    }

    /// Returns `true` iff this token (or any ancestor) has been cancelled.
    ///
    /// Strictly `O(1)`, lock-free, and zero-allocation.
    #[inline]
    #[must_use]
    pub fn is_cancelled(&self) -> bool {
        self.node.cancelled.load(Ordering::Acquire)
    }

    /// Cooperative heartbeat cancellation check (`O(1)` atomic load).
    #[inline]
    #[must_use]
    pub fn check_heartbeat(&self, _ctx: &WorkerCtx<'_>) -> bool {
        self.is_cancelled()
    }

    /// Returns the current [`TaskPriority`] of this token (`O(1)` atomic load).
    #[inline]
    #[must_use]
    pub fn priority(&self) -> TaskPriority {
        TaskPriority::from_u8(self.node.priority.load(Ordering::Acquire))
    }

    /// Cancels this token and iteratively propagates cancellation to every
    /// descendant child token (zero native recursion).
    pub fn cancel(&self) {
        if self.node.cancelled.swap(true, Ordering::AcqRel) {
            return;
        }
        let mut stack: Vec<Arc<CancelNode>> = Vec::new();
        {
            let kids = lock_unpoison(&self.node.children);
            for w in &kids.entries {
                if let Some(c) = w.upgrade() {
                    stack.push(c);
                }
            }
        }
        while let Some(cur) = stack.pop() {
            if cur.cancelled.swap(true, Ordering::AcqRel) {
                continue;
            }
            let kids = lock_unpoison(&cur.children);
            for w in &kids.entries {
                if let Some(c) = w.upgrade() {
                    stack.push(c);
                }
            }
        }
    }

    /// Promotes this token and any descendant child tokens in-place from
    /// [`TaskPriority::Speculative`] to [`TaskPriority::Mandatory`].
    ///
    /// Returns `true` if this token was previously [`TaskPriority::Speculative`].
    pub fn promote_to_mandatory(&self) -> bool {
        let prev = self.node.priority.swap(PRIO_MANDATORY, Ordering::AcqRel);
        let mut stack: Vec<Arc<CancelNode>> = Vec::new();
        {
            let kids = lock_unpoison(&self.node.children);
            for w in &kids.entries {
                if let Some(c) = w.upgrade() {
                    stack.push(c);
                }
            }
        }
        while let Some(cur) = stack.pop() {
            cur.priority.store(PRIO_MANDATORY, Ordering::Release);
            let kids = lock_unpoison(&cur.children);
            for w in &kids.entries {
                if let Some(c) = w.upgrade() {
                    stack.push(c);
                }
            }
        }
        prev == PRIO_SPECULATIVE
    }

    /// Returns a shared reference to the underlying atomic cancellation flag
    /// for C-ABI codegen polling.
    #[inline]
    pub(crate) fn atomic_flag(&self) -> &AtomicBool {
        &self.node.cancelled
    }
}

/// Scoped structured concurrency group managing `N` cancellable, prioritized
/// sibling lanes (`design/05-05 §3.4(3)`).
pub struct CancelGroup {
    pub(crate) root: CancelToken,
    pub(crate) lanes: Vec<CancelToken>,
    winner: AtomicUsize,
    pub(crate) active_dispatch: Mutex<Option<Arc<LaneDispatchState>>>,
}

impl CancelGroup {
    /// Creates a group with `lane_count` [`TaskPriority::Mandatory`] sibling lanes.
    #[must_use]
    pub fn new(lane_count: usize) -> Self {
        let root = CancelToken::new();
        Self::build_from_root(root, lane_count, |_| TaskPriority::Mandatory)
    }

    /// Creates a group with explicit per-lane [`TaskPriority`] settings.
    #[must_use]
    pub fn with_priorities(priorities: &[TaskPriority]) -> Self {
        let root = CancelToken::new();
        Self::build_from_root(root, priorities.len(), |i| priorities[i])
    }

    /// Creates a child group linked to `parent` so cancelling `parent`
    /// recursively cancels every lane in this group and its nested children.
    #[must_use]
    pub fn with_parent(parent: &CancelToken, priorities: &[TaskPriority]) -> Self {
        let root = parent.child();
        Self::build_from_root(root, priorities.len(), |i| priorities[i])
    }

    fn build_from_root(
        root: CancelToken,
        lane_count: usize,
        prio: impl Fn(usize) -> TaskPriority,
    ) -> Self {
        let mut lanes = Vec::with_capacity(lane_count);
        for i in 0..lane_count {
            lanes.push(root.child_with_priority(prio(i)));
        }
        Self {
            root,
            lanes,
            winner: AtomicUsize::new(WINNER_PENDING),
            active_dispatch: Mutex::new(None),
        }
    }

    /// Number of sibling lanes managed by this group.
    #[inline]
    #[must_use]
    pub fn lane_count(&self) -> usize {
        self.lanes.len()
    }

    /// Group-level root cancellation token.
    #[inline]
    #[must_use]
    pub fn root_token(&self) -> &CancelToken {
        &self.root
    }

    /// Returns the child [`CancelToken`] for `lane`, if in bounds.
    #[inline]
    #[must_use]
    pub fn lane_token(&self, lane: usize) -> Option<&CancelToken> {
        self.lanes.get(lane)
    }

    /// Returns the current [`TaskPriority`] of `lane`, if in bounds.
    #[inline]
    #[must_use]
    pub fn lane_priority(&self, lane: usize) -> Option<TaskPriority> {
        self.lanes.get(lane).map(CancelToken::priority)
    }

    /// Returns `true` iff the group root token has been cancelled.
    #[inline]
    #[must_use]
    pub fn is_cancelled(&self) -> bool {
        self.root.is_cancelled()
    }

    /// Returns `true` iff `lane` is out of bounds or cancelled.
    #[inline]
    #[must_use]
    pub fn is_lane_cancelled(&self, lane: usize) -> bool {
        self.lanes.get(lane).is_none_or(CancelToken::is_cancelled)
    }

    /// Cancels `lane` and all its nested child tokens without cancelling siblings.
    ///
    /// Returns `true` if `lane` was in bounds.
    pub fn cancel_lane(&self, lane: usize) -> bool {
        let Some(tok) = self.lanes.get(lane) else {
            return false;
        };
        tok.cancel();
        true
    }

    /// Cancels every lane `i != winner` and their nested descendants, leaving
    /// `winner` uncancelled.
    ///
    /// Returns `true` if `winner` was in bounds.
    pub fn cancel_all_except(&self, winner: usize) -> bool {
        if winner >= self.lanes.len() {
            return false;
        }
        for (idx, tok) in self.lanes.iter().enumerate() {
            if idx != winner {
                tok.cancel();
            }
        }
        true
    }

    /// Cancels the group root token, every lane, and every nested descendant.
    pub fn cancel_all(&self) {
        self.root.cancel();
    }

    /// Upgrades `lane` in-place from [`TaskPriority::Speculative`] to
    /// [`TaskPriority::Mandatory`], preserving any head-start progress if
    /// already running or moving it to the front of the mandatory queue if queued.
    ///
    /// Returns `true` if `lane` was previously [`TaskPriority::Speculative`].
    pub fn promote_to_mandatory(&self, lane: usize) -> bool {
        let Some(tok) = self.lanes.get(lane) else {
            return false;
        };
        let upgraded = tok.promote_to_mandatory();
        if upgraded && let Some(dispatch) = lock_unpoison(&self.active_dispatch).as_ref().cloned() {
            dispatch.enqueue_promoted(lane);
        }
        upgraded
    }

    /// Atomically attempts to claim first-winner status for `lane` via
    /// `compare_exchange(PENDING -> lane, AcqRel, Acquire)`.
    ///
    /// Exactly one caller across all threads wins (`true`); the winner is
    /// promoted to [`TaskPriority::Mandatory`] and all other lanes (`!= lane`)
    /// are immediately cancelled.
    pub fn claim_winner(&self, lane: usize) -> bool {
        if lane >= self.lanes.len() || lane == WINNER_PENDING {
            return false;
        }
        if self
            .winner
            .compare_exchange(WINNER_PENDING, lane, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            return false;
        }
        let _ = self.promote_to_mandatory(lane);
        let _ = self.cancel_all_except(lane);
        true
    }

    /// Returns the winning lane index if [`Self::claim_winner`] has succeeded.
    #[inline]
    #[must_use]
    pub fn winner(&self) -> Option<usize> {
        let raw = self.winner.load(Ordering::Acquire);
        (raw != WINNER_PENDING).then_some(raw)
    }
}
