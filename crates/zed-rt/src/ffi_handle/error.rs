//! Fail-closed error types for [`super`].

#![forbid(unsafe_code)]

use thiserror::Error;

use super::types::{HandleId, HandleLeakDiag, HandleState};

/// Fail-closed error returned by [`super::FfiHandleRegistry`] operations.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum FfiHandleError {
    /// Required identifier field was empty or whitespace-only.
    #[error("empty FFI handle identifier in `{field}`")]
    EmptyIdentifier {
        /// Field name that failed validation.
        field: &'static str,
    },
    /// Required alignment is zero or not a power of two.
    #[error("invalid alignment `{align}` (must be a power of two >= 1)")]
    InvalidAlignment {
        /// Rejected alignment value.
        align: u32,
    },
    /// Attempted to register a null raw pointer (`0`) for a non-nullable `Ptr(T)`.
    #[error("null foreign pointer rejected for non-nullable handle")]
    NullHandle,
    /// Foreign pointer address violated `alignof(T)` (`design/05-06 §2.2(2)`).
    #[error("misaligned foreign pointer 0x{addr:x} (required align {required_align})")]
    MisalignedPointer {
        /// Misaligned raw pointer address.
        addr: u64,
        /// Required alignment in bytes.
        required_align: u32,
    },
    /// Foreign integer handle violated its domain lower bound (e.g. `fd < 0`).
    #[error("invalid foreign integer handle {raw_fd} (must be >= {min_valid})")]
    InvalidIntegerHandle {
        /// Rejected integer descriptor.
        raw_fd: i64,
        /// Inclusive domain lower bound.
        min_valid: i64,
    },
    /// Referenced handle slot index does not exist.
    #[error("unknown foreign handle {id}")]
    UnknownHandle {
        /// Unknown handle token.
        id: HandleId,
    },
    /// Handle token carries a stale generation (use-after-free / ABA rejected).
    #[error("stale handle generation {id} (slot is at generation {current_generation})")]
    StaleGeneration {
        /// Stale handle token presented by caller.
        id: HandleId,
        /// Current slot generation counter.
        current_generation: u32,
    },
    /// Handle was already consumed, handed back, lost, or stop-released.
    #[error("handle {id} is no longer live (state: {state:?})")]
    AlreadyConsumed {
        /// Already-inactive handle token.
        id: HandleId,
        /// Terminal state recorded for the handle.
        state: HandleState,
    },
    /// Dependency in `keeps(...)` or `held(by:)` is unknown, stale, or inactive.
    #[error("handle dependency {dependency} is not live")]
    InactiveDependency {
        /// Missing or inactive dependency handle.
        dependency: HandleId,
    },
    /// Registering a `HeldBuffer` with `keeps(...)` would form a transitive stop-release cycle.
    #[error(
        "held buffer with holder {holder} cannot transitively keep {dependency} \
         (stop-release dependency cycle)"
    )]
    DependencyCycle {
        /// Owning holder handle that must release before the held buffer.
        holder: HandleId,
        /// `keeps(...)` dependency that transitively reaches `holder`.
        dependency: HandleId,
    },
    /// Attempted to consume a handle while active dependents or held buffers still reference it.
    #[error("cannot consume handle {id} while {active_dependents} dependent(s) remain live")]
    HasActiveDependents {
        /// Handle whose premature consumption was blocked.
        id: HandleId,
        /// Number of live dependents still referencing `id`.
        active_dependents: usize,
    },
    /// Consumer function name is not authorized by `mustConsume(by: [...])`.
    #[error("consumer `{consumer}` is not authorized for `{type_name}` ({else_msg})")]
    UnauthorizedConsumer {
        /// Handle being consumed.
        id: HandleId,
        /// Linear resource type name.
        type_name: String,
        /// Attempted consumer function name.
        consumer: String,
        /// Author remediation message.
        else_msg: String,
    },
    /// Attempted `hand_back_held` on a handle that is not a `HeldBuffer` or mismatched holder.
    #[error("handle {id} is not a held buffer owned by holder {expected_holder}")]
    NotHeldByHolder {
        /// Handle presented to `hand_back_held`.
        id: HandleId,
        /// Expected foreign holder handle.
        expected_holder: HandleId,
    },
    /// Scope exit audit discovered one or more unconsumed live handles.
    #[error("scope exited with {} unconsumed FFI handle(s)", .0.len())]
    LeakedHandles(Vec<HandleLeakDiag>),
    /// Registry reached `u32::MAX` slot capacity.
    #[error("FFI handle registry slot capacity overflow")]
    CapacityOverflow,
    /// Caller omitted `RtHeap` while releasing a handle that owns a pinned [`crate::OwnedWord`].
    #[error("handle {id} owns a pinned RtHeap word; pass `&mut RtHeap` to release without leaking")]
    MissingHeapForPinnedWord {
        /// Handle carrying an unpinned `OwnedWord`.
        id: HandleId,
    },
    /// Underlying [`crate::RtHeap`] error while pinning or unpinning a heap [`crate::OwnedWord`].
    #[error("runtime heap error during FFI handle pin/unpin: {0}")]
    Heap(String),
}
