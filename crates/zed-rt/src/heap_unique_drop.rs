//! Statically-unique (`rc == 1`) Perceus teardown fast path and poisoned-heap
//! uniqueness oracle for the Unified Memory Plan (`design/05-10`,
//! Phase UMP-1B).
//!
//! When static Perceus partial evaluation (`zed_zir::StaticMemoryPlan`) proves a
//! value carries `StaticCard::Unique`, codegen lowers its `RcOp::Drop` directly to
//! [`zed_rt_drop_unique`], bypassing the immortal-sentinel, atomic-bit, and `rc > 1`
//! branches. Under `ZED_RT_ASSERT_UNIQUE=1` (or [`RtHeap::set_assert_unique_poison`]),
//! every static-uniqueness claim is dynamically audited against `header.refcount == 1`,
//! failing closed before freeing if any soundness violation occurs.

use std::ffi::OsStr;
use std::ptr::NonNull;
use std::sync::atomic::Ordering;

use crate::abi::{ctx_mut, ctx_ref};
use crate::heap::{RcHeader, RtError, RtHeap};
use crate::heap_raw::object_layout;
use crate::iter_drop::{DropTelemetry, layout_on_cycle};
use crate::iter_drop_raw::{IntrusiveDropQueue, dealloc_dead_node};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

/// Environment variable activating the runtime poisoned-heap `rc == 1` oracle.
pub const ASSERT_UNIQUE_ENV: &str = "ZED_RT_ASSERT_UNIQUE";

/// Returns `true` iff `ZED_RT_ASSERT_UNIQUE=1` is set in the process environment.
#[must_use]
pub fn env_assert_unique_enabled() -> bool {
    std::env::var_os(ASSERT_UNIQUE_ENV).as_deref() == Some(OsStr::new("1"))
}

#[inline]
fn rc_store_dead_raw(ptr: NonNull<RcHeader>) {
    #[expect(
        unsafe_code,
        reason = "marking a provably-unique (rc == 1) object dead before direct teardown"
    )]
    // SAFETY: Caller holds exclusive `&mut RtHeap` and owns the sole live reference to `ptr`.
    unsafe {
        ptr.as_ref().refcount.store(0, Ordering::Relaxed);
    }
}

impl RtHeap {
    /// Enables or disables the runtime poisoned-heap `rc == 1` uniqueness oracle.
    #[inline]
    pub const fn set_assert_unique_poison(&mut self, enabled: bool) {
        self.assert_unique_poison = enabled;
    }

    /// Returns `true` iff the runtime poisoned-heap `rc == 1` uniqueness oracle is active.
    #[inline]
    #[must_use]
    pub const fn assert_unique_poison(&self) -> bool {
        self.assert_unique_poison
    }

    /// Returns the number of poisoned-heap uniqueness assertion failures observed on this heap.
    #[inline]
    #[must_use]
    pub const fn unique_poison_trips(&self) -> u64 {
        self.unique_poison_trips
    }

    /// Runtime poisoned-heap oracle auditing a claimed-`Unique` value (`scalar` or `rc == 1`).
    ///
    /// # Errors
    /// Returns [`RtError::RefCount`] and increments [`Self::unique_poison_trips`] whenever a
    /// heap pointer observes `rc != 1` (shared `>= 2`, dead `0`, immortal, or atomic).
    pub fn assert_unique_inner(&mut self, word: Word) -> Result<bool, RtError> {
        if word.is_scalar() {
            return Ok(true);
        }
        let ptr = Self::ptr_of(word)?;
        let raw_rc = Self::rc_load_raw(ptr);
        if raw_rc == 1 {
            return Ok(true);
        }
        self.unique_poison_trips = self.unique_poison_trips.saturating_add(1);
        Err(RtError::RefCount {
            reason: "poisoned-heap assertion failed: static Unique op observed rc != 1",
        })
    }

    /// Unconditional teardown fast path for a statically proven `Unique` (`rc == 1`) value.
    ///
    /// Skips immortal-sentinel, atomic-bit, and `rc > 1` decrement checks when
    /// `assert_unique_poison` is inactive. When `assert_unique_poison` is enabled, audits
    /// `header.refcount == 1` first and fails closed without freeing if violated.
    ///
    /// # Errors
    /// Returns [`RtError::RefCount`] if the poisoned-heap check trips or if a child header
    /// is corrupt, or [`RtError`] if the object layout is invalid.
    pub fn drop_unique_inner(&mut self, word: Word) -> Result<(), RtError> {
        if word.is_scalar() {
            return Ok(());
        }
        let ptr = Self::ptr_of(word)?;
        self.reject_arena_rc_ptr(ptr)?;
        if (Self::header_flags_raw(ptr) & crate::rc_fast::DEAD_SLAB_FLAG) != 0 {
            self.unique_poison_trips = self.unique_poison_trips.saturating_add(1);
            return Err(crate::rc_fast::dead_slab_uaf_err());
        }
        if self.assert_unique_poison {
            let raw_rc = Self::rc_load_raw(ptr);
            if raw_rc != 1 {
                self.unique_poison_trips = self.unique_poison_trips.saturating_add(1);
                return Err(RtError::RefCount {
                    reason: "poisoned-heap assertion failed: static Unique drop observed rc != 1",
                });
            }
        }
        let mut telemetry = DropTelemetry::default();
        if self.retire_quantum > 0 {
            return self.iter_drop_word_mut(word, &mut telemetry);
        }
        if self.try_drop_shallow_tuple2(ptr, &mut telemetry) {
            return Ok(());
        }
        let tag = Self::header_tag_raw(ptr);
        let cap = Self::header_cap_raw(ptr);
        let layout = object_layout(tag, cap)?;
        rc_store_dead_raw(ptr);
        if !layout_on_cycle(tag) {
            let bytes = layout.size() as u64;
            if !self.flat_slab.try_recycle(ptr, tag, layout.size()) {
                dealloc_dead_node(ptr, layout);
            }
            self.record_direct_free(bytes);
            return Ok(());
        }
        let mut queue = IntrusiveDropQueue::new();
        queue.push_dead(ptr);
        self.drain_intrusive_queue_mut(&mut queue, &mut telemetry)
    }
}

/// C-ABI fast-path drop for a statically proven `Unique` (`rc == 1`) value.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer, and `word`
/// must be either a scalar or a live uniquely-owned (`rc == 1`) heap word from `ctx`.
#[expect(unsafe_code, reason = "C-ABI statically-unique drop entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_drop_unique(ctx: *mut RtContext, word: Word) {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    if let Some(c) = unsafe { ctx_mut(ctx) } {
        let _ = c.heap.drop_unique_inner(word);
    }
}

/// Checked C-ABI drop for a statically proven `Unique` (`rc == 1`) value, returning
/// `Word::unit()` on success or `#typeMismatch` / `#refCountError` atom on failure.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer, and `word`
/// must be either a scalar or a live heap word from `ctx`.
#[expect(
    unsafe_code,
    reason = "C-ABI checked statically-unique drop entrypoint"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_drop_unique_checked(ctx: *mut RtContext, word: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.drop_unique_inner(word) {
        Ok(()) => Word::unit(),
        Err(_) => Word::atom(builtin_atom::TYPE_MISMATCH),
    }
}

/// C-ABI poisoned-heap oracle returning `1` iff `word` is scalar or has `refcount == 1`,
/// else `0` (incrementing `unique_poison_trips`).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer, and `word`
/// must be either a scalar or a live heap word from `ctx`.
#[expect(
    unsafe_code,
    reason = "C-ABI poisoned-heap uniqueness oracle entrypoint"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_assert_unique(ctx: *mut RtContext, word: Word) -> u8 {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return 0;
    };
    u8::from(c.heap.assert_unique_inner(word).is_ok())
}

/// Enables (`enabled != 0`) or disables (`enabled == 0`) the poisoned-heap uniqueness oracle.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI poisoned-heap oracle toggle")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_set_assert_unique(ctx: *mut RtContext, enabled: u8) {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    if let Some(c) = unsafe { ctx_mut(ctx) } {
        c.heap.set_assert_unique_poison(enabled != 0);
    }
}

/// Returns total poisoned-heap uniqueness assertion trips recorded on `ctx` (`0` if null).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI poisoned-heap trip counter query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_unique_poison_trips(ctx: *const RtContext) -> u64 {
    // SAFETY: Forwarded to `ctx_ref` with caller's shared context precondition.
    unsafe { ctx_ref(ctx) }.map_or(0, |c| c.heap.unique_poison_trips())
}
