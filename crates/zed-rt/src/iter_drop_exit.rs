//! `EXIT-nofree` fast path and leak-verifying normal-exit reclamation
//! (`design/05-01 §2.9(3)-(4)`).

use thiserror::Error;

use crate::heap::{RtError, RtHeap};
use crate::iter_drop::DropTelemetry;
use crate::iter_drop_resources::ResourceFinalizerRegistry;
use crate::iter_drop_retire::RetireQueue;
use crate::owned::OwnedWord;
use crate::word::Word;

/// Policy governing pure-heap reclamation at normal program exit (`design/05-01 §2.9(3)-(4)`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum ExitReclaimPolicy {
    /// Default verification policy for `zedc test` and differential harnesses:
    /// runs all explicit-resource finalizers in strict DAG postorder, drops pure roots,
    /// drains pending retired nodes, and fails closed if `live_objects != 0 || live_bytes != 0`.
    #[default]
    FullTeardownVerify,
    /// Optimized standalone exit fast path (`EXIT-nofree`):
    /// runs all explicit-resource finalizers in strict DAG postorder, then skips walking
    /// and freeing pure heap memory in `O(1)` so the OS reclaims the address space.
    ExitNoFreePure,
}

/// Error returned by [`exit_reclaim_raw`] or [`exit_reclaim_owned`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ExitReclaimError {
    /// Heap teardown encountered a runtime error.
    #[error(transparent)]
    Runtime(#[from] RtError),
    /// Full teardown completed with unreleased heap objects still live.
    #[error(
        "heap leak detected at exit: {live_objects} live object(s), {live_bytes} live byte(s) remaining"
    )]
    HeapLeak {
        /// Remaining unreleased heap objects.
        live_objects: u64,
        /// Remaining unreleased heap bytes.
        live_bytes: u64,
    },
}

/// Summary report returned by [`exit_reclaim_raw`] and [`exit_reclaim_owned`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExitReclaimReport {
    /// Policy that was executed.
    pub policy: ExitReclaimPolicy,
    /// Number of explicit-resource finalizers executed in DAG postorder.
    pub finalizers_run: usize,
    /// Number of pure heap objects freed during exit teardown (`0` under `ExitNoFreePure`).
    pub freed_objects: u64,
    /// Pure heap bytes freed during exit teardown (`0` under `ExitNoFreePure`).
    pub freed_bytes: u64,
    /// Pure heap objects intentionally skipped in `O(1)` under `ExitNoFreePure` (`0` under `FullTeardownVerify`).
    pub skipped_pure_objects: u64,
    /// Pure heap bytes intentionally skipped in `O(1)` under `ExitNoFreePure` (`0` under `FullTeardownVerify`).
    pub skipped_pure_bytes: u64,
}

fn finish_full_verify(
    heap: &mut RtHeap,
    retire_queue: &mut RetireQueue,
    finalizers_run: usize,
    telemetry: DropTelemetry,
) -> Result<ExitReclaimReport, ExitReclaimError> {
    let drained = retire_queue.drain_all(heap)?;
    let stats = heap.stats();
    if stats.live_objects != 0 || stats.live_bytes != 0 {
        return Err(ExitReclaimError::HeapLeak {
            live_objects: stats.live_objects,
            live_bytes: stats.live_bytes,
        });
    }
    Ok(ExitReclaimReport {
        policy: ExitReclaimPolicy::FullTeardownVerify,
        finalizers_run,
        freed_objects: telemetry.freed_objects + drained.freed_objects,
        freed_bytes: telemetry.freed_bytes + drained.freed_bytes,
        skipped_pure_objects: 0,
        skipped_pure_bytes: 0,
    })
}

fn finish_nofree(heap: &RtHeap, finalizers_run: usize) -> ExitReclaimReport {
    let stats = heap.stats();
    ExitReclaimReport {
        policy: ExitReclaimPolicy::ExitNoFreePure,
        finalizers_run,
        freed_objects: 0,
        freed_bytes: 0,
        skipped_pure_objects: stats.live_objects,
        skipped_pure_bytes: stats.live_bytes,
    }
}

fn reclaim_raw_after_finalizers(
    heap: &mut RtHeap,
    retire_queue: &mut RetireQueue,
    finalizers_run: usize,
    pure_roots: &[Word],
    policy: ExitReclaimPolicy,
) -> Result<ExitReclaimReport, ExitReclaimError> {
    match policy {
        ExitReclaimPolicy::ExitNoFreePure => Ok(finish_nofree(heap, finalizers_run)),
        ExitReclaimPolicy::FullTeardownVerify => {
            let mut telemetry = DropTelemetry::default();
            for &root in pure_roots {
                heap.iter_drop_word_mut(root, &mut telemetry)?;
            }
            finish_full_verify(heap, retire_queue, finalizers_run, telemetry)
        }
    }
}

fn validate_owned_exit_preconditions(
    heap: &RtHeap,
    retire_queue: &RetireQueue,
    pure_roots: &[OwnedWord],
    policy: ExitReclaimPolicy,
) -> Result<(), ExitReclaimError> {
    retire_queue.check_heap(heap)?;
    if matches!(policy, ExitReclaimPolicy::FullTeardownVerify) {
        for owned in pure_roots {
            heap.check_owned(owned)?;
        }
    }
    Ok(())
}

fn reclaim_owned_after_finalizers(
    heap: &mut RtHeap,
    retire_queue: &mut RetireQueue,
    finalizers_run: usize,
    pure_roots: &mut Vec<OwnedWord>,
    policy: ExitReclaimPolicy,
) -> Result<ExitReclaimReport, ExitReclaimError> {
    match policy {
        ExitReclaimPolicy::ExitNoFreePure => Ok(finish_nofree(heap, finalizers_run)),
        ExitReclaimPolicy::FullTeardownVerify => {
            let mut telemetry = DropTelemetry::default();
            for owned in pure_roots.drain(..) {
                heap.iter_drop_word_mut(owned.word, &mut telemetry)?;
            }
            finish_full_verify(heap, retire_queue, finalizers_run, telemetry)
        }
    }
}

/// Executes normal-exit reclamation over raw [`Word`] roots according to `policy`.
///
/// - Under [`ExitReclaimPolicy::ExitNoFreePure`]: validates `retire_queue` ownership,
///   executes all registered explicit-resource finalizers in strict DAG postorder, and
///   skips walking/freeing pure heap allocations in `O(1)` with zero heap allocation.
/// - Under [`ExitReclaimPolicy::FullTeardownVerify`]: validates `retire_queue` ownership,
///   executes all explicit-resource finalizers, drops every root in `pure_roots` via
///   zero-allocation intrusive teardown, flushes `retire_queue`, and fails closed with
///   [`ExitReclaimError::HeapLeak`] unless `heap.live_objects() == 0 && heap.stats().live_bytes == 0`.
///
/// # Safety
/// Under [`ExitReclaimPolicy::FullTeardownVerify`], every heap-pointer [`Word`] in
/// `pure_roots` must point to a live [`crate::RcHeader`] allocated by `heap` with one
/// owned reference count transferred to this call.
#[expect(
    unsafe_code,
    reason = "public unsafe-contract raw-Word exit reclamation entrypoint matching RtHeap::dec_rc"
)]
pub unsafe fn exit_reclaim_raw<C>(
    heap: &mut RtHeap,
    retire_queue: &mut RetireQueue,
    resources: &mut ResourceFinalizerRegistry<C>,
    ctx: &mut C,
    pure_roots: &[Word],
    policy: ExitReclaimPolicy,
) -> Result<ExitReclaimReport, ExitReclaimError> {
    retire_queue.check_heap(heap)?;
    let finalizers_run = resources.release_all(ctx);
    reclaim_raw_after_finalizers(heap, retire_queue, finalizers_run, pure_roots, policy)
}

/// Safe linear-handle counterpart to [`exit_reclaim_raw`] operating on [`OwnedWord`] roots.
///
/// Validates `retire_queue` ownership (and every handle in `pure_roots` under
/// [`ExitReclaimPolicy::FullTeardownVerify`]) **before** executing any explicit-resource
/// finalizer or draining any root. Under [`ExitReclaimPolicy::ExitNoFreePure`], executes
/// all explicit-resource finalizers in strict DAG postorder and skips walking `pure_roots`
/// and `retire_queue` in `O(1)`.
pub fn exit_reclaim_owned<C>(
    heap: &mut RtHeap,
    retire_queue: &mut RetireQueue,
    resources: &mut ResourceFinalizerRegistry<C>,
    ctx: &mut C,
    pure_roots: &mut Vec<OwnedWord>,
    policy: ExitReclaimPolicy,
) -> Result<ExitReclaimReport, ExitReclaimError> {
    validate_owned_exit_preconditions(heap, retire_queue, pure_roots, policy)?;
    let finalizers_run = resources.release_all(ctx);
    reclaim_owned_after_finalizers(heap, retire_queue, finalizers_run, pure_roots, policy)
}

impl RtHeap {
    /// Executes normal-exit reclamation over raw [`Word`] roots using this heap's
    /// internal [`RetireQueue`] and the caller-supplied explicit-resource registry.
    ///
    /// Under [`ExitReclaimPolicy::FullTeardownVerify`], temporarily forces eager
    /// zero-allocation intrusive teardown (`retire_quantum = 0`), flushes every
    /// previously deferred node in `self.retire`, and fails closed with
    /// [`ExitReclaimError::HeapLeak`] if any live object or byte remains.
    /// Under [`ExitReclaimPolicy::ExitNoFreePure`], executes all registered explicit
    /// resource finalizers in strict DAG postorder and skips walking pure heap roots
    /// and `self.retire` in `O(1)` so the OS reclaims the address space.
    ///
    /// # Safety
    /// Under [`ExitReclaimPolicy::FullTeardownVerify`], every heap-pointer [`Word`] in
    /// `pure_roots` must point to a live [`crate::RcHeader`] allocated by `self` with
    /// one owned reference count transferred to this call.
    #[expect(
        unsafe_code,
        reason = "public unsafe-contract raw-Word exit reclamation over RtHeap internal RetireQueue"
    )]
    pub unsafe fn exit_reclaim_raw_roots<C>(
        &mut self,
        resources: &mut ResourceFinalizerRegistry<C>,
        ctx: &mut C,
        pure_roots: &[Word],
        policy: ExitReclaimPolicy,
    ) -> Result<ExitReclaimReport, ExitReclaimError> {
        let mut rq = std::mem::take(&mut self.retire);
        let saved_quantum = std::mem::replace(&mut self.retire_quantum, 0);
        let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            // SAFETY: Caller upholds the `exit_reclaim_raw` raw-Word ownership contract.
            unsafe { exit_reclaim_raw(self, &mut rq, resources, ctx, pure_roots, policy) }
        }));
        self.retire = rq;
        self.retire_quantum = saved_quantum;
        match outcome {
            Ok(res) => res,
            Err(payload) => std::panic::resume_unwind(payload),
        }
    }

    /// Safe linear-handle counterpart to [`Self::exit_reclaim_raw_roots`] operating on
    /// [`OwnedWord`] roots over this heap's internal [`RetireQueue`].
    pub fn exit_reclaim_owned_roots<C>(
        &mut self,
        resources: &mut ResourceFinalizerRegistry<C>,
        ctx: &mut C,
        pure_roots: &mut Vec<OwnedWord>,
        policy: ExitReclaimPolicy,
    ) -> Result<ExitReclaimReport, ExitReclaimError> {
        let mut rq = std::mem::take(&mut self.retire);
        let saved_quantum = std::mem::replace(&mut self.retire_quantum, 0);
        let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            exit_reclaim_owned(self, &mut rq, resources, ctx, pure_roots, policy)
        }));
        self.retire = rq;
        self.retire_quantum = saved_quantum;
        match outcome {
            Ok(res) => res,
            Err(payload) => std::panic::resume_unwind(payload),
        }
    }
}
