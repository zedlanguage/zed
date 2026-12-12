//! Stack-pinned zero-allocation fork-join job descriptor (`JobHeader` +
//! `JobSlot<FB, B>`) with strict panic capture and acquire-release completion.
//!
//! A [`JobSlot`] lives directly on the promoting caller's stack frame and is
//! never reborrowed (`&JobSlot`/`&mut JobSlot`) or dropped while a thief may
//! access it:
//! 1. All concurrent accesses (`JobHeader::is_completed_raw`,
//!    `JobHeader::execute`, `JobSlot::exec_trampoline`) operate strictly
//!    through the initial raw `NonNull<JobHeader>` pointer derived from
//!    `NonNull::from(&slot)` using `ptr::addr_of!` + `UnsafeCell::raw_get`
//!    (zero `&JobSlot` or `&mut MaybeUninit` created concurrently, 100%
//!    Stacked/Tree Borrows & LLVM `noalias` sound).
//! 2. Exclusive `&self`/`&mut self` access resumes only after either proving
//!    the job was never stolen (reclaimed) or observing [`JOB_COMPLETED`] with
//!    `Ordering::Acquire` via `JobHeader::is_completed_raw`.

use std::cell::UnsafeCell;
use std::mem::MaybeUninit;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::ptr::{NonNull, addr_of};
use std::sync::atomic::{AtomicU8, Ordering};
use std::thread::Result as ThreadResult;

use crate::heartbeat_ctx::WorkerCtx;
use crate::heartbeat_pool::PoolState;

/// Job is queued and waiting for execution (`func` initialized, `result` uninit).
const JOB_QUEUED: u8 = 0;
/// Thief finished executing `func` and populated `result` (`Release`).
const JOB_COMPLETED: u8 = 1;
/// Owner has moved out either `func` or `result`; `Drop` is a no-op.
const JOB_CONSUMED: u8 = 2;

/// Type-erased prefix header placed at byte offset 0 of every [`JobSlot`].
#[repr(C)]
pub(crate) struct JobHeader {
    exec: fn(NonNull<JobHeader>, &WorkerCtx<'_>),
    state: AtomicU8,
}

impl JobHeader {
    /// Polls completion strictly through `ptr` without reborrowing `&JobSlot`.
    #[inline]
    pub(crate) fn is_completed_raw(ptr: NonNull<Self>) -> bool {
        #[expect(
            unsafe_code,
            reason = "atomic Acquire load of JobHeader::state via raw pointer without creating a &JobSlot reference while thief is active"
        )]
        // SAFETY: `ptr` points to a stack-pinned `JobHeader` alive on the
        // owner's frame until `JOB_COMPLETED` is observed; `state` is an
        // `AtomicU8` accessed solely via atomic operations.
        unsafe {
            (*addr_of!((*ptr.as_ptr()).state)).load(Ordering::Acquire) == JOB_COMPLETED
        }
    }

    #[inline]
    pub(crate) fn execute(ptr: NonNull<Self>, ctx: &WorkerCtx<'_>) {
        #[expect(
            unsafe_code,
            reason = "reading immutable exec function pointer via addr_of! from live stack-pinned JobHeader won exclusively by thief"
        )]
        // SAFETY: `ptr` was won exclusively via Chase-Lev steal or injector pop
        // and remains pinned on its owner's stack until `JOB_COMPLETED` is stored.
        let exec_fn = unsafe { addr_of!((*ptr.as_ptr()).exec).read() };
        exec_fn(ptr, ctx);
    }
}

/// Stack-pinned typed fork-join slot holding the promoted closure `FB` and
/// its captured execution result (including any panic payload).
#[repr(C)]
pub(crate) struct JobSlot<FB, B> {
    header: JobHeader,
    func: UnsafeCell<MaybeUninit<FB>>,
    result: UnsafeCell<MaybeUninit<ThreadResult<B>>>,
}

impl<FB, B> JobSlot<FB, B>
where
    FB: FnOnce(&WorkerCtx<'_>) -> B + Send,
    B: Send,
{
    pub(crate) fn new(func: FB) -> Self {
        Self {
            header: JobHeader {
                exec: Self::exec_trampoline,
                state: AtomicU8::new(JOB_QUEUED),
            },
            func: UnsafeCell::new(MaybeUninit::new(func)),
            result: UnsafeCell::new(MaybeUninit::uninit()),
        }
    }

    /// Returns a type-erased header pointer carrying full provenance over `Self`.
    ///
    /// Must be called once before publishing; the owner must not reborrow
    /// `&self` until the job is reclaimed or `JobHeader::is_completed_raw`
    /// returns `true`.
    #[inline]
    pub(crate) fn header_ptr(&self) -> NonNull<JobHeader> {
        // Deriving from `self` (not `&self.header`) preserves provenance across
        // `func` and `result` `UnsafeCell` fields under Stacked/Tree Borrows;
        // `#[repr(C)]` guarantees `header` resides at byte offset 0.
        NonNull::from(self).cast::<JobHeader>()
    }

    /// Moves out the unexecuted closure after proving the job was never stolen.
    pub(crate) fn take_unrun(&self) -> FB {
        self.header.state.store(JOB_CONSUMED, Ordering::Relaxed);
        #[expect(
            unsafe_code,
            reason = "owner reads initialized un-stolen JobSlot::func via UnsafeCell::raw_get after reclaiming it"
        )]
        // SAFETY: Caller proved the job pointer was either never published or
        // reclaimed before any thief claimed it, so `func` is initialized and
        // unaliased. Marking `JOB_CONSUMED` prevents double-drop in `Drop`.
        unsafe {
            UnsafeCell::raw_get(addr_of!(self.func))
                .read()
                .assume_init()
        }
    }

    /// Moves out the completed `ThreadResult<B>` after observing `JOB_COMPLETED` (`Acquire`).
    pub(crate) fn take_result(&self) -> ThreadResult<B> {
        self.header.state.store(JOB_CONSUMED, Ordering::Relaxed);
        #[expect(
            unsafe_code,
            reason = "owner reads initialized JobSlot::result via UnsafeCell::raw_get after Acquire sync with thief"
        )]
        // SAFETY: `JobHeader::is_completed_raw` observed `JOB_COMPLETED` with
        // `Acquire`, establishing happens-before from the thief's write to
        // `self.result` and guaranteeing the thief never touches `self` again.
        unsafe {
            UnsafeCell::raw_get(addr_of!(self.result))
                .read()
                .assume_init()
        }
    }

    fn exec_trampoline(header_ptr: NonNull<JobHeader>, ctx: &WorkerCtx<'_>) {
        let pool: &PoolState = ctx.pool();
        let slot_ptr: *const Self = header_ptr.cast::<Self>().as_ptr();
        #[expect(
            unsafe_code,
            reason = "reading FB via addr_of! + UnsafeCell::raw_get from #[repr(C)] JobSlot<FB, B> without creating &mut"
        )]
        // SAFETY: `header_ptr` originated from `JobSlot::<FB, B>::header_ptr`
        // (full provenance over `Self`), `#[repr(C)]` places `header` at offset 0,
        // and this thief owns exclusive execution rights until `JOB_COMPLETED`.
        let func = unsafe {
            let func_cell = addr_of!((*slot_ptr).func);
            UnsafeCell::raw_get(func_cell).read().assume_init()
        };
        let res = catch_unwind(AssertUnwindSafe(move || func(ctx)));
        if res.is_err() {
            pool.stats.panics_caught.fetch_add(1, Ordering::Relaxed);
        }
        ctx.flush_local_stats();
        #[expect(
            unsafe_code,
            reason = "writing JobSlot::result via raw pointer and publishing JOB_COMPLETED with Release (zero &mut created)"
        )]
        // SAFETY: Thief holds exclusive access to `result` via raw pointer
        // until the `Release` store to `header.state`, after which `slot_ptr`
        // is never dereferenced again.
        unsafe {
            let res_cell = addr_of!((*slot_ptr).result);
            UnsafeCell::raw_get(res_cell).write(MaybeUninit::new(res));
            (*addr_of!((*slot_ptr).header.state)).store(JOB_COMPLETED, Ordering::Release);
        }
        // Only touch `pool` (never `slot_ptr`) after the `Release` store.
        pool.notify_completion();
    }
}

impl<FB, B> Drop for JobSlot<FB, B> {
    fn drop(&mut self) {
        match *self.header.state.get_mut() {
            JOB_QUEUED => {
                #[expect(
                    unsafe_code,
                    reason = "dropping initialized unrun closure FB on unwind after reclaiming un-stolen JobSlot"
                )]
                // SAFETY: `JOB_QUEUED` means `func` was initialized and never
                // moved out by a thief or `take_unrun`.
                unsafe {
                    (*self.func.get()).assume_init_drop();
                }
            }
            JOB_COMPLETED => {
                #[expect(
                    unsafe_code,
                    reason = "dropping initialized ThreadResult<B> on unwind after awaiting stolen JobSlot completion"
                )]
                // SAFETY: `JOB_COMPLETED` means the thief wrote `result` and
                // released exclusive ownership back to this thread.
                unsafe {
                    (*self.result.get()).assume_init_drop();
                }
            }
            _ => {}
        }
    }
}
