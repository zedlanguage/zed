//! Lock-free growable Chase–Lev work-stealing deque (Lê–Pop–Cohen–Nardelli
//! PPoPP 2013 memory-ordering formulation) backed by atomic pointer slots.
//!
//! `AtomicPtr<u8>` slots ensure 100% data-race-free wrap-around reads; retired
//! growth buffers stay live until `RawDequeCore` drops (`< 2 * max_live_capacity`).

use std::cell::Cell;
use std::marker::PhantomData;
use std::ptr::{NonNull, null_mut};
use std::sync::atomic::{AtomicIsize, AtomicPtr, Ordering, fence};
use std::sync::{Arc, Mutex, PoisonError};

use thiserror::Error;

/// Minimum allowed circular-buffer capacity for a Chase–Lev work-stealing deque.
pub const MIN_DEQUE_CAPACITY: usize = 4;

/// Result of a lock-free thief [`WorkStealer::steal`] attempt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Steal<T> {
    /// The target deque was empty.
    Empty,
    /// Successfully stole one item from the top (FIFO end) of the deque.
    Success(T),
    /// Lost a race against another thief or the owner; caller should retry.
    Retry,
}

/// Error returned by checked work-stealing deque construction or growth.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum DequeError {
    /// Supplied capacity was below [`MIN_DEQUE_CAPACITY`], not a power of two,
    /// or `initial_capacity > max_capacity`.
    #[error(
        "invalid work-stealing deque capacity: initial={initial}, max={max} \
         (must be powers of two >= 4 with initial <= max)"
    )]
    InvalidCapacity {
        /// Requested initial capacity.
        initial: usize,
        /// Requested maximum capacity.
        max: usize,
    },
    /// Deque reached its configured `max_capacity` bound and cannot grow further.
    #[error("work-stealing deque reached maximum capacity {capacity}")]
    Full {
        /// Configured upper capacity bound.
        capacity: usize,
    },
}

/// Immutable-capacity power-of-two ring buffer of atomic pointers.
struct RingBuf {
    slots: Box<[AtomicPtr<u8>]>,
    mask: usize,
}

impl RingBuf {
    fn new(cap: usize) -> Box<Self> {
        let slots = (0..cap).map(|_| AtomicPtr::new(null_mut())).collect();
        Box::new(Self {
            slots,
            mask: cap - 1,
        })
    }

    #[inline]
    fn cap(&self) -> usize {
        self.slots.len()
    }

    #[inline]
    fn slot(&self, idx: isize) -> &AtomicPtr<u8> {
        // Power-of-two mask maps wrapping `isize` indices directly into `0..cap`.
        &self.slots[(idx as usize) & self.mask]
    }
}

/// Heap-pinned [`RingBuf`] owner (`Box::leak` -> `Box::from_raw` on drop).
struct RetiredBuf(NonNull<RingBuf>);

#[expect(
    unsafe_code,
    reason = "RetiredBuf exclusively owns heap RingBuf<AtomicPtr<u8>>; cross-thread Send is sound"
)]
// SAFETY: `RingBuf` contains only `AtomicPtr<u8>` slots and an immutable `mask`.
unsafe impl Send for RetiredBuf {}

impl Drop for RetiredBuf {
    fn drop(&mut self) {
        #[expect(
            unsafe_code,
            reason = "reclaiming heap-allocated RingBuf owned by RetiredBuf when RawDequeCore drops"
        )]
        // SAFETY: created by `Box::leak` and reclaimed once on `RawDequeCore::drop`.
        unsafe {
            drop(Box::from_raw(self.0.as_ptr()));
        }
    }
}

/// Shared synchronization core owned by one [`RawWorkWorker`] and any number of
/// [`RawWorkStealer`]s.
/// 64-byte cache-line padding preventing `top`/`bottom` false sharing.
#[repr(align(64))]
struct CachePadded<T>(T);

struct RawDequeCore {
    top: CachePadded<AtomicIsize>,
    bottom: CachePadded<AtomicIsize>,
    array: AtomicPtr<RingBuf>,
    max_cap: usize,
    /// Owns all live/retired `RingBuf`s until `Drop`.
    buffers: Mutex<Vec<RetiredBuf>>,
}

/// Bounds ring storage and keeps signed Chase–Lev index differences representable.
pub(crate) fn validate_capacity(initial_cap: usize, max_cap: usize) -> Result<(), DequeError> {
    if initial_cap < MIN_DEQUE_CAPACITY
        || !initial_cap.is_power_of_two()
        || !max_cap.is_power_of_two()
        || max_cap > (1 << 20)
        || initial_cap > max_cap
    {
        return Err(DequeError::InvalidCapacity {
            initial: initial_cap,
            max: max_cap,
        });
    }
    Ok(())
}

impl RawDequeCore {
    fn new(initial_cap: usize, max_cap: usize) -> Result<Arc<Self>, DequeError> {
        validate_capacity(initial_cap, max_cap)?;
        let buf_ptr = NonNull::from(Box::leak(RingBuf::new(initial_cap)));
        Ok(Arc::new(Self {
            top: CachePadded(AtomicIsize::new(0)),
            bottom: CachePadded(AtomicIsize::new(0)),
            array: AtomicPtr::new(buf_ptr.as_ptr()),
            max_cap,
            buffers: Mutex::new(vec![RetiredBuf(buf_ptr)]),
        }))
    }

    /// Borrows a live [`RingBuf`] pointer owned by `self.buffers`.
    #[inline]
    fn buf_ref(&self, ptr: *const RingBuf) -> &RingBuf {
        #[expect(
            unsafe_code,
            reason = "RingBuf is owned by self.buffers until RawDequeCore::drop, outliving &self"
        )]
        // SAFETY: `self.buffers` owns every `RingBuf` until `RawDequeCore::drop`.
        unsafe {
            &*ptr
        }
    }
}

/// Single-owner LIFO end of a raw Chase–Lev work-stealing deque (`Send`, `!Sync`).
///
/// `!Sync` statically prevents concurrent `push`/`pop` calls from multiple threads.
pub(crate) struct RawWorkWorker {
    core: Arc<RawDequeCore>,
    active_buf: Cell<*const RingBuf>,
    /// Cached lower bound on `core.top` (monotonic) for fast non-full `push`.
    cached_top: Cell<isize>,
    _not_sync: PhantomData<Cell<()>>,
}

#[expect(
    unsafe_code,
    reason = "RawWorkWorker has exclusive producer access (!Sync); sending to one thread is sound"
)]
// SAFETY: `!Sync` preserves single-owner access across thread moves.
unsafe impl Send for RawWorkWorker {}

/// Cloneable multi-thief FIFO end of a raw Chase–Lev work-stealing deque.
#[derive(Clone)]
pub(crate) struct RawWorkStealer {
    core: Arc<RawDequeCore>,
}

#[expect(
    unsafe_code,
    reason = "RawWorkStealer only reads atomic fields and immutable RingBufs owned by Arc<RawDequeCore>"
)]
// SAFETY: `RawWorkStealer` performs exclusively atomic operations on `RawDequeCore`.
unsafe impl Send for RawWorkStealer {}

#[expect(
    unsafe_code,
    reason = "RawWorkStealer shares only atomic fields and immutable RingBufs owned by Arc<RawDequeCore>"
)]
// SAFETY: All `RawWorkStealer` methods take `&self` and use atomic synchronization.
unsafe impl Sync for RawWorkStealer {}

/// Creates a matched `(RawWorkWorker, RawWorkStealer)` pair.
pub(crate) fn raw_work_deque(
    initial_cap: usize,
    max_cap: usize,
) -> Result<(RawWorkWorker, RawWorkStealer), DequeError> {
    let core = RawDequeCore::new(initial_cap, max_cap)?;
    let init_ptr = core.array.load(Ordering::Relaxed) as *const RingBuf;
    let worker = RawWorkWorker {
        core: Arc::clone(&core),
        active_buf: Cell::new(init_ptr),
        cached_top: Cell::new(0),
        _not_sync: PhantomData,
    };
    let stealer = RawWorkStealer { core };
    Ok((worker, stealer))
}

impl RawWorkWorker {
    /// Pushes `ptr` onto the owner's LIFO bottom in `O(1)` amortized lock-free time.
    pub(crate) fn push(&self, ptr: NonNull<u8>) -> Result<(), DequeError> {
        let b = self.core.bottom.0.load(Ordering::Relaxed);
        let mut buf_ptr = self.active_buf.get();
        let mut buf = self.core.buf_ref(buf_ptr);
        if b.wrapping_sub(self.cached_top.get()) >= buf.cap() as isize {
            let t = self.core.top.0.load(Ordering::Acquire);
            self.cached_top.set(t);
            if b.wrapping_sub(t) >= buf.cap() as isize {
                buf_ptr = self.grow(buf, t, b)?;
                buf = self.core.buf_ref(buf_ptr);
            }
        }
        // PPoPP 2013: Relaxed slot write is published by `bottom.store(Release)`.
        buf.slot(b).store(ptr.as_ptr(), Ordering::Relaxed);
        self.core
            .bottom
            .0
            .store(b.wrapping_add(1), Ordering::Release);
        Ok(())
    }

    /// Doubles the backing ring buffer up to `max_cap`, copying live `[t..b)` slots.
    fn grow(&self, old_buf: &RingBuf, t: isize, b: isize) -> Result<*const RingBuf, DequeError> {
        let old_cap = old_buf.cap();
        if old_cap >= self.core.max_cap {
            return Err(DequeError::Full {
                capacity: self.core.max_cap,
            });
        }
        let next_cap = old_cap.saturating_mul(2).min(self.core.max_cap);
        let new_buf = RingBuf::new(next_cap);
        let mut idx = t;
        while idx != b {
            let val = old_buf.slot(idx).load(Ordering::Relaxed);
            // Published atomically by the Release store to `self.core.array` below.
            new_buf.slot(idx).store(val, Ordering::Relaxed);
            idx = idx.wrapping_add(1);
        }
        let new_ptr = NonNull::from(Box::leak(new_buf));
        {
            let mut guard = self
                .core
                .buffers
                .lock()
                .unwrap_or_else(PoisonError::into_inner);
            guard.push(RetiredBuf(new_ptr));
        }
        self.core.array.store(new_ptr.as_ptr(), Ordering::Release);
        self.active_buf.set(new_ptr.as_ptr() as *const RingBuf);
        Ok(new_ptr.as_ptr() as *const RingBuf)
    }

    /// Pops the most recently pushed item from the owner's LIFO bottom in `O(1)`.
    pub(crate) fn pop(&self) -> Option<NonNull<u8>> {
        let b = self.core.bottom.0.load(Ordering::Relaxed).wrapping_sub(1);
        let buf = self.core.buf_ref(self.active_buf.get());
        // Release preserves P0982R1 release-sequence chain for thieves.
        self.core.bottom.0.store(b, Ordering::Release);
        fence(Ordering::SeqCst);
        let t = self.core.top.0.load(Ordering::Relaxed);
        self.cached_top.set(t);
        let diff = b.wrapping_sub(t);
        if diff < 0 {
            // Empty (b + 1 == t): PPoPP 2013 Relaxed restore.
            self.core
                .bottom
                .0
                .store(b.wrapping_add(1), Ordering::Relaxed);
            return None;
        }
        let raw = buf.slot(b).load(Ordering::Relaxed);
        if diff > 0 {
            return NonNull::new(raw);
        }
        let next_t = t.wrapping_add(1);
        let won = self
            .core
            .top
            .0
            .compare_exchange(t, next_t, Ordering::SeqCst, Ordering::Relaxed)
            .is_ok();
        self.cached_top.set(next_t);
        self.core
            .bottom
            .0
            .store(b.wrapping_add(1), Ordering::Relaxed);
        if won { NonNull::new(raw) } else { None }
    }

    /// Returns the approximate number of queued elements (`0` if empty).
    #[must_use]
    pub(crate) fn approx_len(&self) -> usize {
        let b = self.core.bottom.0.load(Ordering::Relaxed);
        let t = self.core.top.0.load(Ordering::Relaxed);
        let diff = b.wrapping_sub(t);
        if diff > 0 { diff as usize } else { 0 }
    }
}

impl RawWorkStealer {
    /// Attempts to steal the oldest element from the FIFO top in `O(1)` lock-free time.
    pub(crate) fn steal(&self) -> Steal<NonNull<u8>> {
        let t = self.core.top.0.load(Ordering::Acquire);
        fence(Ordering::SeqCst);
        let b = self.core.bottom.0.load(Ordering::Acquire);
        if b.wrapping_sub(t) <= 0 {
            return Steal::Empty;
        }
        let buf = self.core.buf_ref(self.core.array.load(Ordering::Acquire));
        let raw = buf.slot(t).load(Ordering::Acquire);
        if self
            .core
            .top
            .0
            .compare_exchange(t, t.wrapping_add(1), Ordering::SeqCst, Ordering::Relaxed)
            .is_ok()
        {
            NonNull::new(raw).map_or(Steal::Empty, Steal::Success)
        } else {
            Steal::Retry
        }
    }

    /// Returns `true` when the deque currently appears empty.
    #[must_use]
    pub(crate) fn is_empty(&self) -> bool {
        let t = self.core.top.0.load(Ordering::Relaxed);
        let b = self.core.bottom.0.load(Ordering::Relaxed);
        b.wrapping_sub(t) <= 0
    }
}

struct OwnedCleanup<T: Send> {
    core: Arc<RawDequeCore>,
    // `Mutex<T>` is `Sync` for `T: Send` and preserves dropck ownership of `T`.
    _marker: PhantomData<Mutex<T>>,
}

impl<T: Send> Drop for OwnedCleanup<T> {
    fn drop(&mut self) {
        // Exclusively owned on drop: reclaim remaining boxed `T`s in `[top..bottom)`.
        let t = self.core.top.0.load(Ordering::Relaxed);
        let b = self.core.bottom.0.load(Ordering::Relaxed);
        if b.wrapping_sub(t) <= 0 {
            return;
        }
        let buf = self.core.buf_ref(self.core.array.load(Ordering::Relaxed));
        let mut idx = t;
        while idx != b {
            let raw = buf.slot(idx).load(Ordering::Relaxed);
            if !raw.is_null() {
                #[expect(
                    unsafe_code,
                    reason = "reclaiming owned Box<T> slots when the last WorkWorker/WorkStealer drops"
                )]
                // SAFETY: created via `Box::into_raw` in `WorkWorker::push`.
                unsafe {
                    drop(Box::from_raw(raw.cast::<T>()));
                }
            }
            idx = idx.wrapping_add(1);
        }
    }
}

/// Safe single-owner LIFO end of a typed Chase–Lev work-stealing deque.
pub struct WorkWorker<T: Send> {
    raw: RawWorkWorker,
    _cleanup: Arc<OwnedCleanup<T>>,
}

/// Safe cloneable multi-thief FIFO end of a typed Chase–Lev work-stealing deque.
pub struct WorkStealer<T: Send> {
    raw: RawWorkStealer,
    cleanup: Arc<OwnedCleanup<T>>,
}

impl<T: Send> Clone for WorkStealer<T> {
    fn clone(&self) -> Self {
        Self {
            raw: self.raw.clone(),
            cleanup: Arc::clone(&self.cleanup),
        }
    }
}

/// Constructs a safe typed Chase–Lev `(WorkWorker<T>, WorkStealer<T>)` pair.
pub fn work_deque<T: Send>(
    initial_cap: usize,
    max_cap: usize,
) -> Result<(WorkWorker<T>, WorkStealer<T>), DequeError> {
    let (raw_w, raw_s) = raw_work_deque(initial_cap, max_cap)?;
    let cleanup = Arc::new(OwnedCleanup {
        core: Arc::clone(&raw_w.core),
        _marker: PhantomData,
    });
    Ok((
        WorkWorker {
            raw: raw_w,
            _cleanup: Arc::clone(&cleanup),
        },
        WorkStealer {
            raw: raw_s,
            cleanup,
        },
    ))
}

impl<T: Send> WorkWorker<T> {
    /// Pushes `item` onto the owner's LIFO bottom in `O(1)` amortized time.
    pub fn push(&self, item: T) -> Result<(), DequeError> {
        let nn_t = NonNull::from(Box::leak(Box::new(item)));
        if let Err(err) = self.raw.push(nn_t.cast::<u8>()) {
            #[expect(
                unsafe_code,
                reason = "reclaiming freshly boxed item after bounded deque full error"
            )]
            // SAFETY: `nn_t` was created by `Box::leak(Box::new(item))` above
            // and never published into the deque.
            unsafe {
                drop(Box::from_raw(nn_t.as_ptr()));
            }
            return Err(err);
        }
        Ok(())
    }

    /// Pops the newest item from the owner's LIFO bottom in `O(1)` time.
    #[must_use]
    pub fn pop(&self) -> Option<T> {
        let nn = self.raw.pop()?;
        #[expect(
            unsafe_code,
            reason = "unboxing exclusively popped Box<T> from Chase-Lev deque"
        )]
        // SAFETY: `nn` was created by `Box::into_raw` in `WorkWorker::push` and
        // won exclusively by this `pop()`.
        let val = unsafe { *Box::from_raw(nn.as_ptr().cast::<T>()) };
        Some(val)
    }

    /// Returns the approximate number of queued items.
    #[must_use]
    pub fn len(&self) -> usize {
        self.raw.approx_len()
    }

    /// Returns `true` when the deque currently holds zero items.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl<T: Send> WorkStealer<T> {
    /// Attempts to steal the oldest item from the FIFO top in `O(1)` time.
    #[must_use]
    pub fn steal(&self) -> Steal<T> {
        match self.raw.steal() {
            Steal::Empty => Steal::Empty,
            Steal::Retry => Steal::Retry,
            Steal::Success(nn) => {
                #[expect(
                    unsafe_code,
                    reason = "unboxing exclusively stolen Box<T> from Chase-Lev deque"
                )]
                // SAFETY: `nn` was created by `Box::into_raw` in `WorkWorker::push`
                // and won exclusively via `SeqCst` CAS in `RawWorkStealer::steal()`.
                let val = unsafe { *Box::from_raw(nn.as_ptr().cast::<T>()) };
                Steal::Success(val)
            }
        }
    }

    /// Returns `true` when the target deque currently appears empty.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.raw.is_empty()
    }
}
