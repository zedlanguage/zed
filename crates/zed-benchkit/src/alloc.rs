//! Lock-free process-global heap byte counting allocator for `zed-benchkit`.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU64, Ordering};

/// Global monotonic counter of heap bytes requested through [`CountingAllocator`].
static ALLOCATED_BYTES: AtomicU64 = AtomicU64::new(0);

/// Returns cumulative bytes allocated via [`CountingAllocator`] since process start.
#[must_use]
#[inline]
pub fn allocated_bytes() -> u64 {
    ALLOCATED_BYTES.load(Ordering::Relaxed)
}

/// Thin lock-free counting allocator wrapping [`System`].
///
/// Install with `#[global_allocator] static ALLOC: CountingAllocator = CountingAllocator;`
/// in benchmark binaries to meter allocation scaling alongside work scaling.
/// Allocation counters are process-global: run scaling binaries single-threaded
/// (`--test-threads=1`) without background worker threads allocating during
/// measured regions (inherited PMU events also attach only to threads spawned
/// inside the measured window).
///
/// Explicitly implements `alloc_zeroed` delegating directly to
/// [`GlobalAlloc::alloc_zeroed`] on [`System`] so OS zero-page (`calloc`)
/// behavior is preserved without double-zeroing. `alloc` and `alloc_zeroed`
/// record `layout.size()`; `realloc` records `new_size` as a conservative upper
/// bound on requested heap traffic because a reallocation may copy into a newly
/// allocated `new_size`-byte buffer.
#[derive(Clone, Copy, Debug, Default)]
pub struct CountingAllocator;

#[inline]
fn record_allocation(ptr: *mut u8, bytes: usize) -> *mut u8 {
    if !ptr.is_null() {
        ALLOCATED_BYTES.fetch_add(bytes as u64, Ordering::Relaxed);
    }
    ptr
}

#[expect(
    unsafe_code,
    reason = "implementing std::alloc::GlobalAlloc requires an unsafe impl delegating to System"
)]
// SAFETY: Every method delegates directly to `std::alloc::System` with the exact
// incoming arguments and only increments an `AtomicU64` counter.
unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: forwarded verbatim to `System::alloc` with caller's layout preconditions.
        record_allocation(unsafe { System.alloc(layout) }, layout.size())
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        // SAFETY: forwarded verbatim to `System::alloc_zeroed` with caller's layout preconditions.
        record_allocation(unsafe { System.alloc_zeroed(layout) }, layout.size())
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: forwarded verbatim to `System::dealloc` with caller's ptr/layout preconditions.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: forwarded verbatim to `System::realloc` with caller's preconditions.
        record_allocation(unsafe { System.realloc(ptr, layout, new_size) }, new_size)
    }
}
