//! Zero-allocation iterative teardown, amortized heartbeat retire queue, and
//! `EXIT-nofree` / DAG-postorder resource finalization (`design/05-01 §2.9`).
//! # Architecture
//! - [`layout_on_cycle`] classifies strictly acyclic leaf tags (`BigInt`, `RopeLeaf`,
//!   `BytesBuf`, `Range`) so they bypass the intrusive queue completely with zero overhead.
//! - [`IntrusiveDropQueue`] repurposes the dead `rc == 0` header word of exclusively
//!   owned cyclic/container heap objects as an intrusive singly-linked next pointer,
//!   performing **zero heap allocation** during teardown (100% OOM-safe).
//! - Heterogeneous mutual recursion uses a stack-allocated `DropQueueFrame` chain
//!   (`outer`) whose depth is strictly bounded by [`CYCLIC_TAG_COUNT`] (`14`), never
//!   by object nesting depth.
//! - [`RetireQueue`] defers large roots on the same zero-allocation intrusive chain for
//!   bounded-quantum (`drain_quantum`) and budget-backpressure (`drain_until_under_budget`)
//!   reclamation.
//! - [`ExitReclaimPolicy`] and [`ResourceFinalizerRegistry`] provide deterministic
//!   DAG-postorder explicit-resource finalization paired with either `O(1)` `EXIT-nofree`
//!   or leak-verifying full teardown (`live_objects == 0 && live_bytes == 0`).

use std::alloc::Layout;
use std::ptr::NonNull;

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_atomic::rc_is_atomic;
use crate::heap_raw::object_layout;
use crate::iter_drop_raw::{
    ChildSource, dealloc_dead_node, dec_header_atomic_raw, dec_header_mut_raw,
    extract_child_source, read_indexed_child_word,
};
use crate::word::Word;

pub use crate::iter_drop_exit::{
    ExitReclaimError, ExitReclaimPolicy, ExitReclaimReport, exit_reclaim_owned, exit_reclaim_raw,
};
pub use crate::iter_drop_raw::IntrusiveDropQueue;
pub use crate::iter_drop_resources::{ResourceError, ResourceFinalizerRegistry, ResourceId};
pub use crate::iter_drop_retire::{
    DrainStats, QuantumDropOutcome, RetireEnqueueOutcome, RetireQueue,
};

/// Number of distinct [`ObjTag`] variants that may contain child heap pointers.
///
/// Heterogeneous mutual recursion in the stack-allocated `DropQueue.outer` chain is
/// strictly bounded by this constant (`15`), independent of runtime value depth.
pub const CYCLIC_TAG_COUNT: usize = 15;

/// Returns `true` iff heap objects with `tag` may reference child heap objects and
/// therefore participate in iterative teardown via [`IntrusiveDropQueue`].
///
/// Strictly acyclic leaf tags (`BigInt`, `RopeLeaf`, `BytesBuf`, `Range`) return
/// `false` and bypass the intrusive queue completely with zero overhead.
#[inline]
#[must_use]
pub const fn layout_on_cycle(tag: ObjTag) -> bool {
    match tag {
        ObjTag::BigInt
        | ObjTag::RopeLeaf
        | ObjTag::BytesBuf
        | ObjTag::Range
        | ObjTag::IntervalSet
        | ObjTag::FlatI64
        | ObjTag::FlatF64 => false,
        ObjTag::RopeConcat
        | ObjTag::Tuple
        | ObjTag::Array
        | ObjTag::AtomPayload
        | ObjTag::Closure
        | ObjTag::Record
        | ObjTag::PVecRoot
        | ObjTag::PVecNode
        | ObjTag::PMapNode
        | ObjTag::PMap
        | ObjTag::PSet
        | ObjTag::BytesSlice
        | ObjTag::PamSeq
        | ObjTag::PamSeqNode
        | ObjTag::FlatMap => true,
    }
}

/// Summary counters recorded during a zero-allocation iterative teardown pass.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DropTelemetry {
    /// Total heap objects freed during this teardown call.
    pub freed_objects: u64,
    /// Total heap bytes freed during this teardown call.
    pub freed_bytes: u64,
    /// Acyclic leaf objects freed directly without touching the intrusive queue.
    pub acyclic_bypassed: u64,
    /// Cyclic/container objects linked through the dead-`rc` intrusive queue.
    pub queued_nodes: u64,
    /// Maximum depth of the stack-allocated `DropQueue.outer` kind chain (`<= CYCLIC_TAG_COUNT`).
    pub max_outer_depth: u8,
}
const TUPLE2_FREE_CAP: usize = 524_288;
const TUPLE2_BYTES: usize = crate::heap_raw::HEADER_SIZE + 2 * std::mem::size_of::<Word>();
trait DropBackend {
    fn dec_to_dead(&mut self, ptr: NonNull<RcHeader>) -> Result<Option<(ObjTag, Layout)>, RtError>;
    fn record_free(&mut self, bytes: u64);
    fn on_resource_dead(&self, ptr: NonNull<RcHeader>);
    fn free_dead_node(&mut self, ptr: NonNull<RcHeader>, tag: ObjTag, layout: Layout);
}

struct MutDropBackend<'a>(&'a mut RtHeap);

impl DropBackend for MutDropBackend<'_> {
    #[inline]
    fn dec_to_dead(&mut self, ptr: NonNull<RcHeader>) -> Result<Option<(ObjTag, Layout)>, RtError> {
        dec_header_mut_raw(ptr)
    }

    #[inline]
    fn record_free(&mut self, bytes: u64) {
        self.0.record_direct_free(bytes);
    }

    #[inline]
    fn on_resource_dead(&self, ptr: NonNull<RcHeader>) {
        self.0.finalize_dead_resource_ptr(ptr);
    }
    #[inline]
    fn free_dead_node(&mut self, ptr: NonNull<RcHeader>, tag: ObjTag, layout: Layout) {
        if self.0.try_recycle_tuple2_slab_mut(ptr)
            || self.0.flat_slab.try_recycle(ptr, tag, layout.size())
        {
            return;
        }
        let recycle = tag == ObjTag::Tuple
            && layout.size() == TUPLE2_BYTES
            && self.0.tuple2_free.len() < TUPLE2_FREE_CAP;
        if recycle {
            self.0.tuple2_free.push_dead(ptr);
        } else {
            dealloc_dead_node(ptr, layout);
        }
    }
}

struct AtomicDropBackend<'a>(&'a RtHeap);

impl DropBackend for AtomicDropBackend<'_> {
    #[inline]
    fn dec_to_dead(&mut self, ptr: NonNull<RcHeader>) -> Result<Option<(ObjTag, Layout)>, RtError> {
        dec_header_atomic_raw(ptr)
    }

    #[inline]
    fn record_free(&mut self, bytes: u64) {
        self.0.record_atomic_free(bytes);
    }

    #[inline]
    fn on_resource_dead(&self, ptr: NonNull<RcHeader>) {
        self.0.finalize_dead_resource_ptr(ptr);
    }
    #[inline]
    fn free_dead_node(&mut self, ptr: NonNull<RcHeader>, _tag: ObjTag, layout: Layout) {
        self.0.free_dead_node_atomic(ptr, layout);
    }
}

/// Safe stack-chain interface for heterogeneous mutual recursion (`DropQueue.outer`),
/// bounded strictly by [`CYCLIC_TAG_COUNT`] (`14`) frames.
trait DropFrameChain {
    fn enqueue_for_kind(&mut self, kind: ObjTag, ptr: NonNull<RcHeader>) -> bool;
}

struct DropQueueFrame<'a> {
    kind: ObjTag,
    depth: u8,
    queue: IntrusiveDropQueue,
    outer: Option<&'a mut dyn DropFrameChain>,
}

impl DropFrameChain for DropQueueFrame<'_> {
    fn enqueue_for_kind(&mut self, kind: ObjTag, ptr: NonNull<RcHeader>) -> bool {
        if self.kind == kind {
            self.queue.push_dead(ptr);
            true
        } else {
            self.outer
                .as_deref_mut()
                .is_some_and(|parent| parent.enqueue_for_kind(kind, ptr))
        }
    }
}

fn free_acyclic_leaf<B: DropBackend>(
    backend: &mut B,
    ptr: NonNull<RcHeader>,
    tag: ObjTag,
    layout: Layout,
    telemetry: &mut DropTelemetry,
) {
    let bytes = layout.size() as u64;
    backend.free_dead_node(ptr, tag, layout);
    backend.record_free(bytes);
    telemetry.freed_objects += 1;
    telemetry.freed_bytes += bytes;
    telemetry.acyclic_bypassed += 1;
}

fn handle_child_word<B: DropBackend>(
    backend: &mut B,
    word: Word,
    frame: &mut DropQueueFrame<'_>,
    telemetry: &mut DropTelemetry,
) -> Result<(), RtError> {
    let Some(child) = RtHeap::opt_ptr(word) else {
        return Ok(());
    };
    let Some((child_tag, child_layout)) = backend.dec_to_dead(child)? else {
        return Ok(());
    };
    if !layout_on_cycle(child_tag) {
        free_acyclic_leaf(backend, child, child_tag, child_layout, telemetry);
        return Ok(());
    }
    if child_tag == frame.kind {
        frame.queue.push_dead(child);
        telemetry.queued_nodes += 1;
    } else if frame
        .outer
        .as_deref_mut()
        .is_some_and(|outer| outer.enqueue_for_kind(child_tag, child))
    {
        telemetry.queued_nodes += 1;
    } else {
        let next_depth = frame.depth + 1;
        drop_frame(
            backend,
            child,
            child_tag,
            child_layout,
            Some(frame),
            next_depth,
            telemetry,
        )?;
    }
    Ok(())
}

/// Iteratively drops all dead nodes of `kind` rooted at `first_ptr` using zero-allocation
/// intrusive links (`DropQueue.outer` depth `<= CYCLIC_TAG_COUNT`).
///
/// # Corrupt-Header Non-Recovery Contract
/// If a child header fails validation (double-free or corrupt metadata), `drop_frame` frees
/// any still-live current `Indexed` container, best-effort frees dead nodes already linked on
/// `frame.queue`, and returns `Err(RtError)`. Callers must treat a corrupt-header drop error
/// as non-recoverable for that heap.
fn drop_frame<B: DropBackend>(
    backend: &mut B,
    first_ptr: NonNull<RcHeader>,
    kind: ObjTag,
    first_layout: Layout,
    outer: Option<&mut dyn DropFrameChain>,
    depth: u8,
    telemetry: &mut DropTelemetry,
) -> Result<(), RtError> {
    debug_assert!((depth as usize) <= CYCLIC_TAG_COUNT);
    if depth > telemetry.max_outer_depth {
        telemetry.max_outer_depth = depth;
    }
    let mut frame = DropQueueFrame {
        kind,
        depth,
        queue: IntrusiveDropQueue::new(),
        outer,
    };
    let mut cur = (first_ptr, first_layout);
    loop {
        let (ptr, layout) = cur;
        let bytes = layout.size() as u64;
        let step_res = match extract_child_source(ptr, kind) {
            ChildSource::Inline { words, len } => {
                if kind == ObjTag::AtomPayload {
                    backend.on_resource_dead(ptr);
                }
                backend.free_dead_node(ptr, kind, layout);
                backend.record_free(bytes);
                telemetry.freed_objects += 1;
                telemetry.freed_bytes += bytes;
                visit_inline_children(backend, &words[..len], &mut frame, telemetry)
            }
            ChildSource::Indexed {
                kind: idx_kind,
                len,
            } => {
                let res =
                    visit_indexed_children(backend, ptr, idx_kind, len, &mut frame, telemetry);
                backend.free_dead_node(ptr, kind, layout);
                backend.record_free(bytes);
                telemetry.freed_objects += 1;
                telemetry.freed_bytes += bytes;
                res
            }
        };
        if let Err(err) = step_res {
            drain_local_dead_links(backend, &mut frame.queue, kind, telemetry);
            return Err(err);
        }
        let Some(next_ptr) = frame.queue.pop_dead() else {
            return Ok(());
        };
        let next_cap = RtHeap::header_cap_raw(next_ptr);
        let next_layout = object_layout(kind, next_cap)?;
        cur = (next_ptr, next_layout);
    }
}

fn visit_inline_children<B: DropBackend>(
    backend: &mut B,
    words: &[Word],
    frame: &mut DropQueueFrame<'_>,
    telemetry: &mut DropTelemetry,
) -> Result<(), RtError> {
    for &w in words {
        handle_child_word(backend, w, frame, telemetry)?;
    }
    Ok(())
}

fn visit_indexed_children<B: DropBackend>(
    backend: &mut B,
    ptr: NonNull<RcHeader>,
    idx_kind: crate::iter_drop_raw::IndexedKind,
    len: usize,
    frame: &mut DropQueueFrame<'_>,
    telemetry: &mut DropTelemetry,
) -> Result<(), RtError> {
    for idx in 0..len {
        let w = read_indexed_child_word(ptr, idx_kind, idx);
        handle_child_word(backend, w, frame, telemetry)?;
    }
    Ok(())
}

fn drain_local_dead_links<B: DropBackend>(
    backend: &mut B,
    queue: &mut IntrusiveDropQueue,
    kind: ObjTag,
    telemetry: &mut DropTelemetry,
) {
    while let Some(dead_ptr) = queue.pop_dead() {
        let cap = RtHeap::header_cap_raw(dead_ptr);
        if let Ok(layout) = object_layout(kind, cap) {
            let bytes = layout.size() as u64;
            if kind == ObjTag::AtomPayload {
                backend.on_resource_dead(dead_ptr);
            }
            backend.free_dead_node(dead_ptr, kind, layout);
            backend.record_free(bytes);
            telemetry.freed_objects += 1;
            telemetry.freed_bytes += bytes;
        }
    }
}

fn drop_root_ptr<B: DropBackend>(
    backend: &mut B,
    ptr: NonNull<RcHeader>,
    telemetry: &mut DropTelemetry,
) -> Result<(), RtError> {
    let Some((tag, layout)) = backend.dec_to_dead(ptr)? else {
        return Ok(());
    };
    if !layout_on_cycle(tag) {
        free_acyclic_leaf(backend, ptr, tag, layout, telemetry);
        return Ok(());
    }
    drop_frame(backend, ptr, tag, layout, None, 1, telemetry)
}

impl RtHeap {
    /// Decrements `word` using zero-allocation intrusive teardown and records telemetry.
    pub(crate) fn iter_drop_word_mut(
        &mut self,
        word: Word,
        telemetry: &mut DropTelemetry,
    ) -> Result<(), RtError> {
        if word.is_scalar() {
            return Ok(());
        }
        let ptr = Self::ptr_of(word)?;
        if self.retire_quantum > 0 && !rc_is_atomic(Self::rc_load_raw(ptr)) {
            return self.retire_drop_word(word, telemetry);
        }
        if self.try_drop_shallow_tuple2(ptr, telemetry) {
            return Ok(());
        }
        let mut backend = MutDropBackend(self);
        drop_root_ptr(&mut backend, ptr, telemetry)
    }

    /// Atomically decrements `ptr` using a stack-local zero-allocation intrusive queue.
    pub(crate) fn iter_drop_ptr_atomic(
        &self,
        ptr: NonNull<RcHeader>,
        telemetry: &mut DropTelemetry,
    ) -> Result<(), RtError> {
        let mut backend = AtomicDropBackend(self);
        drop_root_ptr(&mut backend, ptr, telemetry)
    }

    /// Decrements all child pointers of a uniquely owned object about to be overwritten
    /// in place during Perceus reuse, linking dead cyclic children into `queue` with zero
    /// heap allocation (freeing dead acyclic leaves immediately).
    pub(crate) fn release_children_for_reuse(
        &mut self,
        ptr: NonNull<RcHeader>,
        tag: ObjTag,
        queue: &mut IntrusiveDropQueue,
    ) -> Result<(), RtError> {
        let mut tel = DropTelemetry::default();
        match extract_child_source(ptr, tag) {
            ChildSource::Inline { words, len } => {
                for &w in &words[..len] {
                    self.release_reused_child(w, queue, &mut tel)?;
                }
            }
            ChildSource::Indexed { kind, len } => {
                for idx in 0..len {
                    let w = read_indexed_child_word(ptr, kind, idx);
                    self.release_reused_child(w, queue, &mut tel)?;
                }
            }
        }
        Ok(())
    }

    fn release_reused_child(
        &mut self,
        word: Word,
        queue: &mut IntrusiveDropQueue,
        telemetry: &mut DropTelemetry,
    ) -> Result<(), RtError> {
        let Some(child) = Self::opt_ptr(word) else {
            return Ok(());
        };
        let mut backend = MutDropBackend(self);
        let Some((child_tag, child_layout)) = backend.dec_to_dead(child)? else {
            return Ok(());
        };
        if !layout_on_cycle(child_tag) {
            free_acyclic_leaf(&mut backend, child, child_tag, child_layout, telemetry);
        } else {
            queue.push_dead(child);
        }
        Ok(())
    }

    /// Drains all dead cyclic objects linked in `queue` with zero heap allocation.
    pub(crate) fn drain_intrusive_queue_mut(
        &mut self,
        queue: &mut IntrusiveDropQueue,
        telemetry: &mut DropTelemetry,
    ) -> Result<(), RtError> {
        let mut backend = MutDropBackend(self);
        while let Some(ptr) = queue.pop_dead() {
            let tag = Self::header_tag_raw(ptr);
            let cap = Self::header_cap_raw(ptr);
            let layout = object_layout(tag, cap)?;
            drop_frame(&mut backend, ptr, tag, layout, None, 1, telemetry)?;
        }
        Ok(())
    }

    /// Decrements `word`'s RC via intrusive teardown and returns [`DropTelemetry`].
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, it must point to a live [`RcHeader`] from `self` with an owned RC.
    #[expect(
        unsafe_code,
        reason = "public unsafe-contract raw-Word drop entrypoint returning DropTelemetry"
    )]
    pub unsafe fn dec_rc_with_telemetry(&mut self, word: Word) -> Result<DropTelemetry, RtError> {
        let mut telemetry = DropTelemetry::default();
        self.iter_drop_word_mut(word, &mut telemetry)?;
        Ok(telemetry)
    }

    /// Atomically decrements `word`'s RC via intrusive teardown and returns [`DropTelemetry`].
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live [`RcHeader`] allocated by
    /// `self` with one owned reference count transferred to this call.
    #[expect(unsafe_code, reason = "public raw-Word atomic drop entrypoint")]
    pub unsafe fn dec_rc_atomic_with_telemetry(
        &self,
        word: Word,
    ) -> Result<DropTelemetry, RtError> {
        let mut telemetry = DropTelemetry::default();
        if word.is_scalar() {
            return Ok(telemetry);
        }
        let ptr = Self::ptr_of(word)?;
        self.iter_drop_ptr_atomic(ptr, &mut telemetry)?;
        Ok(telemetry)
    }
}
