//! Low-level audited intrusive queue and dead-header primitives for zero-allocation
//! iterative teardown (`design/05-01 §2.9(1)`).

use std::alloc::{Layout, dealloc};
use std::ptr::NonNull;
use std::sync::atomic::{Ordering, fence};

use crate::heap::{ObjTag, RcHeader, RopeConcatBody, RtError, RtHeap};
use crate::heap_atomic::{RC_FRAME_IMMORTAL, check_rc_live, rc_count_of, rc_is_atomic};
use crate::heap_coll::{BytesSliceBody, PMapNodeBody, PVecRootBody, PamSeqNodeBody};
use crate::heap_raw::{CLOSURE_WORDS_OFFSET, HEADER_ALIGN, HEADER_SIZE, object_layout};
use crate::record::RecordField;
use crate::word::Word;

const _: () = {
    assert!(std::mem::size_of::<Option<NonNull<RcHeader>>>() <= std::mem::size_of::<u64>());
    assert!(std::mem::align_of::<Option<NonNull<RcHeader>>>() <= HEADER_ALIGN);
    assert!(std::mem::offset_of!(RcHeader, refcount) == 0);
};

/// Zero-allocation intrusive singly-linked queue of dead (`rc == 0`) heap objects
/// linked directly through each dead object's [`RcHeader::refcount`] header word.
#[derive(Debug, Default)]
pub struct IntrusiveDropQueue {
    head: Option<NonNull<RcHeader>>,
    len: usize,
}

impl IntrusiveDropQueue {
    /// Creates an empty intrusive drop queue (zero heap allocation).
    #[must_use]
    pub const fn new() -> Self {
        Self { head: None, len: 0 }
    }

    /// Returns `true` iff no dead objects are currently queued.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.head.is_none()
    }

    /// Returns the number of dead root/container nodes currently linked in the queue.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Links a dead (`rc == 0`), exclusively owned heap object onto the head of the
    /// queue by repurposing its dead 8-byte `refcount` header word as the `next` pointer.
    #[inline]
    pub(crate) fn push_dead(&mut self, ptr: NonNull<RcHeader>) {
        #[expect(
            unsafe_code,
            reason = "repurposing dead rc == 0 header word as intrusive next pointer in zero-alloc DropQueue"
        )]
        // SAFETY: `ptr` points to an 8-byte-aligned, exclusively owned `RcHeader` whose
        // refcount already reached `0` (with an `Acquire` fence if previously atomic).
        // `offset_of!(RcHeader, refcount) == 0`, `size_of::<Option<NonNull<RcHeader>>>() <= 8`,
        // and `align_of <= 8`, so writing `self.head` into offset 0 is properly aligned,
        // preserves strict pointer provenance, and aliases zero live references.
        unsafe {
            ptr.as_ptr()
                .cast::<Option<NonNull<RcHeader>>>()
                .write(self.head);
        }
        self.head = Some(ptr);
        self.len += 1;
    }

    /// Unlinks and returns the head dead object, restoring the queue head from its
    /// intrusive next pointer.
    #[inline]
    pub(crate) fn pop_dead(&mut self) -> Option<NonNull<RcHeader>> {
        let ptr = self.head?;
        #[expect(
            unsafe_code,
            reason = "reading intrusive next pointer from dead rc == 0 header word in zero-alloc DropQueue"
        )]
        // SAFETY: `ptr` was linked by `push_dead`, which initialized offset 0 of `ptr`
        // with a valid `Option<NonNull<RcHeader>>`. Exclusive ownership holds until `dealloc`.
        let next = unsafe { ptr.as_ptr().cast::<Option<NonNull<RcHeader>>>().read() };
        self.head = next;
        self.len -= 1;
        Some(ptr)
    }
}

/// Variable-length child payload encoding for container tags whose child count is
/// stored in [`RcHeader::len`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum IndexedKind {
    Words,
    ClosureCaptures,
    RecordFields,
    FlatMapSlots,
}

/// Stack-only description of the child [`Word`] slots owned by a dead or reused object.
pub(crate) enum ChildSource {
    /// Fixed 0..=4 child words already copied onto the stack (object may be freed immediately).
    Inline { words: [Word; 4], len: usize },
    /// Variable-length trailing payload read slot-by-slot prior to `dealloc`.
    Indexed { kind: IndexedKind, len: usize },
}

#[inline]
fn read_payload_copy<T: Copy>(ptr: NonNull<RcHeader>) -> T {
    debug_assert!(std::mem::align_of::<T>() <= HEADER_ALIGN);
    #[expect(
        unsafe_code,
        reason = "copying initialized fixed-size payload body from dead or uniquely owned RcHeader"
    )]
    // SAFETY: `ptr` points to a live-or-dead, not-yet-deallocated `RtHeap` allocation whose
    // tag matches `T`; its payload starts at 8-byte aligned `HEADER_SIZE` and has zero live writers.
    unsafe {
        ptr.as_ptr()
            .cast::<u8>()
            .add(HEADER_SIZE)
            .cast::<T>()
            .read()
    }
}

#[inline]
fn read_inline_word(ptr: NonNull<RcHeader>, idx: usize) -> Word {
    #[expect(
        unsafe_code,
        reason = "reading initialized trailing Word slot from dead or uniquely owned RcHeader"
    )]
    // SAFETY: `ptr` has not been deallocated, `idx < len <= cap`, offset `HEADER_SIZE` is
    // 8-byte aligned, and no live writer aliases `ptr`.
    unsafe {
        ptr.as_ptr()
            .cast::<u8>()
            .add(HEADER_SIZE)
            .cast::<Word>()
            .add(idx)
            .read()
    }
}

/// Reads child `idx` from a variable-length payload prior to `dealloc` without holding
/// any borrow on [`RtHeap`].
#[inline]
pub(crate) fn read_indexed_child_word(
    ptr: NonNull<RcHeader>,
    kind: IndexedKind,
    idx: usize,
) -> Word {
    match kind {
        IndexedKind::Words => read_inline_word(ptr, idx),
        IndexedKind::ClosureCaptures => {
            #[expect(
                unsafe_code,
                reason = "reading initialized closure capture Word from dead or uniquely owned Closure"
            )]
            // SAFETY: `Closure` stores `len` capture `Word`s starting at 8-byte aligned
            // `CLOSURE_WORDS_OFFSET`; `idx < len` and `ptr` has not been deallocated.
            unsafe {
                ptr.as_ptr()
                    .cast::<u8>()
                    .add(CLOSURE_WORDS_OFFSET)
                    .cast::<Word>()
                    .add(idx)
                    .read()
            }
        }
        IndexedKind::RecordFields => {
            #[expect(
                unsafe_code,
                reason = "reading initialized RecordField::value from dead or uniquely owned Record"
            )]
            // SAFETY: `Record` stores `len` `RecordField` entries starting at 8-byte aligned
            // `HEADER_SIZE`; `idx < len` and `ptr` has not been deallocated.
            unsafe {
                ptr.as_ptr()
                    .cast::<u8>()
                    .add(HEADER_SIZE)
                    .cast::<RecordField>()
                    .add(idx)
                    .read()
                    .value
            }
        }
        IndexedKind::FlatMapSlots => crate::map_fast::read_flat_map_child_word(ptr, idx),
    }
}

#[inline]
const fn inline_children(words: [Word; 4], len: usize) -> ChildSource {
    ChildSource::Inline { words, len }
}

#[inline]
const fn indexed_children(kind: IndexedKind, len: usize) -> ChildSource {
    ChildSource::Indexed { kind, len }
}

/// Extracts a stack-only child descriptor for `ptr` based on its immutable `tag`.
pub(crate) fn extract_child_source(ptr: NonNull<RcHeader>, tag: ObjTag) -> ChildSource {
    let u = Word::unit();
    match tag {
        ObjTag::BigInt
        | ObjTag::RopeLeaf
        | ObjTag::BytesBuf
        | ObjTag::Range
        | ObjTag::IntervalSet
        | ObjTag::FlatI64
        | ObjTag::FlatF64 => inline_children([u, u, u, u], 0),
        ObjTag::AtomPayload | ObjTag::PMap | ObjTag::PSet | ObjTag::PamSeq => {
            inline_children([read_inline_word(ptr, 0), u, u, u], 1)
        }
        ObjTag::BytesSlice => {
            let body = read_payload_copy::<BytesSliceBody>(ptr);
            inline_children([body.buf, u, u, u], 1)
        }
        ObjTag::RopeConcat => {
            let body = read_payload_copy::<RopeConcatBody>(ptr);
            inline_children([body.left, body.right, u, u], 2)
        }
        ObjTag::PVecRoot => {
            let body = read_payload_copy::<PVecRootBody>(ptr);
            inline_children([body.root, body.tail, u, u], 2)
        }
        ObjTag::PamSeqNode => {
            let body = read_payload_copy::<PamSeqNodeBody>(ptr);
            inline_children([body.val, body.left, body.right, u], 3)
        }
        ObjTag::PMapNode => {
            let body = read_payload_copy::<PMapNodeBody>(ptr);
            inline_children([body.key, body.val, body.left, body.right], 4)
        }
        ObjTag::Tuple => {
            let len = RtHeap::header_len_raw(ptr) as usize;
            if len == 2 {
                inline_children(
                    [read_inline_word(ptr, 0), read_inline_word(ptr, 1), u, u],
                    2,
                )
            } else {
                indexed_children(IndexedKind::Words, len)
            }
        }
        ObjTag::Array | ObjTag::PVecNode => {
            indexed_children(IndexedKind::Words, RtHeap::header_len_raw(ptr) as usize)
        }
        ObjTag::Closure => indexed_children(
            IndexedKind::ClosureCaptures,
            RtHeap::header_len_raw(ptr) as usize,
        ),
        ObjTag::Record => indexed_children(
            IndexedKind::RecordFields,
            RtHeap::header_len_raw(ptr) as usize,
        ),
        ObjTag::FlatMap => indexed_children(
            IndexedKind::FlatMapSlots,
            (RtHeap::header_cap_raw(ptr) as usize).saturating_mul(2),
        ),
    }
}

/// Deallocates a dead (`rc == 0`), exclusively owned heap block with exact `layout`.
#[inline]
pub(crate) fn dealloc_dead_node(ptr: NonNull<RcHeader>, layout: Layout) {
    #[expect(
        unsafe_code,
        reason = "deallocating exclusively owned RcHeader block whose refcount reached zero"
    )]
    // SAFETY: `ptr` was allocated via `RtHeap::alloc_raw` with the exact `Layout` returned
    // by `object_layout(tag, cap) == layout`. Its refcount reached `0` (with an `Acquire`
    // fence if atomic), all children have been extracted, and zero live aliases remain.
    unsafe {
        dealloc(ptr.as_ptr().cast::<u8>(), layout);
    }
}

/// Validates header capacity invariants and computes the deallocation [`Layout`]
/// for `ptr` before transitioning its refcount to zero.
fn validated_free_layout(ptr: NonNull<RcHeader>) -> Result<(ObjTag, Layout), RtError> {
    let tag = RtHeap::header_tag_raw(ptr);
    let len = RtHeap::header_len_raw(ptr);
    let cap = RtHeap::header_cap_raw(ptr);
    let variable_sized = matches!(
        tag,
        ObjTag::BigInt
            | ObjTag::RopeLeaf
            | ObjTag::BytesBuf
            | ObjTag::Tuple
            | ObjTag::Array
            | ObjTag::PVecNode
            | ObjTag::Closure
            | ObjTag::Record
            | ObjTag::FlatI64
            | ObjTag::FlatF64
            | ObjTag::FlatMap
    );
    if variable_sized && len > cap {
        return Err(RtError::OutOfMemory {
            bytes: len as usize,
        });
    }
    let layout = object_layout(tag, cap)?;
    Ok((tag, layout))
}

/// Atomically decrements `ptr`'s reference count; returns `Some((tag, layout))` iff
/// the count transitioned from `1 -> 0` (establishing exclusive ownership via `Acquire`).
#[inline]
fn dec_header_nonatomic_raw(
    ptr: NonNull<RcHeader>,
    raw: u64,
) -> Result<Option<(ObjTag, Layout)>, RtError> {
    if (RtHeap::header_flags_raw(ptr) & crate::rc_fast::DEAD_SLAB_FLAG) != 0 {
        return Err(crate::rc_fast::dead_slab_uaf_err());
    }
    check_rc_live(raw, "double free detected (refcount already zero)")?;
    if crate::heap::region_arena::is_region_arena_ptr(ptr) {
        return Err(RtError::RefCount {
            reason: "poisoned-heap guard: RC release called on RegionArena object",
        });
    }
    if raw > 1 {
        #[expect(
            unsafe_code,
            reason = "decrementing thread-local non-atomic RcHeader::refcount"
        )]
        // SAFETY: `!rc_is_atomic(raw)` guarantees thread-local exclusive access to `ptr`.
        unsafe {
            (*ptr.as_ptr()).refcount.store(raw - 1, Ordering::Relaxed);
        }
        return Ok(None);
    }
    let (tag, layout) = validated_free_layout(ptr)?;
    #[expect(
        unsafe_code,
        reason = "zeroing dead thread-local non-atomic RcHeader::refcount"
    )]
    // SAFETY: `!rc_is_atomic(raw)` and `raw == 1` guarantee zero remaining live aliases.
    unsafe {
        (*ptr.as_ptr()).refcount.store(0, Ordering::Relaxed);
    }
    Ok(Some((tag, layout)))
}

pub(crate) fn dec_header_atomic_raw(
    ptr: NonNull<RcHeader>,
) -> Result<Option<(ObjTag, Layout)>, RtError> {
    let raw = RtHeap::rc_load_raw(ptr);
    if raw == u64::MAX {
        return Ok(None);
    }
    if !rc_is_atomic(raw) {
        return dec_header_nonatomic_raw(ptr, raw);
    }
    check_rc_live(raw, "double free detected (refcount already zero)")?;
    #[expect(
        unsafe_code,
        reason = "AcqRel atomic decrement on live RcHeader::refcount"
    )]
    // SAFETY: Caller transferred one live reference to `ptr`; `refcount` is an `AtomicU64`.
    let prev = unsafe { (*ptr.as_ptr()).refcount.fetch_sub(1, Ordering::AcqRel) };
    if rc_count_of(prev) != 1 {
        return Ok(None);
    }
    fence(Ordering::Acquire);
    let (tag, layout) = match validated_free_layout(ptr) {
        Ok(pair) => pair,
        Err(err) => {
            #[expect(
                unsafe_code,
                reason = "restoring atomic RcHeader::refcount after non-destructive layout error"
            )]
            // SAFETY: `prev` count was `1` and the `Acquire` fence established exclusive
            // ownership; restoring `prev` preserves the live handle for caller recovery.
            unsafe {
                (*ptr.as_ptr()).refcount.store(prev, Ordering::Release);
            }
            return Err(err);
        }
    };
    #[expect(
        unsafe_code,
        reason = "zeroing dead RcHeader::refcount after exclusive atomic Acquire fence"
    )]
    // SAFETY: `prev` count was `1` and the `Acquire` fence synchronized all prior reads
    // across worker threads, granting exclusive ownership of `ptr`.
    unsafe {
        (*ptr.as_ptr()).refcount.store(0, Ordering::Relaxed);
    }
    Ok(Some((tag, layout)))
}

/// Decrements a non-atomic or atomic header under exclusive `&mut RtHeap`, returning
/// `Some((tag, layout))` iff `ptr` transitioned to dead (`rc == 0`).
pub(crate) fn dec_header_mut_raw(
    ptr: NonNull<RcHeader>,
) -> Result<Option<(ObjTag, Layout)>, RtError> {
    let raw = RtHeap::rc_load_raw(ptr);
    if raw == u64::MAX {
        return Ok(None);
    }
    if rc_is_atomic(raw) {
        return dec_header_atomic_raw(ptr);
    }
    dec_header_nonatomic_raw(ptr, raw)
}

/// Fast-path drop for a uniquely owned 2-element `ObjTag::Tuple` whose children are
/// either scalars or non-atomic heap objects with `rc >= 2` (so neither child dies).
/// Returns `true` when `ptr` has been unlinked from its children and is ready to recycle.
#[inline]
pub(crate) fn try_drop_shallow_tuple2_raw(ptr: NonNull<RcHeader>) -> bool {
    #[expect(
        unsafe_code,
        reason = "reading RcHeader and two trailing Word slots of a uniquely owned Tuple(2)"
    )]
    // SAFETY: `ptr` is a valid live heap object owned by the caller's `&mut RtHeap`.
    unsafe {
        let hdr = ptr.as_ref();
        if hdr.tag != ObjTag::Tuple || hdr.len != 2 || hdr.cap != 2 {
            return false;
        }
        let rc = hdr.refcount.load(Ordering::Relaxed);
        if rc != 1 {
            return false;
        }
        let base = ptr.as_ptr().cast::<u8>().add(HEADER_SIZE).cast::<Word>();
        let w0 = base.read();
        let w1 = base.add(1).read();
        let p0 = opt_ptr_fast(w0);
        let p1 = opt_ptr_fast(w1);
        let rc0 = match p0 {
            Some(c) => {
                let r = c.as_ref().refcount.load(Ordering::Relaxed);
                if !is_shared_nonatomic_heap_rc(r, 2) {
                    return false;
                }
                r
            }
            None => 0,
        };
        let rc1 = match p1 {
            Some(c) => {
                let r = c.as_ref().refcount.load(Ordering::Relaxed);
                let min_r = if p0 == p1 { 3 } else { 2 };
                if !is_shared_nonatomic_heap_rc(r, min_r) {
                    return false;
                }
                r
            }
            None => 0,
        };
        if let Some(c0) = p0 {
            c0.as_ref().refcount.store(rc0 - 1, Ordering::Relaxed);
        }
        if let Some(c1) = p1 {
            let cur = if p0 == p1 { rc0 - 1 } else { rc1 };
            c1.as_ref().refcount.store(cur - 1, Ordering::Relaxed);
        }
        true
    }
}

#[inline]
const fn is_shared_nonatomic_heap_rc(raw: u64, min_rc: u64) -> bool {
    raw >= min_rc && raw != RC_FRAME_IMMORTAL && !rc_is_atomic(raw)
}

#[inline]
fn opt_ptr_fast(w: Word) -> Option<NonNull<RcHeader>> {
    if w.tag() != crate::word::tag::HEAP_PTR {
        return None;
    }
    NonNull::new(w.payload() as usize as *mut RcHeader)
}

impl crate::heap::RtHeap {
    pub(crate) fn try_drop_shallow_tuple2(
        &mut self,
        ptr: NonNull<RcHeader>,
        telemetry: &mut crate::iter_drop::DropTelemetry,
    ) -> bool {
        const TUPLE2_BYTES: usize = crate::heap_raw::HEADER_SIZE + 2 * std::mem::size_of::<Word>();
        const TUPLE2_FREE_CAP: usize = 524_288;
        let is_slab = Self::header_flags_raw(ptr) != 0;
        if (!is_slab && self.tuple2_free.len() >= TUPLE2_FREE_CAP)
            || !try_drop_shallow_tuple2_raw(ptr)
        {
            return false;
        }
        self.record_direct_free(TUPLE2_BYTES as u64);
        if !self.try_recycle_tuple2_slab_mut(ptr) {
            self.tuple2_free.push_dead(ptr);
        }
        telemetry.freed_objects += 1;
        telemetry.freed_bytes += TUPLE2_BYTES as u64;
        true
    }
}
