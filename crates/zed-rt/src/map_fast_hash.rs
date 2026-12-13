//! Canonical deterministic 64-bit hashing, raw slot accessors, and checked
//! iterative merge-sort helpers for [`crate::map_fast`] (`ObjTag::FlatMap = 22`).

use std::cmp::Ordering;
use std::ptr::NonNull;

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_raw::HEADER_SIZE;
use crate::memo::word_hash::hash_heap_word_dag;
use crate::word::{Word, tag};
use crate::word_cmp_key::RopeStack;

/// One 40-byte open-addressed Robin-Hood slot stored inline after [`RcHeader`]
/// in an [`ObjTag::FlatMap`] allocation.
///
/// Empty slots always satisfy `hash == 0 && key == Word::unit() && val == Word::unit()`,
/// making zero-allocation intrusive teardown and child traversal trivial and OOM-safe.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FlatMapSlot {
    /// Deterministic non-zero 64-bit hash (`0` marks an empty slot).
    pub hash: u64,
    /// Entry key [`Word`] (`Word::unit()` when empty).
    pub key: Word,
    /// Entry value [`Word`] (`Word::unit()` when empty).
    pub val: Word,
}

impl FlatMapSlot {
    /// Canonical empty slot sentinel.
    pub const EMPTY: Self = Self {
        hash: 0,
        key: Word::unit(),
        val: Word::unit(),
    };
}

const _: () = {
    assert!(std::mem::size_of::<FlatMapSlot>() == 40);
    assert!(std::mem::align_of::<FlatMapSlot>() == 8);
};

// Domain seeds matching the canonical equivalence classes in `word_cmp_key::tag_rank`.
const H_UNIT: u64 = 0x243f_6a88_85a3_08d3;
const H_BOOL: u64 = 0x1319_8a2e_0370_7344;
const H_INT: u64 = 0xa409_3822_299f_31d0;
const H_F64: u64 = 0x082e_fa98_ec4e_6c89;
const H_ATOM: u64 = 0x4528_21e6_38d0_1377;
const H_STR: u64 = 0xbe54_66cf_34e9_0c6c;
const H_BYTES: u64 = 0xc0ac_29b7_c97c_50dd;
const H_MUL: u64 = 0x9e37_79b9_7f4a_7c15;

#[inline]
const fn mix64(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    let out = x ^ (x >> 31);
    if out == 0 { 1 } else { out }
}

#[inline]
const fn stream_bytes_step(mut acc: u64, bytes: &[u8]) -> u64 {
    let mut i = 0usize;
    while i < bytes.len() {
        acc = (acc ^ (bytes[i] as u64)).wrapping_mul(0x0100_0000_01b3);
        i += 1;
    }
    acc
}

#[inline]
const fn hash_int_parts(sign: i8, limbs: &[u64]) -> u64 {
    let len = limbs.len();
    let norm_sign: u64 = if len == 0 || sign == 0 {
        0
    } else if sign > 0 {
        1
    } else {
        2
    };
    let mut acc = H_INT ^ norm_sign.wrapping_mul(H_MUL);
    let mut i = 0usize;
    while i < len {
        acc = (acc ^ limbs[i]).wrapping_mul(H_MUL);
        acc ^= acc >> 29;
        i += 1;
    }
    mix64(acc ^ (len as u64))
}

/// Non-panicking iterative bottom-up merge sort for `(key, val)` pairs under
/// [`RtHeap::cmp_words_inner`], guaranteeing deterministic canonical order.
pub(crate) fn sort_kv_checked(heap: &RtHeap, entries: &mut [(Word, Word)]) -> Result<(), RtError> {
    let n = entries.len();
    if n <= 1 {
        return Ok(());
    }
    let mut scratch = vec![(Word::unit(), Word::unit()); n];
    let mut width = 1usize;
    while width < n {
        let mut lo = 0usize;
        while lo < n {
            let mid = (lo + width).min(n);
            let hi = (lo + width * 2).min(n);
            let (mut i, mut j, mut k) = (lo, mid, lo);
            while i < mid && j < hi {
                let ord =
                    if let (Some(kx), Some(ky)) = (entries[i].0.as_int(), entries[j].0.as_int()) {
                        kx.cmp(&ky)
                    } else {
                        heap.cmp_words_inner(entries[i].0, entries[j].0)?
                    };
                if ord != Ordering::Greater {
                    scratch[k] = entries[i];
                    i += 1;
                } else {
                    scratch[k] = entries[j];
                    j += 1;
                }
                k += 1;
            }
            while i < mid {
                scratch[k] = entries[i];
                i += 1;
                k += 1;
            }
            while j < hi {
                scratch[k] = entries[j];
                j += 1;
                k += 1;
            }
            entries[lo..hi].copy_from_slice(&scratch[lo..hi]);
            lo = hi;
        }
        width = width.saturating_mul(2);
    }
    Ok(())
}

/// Reads child `idx` (`0..cap * 2`: even = `key`, odd = `val`) from a dead or reused
/// [`ObjTag::FlatMap`] allocation without holding a borrow on [`RtHeap`].
#[inline]
pub(crate) fn read_flat_map_child_word(ptr: NonNull<RcHeader>, idx: usize) -> Word {
    let slot_idx = idx / 2;
    #[expect(
        unsafe_code,
        reason = "reading initialized FlatMapSlot child Word from dead or uniquely owned FlatMap"
    )]
    // SAFETY: `FlatMap` stores `cap` initialized `FlatMapSlot` entries starting at 8-byte
    // aligned `HEADER_SIZE`, and caller enforces `idx < cap * 2`.
    let slot = unsafe {
        ptr.as_ptr()
            .cast::<u8>()
            .add(HEADER_SIZE)
            .cast::<FlatMapSlot>()
            .add(slot_idx)
            .read()
    };
    if (idx & 1) == 0 { slot.key } else { slot.val }
}

impl RtHeap {
    /// Borrows the trailing `[FlatMapSlot; cap]` slice of a live [`ObjTag::FlatMap`].
    #[inline]
    pub(crate) fn flat_map_slots_raw(&self, ptr: NonNull<RcHeader>, cap: usize) -> &[FlatMapSlot] {
        if cap == 0 {
            return &[];
        }
        #[expect(
            unsafe_code,
            reason = "borrowing initialized trailing [FlatMapSlot; cap] after RcHeader"
        )]
        // SAFETY: `ptr` is a live `ObjTag::FlatMap` with `cap` initialized slots at offset 24.
        unsafe {
            let base = ptr
                .as_ptr()
                .cast::<u8>()
                .add(HEADER_SIZE)
                .cast::<FlatMapSlot>();
            std::slice::from_raw_parts(base, cap)
        }
    }

    /// Mutably borrows trailing `[FlatMapSlot; cap]` of a uniquely owned [`ObjTag::FlatMap`].
    #[inline]
    pub(crate) fn flat_map_slots_mut_raw(
        &mut self,
        ptr: NonNull<RcHeader>,
        cap: usize,
    ) -> &mut [FlatMapSlot] {
        #[expect(
            unsafe_code,
            reason = "mutably borrowing initialized trailing [FlatMapSlot; cap] under &mut self"
        )]
        // SAFETY: `&mut self` grants exclusive access to a live `ObjTag::FlatMap` with `cap`
        // initialized slots at 8-byte aligned offset 24.
        unsafe {
            let base = ptr
                .as_ptr()
                .cast::<u8>()
                .add(HEADER_SIZE)
                .cast::<FlatMapSlot>();
            std::slice::from_raw_parts_mut(base, cap)
        }
    }

    pub(crate) fn init_flat_map_slots_empty(ptr: NonNull<RcHeader>, cap: usize) {
        if cap == 0 {
            return;
        }
        #[expect(
            unsafe_code,
            reason = "initializing freshly allocated FlatMapSlot array to FlatMapSlot::EMPTY"
        )]
        // SAFETY: `ptr` reserves `cap` `FlatMapSlot` slots at 8-byte aligned offset 24.
        unsafe {
            let base = ptr
                .as_ptr()
                .cast::<u8>()
                .add(HEADER_SIZE)
                .cast::<FlatMapSlot>();
            for i in 0..cap {
                base.add(i).write(FlatMapSlot::EMPTY);
            }
        }
    }

    /// Computes a deterministic non-zero 64-bit hash agreeing with [`Self::cmp_words_inner`]
    /// on all canonical equivalence classes (`Int`/`BigInt`, `SmallString`/`Rope`,
    /// `SmallBytes`/`Bytes`, `Array`/`PVec`/`PamSeq`, `PMap`/`FlatMap`/`PSet`).
    pub(crate) fn fast_word_hash(&self, word: Word) -> Result<u64, RtError> {
        if word.is_scalar() {
            return Ok(self.hash_scalar_fast(word));
        }
        let ptr = Self::ptr_of(word)?;
        let tag_v = self.header_inner(word)?.tag;
        match tag_v {
            ObjTag::Closure => Err(RtError::TagMismatch {
                expected: ObjTag::Tuple,
                actual: ObjTag::Closure,
            }),
            ObjTag::BigInt => {
                let (sign, limbs) = self.bigint_parts_inner(word)?;
                Ok(hash_int_parts(sign, limbs))
            }
            ObjTag::RopeLeaf | ObjTag::RopeConcat => Ok(self.hash_rope_ptr_fast(ptr)),
            ObjTag::BytesBuf | ObjTag::BytesSlice => {
                let bs = self.bytes_slice_from_ptr(ptr);
                let acc = stream_bytes_step(H_BYTES, bs);
                Ok(mix64(acc ^ (bs.len() as u64)))
            }
            _ => {
                self.validate_orderable_key(word)?;
                let raw = hash_heap_word_dag(self, word).map_or(1, |digest| {
                    let b = digest.as_bytes();
                    u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
                });
                Ok(if raw == 0 { 1 } else { raw })
            }
        }
    }

    #[inline]
    fn hash_scalar_fast(&self, word: Word) -> u64 {
        if let Some(n) = word.as_int() {
            if n == 0 {
                return hash_int_parts(0, &[]);
            }
            let sign = if n > 0 { 1 } else { -1 };
            return hash_int_parts(sign, &[n.unsigned_abs()]);
        }
        if word.is_small_str() {
            let (buf, len) = word.unpack_small_bytes();
            let acc = stream_bytes_step(H_STR, &buf[..len]);
            return mix64(acc ^ (len as u64));
        }
        if word.is_small_bytes() {
            let (buf, len) = word.unpack_small_bytes();
            let acc = stream_bytes_step(H_BYTES, &buf[..len]);
            return mix64(acc ^ (len as u64));
        }
        match word.tag {
            tag::UNIT => mix64(H_UNIT),
            tag::BOOL => mix64(H_BOOL ^ word.payload),
            tag::F64 => mix64(H_F64 ^ word.payload),
            _ => mix64(H_ATOM ^ word.payload),
        }
    }

    fn hash_rope_ptr_fast(&self, root: NonNull<RcHeader>) -> u64 {
        let hdr = self.header_ref(root);
        if hdr.tag == ObjTag::RopeLeaf {
            let bs = self.bytes_slice_raw(root, hdr.len as usize);
            let acc = stream_bytes_step(H_STR, bs);
            return mix64(acc ^ (bs.len() as u64));
        }
        let mut stack = RopeStack::new(root);
        let mut acc = H_STR;
        let mut total_len = 0u64;
        while let Some(ptr) = stack.pop() {
            let chdr = self.header_ref(ptr);
            if chdr.tag == ObjTag::RopeConcat {
                let body = self.concat_body_ref(ptr);
                if let Some(rp) = Self::opt_ptr(body.right) {
                    stack.push(rp);
                }
                if let Some(lp) = Self::opt_ptr(body.left) {
                    stack.push(lp);
                }
            } else {
                let bs = self.bytes_slice_raw(ptr, chdr.len as usize);
                acc = stream_bytes_step(acc, bs);
                total_len = total_len.saturating_add(bs.len() as u64);
            }
        }
        mix64(acc ^ total_len)
    }

    #[inline]
    pub(crate) fn keys_equal_fast(&self, a: Word, b: Word) -> Result<bool, RtError> {
        if a == b {
            return Ok(true);
        }
        self.words_eq_inner(a, b)
    }
}
