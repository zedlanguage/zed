//! Canonical deterministic 64-bit hashing, raw slot accessors, and checked
//! iterative merge-sort / rank-selection helpers for [`crate::map_fast`] (`ObjTag::FlatMap = 22`).

use std::cmp::Ordering;
use std::ptr::NonNull;

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_raw::HEADER_SIZE;
use crate::range::range_extensional_key;
use crate::word::{Word, tag};
use crate::word_cmp_key::RopeStack;

#[path = "map_fast_hash_dag.rs"]
mod dag;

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

/// Byte size of one inline [`FlatMapSlot`] entry (`40` bytes).
pub const FLAT_MAP_SLOT_SIZE: usize = std::mem::size_of::<FlatMapSlot>();
/// Byte offset of `FlatMapSlot::hash` (`0`).
pub const FLAT_MAP_SLOT_HASH_OFF: usize = std::mem::offset_of!(FlatMapSlot, hash);
/// Byte offset of `FlatMapSlot::key` (`8`).
pub const FLAT_MAP_SLOT_KEY_OFF: usize = std::mem::offset_of!(FlatMapSlot, key);
/// Byte offset of `FlatMapSlot::val` (`24`).
pub const FLAT_MAP_SLOT_VAL_OFF: usize = std::mem::offset_of!(FlatMapSlot, val);
/// Byte offset of `RcHeader::len` (`12`) inside an [`ObjTag::FlatMap`] object.
pub const FLAT_MAP_HDR_LEN_OFF: usize = std::mem::offset_of!(RcHeader, len);
/// Byte offset of `RcHeader::cap` (`16`) inside an [`ObjTag::FlatMap`] object.
pub const FLAT_MAP_HDR_CAP_OFF: usize = std::mem::offset_of!(RcHeader, cap);
/// Byte offset of the first [`FlatMapSlot`] after [`RcHeader`] (`24`).
pub const FLAT_MAP_SLOTS_OFF: usize = std::mem::size_of::<RcHeader>();
/// Canonical 64-bit hash seed for `Int` keys (matches `H_INT`).
pub const FLAT_MAP_H_INT: u64 = 0xa409_3822_299f_31d0;
/// Canonical 64-bit hash seed for `SmallString`/`Rope` keys (matches `H_STR`).
pub const FLAT_MAP_H_STR: u64 = 0xbe54_66cf_34e9_0c6c;
/// Canonical 64-bit multiplicative mixer constant (matches `H_MUL`).
pub const FLAT_MAP_H_MUL: u64 = 0x9e37_79b9_7f4a_7c15;
/// Canonical 64-bit FNV-1a prime for byte streaming.
pub const FLAT_MAP_FNV_PRIME: u64 = 0x0100_0000_01b3;
/// Canonical SplitMix64 finalizer constants (matches `mix64`).
pub const FLAT_MAP_MIX1: u64 = 0xbf58_476d_1ce4_e5b9;
/// Second SplitMix64 finalizer multiplier.
pub const FLAT_MAP_MIX2: u64 = 0x94d0_49bb_1331_11eb;

const _: () = {
    assert!(FLAT_MAP_SLOT_SIZE == 40);
    assert!(FLAT_MAP_SLOT_HASH_OFF == 0);
    assert!(FLAT_MAP_SLOT_KEY_OFF == 8);
    assert!(FLAT_MAP_SLOT_VAL_OFF == 24);
    assert!(FLAT_MAP_HDR_LEN_OFF == 12);
    assert!(FLAT_MAP_HDR_CAP_OFF == 16);
    assert!(FLAT_MAP_SLOTS_OFF == 24);
};

// Domain seeds matching the canonical equivalence classes in `word_cmp_key::tag_rank`.
const H_UNIT: u64 = 0x243f_6a88_85a3_08d3;
const H_BOOL: u64 = 0x1319_8a2e_0370_7344;
const H_INT: u64 = 0xa409_3822_299f_31d0;
const H_F64: u64 = 0x082e_fa98_ec4e_6c89;
const H_ATOM: u64 = 0x4528_21e6_38d0_1377;
const H_STR: u64 = 0xbe54_66cf_34e9_0c6c;
const H_BYTES: u64 = 0xc0ac_29b7_c97c_50dd;
const H_RANGE: u64 = 0x3f84_d5b5_b547_0917;
const H_ISET: u64 = 0x9216_d5d9_8979_fb1b;
const H_ATOM_PAYLOAD: u64 = 0xd131_0ba6_98df_b5ac;
const H_TUPLE: u64 = 0x2ffd_72db_d01a_dfb7;
const H_SEQ: u64 = 0xb8e1_afed_6a26_7e96;
const H_RECORD: u64 = 0xba7c_9045_f12c_7f99;
const H_MAP: u64 = 0x24a1_9947_b391_6cf7;
const H_MUL: u64 = 0x9e37_79b9_7f4a_7c15;

#[inline]
const fn mix64(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    let out = x ^ (x >> 31);
    if out == 0 { 1 } else { out }
}

#[inline]
const fn mix_step(acc: u64, val: u64) -> u64 {
    let x = (acc ^ val).wrapping_mul(H_MUL);
    x ^ (x >> 29)
}

#[inline]
const fn stream_bytes_step(mut acc: u64, bytes: &[u8]) -> u64 {
    let mut i = 0;
    while i < bytes.len() {
        acc = (acc ^ (bytes[i] as u64)).wrapping_mul(0x0100_0000_01b3);
        i += 1;
    }
    acc
}

#[inline]
const fn hash_int_parts(sign: i8, limbs: &[u64]) -> u64 {
    let norm: u64 = if limbs.is_empty() || sign == 0 {
        0
    } else if sign > 0 {
        1
    } else {
        2
    };
    let (mut acc, mut i) = (H_INT ^ norm.wrapping_mul(H_MUL), 0);
    while i < limbs.len() {
        acc = (acc ^ limbs[i]).wrapping_mul(H_MUL);
        acc ^= acc >> 29;
        i += 1;
    }
    mix64(acc ^ (limbs.len() as u64))
}

/// Non-panicking iterative bottom-up merge sort for `(key, val)` pairs under
/// [`RtHeap::cmp_words_inner`], guaranteeing deterministic canonical order.
pub(crate) fn sort_kv_checked(heap: &RtHeap, entries: &mut [(Word, Word)]) -> Result<(), RtError> {
    let n = entries.len();
    if n <= 1 {
        return Ok(());
    }
    let (mut scratch, mut width) = (vec![(Word::unit(), Word::unit()); n], 1usize);
    while width < n {
        let mut lo = 0usize;
        while lo < n {
            let (mid, hi) = ((lo + width).min(n), (lo + width * 2).min(n));
            let (mut i, mut j, mut k) = (lo, mid, lo);
            while i < mid && j < hi {
                let ord = match (entries[i].0.as_int(), entries[j].0.as_int()) {
                    (Some(kx), Some(ky)) => kx.cmp(&ky),
                    _ => heap.cmp_words_inner(entries[i].0, entries[j].0)?,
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
            if i < mid {
                scratch[k..k + (mid - i)].copy_from_slice(&entries[i..mid]);
                k += mid - i;
            }
            if j < hi {
                scratch[k..k + (hi - j)].copy_from_slice(&entries[j..hi]);
            }
            entries[lo..hi].copy_from_slice(&scratch[lo..hi]);
            lo = hi;
        }
        width = width.saturating_mul(2);
    }
    Ok(())
}

/// Non-panicking `O(N)` expected (`O(N log N)` worst-case pdqselect) rank selection
/// for distinct `(key, val)` pairs under [`RtHeap::cmp_words_inner`].
pub(crate) fn select_kth_kv_checked(
    heap: &RtHeap,
    entries: &mut [(Word, Word)],
    idx: usize,
) -> Result<(Word, Word), RtError> {
    if idx >= entries.len() {
        return Err(RtError::OutOfBounds {
            index: idx,
            len: entries.len(),
        });
    }
    let mut cmp_err: Option<RtError> = None;
    let (_, &mut picked, _) = entries.select_nth_unstable_by(idx, |(kx, _), (ky, _)| {
        if cmp_err.is_some() {
            return Ordering::Equal;
        }
        match (kx.as_int(), ky.as_int()) {
            (Some(ix), Some(iy)) => ix.cmp(&iy),
            _ => match heap.cmp_words_inner(*kx, *ky) {
                Ok(ord) => ord,
                Err(err) => {
                    cmp_err = Some(err);
                    Ordering::Equal
                }
            },
        }
    });
    if let Some(err) = cmp_err {
        return Err(err);
    }
    Ok(picked)
}

#[expect(
    unsafe_code,
    reason = "offsetting past 24-byte RcHeader to FlatMapSlot array"
)]
#[inline]
unsafe fn flat_map_base(ptr: NonNull<RcHeader>) -> *mut FlatMapSlot {
    // SAFETY: Caller guarantees `ptr` points to a live `ObjTag::FlatMap` allocation.
    unsafe {
        ptr.as_ptr()
            .cast::<u8>()
            .add(HEADER_SIZE)
            .cast::<FlatMapSlot>()
    }
}

/// Reads child `idx` (`0..cap * 2`: even = `key`, odd = `val`) from a `FlatMap`.
#[inline]
pub(crate) fn read_flat_map_child_word(ptr: NonNull<RcHeader>, idx: usize) -> Word {
    #[expect(unsafe_code, reason = "reading initialized FlatMapSlot child Word")]
    // SAFETY: `FlatMap` stores `cap` initialized slots at `+HEADER_SIZE`; `idx < cap * 2`.
    let slot = unsafe { flat_map_base(ptr).add(idx / 2).read() };
    if (idx & 1) == 0 { slot.key } else { slot.val }
}

impl RtHeap {
    #[inline]
    pub(crate) fn flat_map_slots_raw(&self, ptr: NonNull<RcHeader>, cap: usize) -> &[FlatMapSlot] {
        if cap == 0 {
            return &[];
        }
        #[expect(unsafe_code, reason = "borrowing initialized [FlatMapSlot; cap]")]
        // SAFETY: `ptr` is a live `ObjTag::FlatMap` with `cap` initialized slots at `+HEADER_SIZE`.
        unsafe {
            std::slice::from_raw_parts(flat_map_base(ptr), cap)
        }
    }

    #[inline]
    pub(crate) fn flat_map_slots_mut_raw(
        &mut self,
        ptr: NonNull<RcHeader>,
        cap: usize,
    ) -> &mut [FlatMapSlot] {
        if cap == 0 {
            return &mut [];
        }
        #[expect(unsafe_code, reason = "mutably borrowing [FlatMapSlot; cap]")]
        // SAFETY: `&mut self` grants exclusive access to a live `ObjTag::FlatMap` of `cap` slots.
        unsafe {
            std::slice::from_raw_parts_mut(flat_map_base(ptr), cap)
        }
    }

    pub(crate) fn init_flat_map_slots_empty(ptr: NonNull<RcHeader>, cap: usize) {
        #[expect(unsafe_code, reason = "initializing fresh FlatMapSlot array to EMPTY")]
        // SAFETY: `ptr` reserves `cap` `FlatMapSlot` slots at `+HEADER_SIZE`.
        unsafe {
            let base = flat_map_base(ptr);
            for i in 0..cap {
                base.add(i).write(FlatMapSlot::EMPTY);
            }
        }
    }

    /// Computes a deterministic non-zero 64-bit hash agreeing with [`Self::cmp_words_inner`]
    /// on all canonical equivalence classes (`Int`/`BigInt`, `SmallString`/`Rope`,
    /// `SmallBytes`/`Bytes`, `Array`/`PVec`/`PamSeq`, `PMap`/`FlatMap`/`PSet`).
    #[inline]
    pub(crate) fn fast_word_hash(&self, word: Word) -> Result<u64, RtError> {
        if word.is_scalar() {
            return Ok(self.hash_scalar_fast(word));
        }
        let ptr = Self::ptr_of(word)?;
        let tag_v = self.header_inner(word)?.tag;
        if let Some(leaf) = self.try_hash_leaf_fast(word, ptr, tag_v)? {
            return Ok(leaf);
        }
        if let Some(shallow) = self.try_hash_shallow_compound_fast(word, tag_v) {
            return Ok(shallow);
        }
        self.hash_compound_dag_fast(word)
    }

    pub(crate) fn try_hash_leaf_fast(
        &self,
        word: Word,
        ptr: NonNull<RcHeader>,
        tag_v: ObjTag,
    ) -> Result<Option<u64>, RtError> {
        match tag_v {
            ObjTag::BigInt => {
                let (sign, limbs) = self.bigint_parts_inner(word)?;
                Ok(Some(hash_int_parts(sign, limbs)))
            }
            ObjTag::RopeLeaf | ObjTag::RopeConcat => Ok(Some(self.hash_rope_ptr_fast(ptr))),
            ObjTag::BytesBuf | ObjTag::BytesSlice => {
                let bs = self.bytes_slice_from_ptr(ptr);
                Ok(Some(mix64(
                    stream_bytes_step(H_BYTES, bs) ^ (bs.len() as u64),
                )))
            }
            ObjTag::FlatI64 | ObjTag::FlatF64 => {
                let (kind, bits) = self.flat_bits_inner(word)?;
                let mut acc = mix_step(H_SEQ, bits.len() as u64);
                for &b in bits {
                    acc = mix_step(acc, self.hash_scalar_fast(kind.word_of(b)));
                }
                Ok(Some(mix64(acc)))
            }
            ObjTag::Range => {
                let mut acc = H_RANGE;
                if let Some((s, m, step, (lk, lv))) =
                    range_extensional_key(self.range_body_inner(word)?)
                {
                    let parts = [
                        1,
                        s.cast_unsigned(),
                        u64::from(m),
                        step.cast_unsigned(),
                        u64::from(lk),
                        lv as u64,
                        (lv >> 64) as u64,
                    ];
                    for v in parts {
                        acc = mix_step(acc, v);
                    }
                }
                Ok(Some(mix64(acc)))
            }
            ObjTag::IntervalSet => {
                let ivs = self.interval_set_slice_inner(word)?;
                let mut acc = mix_step(H_ISET, ivs.len() as u64);
                for iv in ivs {
                    acc = mix_step(mix_step(acc, iv.lo.cast_unsigned()), iv.hi.cast_unsigned());
                }
                Ok(Some(mix64(acc)))
            }
            _ => Ok(None),
        }
    }

    #[inline]
    pub(crate) fn hash_scalar_fast(&self, word: Word) -> u64 {
        if let Some(n) = word.as_int() {
            if n == 0 {
                return const { mix64(H_INT) };
            }
            let seed = if n > 0 {
                const { H_INT ^ H_MUL }
            } else {
                const { H_INT ^ 2u64.wrapping_mul(H_MUL) }
            };
            let mut acc = (seed ^ n.unsigned_abs()).wrapping_mul(H_MUL);
            acc ^= acc >> 29;
            return mix64(acc ^ 1);
        }
        if word.is_small_str() || word.is_small_bytes() {
            let (buf, len) = word.unpack_small_bytes();
            let seed = if word.is_small_str() { H_STR } else { H_BYTES };
            return mix64(stream_bytes_step(seed, &buf[..len]) ^ (len as u64));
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
            return mix64(stream_bytes_step(H_STR, bs) ^ (bs.len() as u64));
        }
        let mut stack = RopeStack::new(root);
        let (mut acc, mut total_len) = (H_STR, 0u64);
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
        if a.as_int().is_some() && b.as_int().is_some() {
            return Ok(false);
        }
        self.words_eq_inner(a, b)
    }
}

#[inline]
pub(crate) const fn probe_dist(idx: usize, hash: u64, mask: usize) -> usize {
    idx.wrapping_sub(hash as usize) & mask
}

/// Displaces `(cur_h, cur_k, cur_v)` into `slots` starting at `(idx, cur_d)`.
#[inline]
pub(crate) fn robin_hood_displace_from(
    slots: &mut [FlatMapSlot],
    mut idx: usize,
    mut cur_d: usize,
    mut cur_h: u64,
    mut cur_k: Word,
    mut cur_v: Word,
) {
    let mask = slots.len() - 1;
    loop {
        let slot = slots[idx];
        if slot.hash == 0 {
            slots[idx] = FlatMapSlot {
                hash: cur_h,
                key: cur_k,
                val: cur_v,
            };
            return;
        }
        let slot_d = probe_dist(idx, slot.hash, mask);
        if cur_d > slot_d {
            slots[idx] = FlatMapSlot {
                hash: cur_h,
                key: cur_k,
                val: cur_v,
            };
            cur_h = slot.hash;
            cur_k = slot.key;
            cur_v = slot.val;
            cur_d = slot_d;
        }
        idx = (idx + 1) & mask;
        cur_d += 1;
    }
}

/// Inserts a distinct `(hash, key, val)` into `slots` (guaranteed to have free space)
/// using Robin-Hood displacement.
#[inline]
pub(crate) fn robin_hood_place_new(
    slots: &mut [FlatMapSlot],
    cur_h: u64,
    cur_k: Word,
    cur_v: Word,
) {
    let idx = (cur_h as usize) & (slots.len() - 1);
    robin_hood_displace_from(slots, idx, 0, cur_h, cur_k, cur_v);
}

/// Deletes occupied slot `found_idx` via Robin-Hood backward shift (zero tombstones).
pub(crate) fn robin_hood_backshift_delete(slots: &mut [FlatMapSlot], found_idx: usize) {
    let mask = slots.len() - 1;
    let mut hole = found_idx;
    loop {
        let next = (hole + 1) & mask;
        let next_slot = slots[next];
        if next_slot.hash == 0 || probe_dist(next, next_slot.hash, mask) == 0 {
            slots[hole] = FlatMapSlot::EMPTY;
            return;
        }
        slots[hole] = next_slot;
        hole = next;
    }
}
