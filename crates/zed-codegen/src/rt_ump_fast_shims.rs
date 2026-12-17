//! Unconditional statically-unique (`rc == 1`) Perceus C-ABI runtime shims (`UMP-1B-SHIMS`).
//!
//! Zero compiler or Cranelift dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.
//!
//! Every shim elides runtime `rc == 1` checks and CoW alloc/free branches on the
//! hot path while honoring `RtHeap::assert_unique_inner` poisoned-heap verification
//! whenever `ZED_RT_ASSERT_UNIQUE=1` / `set_assert_unique_poison(true)` is active.

use zed_rt::{ObjTag, RcHeader, RecordField, RtContext, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_atoms::encode_atom_payload;
use crate::rt_shims::{
    atoms_ref, ctx_mut, or_atom, release_items, slice_from_raw, user_atom_id_of,
};

const HEADER_SIZE: usize = std::mem::size_of::<RcHeader>();
const INLINE_PAIR_CAP: usize = 16;

#[inline]
fn audit_unique_if_poisoned(c: &mut RtContext, word: Word) -> bool {
    if c.heap.assert_unique_poison() {
        return c.heap.assert_unique_inner(word).is_ok();
    }
    true
}

#[inline]
fn heap_hdr_ptr(word: Word) -> Option<*mut RcHeader> {
    if !word.is_heap_ptr() {
        return None;
    }
    let addr = usize::try_from(word.payload()).ok()?;
    if addr == 0 || !addr.is_multiple_of(std::mem::align_of::<RcHeader>()) {
        return None;
    }
    Some(std::ptr::with_exposed_provenance_mut::<RcHeader>(addr))
}

#[expect(
    unsafe_code,
    reason = "computing aligned trailing [Word] payload pointer after RcHeader"
)]
#[inline]
unsafe fn words_payload_ptr(hdr: *mut RcHeader) -> *mut Word {
    // SAFETY: Caller guarantees `hdr` points to a live RcHeader with aligned payload at +HEADER_SIZE.
    unsafe { hdr.cast::<u8>().add(HEADER_SIZE).cast::<Word>() }
}

#[expect(
    unsafe_code,
    reason = "computing aligned trailing [RecordField] payload pointer after RcHeader"
)]
#[inline]
unsafe fn record_fields_mut<'a>(hdr: *mut RcHeader, len: usize) -> &'a mut [RecordField] {
    // SAFETY: Caller guarantees `hdr` is a uniquely-owned live Record with `len <= cap` fields.
    unsafe {
        let base = hdr.cast::<u8>().add(HEADER_SIZE).cast::<RecordField>();
        std::slice::from_raw_parts_mut(base, len)
    }
}

#[expect(
    unsafe_code,
    reason = "dropping a unique fallback shell before reallocation"
)]
#[inline]
unsafe fn drop_unique_fallback(c: &mut RtContext, word: Word) {
    if c.heap.drop_unique_inner(word).is_err() {
        // SAFETY: Caller passes an owned word in `c.heap`; fallback `dec_rc` keeps accounting exact.
        let _ = unsafe { c.heap.dec_rc(word) };
    }
}

/// Checks whether `[k0, v0, k1, v1, ...]` has valid atom keys in strictly ascending order.
fn record_pairs_strictly_sorted(items: &[Word]) -> bool {
    if !items.len().is_multiple_of(2) {
        return false;
    }
    let mut prev: Option<u32> = None;
    for chunk in items.as_chunks::<2>().0 {
        let Some(k) = chunk[0].as_atom() else {
            return false;
        };
        if prev.is_some_and(|p| p >= k) {
            return false;
        }
        prev = Some(k);
    }
    true
}

/// Unpacks `[k0, v0, ...]` into `(u32, Word)` pairs, returning `None` on odd length or non-atom key.
fn unpack_pairs_vec(items: &[Word]) -> Option<Vec<(u32, Word)>> {
    if !items.len().is_multiple_of(2) {
        return None;
    }
    let mut out = Vec::with_capacity(items.len() / 2);
    for chunk in items.as_chunks::<2>().0 {
        out.push((chunk[0].as_atom()?, chunk[1]));
    }
    Some(out)
}

/// Unconditional statically-unique (`rc == 1`) Perceus tuple reuse.
///
/// Overwrites `old`'s slots in place when `old` is a `Tuple` of matching capacity,
/// releasing overwritten old children via `dec_rc` and moving owned `items[0..len]`
/// directly into place with zero `rc == 1` branch and zero heap allocation.
///
/// # Safety
/// Caller provides valid `ctx`, `atoms`, live uniquely-owned `old`, and owned `items[0..len]`.
#[expect(
    unsafe_code,
    reason = "C-ABI statically-unique Perceus tuple reuse shim"
)]
pub unsafe extern "C" fn zed_jit_tuple_reuse_unique_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    old_tag: u64,
    old_payload: u64,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Caller supplies valid C-ABI pointers and live owned words in `ctx.heap`.
    unsafe {
        let at = atoms_ref(atoms);
        let old = Word::from_raw_parts(old_tag, old_payload);
        let (Some(c), Some(items)) = (ctx_mut(ctx), slice_from_raw(ptr, len)) else {
            if let Some(c) = ctx_mut(ctx) {
                let _ = c.heap.dec_rc(old);
            }
            return Word::atom(at.type_mismatch);
        };
        if !audit_unique_if_poisoned(c, old) {
            release_items(c, items);
            let _ = c.heap.dec_rc(old);
            return Word::atom(at.type_mismatch);
        }
        if !items.is_empty()
            && let Some(hdr_ptr) = heap_hdr_ptr(old)
        {
            let tag = (*hdr_ptr).tag;
            let cap = (*hdr_ptr).cap as usize;
            let old_len = (*hdr_ptr).len as usize;
            if tag == ObjTag::Tuple && cap == items.len() {
                let base = words_payload_ptr(hdr_ptr);
                for (i, &new_w) in items.iter().enumerate() {
                    let slot = base.add(i);
                    let prev = if i < old_len {
                        slot.read()
                    } else {
                        Word::unit()
                    };
                    slot.write(new_w);
                    if !prev.is_scalar() {
                        let _ = c.heap.dec_rc(prev);
                    }
                }
                (*hdr_ptr).len = items.len() as u32;
                return old;
            }
        }
        drop_unique_fallback(c, old);
        or_atom(c.heap.alloc_tuple_moving(items), at.alloc_failed)
    }
}

/// Unconditional statically-unique (`rc == 1`) Perceus record reuse.
///
/// Overwrites `old`'s `RecordField` slots in place when `old` is a `Record` of matching
/// capacity and `items` contains strictly sorted `(atom_key, value)` pairs, moving owned
/// values into place with zero `rc == 1` branch and zero heap allocation.
///
/// # Safety
/// Caller provides valid `ctx`, `atoms`, live uniquely-owned `old`, and owned `items[0..len]`.
#[expect(
    unsafe_code,
    reason = "C-ABI statically-unique Perceus record reuse shim"
)]
pub unsafe extern "C" fn zed_jit_record_make_reuse_unique_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    old_tag: u64,
    old_payload: u64,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Caller supplies valid C-ABI pointers and live owned words in `ctx.heap`.
    unsafe {
        let at = atoms_ref(atoms);
        let old = Word::from_raw_parts(old_tag, old_payload);
        let (Some(c), Some(items)) = (ctx_mut(ctx), slice_from_raw(ptr, len)) else {
            if let Some(c) = ctx_mut(ctx) {
                let _ = c.heap.dec_rc(old);
            }
            return Word::atom(at.type_mismatch);
        };
        if !audit_unique_if_poisoned(c, old) {
            release_items(c, items);
            let _ = c.heap.dec_rc(old);
            return Word::atom(at.type_mismatch);
        }
        let field_count = items.len() / 2;
        if field_count > 0
            && record_pairs_strictly_sorted(items)
            && let Some(hdr_ptr) = heap_hdr_ptr(old)
            && (*hdr_ptr).tag == ObjTag::Record
            && (*hdr_ptr).cap as usize == field_count
        {
            let old_len = (*hdr_ptr).len as usize;
            let slots = record_fields_mut(hdr_ptr, field_count);
            for (i, chunk) in items.as_chunks::<2>().0.iter().enumerate() {
                let key = chunk[0].as_atom().unwrap_or(0);
                let prev = if i < old_len {
                    slots[i].value
                } else {
                    Word::unit()
                };
                slots[i] = RecordField::new(key, chunk[1]);
                if !prev.is_scalar() {
                    let _ = c.heap.dec_rc(prev);
                }
            }
            (*hdr_ptr).len = field_count as u32;
            return old;
        }
        drop_unique_fallback(c, old);
        let out = if items.len() <= INLINE_PAIR_CAP * 2 && items.len().is_multiple_of(2) {
            let mut buf = [(0u32, Word::unit()); INLINE_PAIR_CAP];
            let mut valid = true;
            for (dst, chunk) in buf.iter_mut().zip(items.as_chunks::<2>().0) {
                match chunk[0].as_atom() {
                    Some(k) => *dst = (k, chunk[1]),
                    None => {
                        valid = false;
                        break;
                    }
                }
            }
            if valid {
                or_atom(c.heap.alloc_record(&buf[..field_count]), at.alloc_failed)
            } else {
                Word::atom(at.type_mismatch)
            }
        } else {
            match unpack_pairs_vec(items) {
                Some(pairs) => or_atom(c.heap.alloc_record(&pairs), at.alloc_failed),
                None => Word::atom(at.type_mismatch),
            }
        };
        release_items(c, items);
        out
    }
}

/// Unconditional statically-unique (`rc == 1`) Perceus `AtomPayload` reuse.
///
/// Overwrites `old`'s atom tag and single payload slot in place when `old` is an
/// `AtomPayload` and `len == 1`, moving the owned payload into place with zero `rc == 1`
/// branch and zero heap allocation.
///
/// # Safety
/// Caller provides valid `ctx`, `atoms`, live uniquely-owned `old`, and owned `items[0..len]`.
#[expect(
    unsafe_code,
    reason = "C-ABI statically-unique Perceus AtomPayload reuse shim"
)]
pub unsafe extern "C" fn zed_jit_atom_wrap_reuse_unique_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    old_tag: u64,
    old_payload: u64,
    atom_id: u32,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Caller supplies valid C-ABI pointers and live owned words in `ctx.heap`.
    unsafe {
        let at = atoms_ref(atoms);
        let old = Word::from_raw_parts(old_tag, old_payload);
        let (Some(c), Some(items)) = (ctx_mut(ctx), slice_from_raw(ptr, len)) else {
            if let Some(c) = ctx_mut(ctx) {
                let _ = c.heap.dec_rc(old);
            }
            return Word::atom(at.type_mismatch);
        };
        if !audit_unique_if_poisoned(c, old) {
            release_items(c, items);
            let _ = c.heap.dec_rc(old);
            return Word::atom(at.type_mismatch);
        }
        if let [single] = items
            && let Some(hdr_ptr) = heap_hdr_ptr(old)
            && (*hdr_ptr).tag == ObjTag::AtomPayload
        {
            let slot = words_payload_ptr(hdr_ptr);
            let prev = slot.read();
            (*hdr_ptr).len = atom_id;
            slot.write(*single);
            if !prev.is_scalar() {
                let _ = c.heap.dec_rc(prev);
            }
            return old;
        }
        drop_unique_fallback(c, old);
        let out = or_atom(encode_atom_payload(c, atom_id, items), at.alloc_failed);
        release_items(c, items);
        out
    }
}

/// Unconditional statically-unique (`rc == 1`) `DismantleTake` for `Tuple`.
///
/// Moves element `idx` out of uniquely-owned `tup` and writes `Word::unit()` into
/// the vacated slot with zero `rc == 1` check, zero `inc_rc`, and zero allocation.
///
/// # Safety
/// Caller provides valid `ctx`, `atoms`, and a live uniquely-owned `tup`.
#[expect(
    unsafe_code,
    reason = "C-ABI statically-unique tuple DismantleTake shim"
)]
pub unsafe extern "C" fn zed_jit_tuple_take_unique_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    t_tag: u64,
    t_payload: u64,
    idx: usize,
) -> Word {
    // SAFETY: Caller supplies valid C-ABI pointers and a live uniquely-owned `tup`.
    unsafe {
        let tup = Word::from_raw_parts(t_tag, t_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if user_atom_id_of(c, tup).is_some() {
            let _ = c.heap.inc_rc(tup);
            return tup;
        }
        if !audit_unique_if_poisoned(c, tup) {
            return Word::atom(at.type_mismatch);
        }
        let Some(hdr_ptr) = heap_hdr_ptr(tup) else {
            return Word::atom(at.type_mismatch);
        };
        if (*hdr_ptr).tag != ObjTag::Tuple {
            return Word::atom(at.type_mismatch);
        }
        if idx >= (*hdr_ptr).len as usize {
            return Word::atom(at.out_of_bounds);
        }
        let slot = words_payload_ptr(hdr_ptr).add(idx);
        let val = slot.read();
        slot.write(Word::unit());
        val
    }
}

/// Unconditional statically-unique (`rc == 1`) `DismantleTake` for sorted-field `Record`.
///
/// Finds `field_id` (linear scan for `<= 8` fields, binary search for `> 8`), moves its
/// value out of uniquely-owned `rec`, and writes `Word::unit()` into the vacated slot
/// with zero `rc == 1` check, zero `inc_rc`, and zero allocation.
///
/// # Safety
/// Caller provides valid `ctx`, `atoms`, and a live uniquely-owned `rec`.
#[expect(
    unsafe_code,
    reason = "C-ABI statically-unique record DismantleTake shim"
)]
pub unsafe extern "C" fn zed_jit_record_take_unique_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    r_tag: u64,
    r_payload: u64,
    field_id: u32,
) -> Word {
    // SAFETY: Caller supplies valid C-ABI pointers and a live uniquely-owned `rec`.
    unsafe {
        let rec = Word::from_raw_parts(r_tag, r_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if user_atom_id_of(c, rec).is_some() {
            let _ = c.heap.inc_rc(rec);
            return rec;
        }
        if !audit_unique_if_poisoned(c, rec) {
            return Word::atom(at.type_mismatch);
        }
        let Some(hdr_ptr) = heap_hdr_ptr(rec) else {
            return Word::atom(at.type_mismatch);
        };
        if (*hdr_ptr).tag != ObjTag::Record {
            return Word::atom(at.type_mismatch);
        }
        let len = (*hdr_ptr).len as usize;
        let fields = record_fields_mut(hdr_ptr, len);
        let found = if len <= 8 {
            fields.iter().position(|f| f.key == field_id)
        } else {
            fields.binary_search_by_key(&field_id, |f| f.key).ok()
        };
        let Some(idx) = found else {
            return Word::atom(at.type_mismatch);
        };
        let val = fields[idx].value;
        fields[idx].value = Word::unit();
        val
    }
}

/// Unconditional statically-unique (`rc == 1`) `DropResidual`.
///
/// Drops only the fields whose bit is set in `remaining_mask` (zeroing taken slots so
/// they are not double-dropped) and frees the residual shell directly via
/// [`zed_rt::RtHeap::drop_unique_inner`] with zero `rc == 1` fallback branch.
///
/// # Safety
/// Caller provides valid `ctx` and a live uniquely-owned `agg` (or scalar).
#[expect(unsafe_code, reason = "C-ABI statically-unique DropResidual shim")]
pub unsafe extern "C" fn zed_jit_drop_residual_unique_owned(
    ctx: *mut RtContext,
    agg_tag: u64,
    agg_payload: u64,
    remaining_mask: u64,
) {
    // SAFETY: Caller supplies valid `ctx` and live uniquely-owned `agg` (or scalar).
    unsafe {
        let agg = Word::from_raw_parts(agg_tag, agg_payload);
        let Some(c) = ctx_mut(ctx) else {
            return;
        };
        if agg.is_scalar() || !audit_unique_if_poisoned(c, agg) {
            return;
        }
        if let Some(hdr_ptr) = heap_hdr_ptr(agg) {
            match (*hdr_ptr).tag {
                ObjTag::Tuple => {
                    let len = (*hdr_ptr).len as usize;
                    let base = words_payload_ptr(hdr_ptr);
                    for i in 0..len {
                        let slot = base.add(i);
                        let drop_it = i >= 64 || ((remaining_mask >> i) & 1) != 0;
                        let prev = slot.read();
                        slot.write(Word::unit());
                        if drop_it && !prev.is_scalar() {
                            let _ = c.heap.dec_rc(prev);
                        }
                    }
                }
                ObjTag::Record => {
                    let len = (*hdr_ptr).len as usize;
                    let fields = record_fields_mut(hdr_ptr, len);
                    for (i, field) in fields.iter_mut().enumerate() {
                        let drop_it = i >= 64 || ((remaining_mask >> i) & 1) != 0;
                        let prev = field.value;
                        field.value = Word::unit();
                        if drop_it && !prev.is_scalar() {
                            let _ = c.heap.dec_rc(prev);
                        }
                    }
                }
                ObjTag::AtomPayload => {
                    let slot = words_payload_ptr(hdr_ptr);
                    let prev = slot.read();
                    slot.write(Word::unit());
                    if (remaining_mask & 1) != 0 && !prev.is_scalar() {
                        let _ = c.heap.dec_rc(prev);
                    }
                }
                _ => {}
            }
        }
        let _ = c.heap.drop_unique_inner(agg);
    }
}
