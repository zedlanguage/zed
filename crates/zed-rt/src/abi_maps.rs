//! C-ABI (`extern "C"`) runtime entrypoints for canonical persistent ordered maps
//! (`ObjTag::PMap`) and sets (`ObjTag::PSet`), plus Rust ABI forwarding methods
//! for interval sets.

use crate::abi::{ctx_mut, ctx_ref, error_atom};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};
use crate::{RtError, RtHeap, RtInterval};

/// Allocates an empty canonical persistent `Map(K, V)`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI empty PMap constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmap_empty(ctx: *mut RtContext) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.alloc_pmap_empty() {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Returns the cardinality of a `PMap`, or `-1` on error.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI PMap length query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmap_len(ctx: *const RtContext, map: Word) -> i64 {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return -1;
    };
    c.heap
        .pmap_len_inner(map)
        .ok()
        .and_then(|n| i64::try_from(n).ok())
        .unwrap_or(-1)
}

/// Looks up `key` in `map`, returning the mapped value or `#notFound` / error atom.
///
/// Returns a **borrowed (unretained)** [`Word`] valid only while `map` remains live;
/// callers keeping a mapped heap value past `map`'s release must retain it via `zed_rt_inc_rc`.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer, and the returned borrowed
/// [`Word`] must not be dereferenced after `map` is freed unless retained first.
#[expect(unsafe_code, reason = "C-ABI PMap lookup")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmap_get(ctx: *const RtContext, map: Word, key: Word) -> Word {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pmap_get_inner(map, key) {
        Ok(Some(v)) => v,
        Ok(None) => Word::atom(builtin_atom::NOT_FOUND),
        Err(ref err) => error_atom(err),
    }
}

/// Tests whether `map` contains `key` (`1` = true, `0` = false, `-1` = error).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI PMap membership query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmap_contains(ctx: *const RtContext, map: Word, key: Word) -> i32 {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return -1;
    };
    c.heap.pmap_contains_inner(map, key).map_or(-1, i32::from)
}

/// Inserts or updates `(key, val)` in `old` with Perceus in-place reuse.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `old` transfers one owned reference on `Ok`.
#[expect(unsafe_code, reason = "C-ABI PMap Perceus insert")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmap_insert(
    ctx: *mut RtContext,
    old: Word,
    key: Word,
    val: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pmap_insert_inner(old, key, val) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Removes `key` from `old` with Perceus in-place reuse, returning the updated map.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `old` transfers one owned reference on `Ok`.
#[expect(unsafe_code, reason = "C-ABI PMap Perceus remove")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmap_remove(ctx: *mut RtContext, old: Word, key: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pmap_remove_inner(old, key) {
        Ok((new_map, removed)) => {
            if let Some(v) = removed {
                let _ = c.heap.dec_rc_inner(v);
            }
            new_map
        }
        Err(ref err) => error_atom(err),
    }
}

/// Computes canonical union of two `PMap`s (`b` overrides `a` on duplicate keys).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI PMap union")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmap_union(ctx: *mut RtContext, a: Word, b: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pmap_union_inner(a, b) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Computes canonical intersection of two `PMap`s (`a`'s value retained).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI PMap intersection")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmap_intersect(ctx: *mut RtContext, a: Word, b: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pmap_intersect_inner(a, b) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Computes canonical difference `a \ b` of two `PMap`s.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI PMap difference")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmap_diff(ctx: *mut RtContext, a: Word, b: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pmap_diff_inner(a, b) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Allocates an empty canonical persistent `Set(T)`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI empty PSet constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pset_empty(ctx: *mut RtContext) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.alloc_pset_empty() {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Returns the cardinality of a `PSet`, or `-1` on error.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI PSet length query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pset_len(ctx: *const RtContext, set: Word) -> i64 {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return -1;
    };
    c.heap
        .pset_len_inner(set)
        .ok()
        .and_then(|n| i64::try_from(n).ok())
        .unwrap_or(-1)
}

/// Tests whether `set` contains `item` (`1` = true, `0` = false, `-1` = error).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI PSet membership query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pset_contains(ctx: *const RtContext, set: Word, item: Word) -> i32 {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return -1;
    };
    c.heap.pset_contains_inner(set, item).map_or(-1, i32::from)
}

/// Inserts `item` into `old` with Perceus in-place reuse.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `old` transfers one owned reference on `Ok`.
#[expect(unsafe_code, reason = "C-ABI PSet Perceus insert")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pset_insert(ctx: *mut RtContext, old: Word, item: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pset_insert_inner(old, item) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Removes `item` from `old` with Perceus in-place reuse.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `old` transfers one owned reference on `Ok`.
#[expect(unsafe_code, reason = "C-ABI PSet Perceus remove")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pset_remove(ctx: *mut RtContext, old: Word, item: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pset_remove_inner(old, item) {
        Ok((new_set, _)) => new_set,
        Err(ref err) => error_atom(err),
    }
}

/// Computes canonical set union `a ∪ b`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI PSet union")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pset_union(ctx: *mut RtContext, a: Word, b: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pset_union_inner(a, b) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Computes canonical set intersection `a ∩ b`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI PSet intersection")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pset_intersect(ctx: *mut RtContext, a: Word, b: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pset_intersect_inner(a, b) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Computes canonical set difference `a \ b`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI PSet difference")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pset_diff(ctx: *mut RtContext, a: Word, b: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pset_diff_inner(a, b) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

#[expect(
    unsafe_code,
    reason = "raw ABI interval operands require caller-proved ownership and liveness"
)]
impl RtHeap {
    /// Borrows the canonical sorted disjoint interval slice of a live
    /// [`crate::ObjTag::IntervalSet`].
    ///
    /// # Safety
    /// Every heap pointer in the inputs must belong to this heap and remain live during the call.
    /// The allocation must also remain live and immutable for the returned borrow.
    pub unsafe fn interval_set_slice(&self, word: Word) -> Result<&[RtInterval], RtError> {
        self.interval_set_slice_inner(word)
    }

    /// Tests whether `x` belongs to a live [`crate::ObjTag::IntervalSet`]: inline
    /// linear scan for `K <= 4` and iterative `O(log K)` binary search for `K > 4`.
    ///
    /// # Safety
    /// Every heap pointer in the inputs must belong to this heap and remain live during the call.
    ///
    /// ```compile_fail,E0133
    /// use zed_rt::{RtHeap, Word};
    /// fn raw_membership(heap: &RtHeap, word: Word) {
    ///     let _ = heap.interval_set_contains(word, 5);
    /// }
    /// ```
    pub unsafe fn interval_set_contains(&self, word: Word, x: i64) -> Result<bool, RtError> {
        self.interval_set_contains_inner(word, x)
    }

    /// Constant-time membership test over a live [`crate::ObjTag::IntervalSet`] with
    /// zero secret-dependent early exits (`@cryptosafe` / `#secret` dynamic path).
    ///
    /// # Safety
    /// Every heap pointer in the inputs must belong to this heap and remain live during the call.
    pub unsafe fn interval_set_contains_ct(&self, word: Word, x: i64) -> Result<bool, RtError> {
        self.interval_set_contains_ct_inner(word, x)
    }

    /// Returns the number of disjoint coalesced intervals `K` in `O(1)`.
    ///
    /// # Safety
    /// Every heap pointer in the inputs must belong to this heap and remain live during the call.
    pub unsafe fn interval_set_count(&self, word: Word) -> Result<u64, RtError> {
        self.interval_set_count_inner(word)
    }

    /// Returns the exact total integer cardinality across all disjoint intervals.
    ///
    /// # Safety
    /// Every heap pointer in the inputs must belong to this heap and remain live during the call.
    pub unsafe fn interval_set_total_len(&self, word: Word) -> Result<u128, RtError> {
        self.interval_set_total_len_inner(word)
    }

    /// Converts a finite unit-step [`crate::ObjTag::Range`] into a canonical 0- or
    /// 1-interval [`crate::ObjTag::IntervalSet`].
    ///
    /// # Safety
    /// Every heap pointer in the inputs must belong to this heap and remain live during the call.
    pub unsafe fn interval_set_from_range(&mut self, range_word: Word) -> Result<Word, RtError> {
        self.interval_set_from_range_inner(range_word)
    }

    /// Builds a canonical [`crate::ObjTag::IntervalSet`] from a slice of `Int`,
    /// finite unit-step [`crate::ObjTag::Range`], or [`crate::ObjTag::IntervalSet`] words.
    ///
    /// # Safety
    /// Every heap pointer in the inputs must belong to this heap and remain live during the call.
    ///
    /// ```compile_fail,E0133
    /// use zed_rt::{RtHeap, Word};
    /// fn raw(heap: &mut RtHeap, word: Word) {
    ///     let _ = heap.interval_set_from_words(&[word]);
    /// }
    /// ```
    pub unsafe fn interval_set_from_words(&mut self, items: &[Word]) -> Result<Word, RtError> {
        self.interval_set_from_words_inner(items)
    }

    /// Computes `a ∪ b` in `O(K_1 + K_2)` merge-pass time (accepting
    /// `ObjTag::IntervalSet`, finite unit-step `ObjTag::Range`, or `Int`).
    ///
    /// # Safety
    /// Every heap pointer in the inputs must belong to this heap and remain live during the call.
    ///
    /// ```compile_fail,E0133
    /// use zed_rt::{RtHeap, Word};
    /// fn raw(heap: &mut RtHeap, word: Word) {
    ///     let _ = heap.interval_set_union(word, word);
    /// }
    /// ```
    pub unsafe fn interval_set_union(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        self.interval_set_union_inner(a, b)
    }

    /// Computes `a ∩ b` in `O(K_1 + K_2)` two-pointer sweep time.
    ///
    /// # Safety
    /// Every heap pointer in the inputs must belong to this heap and remain live during the call.
    pub unsafe fn interval_set_intersect(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        self.interval_set_intersect_inner(a, b)
    }

    /// Computes `a \ b` in `O(K_1 + K_2)` two-pointer subtraction time.
    ///
    /// # Safety
    /// Every heap pointer in the inputs must belong to this heap and remain live during the call.
    pub unsafe fn interval_set_diff(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        self.interval_set_diff_inner(a, b)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn raw_interval_abi_roundtrip() {
        let mut heap = RtHeap::new();
        let range = heap
            .alloc_range_owned(0, 3, 1, true)
            .expect("valid ABI operand");
        let empty = heap.alloc_pam_seq_empty().expect("valid ABI operand");
        #[expect(
            unsafe_code,
            reason = "live raw ABI operands with matched releases on their owning heap"
        )]
        // SAFETY: The range owner and all freshly allocated words stay live until their last use.
        unsafe {
            let a = heap
                .interval_set_from_range(range.as_raw_word())
                .expect("valid ABI operand");
            let b = heap
                .interval_set_from_words(&[empty, Word::int(7)])
                .expect("valid ABI operand");
            let u = heap.interval_set_union(a, b).expect("valid ABI operand");
            let i = heap
                .interval_set_intersect(a, b)
                .expect("valid ABI operand");
            let d = heap.interval_set_diff(u, a).expect("valid ABI operand");
            assert_eq!(
                heap.interval_set_slice(d).expect("valid ABI operand"),
                &[RtInterval::singleton(7)]
            );
            assert_eq!(heap.interval_set_count(i).expect("valid ABI operand"), 0);
            assert_eq!(
                heap.interval_set_total_len(u).expect("valid ABI operand"),
                5
            );
            assert!(heap.interval_set_contains(a, 2).expect("valid ABI operand"));
            assert!(
                heap.interval_set_contains_ct(b, 7)
                    .expect("valid ABI operand")
            );
            for word in [a, b, u, i, d, empty, range.into_raw_word()] {
                heap.dec_rc(word).expect("valid ABI operand");
            }
        }
        assert_eq!(heap.live_objects(), 0);
    }
    #[test]
    fn raw_rope_abi_preserves_multibyte_slice() {
        let mut heap = RtHeap::new();
        #[expect(
            unsafe_code,
            reason = "the owning heap keeps each rope and byte allocation live"
        )]
        // SAFETY: All inputs are live words allocated by this heap, released after their final use.
        unsafe {
            let rope = heap.alloc_rope_str("aéz").expect("UTF-8 fixture");
            assert_eq!(
                heap.rope_char_to_byte_offset(rope, 2)
                    .expect("character index"),
                3
            );
            let slice = heap.rope_slice_chars(rope, 1, 2).expect("character slice");
            let bytes = heap.rope_to_bytes(slice).expect("UTF-8 bytes");
            let restored = heap.bytes_to_rope(bytes).expect("valid UTF-8");
            assert!(heap.words_eq(slice, restored).expect("rope equality"));
            for word in [rope, slice, bytes, restored] {
                heap.dec_rc(word).expect("live word");
            }
        }
        assert_eq!(heap.live_objects(), 0);
    }
}
