//! Safe read-only inspection methods on [`RtHeap`] operating on lifetime-bound
//! [`WordRef`] handles.

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::marker::PhantomData;

use crate::bytes::BytesView;
use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_coll::RangeBody;
use crate::interval_set::RtInterval;
use crate::owned::WordRef;
use crate::word::Word;

impl<'a> WordRef<'a> {
    /// Creates a [`WordRef`] for an immediate scalar value (valid for any heap borrow).
    pub fn from_scalar(_heap: &'a RtHeap, word: Word) -> Result<Self, RtError> {
        if !word.is_valid_scalar() {
            return Err(RtError::RefCount {
                reason: "cannot wrap raw heap pointer or unknown tag as scalar WordRef",
            });
        }
        Ok(Self {
            word,
            heap_id: 0,
            _heap: PhantomData,
        })
    }

    /// Constructs an immediate bare atom [`WordRef`].
    #[must_use]
    pub const fn atom(_heap: &'a RtHeap, id: u32) -> Self {
        Self {
            word: Word::atom(id),
            heap_id: 0,
            _heap: PhantomData,
        }
    }

    pub(crate) const fn from_heap_child(heap_id: u64, word: Word) -> Self {
        let id = if word.is_heap_ptr() { heap_id } else { 0 };
        Self {
            word,
            heap_id: id,
            _heap: PhantomData,
        }
    }

    /// Returns the underlying raw [`Word`] value (safe: no pointer dereference).
    #[must_use]
    pub const fn as_word(self) -> Word {
        self.word
    }

    /// Returns the discriminant tag of this value.
    #[must_use]
    pub const fn tag(self) -> u64 {
        self.word.tag()
    }

    /// Returns the raw payload bits of this value.
    #[must_use]
    pub const fn payload_bits(self) -> u64 {
        self.word.payload_bits()
    }

    /// Returns `true` if this value is `()`.
    #[must_use]
    pub const fn is_unit(self) -> bool {
        self.word.is_unit()
    }

    /// Returns `true` if this value is a boolean.
    #[must_use]
    pub const fn is_bool(self) -> bool {
        self.word.is_bool()
    }

    /// Returns `true` if this value is an inline `i64`.
    #[must_use]
    pub const fn is_int(self) -> bool {
        self.word.is_int()
    }

    /// Returns `true` if this value is an inline `f64`.
    #[must_use]
    pub const fn is_f64(self) -> bool {
        self.word.is_f64()
    }

    /// Returns `true` if this value is a bare atom.
    #[must_use]
    pub const fn is_atom(self) -> bool {
        self.word.is_atom()
    }

    /// Returns `true` if this value is an inline `SmallString` (`0..=14` UTF-8 bytes).
    #[must_use]
    pub const fn is_small_str(self) -> bool {
        self.word.is_small_str()
    }

    /// Returns `true` if this value is an inline `SmallBytes` (`0..=14` bytes).
    #[must_use]
    pub const fn is_small_bytes(self) -> bool {
        self.word.is_small_bytes()
    }

    /// Returns `true` if this value references an RC-managed heap object.
    #[must_use]
    pub const fn is_heap_ptr(self) -> bool {
        self.word.is_heap_ptr()
    }

    /// Extracts an inline `i64` if tagged [`crate::tag::INT`].
    #[must_use]
    pub const fn as_int(self) -> Option<i64> {
        self.word.as_int()
    }

    /// Extracts a `bool` if tagged [`crate::tag::BOOL`].
    #[must_use]
    pub const fn as_bool(self) -> Option<bool> {
        self.word.as_bool()
    }

    /// Extracts an `f64` if tagged [`crate::tag::F64`].
    #[must_use]
    pub fn as_f64(self) -> Option<f64> {
        self.word.as_f64()
    }

    /// Extracts a bare atom ID if tagged [`crate::tag::ATOM`].
    #[must_use]
    pub const fn as_atom(self) -> Option<u32> {
        self.word.as_atom()
    }
}

impl RtHeap {
    /// Reads the [`RcHeader`] of a live value referenced by `word`.
    pub fn inspect_header<'a>(&'a self, word: WordRef<'a>) -> Result<&'a RcHeader, RtError> {
        let w = self.check_ref(word)?;
        self.header_inner(w)
    }

    /// Returns the [`ObjTag`] of a live heap object referenced by `word`.
    pub fn inspect_obj_tag<'a>(&'a self, word: WordRef<'a>) -> Result<ObjTag, RtError> {
        Ok(self.inspect_header(word)?.tag)
    }

    /// Materializes a rope string referenced by `word` into a Rust `String`.
    pub fn inspect_rope_to_string<'a>(&'a self, word: WordRef<'a>) -> Result<String, RtError> {
        let w = self.check_ref(word)?;
        self.rope_to_string_inner(w)
    }

    /// Returns borrowed element references of a `Tuple` referenced by `word`.
    pub fn inspect_tuple_items<'a>(
        &'a self,
        word: WordRef<'a>,
    ) -> Result<Vec<WordRef<'a>>, RtError> {
        let w = self.check_ref(word)?;
        let hid = self.heap_id();
        Ok(self
            .tuple_items_inner(w)?
            .iter()
            .map(|&item| WordRef::from_heap_child(hid, item))
            .collect())
    }

    /// Returns borrowed element references of a flat `Array` referenced by `word`.
    pub fn inspect_array_items<'a>(
        &'a self,
        word: WordRef<'a>,
    ) -> Result<Vec<WordRef<'a>>, RtError> {
        let w = self.check_ref(word)?;
        let hid = self.heap_id();
        Ok(self
            .array_items_inner(w)?
            .iter()
            .map(|&item| WordRef::from_heap_child(hid, item))
            .collect())
    }

    /// Returns borrowed element references of a flat unboxed array (`FlatI64`/`FlatF64`).
    pub fn inspect_flat_items<'a>(
        &'a self,
        word: WordRef<'a>,
    ) -> Result<Vec<WordRef<'a>>, RtError> {
        let w = self.check_ref(word)?;
        let hid = self.heap_id();
        Ok(self
            .flat_to_words_inner(w)?
            .into_iter()
            .map(|item| WordRef::from_heap_child(hid, item))
            .collect())
    }

    /// Borrows the raw `i64` elements of a `FlatI64` array with zero copying.
    pub fn inspect_flat_i64_slice<'a>(&'a self, word: WordRef<'a>) -> Result<&'a [i64], RtError> {
        let w = self.check_ref(word)?;
        self.flat_i64_slice_inner(w)
    }

    /// Borrows the raw `f64` elements of a `FlatF64` array with zero copying.
    pub fn inspect_flat_f64_slice<'a>(&'a self, word: WordRef<'a>) -> Result<&'a [f64], RtError> {
        let w = self.check_ref(word)?;
        self.flat_f64_slice_inner(w)
    }

    /// Returns borrowed element references of a persistent `PVec` referenced by `word`.
    pub fn inspect_pvec_items<'a>(
        &'a self,
        word: WordRef<'a>,
    ) -> Result<Vec<WordRef<'a>>, RtError> {
        let w = self.check_ref(word)?;
        let hid = self.heap_id();
        Ok(self
            .pvec_to_vec_inner(w)?
            .into_iter()
            .map(|item| WordRef::from_heap_child(hid, item))
            .collect())
    }

    /// Returns borrowed element references of a persistent `PamSeq` referenced by `word`.
    pub fn inspect_pam_seq_items<'a>(
        &'a self,
        word: WordRef<'a>,
    ) -> Result<Vec<WordRef<'a>>, RtError> {
        let w = self.check_ref(word)?;
        let hid = self.heap_id();
        Ok(self
            .pam_seq_to_vec_inner(w)?
            .into_iter()
            .map(|item| WordRef::from_heap_child(hid, item))
            .collect())
    }

    /// Returns the borrowed or inline byte view of a `SmallBytes` / `BytesSlice` referenced by `word`.
    pub fn inspect_bytes<'a>(&'a self, word: WordRef<'a>) -> Result<BytesView<'a>, RtError> {
        let w = self.check_ref(word)?;
        self.bytes_as_slice_inner(w)
    }

    /// Returns sorted `(field_id, value_ref)` pairs of a `Record` referenced by `word`.
    pub fn inspect_record_fields<'a>(
        &'a self,
        word: WordRef<'a>,
    ) -> Result<Vec<(u32, WordRef<'a>)>, RtError> {
        let w = self.check_ref(word)?;
        let hid = self.heap_id();
        Ok(self
            .record_fields_inner(w)?
            .iter()
            .map(|f| (f.key, WordRef::from_heap_child(hid, f.value)))
            .collect())
    }

    /// Returns sorted `(key_ref, val_ref)` entries of a `PMap` referenced by `word`.
    pub fn inspect_pmap_entries<'a>(
        &'a self,
        word: WordRef<'a>,
    ) -> Result<Vec<(WordRef<'a>, WordRef<'a>)>, RtError> {
        let w = self.check_ref(word)?;
        let hid = self.heap_id();
        Ok(self
            .pmap_entries_inner(w)?
            .into_iter()
            .map(|(k, v)| {
                (
                    WordRef::from_heap_child(hid, k),
                    WordRef::from_heap_child(hid, v),
                )
            })
            .collect())
    }

    /// Returns sorted element references of a `PSet` referenced by `word`.
    pub fn inspect_pset_items<'a>(
        &'a self,
        word: WordRef<'a>,
    ) -> Result<Vec<WordRef<'a>>, RtError> {
        let w = self.check_ref(word)?;
        let hid = self.heap_id();
        Ok(self
            .pset_to_vec_inner(w)?
            .into_iter()
            .map(|item| WordRef::from_heap_child(hid, item))
            .collect())
    }

    /// Extracts `(atom_id, payload_ref)` from an `AtomPayload` referenced by `word`.
    pub fn inspect_atom_payload<'a>(
        &'a self,
        word: WordRef<'a>,
    ) -> Result<(u32, WordRef<'a>), RtError> {
        let w = self.check_ref(word)?;
        let (id, pay) = self.atom_payload_parts_inner(w)?;
        Ok((id, WordRef::from_heap_child(self.heap_id(), pay)))
    }

    /// Extracts `(fn_ptr, arity, capture_refs)` from a live `Closure` referenced by `word`.
    pub fn inspect_closure_parts<'a>(
        &'a self,
        word: WordRef<'a>,
    ) -> Result<(u64, u16, Vec<WordRef<'a>>), RtError> {
        let w = self.check_ref(word)?;
        let (fn_ptr, arity, captures) = self.closure_info_inner(w)?;
        let hid = self.heap_id();
        let caps = captures
            .iter()
            .map(|&item| WordRef::from_heap_child(hid, item))
            .collect();
        Ok((fn_ptr as u64, arity, caps))
    }

    /// Extracts `(sign, limbs)` from a boxed `BigInt` referenced by `word`.
    pub fn inspect_bigint<'a>(&'a self, word: WordRef<'a>) -> Result<(i8, &'a [u64]), RtError> {
        let w = self.check_ref(word)?;
        self.bigint_parts_inner(w)
    }

    /// Reads the [`RangeBody`] descriptor of a `Range` referenced by `word`.
    pub fn inspect_range<'a>(&'a self, word: WordRef<'a>) -> Result<RangeBody, RtError> {
        let w = self.check_ref(word)?;
        self.range_body_inner(w)
    }

    /// Compares two live values under Zed's canonical total key ordering.
    pub fn inspect_cmp_words<'a>(
        &'a self,
        a: WordRef<'a>,
        b: WordRef<'a>,
    ) -> Result<Ordering, RtError> {
        let wa = self.check_ref(a)?;
        let wb = self.check_ref(b)?;
        self.cmp_words_inner(wa, wb)
    }

    /// Returns `true` iff two live values are canonically key-equivalent.
    pub fn inspect_words_eq<'a>(&'a self, a: WordRef<'a>, b: WordRef<'a>) -> Result<bool, RtError> {
        let wa = self.check_ref(a)?;
        let wb = self.check_ref(b)?;
        self.words_eq_inner(wa, wb)
    }
}

impl RtHeap {
    /// Borrows the canonical sorted disjoint interval slice of a live
    /// [`ObjTag::IntervalSet`].
    pub(crate) fn interval_set_slice_inner(&self, word: Word) -> Result<&[RtInterval], RtError> {
        let ptr = Self::ptr_of(word)?;
        let hdr = self.header_inner(word)?;
        if hdr.tag != ObjTag::IntervalSet {
            return Err(RtError::TagMismatch {
                expected: ObjTag::IntervalSet,
                actual: hdr.tag,
            });
        }
        Ok(self.interval_set_slice_raw(ptr, hdr.len as usize))
    }

    /// Safe lifetime-bound inspection of a live [`ObjTag::IntervalSet`].
    pub fn inspect_interval_set<'a>(
        &'a self,
        word: WordRef<'a>,
    ) -> Result<&'a [RtInterval], RtError> {
        let w = self.check_ref(word)?;
        self.interval_set_slice_inner(w)
    }

    /// Tests interval membership through a heap-checked borrow.
    ///
    /// ```compile_fail,E0382
    /// use zed_rt::{OwnedWord, RtHeap};
    /// fn after_release(heap: &mut RtHeap, owner: OwnedWord) {
    ///     heap.release(owner).unwrap();
    ///     let _ = heap.interval_set_contains_ref(owner.as_ref(heap).unwrap(), 5);
    /// }
    /// ```
    pub fn interval_set_contains_ref(&self, word: WordRef<'_>, x: i64) -> Result<bool, RtError> {
        self.interval_set_contains_inner(self.check_ref(word)?, x)
    }

    /// Tests membership by scanning every interval through a heap-checked borrow.
    pub fn interval_set_contains_ct_ref(&self, word: WordRef<'_>, x: i64) -> Result<bool, RtError> {
        self.interval_set_contains_ct_inner(self.check_ref(word)?, x)
    }

    /// Counts the disjoint intervals through a heap-checked borrow.
    pub fn interval_set_count_ref(&self, word: WordRef<'_>) -> Result<u64, RtError> {
        self.interval_set_count_inner(self.check_ref(word)?)
    }

    /// Returns the total cardinality through a heap-checked borrow.
    pub fn interval_set_total_len_ref(&self, word: WordRef<'_>) -> Result<u128, RtError> {
        self.interval_set_total_len_inner(self.check_ref(word)?)
    }
}
