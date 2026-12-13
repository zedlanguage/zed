//! Safe, unforgeable linear ([`OwnedWord`]) and lifetime-bound ([`WordRef`])
//! handles for [`RtHeap`] values.
//!
//! These handles prevent pointer forgery, temporal use-after-free, double-free,
//! and cross-heap aliasing in 100% safe Rust (including crates with
//! `unsafe_code = "forbid"` such as `zed-driver`).

use std::fmt;
use std::marker::PhantomData;

use crate::heap::{RcHeader, RtError, RtHeap};
use crate::word::{Word, tag};

/// Failure returned by [`RtHeap::release`] that preserves the rejected
/// [`OwnedWord`] handle so callers can recover and release it on its true heap
/// without leaking or resorting to `unsafe` cleanup.
///
/// Intentionally does **not** implement `From<ReleaseError> for RtError` so `?`
/// in `Result<_, RtError>` functions cannot silently drop and leak [`Self::owned`].
///
/// ```compile_fail
/// use zed_rt::{OwnedWord, RtError, RtHeap};
///
/// fn must_not_convert_release_error(
///     heap: &mut RtHeap,
///     word: OwnedWord,
/// ) -> Result<(), RtError> {
///     heap.release(word)?;
///     Ok(())
/// }
/// ```
#[derive(Debug)]
pub struct ReleaseError {
    /// Unmodified linear handle returned back to the caller.
    pub owned: OwnedWord,
    /// Underlying runtime provenance or refcount error.
    pub error: RtError,
}

impl ReleaseError {
    /// Splits this error into the recovered [`OwnedWord`] and underlying [`RtError`].
    #[must_use]
    pub fn into_parts(self) -> (OwnedWord, RtError) {
        (self.owned, self.error)
    }
}

impl fmt::Display for ReleaseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.error, f)
    }
}

impl std::error::Error for ReleaseError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.error)
    }
}

/// Move-only, heap-bound handle to an owned runtime value in a specific [`RtHeap`].
///
/// Unlike raw C-ABI [`Word`] (`Copy`), an [`OwnedWord`] cannot be duplicated
/// without calling [`RtHeap::retain_owned`], cannot be forged from arbitrary
/// integers, and carries the owning heap's instance ID so cross-heap misuse
/// fails cleanly with [`RtError::RefCount`] instead of causing undefined behavior.
///
/// Release with [`RtHeap::release`] to decrement its reference count and free
/// any unreachable sub-objects.
#[derive(Debug)]
pub struct OwnedWord {
    pub(crate) word: Word,
    pub(crate) heap_id: u64,
    pub(crate) _not_send_sync: PhantomData<*mut RcHeader>,
}

/// Lifetime-bound read-only handle to a live value inside a specific [`RtHeap`].
///
/// Because `'a` borrows `&'a RtHeap`, Rust's borrow checker forbids mutating or
/// releasing any object in that heap while a [`WordRef<'a>`] derived from it is live.
#[derive(Clone, Copy, Debug)]
pub struct WordRef<'a> {
    pub(crate) word: Word,
    pub(crate) heap_id: u64,
    pub(crate) _heap: PhantomData<&'a RtHeap>,
}

impl OwnedWord {
    /// Constructs an immediate unit `()` handle (valid on any heap).
    #[must_use]
    pub const fn unit() -> Self {
        Self::scalar_unchecked(Word::unit())
    }

    /// Constructs an immediate boolean handle (valid on any heap).
    #[must_use]
    pub const fn bool(value: bool) -> Self {
        Self::scalar_unchecked(Word::bool(value))
    }

    /// Constructs an immediate 64-bit signed integer handle (valid on any heap).
    #[must_use]
    pub const fn int(value: i64) -> Self {
        Self::scalar_unchecked(Word::int(value))
    }

    /// Constructs an immediate canonical-NaN IEEE-754 `f64` handle (valid on any heap).
    #[must_use]
    pub fn f64(value: f64) -> Self {
        Self::scalar_unchecked(Word::f64(value))
    }

    /// Constructs an immediate bare atom handle (valid on any heap).
    #[must_use]
    pub const fn atom(id: u32) -> Self {
        Self::scalar_unchecked(Word::atom(id))
    }

    /// Wraps a scalar [`Word`] into an [`OwnedWord`], rejecting heap pointers and unknown tags.
    pub fn from_scalar(word: Word) -> Result<Self, RtError> {
        if !word.is_valid_scalar() {
            return Err(RtError::RefCount {
                reason: "cannot wrap raw heap pointer or unknown tag as scalar OwnedWord",
            });
        }
        Ok(Self::scalar_unchecked(word))
    }

    /// Wraps a raw C-ABI [`Word`] returned by compiled native code into an [`OwnedWord`].
    ///
    /// # Safety
    /// If `word.tag() == tag::HEAP_PTR`, `word` must point to a live [`RcHeader`] allocated by
    /// `heap` with an owned reference count (`>= 1`) transferred to this handle.
    #[expect(
        unsafe_code,
        reason = "unsafe-contract FFI bridge wrapping a live heap Word into a linear OwnedWord"
    )]
    pub unsafe fn from_raw_word(heap: &RtHeap, word: Word) -> Result<Self, RtError> {
        if word.tag() == tag::HEAP_PTR {
            if heap.heap_id() == 0 {
                return Err(RtError::RefCount {
                    reason: "heap word does not belong to empty RtHeap",
                });
            }
            heap.header_inner(word)?;
            Ok(Self {
                word,
                heap_id: heap.heap_id(),
                _not_send_sync: PhantomData,
            })
        } else {
            Self::from_scalar(word)
        }
    }

    pub(crate) const fn scalar_unchecked(word: Word) -> Self {
        Self {
            word,
            heap_id: 0,
            _not_send_sync: PhantomData,
        }
    }

    pub(crate) const fn heap_word(heap_id: u64, word: Word) -> Self {
        Self {
            word,
            heap_id,
            _not_send_sync: PhantomData,
        }
    }

    /// Borrows this owned value as a lifetime-bound [`WordRef`] checked against `heap`.
    pub fn as_ref<'a>(&'a self, heap: &'a RtHeap) -> Result<WordRef<'a>, RtError> {
        heap.check_owned(self)?;
        Ok(WordRef {
            word: self.word,
            heap_id: self.heap_id,
            _heap: PhantomData,
        })
    }

    /// Returns the underlying raw C-ABI [`Word`] value without transferring ownership.
    #[must_use]
    pub const fn as_raw_word(&self) -> Word {
        self.word
    }

    /// Consumes this handle and returns its raw C-ABI [`Word`] value for FFI handoff.
    #[must_use]
    pub const fn into_raw_word(self) -> Word {
        self.word
    }

    /// Returns the discriminant tag of this value.
    #[must_use]
    pub const fn tag(&self) -> u64 {
        self.word.tag()
    }

    /// Returns the raw payload bits of this value.
    #[must_use]
    pub const fn payload_bits(&self) -> u64 {
        self.word.payload_bits()
    }

    /// Returns `true` if this value is `()`.
    #[must_use]
    pub const fn is_unit(&self) -> bool {
        self.word.is_unit()
    }

    /// Returns `true` if this value is a boolean.
    #[must_use]
    pub const fn is_bool(&self) -> bool {
        self.word.is_bool()
    }

    /// Returns `true` if this value is an inline `i64`.
    #[must_use]
    pub const fn is_int(&self) -> bool {
        self.word.is_int()
    }

    /// Returns `true` if this value is an inline `f64`.
    #[must_use]
    pub const fn is_f64(&self) -> bool {
        self.word.is_f64()
    }

    /// Returns `true` if this value is a bare atom.
    #[must_use]
    pub const fn is_atom(&self) -> bool {
        self.word.is_atom()
    }

    /// Returns `true` if this value is an inline `SmallString` (`0..=14` UTF-8 bytes).
    #[must_use]
    pub const fn is_small_str(&self) -> bool {
        self.word.is_small_str()
    }

    /// Returns `true` if this value is an inline `SmallBytes` (`0..=14` bytes).
    #[must_use]
    pub const fn is_small_bytes(&self) -> bool {
        self.word.is_small_bytes()
    }

    /// Returns `true` if this value references an RC-managed heap object.
    #[must_use]
    pub const fn is_heap_ptr(&self) -> bool {
        self.word.is_heap_ptr()
    }

    /// Returns `true` if this value is an immediate scalar.
    #[must_use]
    pub const fn is_scalar(&self) -> bool {
        self.word.is_scalar()
    }

    /// Extracts an inline `i64` if tagged [`crate::tag::INT`].
    #[must_use]
    pub const fn as_int(&self) -> Option<i64> {
        self.word.as_int()
    }

    /// Extracts a `bool` if tagged [`crate::tag::BOOL`].
    #[must_use]
    pub const fn as_bool(&self) -> Option<bool> {
        self.word.as_bool()
    }

    /// Extracts an `f64` if tagged [`crate::tag::F64`].
    #[must_use]
    pub fn as_f64(&self) -> Option<f64> {
        self.word.as_f64()
    }

    /// Extracts a bare atom ID if tagged [`crate::tag::ATOM`].
    #[must_use]
    pub const fn as_atom(&self) -> Option<u32> {
        self.word.as_atom()
    }
}

impl RtHeap {
    /// Returns `true` iff `owned` is a scalar or belongs to this [`RtHeap`] instance.
    #[must_use]
    pub const fn owns_word(&self, owned: &OwnedWord) -> bool {
        !owned.word.is_heap_ptr() || (self.heap_id() != 0 && owned.heap_id == self.heap_id())
    }

    /// Returns `true` iff `word` is a scalar or belongs to this [`RtHeap`] instance.
    #[must_use]
    pub const fn owns_word_ref(&self, word: WordRef<'_>) -> bool {
        !word.word.is_heap_ptr() || (self.heap_id() != 0 && word.heap_id == self.heap_id())
    }

    pub(crate) fn check_owned(&self, owned: &OwnedWord) -> Result<Word, RtError> {
        if !self.owns_word(owned) {
            return Err(RtError::RefCount {
                reason: "heap word does not belong to this RtHeap",
            });
        }
        Ok(owned.word)
    }

    pub(crate) fn check_ref(&self, word: WordRef<'_>) -> Result<Word, RtError> {
        if !self.owns_word_ref(word) {
            return Err(RtError::RefCount {
                reason: "heap word reference does not belong to this RtHeap",
            });
        }
        Ok(word.word)
    }

    /// Safely allocates a Perceus-unique open-addressed [`crate::ObjTag::FlatMap`]
    /// after validating every pair belongs to `self`.
    pub fn alloc_flat_map_owned(
        &mut self,
        entries: &[(&OwnedWord, &OwnedWord)],
    ) -> Result<OwnedWord, RtError> {
        let mut raw = Vec::with_capacity(entries.len());
        for &(k, v) in entries {
            raw.push((self.check_owned(k)?, self.check_owned(v)?));
        }
        let w = self.alloc_flat_map_inner(&raw)?;
        Ok(self.wrap_allocated(w))
    }

    pub(crate) fn wrap_allocated(&self, word: Word) -> OwnedWord {
        if word.is_heap_ptr() {
            OwnedWord::heap_word(self.heap_id(), word)
        } else {
            OwnedWord::scalar_unchecked(word)
        }
    }

    fn collect_owned_slice(&self, items: &[&OwnedWord]) -> Result<Vec<Word>, RtError> {
        let mut raw = Vec::with_capacity(items.len());
        for &item in items {
            raw.push(self.check_owned(item)?);
        }
        Ok(raw)
    }

    /// Releases `owned`, freeing any sub-objects whose refcount hits zero.
    ///
    /// Top-level ownership, refcount, and root layout validation fail
    /// non-destructively (leaving `refcount` and heap statistics unmodified)
    /// and return `Err(ReleaseError { owned, error })` so the caller retains
    /// ownership and can safely recover or release `owned` on its true heap.
    ///
    /// If a corrupted nested child header is encountered mid-cascade after the
    /// root's refcount was already decremented, the drop worklist is cleared
    /// before returning `Err(ReleaseError { owned, error })` to prevent
    /// double-free/UB; treat the heap as poisoned rather than retrying `release`.
    pub fn release(&mut self, owned: OwnedWord) -> Result<(), ReleaseError> {
        self.check_owned(&owned)
            .and_then(|w| self.dec_rc_inner(w))
            .map_err(|error| ReleaseError { owned, error })
    }

    /// Increments the reference count of `owned` and returns an independent owned handle.
    pub fn retain_owned(&mut self, owned: &OwnedWord) -> Result<OwnedWord, RtError> {
        let w = self.check_owned(owned)?;
        self.inc_rc_inner(w)?;
        Ok(self.wrap_allocated(w))
    }

    /// Safely allocates a UTF-8 rope string returning an owned linear handle.
    pub fn alloc_rope_str_owned(&mut self, text: &str) -> Result<OwnedWord, RtError> {
        let w = self.alloc_rope_str(text)?;
        Ok(self.wrap_allocated(w))
    }

    /// Safely allocates a `BytesSlice` returning an owned linear handle.
    pub fn alloc_bytes_owned(&mut self, data: &[u8]) -> Result<OwnedWord, RtError> {
        let w = self.alloc_bytes(data)?;
        Ok(self.wrap_allocated(w))
    }

    /// Safely allocates a boxed `BigInt` returning an owned linear handle.
    pub fn alloc_bigint_owned(&mut self, sign: i8, limbs: &[u64]) -> Result<OwnedWord, RtError> {
        let w = self.alloc_bigint(sign, limbs)?;
        Ok(self.wrap_allocated(w))
    }

    /// Safely allocates a bounded integer `Range` returning an owned linear handle.
    pub fn alloc_range_owned(
        &mut self,
        start: i64,
        end: i64,
        step: i64,
        inclusive: bool,
    ) -> Result<OwnedWord, RtError> {
        let w = self.alloc_range(start, end, step, inclusive)?;
        Ok(self.wrap_allocated(w))
    }

    /// Safely allocates an open-ended integer `Range` returning an owned linear handle.
    pub fn alloc_range_open_owned(&mut self, start: i64, step: i64) -> Result<OwnedWord, RtError> {
        let w = self.alloc_range_open(start, step)?;
        Ok(self.wrap_allocated(w))
    }

    /// Safely allocates a canonical [`crate::ObjTag::IntervalSet`] returning an owned linear handle.
    pub fn alloc_interval_set_owned(&mut self, raw: &[(i64, i64)]) -> Result<OwnedWord, RtError> {
        let w = self.alloc_interval_set(raw)?;
        Ok(self.wrap_allocated(w))
    }

    /// Safely allocates an immutable `Tuple` after validating every item belongs to `self`.
    pub fn alloc_tuple_owned(&mut self, items: &[&OwnedWord]) -> Result<OwnedWord, RtError> {
        let raw = self.collect_owned_slice(items)?;
        let w = self.alloc_tuple_inner(&raw)?;
        Ok(self.wrap_allocated(w))
    }

    /// Safely allocates an immutable flat `Array` after validating every item belongs to `self`.
    pub fn alloc_array_owned(&mut self, items: &[&OwnedWord]) -> Result<OwnedWord, RtError> {
        let raw = self.collect_owned_slice(items)?;
        let w = self.alloc_array_inner(&raw)?;
        Ok(self.wrap_allocated(w))
    }

    /// Safely allocates a persistent radix-32 `PVec` after validating every item belongs to `self`.
    pub fn alloc_pvec_owned(&mut self, items: &[&OwnedWord]) -> Result<OwnedWord, RtError> {
        let raw = self.collect_owned_slice(items)?;
        let w = self.alloc_pvec_inner(&raw)?;
        Ok(self.wrap_allocated(w))
    }

    /// Safely allocates a persistent ordered `PSet` after validating every item belongs to `self`.
    pub fn alloc_pset_owned(&mut self, items: &[&OwnedWord]) -> Result<OwnedWord, RtError> {
        let raw = self.collect_owned_slice(items)?;
        let w = self.alloc_pset_inner(&raw)?;
        Ok(self.wrap_allocated(w))
    }

    /// Safely allocates a persistent ordered `PMap` after validating every pair belongs to `self`.
    pub fn alloc_pmap_owned(
        &mut self,
        entries: &[(&OwnedWord, &OwnedWord)],
    ) -> Result<OwnedWord, RtError> {
        let mut raw = Vec::with_capacity(entries.len());
        for &(k, v) in entries {
            raw.push((self.check_owned(k)?, self.check_owned(v)?));
        }
        let w = self.alloc_pmap_inner(&raw)?;
        Ok(self.wrap_allocated(w))
    }

    /// Safely allocates a sorted-field `Record` after validating every field value belongs to `self`.
    pub fn alloc_record_owned(
        &mut self,
        fields: &[(u32, &OwnedWord)],
    ) -> Result<OwnedWord, RtError> {
        let mut raw = Vec::with_capacity(fields.len());
        for &(k, v) in fields {
            raw.push((k, self.check_owned(v)?));
        }
        let w = self.alloc_record_inner(&raw)?;
        Ok(self.wrap_allocated(w))
    }

    /// Safely allocates a tagged `AtomPayload` after validating `payload` belongs to `self`.
    pub fn alloc_atom_payload_owned(
        &mut self,
        atom_id: u32,
        payload: &OwnedWord,
    ) -> Result<OwnedWord, RtError> {
        let pw = self.check_owned(payload)?;
        let w = self.alloc_atom_payload_inner(atom_id, pw)?;
        Ok(self.wrap_allocated(w))
    }

    /// Safely allocates a refcounted `Closure` storing opaque `fn_ptr` metadata and captures.
    pub fn alloc_closure_owned(
        &mut self,
        fn_ptr: usize,
        arity: u16,
        captures: &[&OwnedWord],
    ) -> Result<OwnedWord, RtError> {
        let raw = self.collect_owned_slice(captures)?;
        let w = self.alloc_closure_inner(fn_ptr, arity, &raw)?;
        Ok(self.wrap_allocated(w))
    }
}
