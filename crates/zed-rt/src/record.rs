//! Sorted-field immutable heap records (`ObjTag::Record`) with `O(log F)` binary
//! search field access, width-preserving `with` updates, and Perceus `O(1)` in-place
//! reuse when uniquely owned (`R2-02` `switch-gen`).
//!
//! All functions in this module are 100% safe Rust layered over [`RtHeap`]'s audited
//! contiguous RC primitives.

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_raw::len_to_u32;
use crate::word::Word;

/// One sorted `(field_id, value)` entry stored contiguously in an [`ObjTag::Record`].
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecordField {
    /// Interned field symbol ID (`SymId.0`), strictly ascending within a record.
    pub key: u32,
    /// Explicit 4-byte alignment padding before the 8-byte-aligned [`Word`].
    pub pad: u32,
    /// Field value [`Word`].
    pub value: Word,
}

impl RecordField {
    /// Constructs one [`RecordField`] entry with zeroed padding.
    #[must_use]
    pub const fn new(key: u32, value: Word) -> Self {
        Self { key, pad: 0, value }
    }
}

const INLINE_RECORD_CAP: usize = 16;

#[expect(
    clippy::large_enum_variant,
    reason = "stack-allocated small buffer avoids heap Vec for <= 16 fields"
)]
enum SmallRecordBuf {
    Inline([RecordField; INLINE_RECORD_CAP], usize),
    Heap(Vec<RecordField>),
}

impl SmallRecordBuf {
    fn as_slice(&self) -> &[RecordField] {
        match self {
            Self::Inline(buf, len) => &buf[..*len],
            Self::Heap(v) => v.as_slice(),
        }
    }
}

fn sift_down_indexed(xs: &mut [(u32, usize, Word)], mut root: usize, end: usize) {
    loop {
        let left = root * 2 + 1;
        if left >= end {
            break;
        }
        let mut max_idx = root;
        if (xs[left].0, xs[left].1) > (xs[max_idx].0, xs[max_idx].1) {
            max_idx = left;
        }
        let right = left + 1;
        if right < end && (xs[right].0, xs[right].1) > (xs[max_idx].0, xs[max_idx].1) {
            max_idx = right;
        }
        if max_idx == root {
            break;
        }
        xs.swap(root, max_idx);
        root = max_idx;
    }
}

fn sort_indexed_fields(xs: &mut [(u32, usize, Word)]) {
    let n = xs.len();
    if n <= 16 {
        for i in 1..n {
            let mut j = i;
            while j > 0 && (xs[j - 1].0, xs[j - 1].1) > (xs[j].0, xs[j].1) {
                xs.swap(j - 1, j);
                j -= 1;
            }
        }
        return;
    }
    for start in (0..n / 2).rev() {
        sift_down_indexed(xs, start, n);
    }
    for end in (1..n).rev() {
        xs.swap(0, end);
        sift_down_indexed(xs, 0, end);
    }
}

fn canonicalize_record_fields(fields: &[(u32, Word)]) -> SmallRecordBuf {
    let strictly_sorted = fields.windows(2).all(|w| w[0].0 < w[1].0);
    if strictly_sorted && fields.len() <= INLINE_RECORD_CAP {
        let mut buf = [RecordField::new(0, Word::unit()); INLINE_RECORD_CAP];
        for (dst, &(k, v)) in buf.iter_mut().zip(fields.iter()) {
            *dst = RecordField::new(k, v);
        }
        return SmallRecordBuf::Inline(buf, fields.len());
    }
    if strictly_sorted {
        return SmallRecordBuf::Heap(
            fields
                .iter()
                .map(|&(k, v)| RecordField::new(k, v))
                .collect(),
        );
    }
    if fields.len() <= INLINE_RECORD_CAP {
        let n = fields.len();
        let mut indexed = [(0u32, 0usize, Word::unit()); INLINE_RECORD_CAP];
        for (i, &(k, v)) in fields.iter().enumerate() {
            indexed[i] = (k, i, v);
        }
        sort_indexed_fields(&mut indexed[..n]);
        let mut buf = [RecordField::new(0, Word::unit()); INLINE_RECORD_CAP];
        let mut out_len = 0usize;
        for &(k, _, v) in &indexed[..n] {
            if out_len > 0 && buf[out_len - 1].key == k {
                buf[out_len - 1].value = v;
            } else {
                buf[out_len] = RecordField::new(k, v);
                out_len += 1;
            }
        }
        return SmallRecordBuf::Inline(buf, out_len);
    }
    let mut indexed: Vec<(u32, usize, Word)> = fields
        .iter()
        .enumerate()
        .map(|(i, &(k, v))| (k, i, v))
        .collect();
    sort_indexed_fields(&mut indexed);
    let mut out: Vec<RecordField> = Vec::with_capacity(indexed.len());
    for (k, _, v) in indexed {
        if let Some(last) = out.last_mut()
            && last.key == k
        {
            last.value = v;
        } else {
            out.push(RecordField::new(k, v));
        }
    }
    SmallRecordBuf::Heap(out)
}

impl RtHeap {
    fn validate_record_fields(&self, fields: &[RecordField]) -> Result<(), RtError> {
        for f in fields {
            if !f.value.is_scalar() {
                self.header_inner(f.value)?;
            }
        }
        Ok(())
    }

    fn retain_record_fields(&mut self, fields: &[RecordField]) {
        for f in fields {
            self.retain_live(f.value);
        }
    }

    /// Allocates an immutable sorted-field [`ObjTag::Record`] from owned `[k0, v0, ...]`
    /// words without redundant `inc_rc`/`dec_rc` pairs when keys are unique (either
    /// strictly ascending or up to `INLINE_RECORD_CAP` unsorted fields sorted on stack).
    ///
    /// Returns `Ok(Some(word))` on direct move-owned allocation, `Ok(None)` when duplicate
    /// keys or >16 unsorted fields require the general canonicalizing path, or `Err`.
    /// # Safety
    /// Every non-scalar value word in `items` must be a live owned word in `self`.
    #[expect(unsafe_code, reason = "unsafe heap API taking raw owned Words")]
    pub unsafe fn alloc_record_sorted_owned(
        &mut self,
        items: &[Word],
    ) -> Result<Option<Word>, RtError> {
        let (chunks, rem) = items.as_chunks::<2>();
        if !rem.is_empty() {
            return Err(RtError::TagMismatch {
                expected: ObjTag::Record,
                actual: ObjTag::Record,
            });
        }
        let n = chunks.len();
        let mut sorted = true;
        let mut prev: Option<u32> = None;
        for &[tag_w, val_w] in chunks {
            let Some(k) = tag_w.as_atom() else {
                return Err(RtError::TagMismatch {
                    expected: ObjTag::Record,
                    actual: ObjTag::Record,
                });
            };
            if let Some(pk) = prev
                && k <= pk
            {
                sorted = false;
            }
            if !val_w.is_scalar() {
                self.header_inner(val_w)?;
            }
            prev = Some(k);
        }
        if sorted {
            let ptr = self.alloc_record_header(n)?;
            let dst = self.record_slice_mut_raw(ptr, n);
            for (slot, &[tag_w, val_w]) in dst.iter_mut().zip(chunks.iter()) {
                *slot = RecordField::new(tag_w.as_atom().unwrap_or(0), val_w);
            }
            return Ok(Some(Self::word_from_ptr(ptr)));
        }
        if n > INLINE_RECORD_CAP {
            return Ok(None);
        }
        let mut buf = [RecordField::new(0, Word::unit()); INLINE_RECORD_CAP];
        for (i, &[tag_w, val_w]) in chunks.iter().enumerate() {
            let key = tag_w.as_atom().unwrap_or(0);
            let mut pos = i;
            while pos > 0 && buf[pos - 1].key > key {
                buf[pos] = buf[pos - 1];
                pos -= 1;
            }
            if pos > 0 && buf[pos - 1].key == key {
                return Ok(None);
            }
            buf[pos] = RecordField::new(key, val_w);
        }
        let ptr = self.alloc_record_header(n)?;
        self.record_slice_mut_raw(ptr, n).copy_from_slice(&buf[..n]);
        Ok(Some(Self::word_from_ptr(ptr)))
    }

    fn alloc_record_header(&mut self, n: usize) -> Result<std::ptr::NonNull<RcHeader>, RtError> {
        let len_u32 = len_to_u32(n)?;
        self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::Record,
            aux: 0,
            flags: 0,
            len: len_u32,
            cap: len_u32,
            reserved: 0,
        })
    }

    /// Allocates an immutable sorted-field [`ObjTag::Record`] retaining all field
    /// values (when duplicate keys appear in `fields`, the last entry wins).
    pub(crate) fn alloc_record_inner(&mut self, fields: &[(u32, Word)]) -> Result<Word, RtError> {
        let canon = canonicalize_record_fields(fields);
        let cs = canon.as_slice();
        self.validate_record_fields(cs)?;
        let len_u32 = len_to_u32(cs.len())?;
        let ptr = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::Record,
            aux: 0,
            flags: 0,
            len: len_u32,
            cap: len_u32,
            reserved: 0,
        })?;
        self.retain_record_fields(cs);
        Self::write_record_fields_at(ptr, cs);
        Ok(Self::word_from_ptr(ptr))
    }

    /// Allocates an immutable [`ObjTag::Record`], reusing `old` in place via Perceus
    /// when `old` is unique (`refcount == 1`) and layout-compatible.
    ///
    /// Consumes one ownership reference to `old` on `Ok` and retains all kept field values.
    pub(crate) fn record_alloc_or_reuse_inner(
        &mut self,
        old: Word,
        fields: &[(u32, Word)],
    ) -> Result<Word, RtError> {
        let canon = canonicalize_record_fields(fields);
        let cs = canon.as_slice();
        self.validate_record_fields(cs)?;
        let len_u32 = len_to_u32(cs.len())?;
        self.retain_record_fields(cs);
        let res = self.try_reuse_or_alloc(
            old,
            RcHeader {
                refcount: std::sync::atomic::AtomicU64::new(1),
                tag: ObjTag::Record,
                aux: 0,
                flags: 0,
                len: len_u32,
                cap: len_u32,
                reserved: 0,
            },
            |ptr| Self::write_record_fields_at(ptr, cs),
        );
        if res.is_err() {
            for f in cs {
                self.release_live(f.value);
            }
        }
        res
    }

    /// Returns the sorted `[RecordField]` slice of a live [`ObjTag::Record`].
    #[inline]
    pub(crate) fn record_fields_inner(&self, word: Word) -> Result<&[RecordField], RtError> {
        let (ptr, hdr) = self.live_ptr_and_header(word)?;
        if hdr.tag != ObjTag::Record {
            return Err(RtError::TagMismatch {
                expected: ObjTag::Record,
                actual: hdr.tag,
            });
        }
        Ok(self.record_slice_raw(ptr, hdr.len as usize))
    }

    /// Looks up `field_id` in a live [`ObjTag::Record`] in `O(log F)` via binary search.
    pub(crate) fn record_get_inner(&self, word: Word, field_id: u32) -> Result<Word, RtError> {
        let fields = self.record_fields_inner(word)?;
        if fields.len() <= 8 {
            for f in fields {
                if f.key == field_id {
                    return Ok(f.value);
                }
            }
            return Err(RtError::OutOfBounds {
                index: field_id as usize,
                len: fields.len(),
            });
        }
        let idx = fields
            .binary_search_by_key(&field_id, |f| f.key)
            .map_err(|_| RtError::OutOfBounds {
                index: field_id as usize,
                len: fields.len(),
            })?;
        Ok(fields[idx].value)
    }

    /// Functional record update (`rec with { field_id = new_val }`) preserving all
    /// other fields (including width-subtyped extra fields).
    ///
    /// Reuses `old` in place in `O(1)` via Perceus when `field_id` already exists
    /// and `old` is uniquely owned (`refcount == 1`). Consumes one ownership reference
    /// to `old` on `Ok` and retains `new_val` on `Ok`.
    pub(crate) fn record_with_or_reuse_inner(
        &mut self,
        old: Word,
        field_id: u32,
        new_val: Word,
    ) -> Result<Word, RtError> {
        let (ptr, len, unique) = {
            let (ptr, hdr) = self.live_ptr_and_header(old)?;
            if hdr.tag != ObjTag::Record {
                return Err(RtError::TagMismatch {
                    expected: ObjTag::Record,
                    actual: hdr.tag,
                });
            }
            (
                ptr,
                hdr.len as usize,
                hdr.refcount.load(std::sync::atomic::Ordering::Relaxed) == 1,
            )
        };
        if !new_val.is_scalar() {
            self.header_inner(new_val)?;
        }
        let search = self
            .record_slice_raw(ptr, len)
            .binary_search_by_key(&field_id, |f| f.key);
        match search {
            Ok(idx) if unique && new_val != old => {
                self.retain_live(new_val);
                let prev = {
                    let slice = self.record_slice_mut_raw(ptr, len);
                    let prev = slice[idx].value;
                    slice[idx].value = new_val;
                    prev
                };
                self.bump_reuse_count();
                self.release_live(prev);
                Ok(old)
            }
            Ok(idx) => self.copy_record_replace(old, ptr, len, idx, field_id, new_val),
            Err(ins_idx) => self.copy_record_insert(old, ptr, len, ins_idx, field_id, new_val),
        }
    }

    fn copy_record_replace(
        &mut self,
        old: Word,
        ptr: std::ptr::NonNull<RcHeader>,
        len: usize,
        idx: usize,
        field_id: u32,
        new_val: Word,
    ) -> Result<Word, RtError> {
        let len_u32 = len_to_u32(len)?;
        let fresh = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::Record,
            aux: 0,
            flags: 0,
            len: len_u32,
            cap: len_u32,
            reserved: 0,
        })?;
        self.retain_live(new_val);
        for i in 0..len {
            let entry = if i == idx {
                RecordField::new(field_id, new_val)
            } else {
                let existing = self.record_slice_raw(ptr, len)[i];
                self.retain_live(existing.value);
                existing
            };
            Self::write_record_field_at(fresh, i, entry);
        }
        self.release_live(old);
        Ok(Self::word_from_ptr(fresh))
    }

    fn copy_record_insert(
        &mut self,
        old: Word,
        ptr: std::ptr::NonNull<RcHeader>,
        len: usize,
        ins_idx: usize,
        field_id: u32,
        new_val: Word,
    ) -> Result<Word, RtError> {
        let new_len_u32 = len_to_u32(len.saturating_add(1))?;
        let fresh = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::Record,
            aux: 0,
            flags: 0,
            len: new_len_u32,
            cap: new_len_u32,
            reserved: 0,
        })?;
        self.retain_live(new_val);
        for i in 0..ins_idx {
            let existing = self.record_slice_raw(ptr, len)[i];
            self.retain_live(existing.value);
            Self::write_record_field_at(fresh, i, existing);
        }
        Self::write_record_field_at(fresh, ins_idx, RecordField::new(field_id, new_val));
        for i in ins_idx..len {
            let existing = self.record_slice_raw(ptr, len)[i];
            self.retain_live(existing.value);
            Self::write_record_field_at(fresh, i + 1, existing);
        }
        self.release_live(old);
        Ok(Self::word_from_ptr(fresh))
    }
}
