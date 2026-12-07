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

fn canonicalize_record_fields(fields: &[(u32, Word)]) -> Vec<RecordField> {
    let strictly_sorted = fields.windows(2).all(|w| w[0].0 < w[1].0);
    if strictly_sorted {
        return fields
            .iter()
            .map(|&(k, v)| RecordField::new(k, v))
            .collect();
    }
    let mut indexed: Vec<(u32, usize, Word)> = fields
        .iter()
        .enumerate()
        .map(|(i, &(k, v))| (k, i, v))
        .collect();
    indexed.sort_unstable_by_key(|&(k, i, _)| (k, i));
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
    out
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

    /// Allocates an immutable sorted-field [`ObjTag::Record`] retaining all field
    /// values (when duplicate keys appear in `fields`, the last entry wins).
    pub(crate) fn alloc_record_inner(&mut self, fields: &[(u32, Word)]) -> Result<Word, RtError> {
        let canon = canonicalize_record_fields(fields);
        self.validate_record_fields(&canon)?;
        let len_u32 = len_to_u32(canon.len())?;
        let ptr = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::Record,
            aux: 0,
            flags: 0,
            len: len_u32,
            cap: len_u32,
            reserved: 0,
        })?;
        self.retain_record_fields(&canon);
        Self::write_record_fields_at(ptr, &canon);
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
        self.validate_record_fields(&canon)?;
        let len_u32 = len_to_u32(canon.len())?;
        self.retain_record_fields(&canon);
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
            |ptr| Self::write_record_fields_at(ptr, &canon),
        );
        if res.is_err() {
            for f in &canon {
                self.release_live(f.value);
            }
        }
        res
    }

    /// Returns the sorted `[RecordField]` slice of a live [`ObjTag::Record`].
    pub(crate) fn record_fields_inner(&self, word: Word) -> Result<&[RecordField], RtError> {
        let ptr = Self::ptr_of(word)?;
        let hdr = self.header_inner(word)?;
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
        let ptr = Self::ptr_of(old)?;
        let (len, unique) = {
            let hdr = self.header_inner(old)?;
            if hdr.tag != ObjTag::Record {
                return Err(RtError::TagMismatch {
                    expected: ObjTag::Record,
                    actual: hdr.tag,
                });
            }
            (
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
