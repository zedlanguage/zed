//! AVL-balanced immutable UTF-8 rope strings managed by [`RtHeap`].
//!
//! Provides `O(1)` amortized concatenation via an RRB-style root tail leaf,
//! `O(log N)` byte and Unicode scalar indexing and splitting, `O(N)` iterative
//! flat-slice traversal, full structural RC sharing, and zero native recursion.

use crate::heap::{ObjTag, RcHeader, RopeConcatBody, RtError, RtHeap};
use crate::heap_raw::len_to_u32;
use crate::rope_balance::{LEAF_COALESCE_BYTES, MAX_ROPE_DEPTH, MAX_ROPE_LEAF_BYTES};
use crate::rope_ops::{count_utf8_chars, nth_utf8_char};
use crate::word::Word;

#[derive(Clone, Copy, Debug)]
pub(crate) struct RopeMeta {
    pub(crate) height: u8,
    pub(crate) bytes: u64,
    pub(crate) chars: u64,
}

pub(crate) enum RopeNode<'a> {
    Leaf { bytes: &'a [u8], chars: usize },
    Concat(&'a RopeConcatBody),
}

impl RtHeap {
    /// Allocates an immutable UTF-8 string: inline `SmallString` (`0 B` heap) when
    /// `text.len() <= SMALL_INLINE_CAP` (`14`), else a heap `RopeLeaf` or AVL-balanced
    /// tree chunked at `MAX_ROPE_LEAF_BYTES` so `rope_char_at` and `rope_split_byte`
    /// stay `O(log N)` worst-case.
    pub fn alloc_rope_str(&mut self, text: &str) -> Result<Word, RtError> {
        if let Some(small) = Word::small_str(text) {
            return Ok(small);
        }
        if text.len() <= MAX_ROPE_LEAF_BYTES {
            return self.alloc_rope_leaf_str(text);
        }
        let mut level = Vec::with_capacity(text.len().div_ceil(MAX_ROPE_LEAF_BYTES));
        let mut pos = 0usize;
        while pos < text.len() {
            let mut end = (pos + MAX_ROPE_LEAF_BYTES).min(text.len());
            while end > pos && !text.is_char_boundary(end) {
                end -= 1;
            }
            match self.alloc_rope_leaf_str(&text[pos..end]) {
                Ok(leaf) => level.push(leaf),
                Err(err) => {
                    for w in level {
                        self.release_live(w);
                    }
                    return Err(err);
                }
            }
            pos = end;
        }
        self.fold_rope_chunks_balanced(level)
    }

    pub(crate) fn alloc_rope_leaf_str(&mut self, text: &str) -> Result<Word, RtError> {
        let bytes = text.as_bytes();
        let len_u32 = len_to_u32(bytes.len())?;
        let chars_u32 = len_to_u32(count_utf8_chars(bytes))?;
        let ptr = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::RopeLeaf,
            aux: 0,
            flags: 0,
            len: len_u32,
            cap: len_u32,
            reserved: chars_u32,
        })?;
        Self::write_bytes_at(ptr, bytes);
        Ok(Self::word_from_ptr(ptr))
    }

    fn fold_rope_chunks_balanced(&mut self, mut level: Vec<Word>) -> Result<Word, RtError> {
        while level.len() > 1 {
            let mut next = Vec::with_capacity(level.len().div_ceil(2));
            let mut iter = level.into_iter();
            while let Some(left) = iter.next() {
                if let Some(right) = iter.next() {
                    match self.join_owned(left, right) {
                        Ok(joined) => next.push(joined),
                        Err(err) => {
                            for w in next.into_iter().chain(iter) {
                                self.release_live(w);
                            }
                            return Err(err);
                        }
                    }
                } else {
                    next.push(left);
                }
            }
            level = next;
        }
        Ok(level.pop().unwrap_or_else(Word::unit))
    }

    /// Allocates an immutable UTF-8 rope leaf after validating `bytes` as UTF-8.
    pub fn alloc_rope_utf8(&mut self, bytes: &[u8]) -> Result<Word, RtError> {
        let text = std::str::from_utf8(bytes).map_err(|err| RtError::InvalidUtf8 {
            offset: err.valid_up_to(),
        })?;
        self.alloc_rope_str(text)
    }

    /// Inspects a rope node whose root has already been validated by [`Self::rope_meta`].
    pub(crate) fn rope_node(&self, word: Word) -> RopeNode<'_> {
        let (Ok(ptr), Ok(hdr)) = (Self::ptr_of(word), self.header_inner(word)) else {
            return RopeNode::Leaf {
                bytes: &[],
                chars: 0,
            };
        };
        if hdr.tag == ObjTag::RopeConcat {
            RopeNode::Concat(self.concat_body_ref(ptr))
        } else {
            RopeNode::Leaf {
                bytes: self.bytes_slice_raw(ptr, hdr.len as usize),
                chars: hdr.reserved as usize,
            }
        }
    }

    /// Returns the total UTF-8 byte length of a string (`SmallString` or rope) in `O(1)`.
    pub(crate) fn rope_byte_len_inner(&self, word: Word) -> Result<u64, RtError> {
        if word.is_small_str() {
            return Ok(word.small_len() as u64);
        }
        Ok(self.rope_meta(word)?.bytes)
    }

    /// Returns the total Unicode scalar (`char`) count of a string in `O(1)`.
    pub(crate) fn rope_char_len_inner(&self, word: Word) -> Result<u64, RtError> {
        Ok(self.rope_meta(word)?.chars)
    }

    /// Returns the AVL tree height of a string in `O(1)` (`0` for inline or single leaf).
    pub(crate) fn rope_height_inner(&self, word: Word) -> Result<u8, RtError> {
        Ok(self.rope_meta(word)?.height)
    }

    /// Returns the UTF-8 byte at `byte_idx` in `O(1)` (inline) or `O(log N)` (rope).
    pub(crate) fn rope_byte_at_inner(
        &self,
        mut word: Word,
        mut byte_idx: u64,
    ) -> Result<u8, RtError> {
        if word.is_small_str() {
            let len = word.small_len();
            let idx = usize::try_from(byte_idx).unwrap_or(usize::MAX);
            return word
                .small_byte_at(idx)
                .ok_or(RtError::OutOfBounds { index: idx, len });
        }
        let total = self.rope_byte_len_inner(word)?;
        if byte_idx >= total {
            return Err(RtError::OutOfBounds {
                index: usize::try_from(byte_idx).unwrap_or(usize::MAX),
                len: usize::try_from(total).unwrap_or(usize::MAX),
            });
        }
        loop {
            match self.rope_node(word) {
                RopeNode::Leaf { bytes, .. } => {
                    let idx = byte_idx as usize;
                    return Ok(bytes[idx]);
                }
                RopeNode::Concat(body) => {
                    if byte_idx < body.left_bytes {
                        word = body.left;
                    } else {
                        byte_idx -= body.left_bytes;
                        word = body.right;
                    }
                }
            }
        }
    }

    /// Returns the Unicode scalar (`char`) at `char_idx` in `O(1)` (inline) or `O(log N)` (rope).
    pub(crate) fn rope_char_at_inner(
        &self,
        mut word: Word,
        mut char_idx: u64,
    ) -> Result<char, RtError> {
        if word.is_small_str() {
            let (buf, len) = word.unpack_small_bytes();
            let chars = count_utf8_chars(&buf[..len]);
            let target = usize::try_from(char_idx).unwrap_or(usize::MAX);
            return nth_utf8_char(&buf[..len], target).ok_or(RtError::OutOfBounds {
                index: target,
                len: chars,
            });
        }
        let total = self.rope_char_len_inner(word)?;
        if char_idx >= total {
            return Err(RtError::OutOfBounds {
                index: usize::try_from(char_idx).unwrap_or(usize::MAX),
                len: usize::try_from(total).unwrap_or(usize::MAX),
            });
        }
        loop {
            match self.rope_node(word) {
                RopeNode::Leaf { bytes, chars } => {
                    let target = char_idx as usize;
                    return nth_utf8_char(bytes, target).ok_or(RtError::OutOfBounds {
                        index: target,
                        len: chars,
                    });
                }
                RopeNode::Concat(body) => {
                    if char_idx < body.left_chars {
                        word = body.left;
                    } else {
                        char_idx -= body.left_chars;
                        word = body.right;
                    }
                }
            }
        }
    }

    /// Visits every leaf UTF-8 chunk left-to-right iteratively in `O(N)` time
    /// and `O(log N)` stack space.
    pub(crate) fn rope_for_each_chunk_inner(
        &self,
        word: Word,
        mut visit: impl FnMut(&str),
    ) -> Result<(), RtError> {
        self.rope_for_each_chunk_dyn(word, &mut visit)
    }

    fn rope_for_each_chunk_dyn(
        &self,
        word: Word,
        visit: &mut dyn FnMut(&str),
    ) -> Result<(), RtError> {
        if word.is_small_str() {
            let (buf, len) = word.unpack_small_bytes();
            if len > 0
                && let Ok(text) = std::str::from_utf8(&buf[..len])
            {
                visit(text);
            }
            return Ok(());
        }
        let _ = self.rope_meta(word)?;
        let mut stack = vec![word];
        while let Some(cur) = stack.pop() {
            match self.rope_node(cur) {
                RopeNode::Leaf { bytes, .. } => {
                    let text = std::str::from_utf8(bytes).unwrap_or("");
                    if !text.is_empty() {
                        visit(text);
                    }
                }
                RopeNode::Concat(body) => {
                    stack.push(body.right);
                    stack.push(body.left);
                }
            }
        }
        Ok(())
    }

    /// Materializes a string (`SmallString` or rope) into a contiguous Rust [`String`] in `O(N)`.
    ///
    /// Returns [`RtError::OutOfMemory`] without panicking when the logical rope length
    /// exceeds host address-space or allocator capacity.
    pub(crate) fn rope_to_string_inner(&self, word: Word) -> Result<String, RtError> {
        if word.is_small_str() {
            let (buf, len) = word.unpack_small_bytes();
            return Ok(std::str::from_utf8(&buf[..len]).unwrap_or("").to_owned());
        }
        let total = self.rope_byte_len_inner(word)?;
        let cap = usize::try_from(total).map_err(|_| RtError::OutOfMemory { bytes: usize::MAX })?;
        let mut out = String::new();
        out.try_reserve_exact(cap)
            .map_err(|_| RtError::OutOfMemory { bytes: cap })?;
        self.rope_for_each_chunk_inner(word, |chunk| out.push_str(chunk))?;
        Ok(out)
    }

    /// Concatenates two borrowed ropes into a balanced immutable rope in `O(1)`
    /// amortized time for leaf appends of any chunk size and `O(log N)`
    /// worst-case for arbitrary tree joins, retaining shared subtrees.
    pub(crate) fn rope_concat_inner(&mut self, left: Word, right: Word) -> Result<Word, RtError> {
        let ml = self.rope_meta(left)?;
        let mr = self.rope_meta(right)?;
        if ml.bytes == 0 {
            self.retain_live(right);
            return Ok(right);
        }
        if mr.bytes == 0 {
            self.retain_live(left);
            return Ok(left);
        }
        if ml.height == 0
            && mr.height == 0
            && (ml.bytes as usize).saturating_add(mr.bytes as usize) <= LEAF_COALESCE_BYTES
        {
            return self.coalesce_leaves(left, right);
        }
        if mr.height == 0 {
            if let Some(merged) = self.try_append_tail_leaf(left, right, mr.bytes)? {
                return Ok(merged);
            }
            if let Some(carried) = self.try_append_carry_leaf(left, right)? {
                return Ok(carried);
            }
        }
        self.retain_live(left);
        self.retain_live(right);
        self.join_owned(left, right)
    }

    /// Splits a borrowed string (`SmallString` or rope) at `byte_idx` into `(left, right)`
    /// in `O(1)` (inline) or `O(log N)` (rope), validating UTF-8 char boundaries.
    pub(crate) fn rope_split_byte_inner(
        &mut self,
        word: Word,
        byte_idx: u64,
    ) -> Result<(Word, Word), RtError> {
        if word.is_small_str() {
            return split_small_str_byte(word, byte_idx);
        }
        let total = self.rope_byte_len_inner(word)?;
        if byte_idx > total {
            return Err(RtError::OutOfBounds {
                index: usize::try_from(byte_idx).unwrap_or(usize::MAX),
                len: usize::try_from(total).unwrap_or(usize::MAX),
            });
        }
        if byte_idx == 0 {
            let empty = self.alloc_rope_str("")?;
            self.retain_live(word);
            return Ok((empty, word));
        }
        if byte_idx == total {
            let empty = self.alloc_rope_str("")?;
            self.retain_live(word);
            return Ok((word, empty));
        }
        let mut left_siblings = [Word::unit(); MAX_ROPE_DEPTH];
        let mut left_len = 0usize;
        let mut right_siblings = [Word::unit(); MAX_ROPE_DEPTH];
        let mut right_len = 0usize;
        let mut cur = word;
        let mut local = byte_idx;
        let (left_acc, right_acc) = loop {
            match self.rope_node(cur) {
                RopeNode::Leaf { bytes, chars } => {
                    let split_at = local as usize;
                    if split_at > bytes.len()
                        || (split_at < bytes.len() && (bytes[split_at] & 0xC0) == 0x80)
                    {
                        return Err(RtError::InvalidUtf8 {
                            offset: byte_idx as usize,
                        });
                    }
                    let total_leaf = bytes.len();
                    let left_chars = count_utf8_chars(&bytes[..split_at]);
                    let right_chars = chars.saturating_sub(left_chars);
                    break self.split_rope_leaf(
                        cur,
                        total_leaf,
                        split_at,
                        left_chars,
                        right_chars,
                    )?;
                }
                RopeNode::Concat(body) => {
                    if local < body.left_bytes {
                        right_siblings[right_len] = body.right;
                        right_len += 1;
                        cur = body.left;
                    } else if local == body.left_bytes {
                        let (l, r) = (body.left, body.right);
                        self.retain_live(l);
                        self.retain_live(r);
                        break (l, r);
                    } else {
                        left_siblings[left_len] = body.left;
                        left_len += 1;
                        local -= body.left_bytes;
                        cur = body.right;
                    }
                }
            }
        };
        let (l, r) = self.rejoin_split_siblings(
            left_acc,
            right_acc,
            &left_siblings[..left_len],
            &right_siblings[..right_len],
        )?;
        Ok((self.demote_small_rope(l), self.demote_small_rope(r)))
    }

    fn split_rope_leaf(
        &mut self,
        leaf: Word,
        total_leaf: usize,
        split_at: usize,
        left_chars: usize,
        right_chars: usize,
    ) -> Result<(Word, Word), RtError> {
        let src_ptr = Self::ptr_of(leaf)?;
        let lw = self.copy_rope_leaf_range(src_ptr, total_leaf, 0, split_at, left_chars)?;
        let rw = match self.copy_rope_leaf_range(
            src_ptr,
            total_leaf,
            split_at,
            total_leaf - split_at,
            right_chars,
        ) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(lw);
                return Err(err);
            }
        };
        Ok((lw, rw))
    }

    fn rejoin_split_siblings(
        &mut self,
        mut left_acc: Word,
        mut right_acc: Word,
        left_siblings: &[Word],
        right_siblings: &[Word],
    ) -> Result<(Word, Word), RtError> {
        for &sib in left_siblings.iter().rev() {
            self.retain_live(sib);
            match self.join_owned(sib, left_acc) {
                Ok(w) => left_acc = w,
                Err(err) => {
                    self.release_live(right_acc);
                    return Err(err);
                }
            }
        }
        for &sib in right_siblings.iter().rev() {
            self.retain_live(sib);
            match self.join_owned(right_acc, sib) {
                Ok(w) => right_acc = w,
                Err(err) => {
                    self.release_live(left_acc);
                    return Err(err);
                }
            }
        }
        Ok((left_acc, right_acc))
    }

    fn copy_rope_leaf_range(
        &mut self,
        src_ptr: std::ptr::NonNull<RcHeader>,
        src_len: usize,
        offset: usize,
        len: usize,
        chars: usize,
    ) -> Result<Word, RtError> {
        let len_u32 = len_to_u32(len)?;
        let chars_u32 = len_to_u32(chars)?;
        let dst = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::RopeLeaf,
            aux: 0,
            flags: 0,
            len: len_u32,
            cap: len_u32,
            reserved: chars_u32,
        })?;
        let src_bytes = self.bytes_slice_raw(src_ptr, src_len);
        Self::write_bytes_at(dst, &src_bytes[offset..offset + len]);
        Ok(Self::word_from_ptr(dst))
    }
}

fn split_small_str_byte(word: Word, byte_idx: u64) -> Result<(Word, Word), RtError> {
    let (buf, len) = word.unpack_small_bytes();
    let split_at = usize::try_from(byte_idx).unwrap_or(usize::MAX);
    if split_at > len {
        return Err(RtError::OutOfBounds {
            index: split_at,
            len,
        });
    }
    if split_at < len && (buf[split_at] & 0xC0) == 0x80 {
        return Err(RtError::InvalidUtf8 { offset: split_at });
    }
    let l = Word::small_str_from_utf8(&buf[..split_at]).unwrap_or_else(Word::unit);
    let r = Word::small_str_from_utf8(&buf[split_at..len]).unwrap_or_else(Word::unit);
    Ok((l, r))
}
