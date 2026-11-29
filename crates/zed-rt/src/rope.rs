//! AVL-balanced immutable UTF-8 rope strings managed by [`RtHeap`].
//!
//! Provides `O(1)` amortized concatenation via an RRB-style root tail leaf,
//! `O(log N)` byte and Unicode scalar indexing and splitting, `O(N)` iterative
//! flat-slice traversal, full structural RC sharing, and zero native recursion.

use crate::heap::{ObjTag, RcHeader, RopeConcatBody, RtError, RtHeap};
use crate::heap_raw::len_to_u32;
use crate::rope_balance::{LEAF_COALESCE_BYTES, MAX_ROPE_DEPTH};
use crate::word::Word;

#[derive(Clone, Copy, Debug)]
pub(crate) struct RopeMeta {
    pub(crate) height: u8,
    pub(crate) bytes: u64,
    pub(crate) chars: u64,
}

enum RopeNode<'a> {
    Leaf { bytes: &'a [u8], chars: usize },
    Concat(&'a RopeConcatBody),
}

impl RtHeap {
    /// Allocates an immutable UTF-8 rope leaf from a string slice.
    pub fn alloc_rope_str(&mut self, text: &str) -> Result<Word, RtError> {
        let bytes = text.as_bytes();
        let len_u32 = len_to_u32(bytes.len())?;
        let chars_u32 = len_to_u32(text.chars().count())?;
        let ptr = self.alloc_raw(RcHeader {
            refcount: 1,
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

    /// Allocates an immutable UTF-8 rope leaf after validating `bytes` as UTF-8.
    pub fn alloc_rope_utf8(&mut self, bytes: &[u8]) -> Result<Word, RtError> {
        let text = std::str::from_utf8(bytes).map_err(|err| RtError::InvalidUtf8 {
            offset: err.valid_up_to(),
        })?;
        self.alloc_rope_str(text)
    }

    /// Inspects a rope node whose root has already been validated by [`Self::rope_meta`].
    fn rope_node(&self, word: Word) -> RopeNode<'_> {
        let (Ok(ptr), Ok(hdr)) = (Self::ptr_of(word), self.header(word)) else {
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

    /// Returns the total UTF-8 byte length of a rope in `O(1)`.
    pub fn rope_byte_len(&self, word: Word) -> Result<u64, RtError> {
        Ok(self.rope_meta(word)?.bytes)
    }

    /// Returns the total Unicode scalar (`char`) count of a rope in `O(1)`.
    pub fn rope_char_len(&self, word: Word) -> Result<u64, RtError> {
        Ok(self.rope_meta(word)?.chars)
    }

    /// Returns the AVL tree height of a rope in `O(1)` (`0` for a single leaf).
    pub fn rope_height(&self, word: Word) -> Result<u8, RtError> {
        Ok(self.rope_meta(word)?.height)
    }

    /// Returns the UTF-8 byte at `byte_idx` in `O(log N)` time.
    pub fn rope_byte_at(&self, mut word: Word, mut byte_idx: u64) -> Result<u8, RtError> {
        let total = self.rope_byte_len(word)?;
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

    /// Returns the Unicode scalar (`char`) at `char_idx` in `O(log N)` time.
    pub fn rope_char_at(&self, mut word: Word, mut char_idx: u64) -> Result<char, RtError> {
        let total = self.rope_char_len(word)?;
        if char_idx >= total {
            return Err(RtError::OutOfBounds {
                index: usize::try_from(char_idx).unwrap_or(usize::MAX),
                len: usize::try_from(total).unwrap_or(usize::MAX),
            });
        }
        loop {
            match self.rope_node(word) {
                RopeNode::Leaf { bytes, chars } => {
                    let text = std::str::from_utf8(bytes).unwrap_or("");
                    let target = char_idx as usize;
                    return text.chars().nth(target).ok_or(RtError::OutOfBounds {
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
    pub fn rope_for_each_chunk(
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

    /// Materializes a rope into a contiguous Rust [`String`] iteratively in `O(N)`.
    pub fn rope_to_string(&self, word: Word) -> Result<String, RtError> {
        let cap = usize::try_from(self.rope_byte_len(word)?).unwrap_or(0);
        let mut out = String::with_capacity(cap);
        let _ = self.rope_for_each_chunk(word, |chunk| out.push_str(chunk));
        Ok(out)
    }

    /// Concatenates two borrowed ropes into a new AVL-balanced rope in `O(1)`
    /// amortized / `O(|h_l - h_r|)` worst-case time, retaining shared subtrees.
    pub fn rope_concat(&mut self, left: Word, right: Word) -> Result<Word, RtError> {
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
        if mr.height == 0
            && let Some(merged) = self.try_append_tail_leaf(left, right, mr.bytes)?
        {
            return Ok(merged);
        }
        self.retain_live(left);
        self.retain_live(right);
        self.join_owned(left, right)
    }

    /// Splits a borrowed rope at `byte_idx` into `(left, right)` in `O(log N)`
    /// time, validating that `byte_idx` falls on a UTF-8 character boundary.
    pub fn rope_split_byte(&mut self, word: Word, byte_idx: u64) -> Result<(Word, Word), RtError> {
        let total = self.rope_byte_len(word)?;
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
                RopeNode::Leaf { bytes, .. } => {
                    let text = std::str::from_utf8(bytes).unwrap_or("");
                    let split_at = local as usize;
                    if !text.is_char_boundary(split_at) {
                        return Err(RtError::InvalidUtf8 {
                            offset: byte_idx as usize,
                        });
                    }
                    let (a, b) = text.split_at(split_at);
                    let a_owned = a.to_owned();
                    let b_owned = b.to_owned();
                    let lw = self.alloc_rope_str(&a_owned)?;
                    let rw = match self.alloc_rope_str(&b_owned) {
                        Ok(w) => w,
                        Err(err) => {
                            self.release_live(lw);
                            return Err(err);
                        }
                    };
                    break (lw, rw);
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
        self.rejoin_split_siblings(
            left_acc,
            right_acc,
            &left_siblings[..left_len],
            &right_siblings[..right_len],
        )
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

    /// Extracts the sub-rope `word[start..end]` in `O(log N)` time via two splits.
    pub fn rope_slice_bytes(&mut self, word: Word, start: u64, end: u64) -> Result<Word, RtError> {
        let total = self.rope_byte_len(word)?;
        if start > end || end > total {
            return Err(RtError::OutOfBounds {
                index: usize::try_from(end.max(start)).unwrap_or(usize::MAX),
                len: usize::try_from(total).unwrap_or(usize::MAX),
            });
        }
        let (prefix, rest) = self.rope_split_byte(word, start)?;
        self.release_live(prefix);
        let split = self.rope_split_byte(rest, end - start);
        self.release_live(rest);
        let (mid, suffix) = split?;
        self.release_live(suffix);
        Ok(mid)
    }
}
