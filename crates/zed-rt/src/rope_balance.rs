//! Internal AVL balancing, RRB-style tail buffering, and leaf-coalescing helpers
//! for [`crate::rope`].

use crate::heap::{ObjTag, RcHeader, RopeConcatBody, RtError, RtHeap};
use crate::rope::RopeMeta;
use crate::rope_ops::count_utf8_chars;
use crate::word::{SMALL_INLINE_CAP, Word};

/// Maximum byte length of a coalesced/tail `RopeLeaf` chunk.
///
/// # Equal-Output Equivalence Proof (Performance Crossover Invariant)
///
/// A rope denotes the immutable UTF-8 byte sequence `S(r) = flatten(r)`.
/// Both leaf coalescing (merging two valid UTF-8 leaves `a, b` with
/// `len(a) + len(b) <= LEAF_COALESCE_BYTES` into one leaf `M(a, b)`) and
/// deferring leaf insertion into an AVL body via a root tail leaf
/// `Concat(body, tail)` satisfy:
/// 1. `flatten(M(a, b)) == bytes(a) ++ bytes(b) == flatten(Concat(a, b))` and
///    `flatten(Concat(body, tail)) == flatten(body) ++ bytes(tail)` — valid UTF-8
///    is closed under concatenation, and concatenation is associative.
/// 2. `byte_len` and `char_len` are additive over UTF-8 concatenation, so
///    metadata matches identically for every rope shape.
/// 3. `byte_at(i)` and `char_at(c)` depend exclusively on `flatten(r)[i]` and
///    the `c`-th Unicode scalar of `flatten(r)`, hence agree on all `i`, `c`.
/// 4. `split_at_byte(k)` validates UTF-8 boundaries of `flatten(r)` and returns
///    two ropes whose flattened strings equal `flatten(r)[..k]` and
///    `flatten(r)[k..]` for all `k` regardless of internal tree balance.
///
/// Therefore tail buffering and leaf coalescing produce provably identical
/// observable outputs on every input while making sequential appends `O(1)`
/// amortized instead of `O(log N)` per append.
pub(crate) const LEAF_COALESCE_BYTES: usize = 512;

/// Maximum byte length of any newly allocated `RopeLeaf` chunk (`2 * LEAF_COALESCE_BYTES`).
///
/// Larger strings are chunked on UTF-8 boundaries into a balanced AVL rope so
/// `rope_char_at` and `rope_split_byte` remain `O(log N)` worst-case.
pub(crate) const MAX_ROPE_LEAF_BYTES: usize = 1024;

/// Maximum stack-resident spine depth for iterative AVL joins and binary-carry
/// flushes (`height <= 128` holds for ropes well beyond `2^64` bytes).
pub(crate) const MAX_ROPE_DEPTH: usize = 128;

impl RtHeap {
    pub(crate) fn rope_meta(&self, word: Word) -> Result<RopeMeta, RtError> {
        if word.is_small_str() {
            let (buf, len) = word.unpack_small_bytes();
            return Ok(RopeMeta {
                height: 0,
                bytes: len as u64,
                chars: count_utf8_chars(&buf[..len]) as u64,
            });
        }
        let ptr = Self::ptr_of(word)?;
        let hdr = self.header_ref(ptr);
        match hdr.tag {
            ObjTag::RopeLeaf => Ok(RopeMeta {
                height: 0,
                bytes: u64::from(hdr.len),
                chars: u64::from(hdr.reserved),
            }),
            ObjTag::RopeConcat => {
                let body = self.concat_body_ref(ptr);
                Ok(RopeMeta {
                    height: hdr.aux,
                    bytes: body.total_bytes,
                    chars: body.total_chars,
                })
            }
            other => Err(RtError::TagMismatch {
                expected: ObjTag::RopeLeaf,
                actual: other,
            }),
        }
    }

    fn rope_meta_valid(&self, word: Word) -> RopeMeta {
        self.rope_meta(word).unwrap_or(RopeMeta {
            height: 0,
            bytes: 0,
            chars: 0,
        })
    }

    fn release_all(&mut self, words: &[Word]) {
        for &w in words {
            self.release_live(w);
        }
    }

    fn unpack_concat_owned(&mut self, word: Word) -> (Word, Word) {
        let Ok(ptr) = Self::ptr_of(word) else {
            return (Word::unit(), Word::unit());
        };
        let body = self.concat_body_raw(ptr);
        self.retain_live(body.left);
        self.retain_live(body.right);
        self.release_live(word);
        (body.left, body.right)
    }

    fn copy_leaf_or_small(&self, word: Word, dst: &mut [u8]) -> Result<(usize, u32), RtError> {
        if word.is_small_str() {
            let (buf, len) = word.unpack_small_bytes();
            dst[..len].copy_from_slice(&buf[..len]);
            return Ok((len, count_utf8_chars(&buf[..len]) as u32));
        }
        let ptr = Self::ptr_of(word)?;
        let hdr = self.header_ref(ptr);
        let bytes = self.bytes_slice_raw(ptr, hdr.len as usize);
        dst[..bytes.len()].copy_from_slice(bytes);
        Ok((bytes.len(), hdr.reserved))
    }

    pub(crate) fn coalesce_leaves(&mut self, left: Word, right: Word) -> Result<Word, RtError> {
        let mut buf = [0u8; LEAF_COALESCE_BYTES];
        let (len_l, chars_l) = self.copy_leaf_or_small(left, &mut buf)?;
        let (len_r, chars_r) = self.copy_leaf_or_small(right, &mut buf[len_l..])?;
        let total_len = len_l + len_r;
        if total_len <= SMALL_INLINE_CAP {
            return Word::small_str_from_utf8(&buf[..total_len])
                .ok_or(RtError::InvalidUtf8 { offset: 0 });
        }
        let chars_total = chars_l.saturating_add(chars_r);
        let ptr = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::RopeLeaf,
            aux: 0,
            flags: 0,
            len: total_len as u32,
            cap: total_len as u32,
            reserved: chars_total,
        })?;
        Self::write_bytes_at(ptr, &buf[..total_len]);
        Ok(Self::word_from_ptr(ptr))
    }

    /// Allocates a `RopeConcat` consuming owned `left` and `right` (releasing both on `Err`).
    ///
    /// Materializes any inline `SmallString` operand into a heap `RopeLeaf` so every
    /// `RopeConcat` child is strictly a live heap pointer. Rejects `u64` byte/char
    /// overflow and heights `>= MAX_ROPE_DEPTH` cleanly with [`RtError::OutOfMemory`].
    pub(crate) fn alloc_concat_owned(&mut self, left: Word, right: Word) -> Result<Word, RtError> {
        let left = if left.is_small_str() {
            match self.materialize_small_str_leaf(left) {
                Ok(w) => w,
                Err(err) => {
                    self.release_live(right);
                    return Err(err);
                }
            }
        } else {
            left
        };
        let right = if right.is_small_str() {
            match self.materialize_small_str_leaf(right) {
                Ok(w) => w,
                Err(err) => {
                    self.release_live(left);
                    return Err(err);
                }
            }
        } else {
            right
        };
        let ml = self.rope_meta_valid(left);
        let mr = self.rope_meta_valid(right);
        let height = ml.height.max(mr.height).saturating_add(1);
        let checked = ml
            .bytes
            .checked_add(mr.bytes)
            .zip(ml.chars.checked_add(mr.chars))
            .filter(|_| usize::from(height) < MAX_ROPE_DEPTH);
        let Some((total_bytes, total_chars)) = checked else {
            self.release_all(&[left, right]);
            return Err(RtError::OutOfMemory { bytes: usize::MAX });
        };
        let ptr = match self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::RopeConcat,
            aux: height,
            flags: 0,
            len: 0,
            cap: 0,
            reserved: 0,
        }) {
            Ok(p) => p,
            Err(err) => {
                self.release_all(&[left, right]);
                return Err(err);
            }
        };
        Self::write_concat_at(
            ptr,
            RopeConcatBody {
                left,
                right,
                left_bytes: ml.bytes,
                total_bytes,
                left_chars: ml.chars,
                total_chars,
            },
        );
        Ok(Self::word_from_ptr(ptr))
    }

    fn concat_or_release(&mut self, l: Word, r: Word, rest: &[Word]) -> Result<Word, RtError> {
        match self.alloc_concat_owned(l, r) {
            Ok(w) => Ok(w),
            Err(err) => {
                self.release_all(rest);
                Err(err)
            }
        }
    }

    /// Fast `O(1)` root tail-leaf coalescing for `Concat(body, tail) ++ right_leaf`.
    pub(crate) fn try_append_tail_leaf(
        &mut self,
        left: Word,
        right: Word,
        right_bytes: u64,
    ) -> Result<Option<Word>, RtError> {
        let Ok(ptr) = Self::ptr_of(left) else {
            return Ok(None);
        };
        if self.header_ref(ptr).tag != ObjTag::RopeConcat {
            return Ok(None);
        }
        let body = self.concat_body_raw(ptr);
        let tail_meta = self.rope_meta_valid(body.right);
        if tail_meta.height == 0
            && (tail_meta.bytes as usize).saturating_add(right_bytes as usize)
                <= LEAF_COALESCE_BYTES
        {
            let merged_tail = self.coalesce_leaves(body.right, right)?;
            self.retain_live(body.left);
            return self.alloc_concat_owned(body.left, merged_tail).map(Some);
        }
        Ok(None)
    }

    /// Amortized `O(1)` left-leaning binary-carry leaf append for any leaf chunk
    /// size.
    ///
    /// Maintains a strictly decreasing chain of balanced right subtrees along the
    /// left spine (`h(L) > h(R)` for spine links; `h(L) == h(R)` for complete power-of-2
    /// balanced subtrees). Returns `Ok(None)` when `left` is right-heavy (`h(L) < h(R)`),
    /// falling back to [`Self::join_owned`] so AVL double rotations preserve exact balance.
    pub(crate) fn try_append_carry_leaf(
        &mut self,
        left: Word,
        right: Word,
    ) -> Result<Option<Word>, RtError> {
        if left.is_small_str() {
            return Ok(None);
        }
        let ptr = Self::ptr_of(left)?;
        if self.header_ref(ptr).tag == ObjTag::RopeConcat {
            let body = self.concat_body_raw(ptr);
            let hl = self.rope_meta_valid(body.left).height;
            let hr = self.rope_meta_valid(body.right).height;
            if hl < hr {
                return Ok(None);
            }
        }
        let mut carry = if right.is_small_str() {
            self.materialize_small_str_leaf(right)?
        } else {
            self.retain_live(right);
            right
        };
        let mut carry_h = 0u8;
        let mut cur = left;
        let mut cptr = ptr;
        loop {
            let (ctag, caux) = {
                let chdr = self.header_ref(cptr);
                (chdr.tag, chdr.aux)
            };
            let should_attach = if ctag == ObjTag::RopeConcat {
                let body = self.concat_body_raw(cptr);
                let hl = self.rope_meta_valid(body.left).height;
                let hr = self.rope_meta_valid(body.right).height;
                if hl > hr && hr == carry_h {
                    self.retain_live(body.right);
                    carry = self.alloc_concat_owned(body.right, carry)?;
                    carry_h = carry_h.saturating_add(1);
                    cur = body.left;
                    cptr = match Self::ptr_of(cur) {
                        Ok(p) => p,
                        Err(err) => {
                            self.release_live(carry);
                            return Err(err);
                        }
                    };
                    continue;
                }
                (hl > hr && hr > carry_h) || (hl == hr && caux >= carry_h)
            } else {
                carry_h == 0
            };
            self.retain_live(cur);
            return if should_attach {
                self.alloc_concat_owned(cur, carry).map(Some)
            } else {
                self.join_owned(cur, carry).map(Some)
            };
        }
    }

    /// Flushes a left-leaning binary-carry spine into a strictly AVL-balanced owned
    /// rope in telescoping `O(log N)` time with `O(1)` stack. Always consumes `word`.
    pub(crate) fn ensure_balanced_owned(&mut self, word: Word) -> Result<Word, RtError> {
        let mut carries = [Word::unit(); MAX_ROPE_DEPTH];
        let mut sp = 0usize;
        let mut cur = word;
        while let Ok(ptr) = Self::ptr_of(cur) {
            if self.header_ref(ptr).tag != ObjTag::RopeConcat {
                break;
            }
            let body = self.concat_body_raw(ptr);
            let hl = self.rope_meta_valid(body.left).height;
            let hr = self.rope_meta_valid(body.right).height;
            if hl <= hr.saturating_add(1) {
                break;
            }
            let (l, r) = self.unpack_concat_owned(cur);
            carries[sp] = r;
            sp += 1;
            cur = l;
        }
        if sp == 0 {
            return Ok(cur);
        }
        let mut acc = carries[0];
        for i in 1..sp {
            acc = match self.join_balanced_owned(carries[i], acc) {
                Ok(w) => w,
                Err(err) => {
                    self.release_live(cur);
                    self.release_all(&carries[i + 1..sp]);
                    return Err(err);
                }
            };
        }
        self.join_balanced_owned(cur, acc)
    }

    /// Joins two non-empty owned ropes (possibly carrying binary-carry spines) iteratively.
    /// Always consumes both `left` and `right` (including on `Err`).
    pub(crate) fn join_owned(&mut self, left: Word, right: Word) -> Result<Word, RtError> {
        let left_bal = match self.ensure_balanced_owned(left) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(right);
                return Err(err);
            }
        };
        let right_bal = match self.ensure_balanced_owned(right) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(left_bal);
                return Err(err);
            }
        };
        self.join_balanced_owned(left_bal, right_bal)
    }

    /// Re-balances along an accumulated AVL spine, releasing all remaining owned
    /// spine siblings if any node allocation fails.
    fn fold_spine_owned(
        &mut self,
        spine: &[Word],
        init: Result<Word, RtError>,
        spine_on_left: bool,
    ) -> Result<Word, RtError> {
        let mut sp = spine.len();
        let mut acc = match init {
            Ok(w) => w,
            Err(err) => {
                self.release_all(spine);
                return Err(err);
            }
        };
        while sp > 0 {
            sp -= 1;
            let step = if spine_on_left {
                self.balance_node_owned(spine[sp], acc)
            } else {
                self.balance_node_owned(acc, spine[sp])
            };
            match step {
                Ok(w) => acc = w,
                Err(err) => {
                    self.release_all(&spine[..sp]);
                    return Err(err);
                }
            }
        }
        Ok(acc)
    }

    /// Strictly AVL-balanced iterative join of two already-balanced owned ropes
    /// using a fixed stack buffer (zero heap `Vec` allocation).
    /// Always consumes both `left` and `right` (including on `Err`).
    fn join_balanced_owned(&mut self, left: Word, right: Word) -> Result<Word, RtError> {
        let ml = self.rope_meta_valid(left);
        let mr = self.rope_meta_valid(right);
        if ml.height > mr.height + 1 {
            let mut spine = [Word::unit(); MAX_ROPE_DEPTH];
            let mut sp = 0usize;
            let mut cur = left;
            while self.rope_meta_valid(cur).height > mr.height + 1 && sp < MAX_ROPE_DEPTH {
                let (cl, cr) = self.unpack_concat_owned(cur);
                spine[sp] = cl;
                sp += 1;
                cur = cr;
            }
            let init = self.balance_node_owned(cur, right);
            return self.fold_spine_owned(&spine[..sp], init, true);
        }
        if mr.height > ml.height + 1 {
            let mut spine = [Word::unit(); MAX_ROPE_DEPTH];
            let mut sp = 0usize;
            let mut cur = right;
            while self.rope_meta_valid(cur).height > ml.height + 1 && sp < MAX_ROPE_DEPTH {
                let (cl, cr) = self.unpack_concat_owned(cur);
                spine[sp] = cr;
                sp += 1;
                cur = cl;
            }
            let init = self.balance_node_owned(left, cur);
            return self.fold_spine_owned(&spine[..sp], init, false);
        }
        self.balance_node_owned(left, right)
    }

    /// Joins `left` and `right` (heights differing by at most 2) using at most
    /// one AVL single or double rotation, always consuming both owned operands.
    fn balance_node_owned(&mut self, left: Word, right: Word) -> Result<Word, RtError> {
        let hl = self.rope_meta_valid(left).height;
        let hr = self.rope_meta_valid(right).height;
        if hl > hr + 1 {
            let (ll, lr) = self.unpack_concat_owned(left);
            if self.rope_meta_valid(ll).height >= self.rope_meta_valid(lr).height {
                let new_r = self.concat_or_release(lr, right, &[ll])?;
                return self.alloc_concat_owned(ll, new_r);
            }
            let (lrl, lrr) = self.unpack_concat_owned(lr);
            let new_l = self.concat_or_release(ll, lrl, &[lrr, right])?;
            let new_r = self.concat_or_release(lrr, right, &[new_l])?;
            return self.alloc_concat_owned(new_l, new_r);
        }
        if hr > hl + 1 {
            let (rl, rr) = self.unpack_concat_owned(right);
            if self.rope_meta_valid(rr).height >= self.rope_meta_valid(rl).height {
                let new_l = self.concat_or_release(left, rl, &[rr])?;
                return self.alloc_concat_owned(new_l, rr);
            }
            let (rll, rlr) = self.unpack_concat_owned(rl);
            let new_l = self.concat_or_release(left, rll, &[rlr, rr])?;
            let new_r = self.concat_or_release(rlr, rr, &[new_l])?;
            return self.alloc_concat_owned(new_l, new_r);
        }
        self.alloc_concat_owned(left, right)
    }
}
