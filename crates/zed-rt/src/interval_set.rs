//! Perceus-RC-safe runtime canonical integer interval sets (`ObjTag::IntervalSet`),
//! implementing `O(K log K)` dynamic normalization, `O(K_1 + K_2)` merge-pass
//! `.union` / `.intersect` / `.diff`, inline linear lookup (`K <= 4`), and
//! iterative `O(log K)` binary search (`K > 4`) (`design/05-04 §5c.1`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::ptr::NonNull;
use std::sync::atomic::AtomicU64;

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_coll::{RANGE_FLAG_INCLUSIVE, RANGE_FLAG_OPEN};
use crate::heap_raw::len_to_u32;
use crate::owned::OwnedWord;
use crate::word::Word;

/// Maximum disjoint interval count searched via inline linear scan before
/// switching to `O(log K)` binary search.
pub const RT_INTERVAL_LINEAR_LIMIT: usize = 4;

/// Contiguous `#[repr(C)]` closed integer interval `[lo, hi]` stored in an
/// [`ObjTag::IntervalSet`] payload (`16` bytes, 8-byte aligned).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RtInterval {
    /// Inclusive lower bound.
    pub lo: i64,
    /// Inclusive upper bound.
    pub hi: i64,
}

impl RtInterval {
    /// Creates a closed interval `[lo, hi]`, returning `None` when `lo > hi`.
    #[inline]
    #[must_use]
    pub const fn new(lo: i64, hi: i64) -> Option<Self> {
        if lo <= hi {
            Some(Self { lo, hi })
        } else {
            None
        }
    }

    /// Creates a singleton interval `[v, v]`.
    #[inline]
    #[must_use]
    pub const fn singleton(v: i64) -> Self {
        Self { lo: v, hi: v }
    }

    /// Returns `true` when `x` lies inside `[lo, hi]`.
    #[inline]
    #[must_use]
    pub const fn contains(self, x: i64) -> bool {
        x >= self.lo && x <= self.hi
    }

    /// Returns `true` when sorted intervals `self` and `next` overlap or touch
    /// without overflowing `i64::MAX`.
    #[inline]
    #[must_use]
    pub const fn touches_or_overlaps(self, next: Self) -> bool {
        self.hi == i64::MAX || self.hi.saturating_add(1) >= next.lo
    }

    /// Exact integer width `hi - lo + 1` in `u128`.
    #[inline]
    #[must_use]
    pub const fn width_u128(self) -> u128 {
        (self.hi as i128 - self.lo as i128 + 1) as u128
    }
}

fn coalesce_rt_intervals(ivs: &mut Vec<RtInterval>) {
    if ivs.len() <= 1 {
        return;
    }
    ivs.sort_unstable();
    let mut write = 0usize;
    for read in 1..ivs.len() {
        if ivs[write].touches_or_overlaps(ivs[read]) {
            if ivs[read].hi > ivs[write].hi {
                ivs[write].hi = ivs[read].hi;
            }
        } else {
            write += 1;
            ivs[write] = ivs[read];
        }
    }
    ivs.truncate(write + 1);
}

fn merge_union_slices(a: &[RtInterval], b: &[RtInterval]) -> Vec<RtInterval> {
    let mut out: Vec<RtInterval> = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0usize, 0usize);
    loop {
        let next = match (a.get(i), b.get(j)) {
            (Some(&x), Some(&y)) if x.lo <= y.lo => {
                i += 1;
                x
            }
            (Some(_), Some(&y)) => {
                j += 1;
                y
            }
            (Some(&x), None) => {
                i += 1;
                x
            }
            (None, Some(&y)) => {
                j += 1;
                y
            }
            (None, None) => break,
        };
        if let Some(last) = out.last_mut()
            && last.touches_or_overlaps(next)
        {
            if next.hi > last.hi {
                last.hi = next.hi;
            }
        } else {
            out.push(next);
        }
    }
    out
}

fn merge_intersect_slices(a: &[RtInterval], b: &[RtInterval]) -> Vec<RtInterval> {
    let mut out = Vec::with_capacity(a.len().min(b.len()));
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.len() && j < b.len() {
        let lo = a[i].lo.max(b[j].lo);
        let hi = a[i].hi.min(b[j].hi);
        if lo <= hi {
            out.push(RtInterval { lo, hi });
        }
        if a[i].hi < b[j].hi {
            i += 1;
        } else {
            j += 1;
        }
    }
    out
}

fn merge_diff_slices(a: &[RtInterval], b: &[RtInterval]) -> Vec<RtInterval> {
    if a.is_empty() || b.is_empty() {
        return a.to_vec();
    }
    let mut out = Vec::with_capacity(a.len());
    let mut j = 0usize;
    for &iv in a {
        let mut cur_lo = iv.lo;
        let mut exhausted = false;
        while j < b.len() && b[j].hi < cur_lo {
            j += 1;
        }
        let mut k = j;
        while k < b.len() && b[k].lo <= iv.hi {
            if b[k].lo > cur_lo {
                out.push(RtInterval {
                    lo: cur_lo,
                    hi: b[k].lo - 1,
                });
            }
            if b[k].hi >= iv.hi || b[k].hi == i64::MAX {
                exhausted = true;
                break;
            }
            cur_lo = b[k].hi + 1;
            k += 1;
        }
        if !exhausted && cur_lo <= iv.hi {
            out.push(RtInterval {
                lo: cur_lo,
                hi: iv.hi,
            });
        }
    }
    out
}

impl RtHeap {
    /// Allocates a canonical [`ObjTag::IntervalSet`] from already-normalized
    /// sorted, disjoint, non-adjacent intervals (`refcount == 1`).
    pub fn alloc_interval_set_normalized(&mut self, ivs: &[RtInterval]) -> Result<Word, RtError> {
        let len_u32 = len_to_u32(ivs.len())?;
        let ptr = self.alloc_raw(RcHeader {
            refcount: AtomicU64::new(1),
            tag: ObjTag::IntervalSet,
            aux: 0,
            flags: 0,
            len: len_u32,
            cap: len_u32,
            reserved: 0,
        })?;
        Self::write_interval_set_at(ptr, ivs);
        Ok(Self::word_from_ptr(ptr))
    }

    /// Allocates a canonical [`ObjTag::IntervalSet`] from arbitrary `(lo, hi)`
    /// closed intervals, sorting and coalescing in `O(K log K)` time.
    pub fn alloc_interval_set(&mut self, raw: &[(i64, i64)]) -> Result<Word, RtError> {
        let mut ivs: Vec<RtInterval> = raw
            .iter()
            .filter_map(|&(lo, hi)| RtInterval::new(lo, hi))
            .collect();
        coalesce_rt_intervals(&mut ivs);
        self.alloc_interval_set_normalized(&ivs)
    }

    /// Tests whether `x` belongs to a live [`ObjTag::IntervalSet`]: inline
    /// linear scan for `K <= 4` and iterative `O(log K)` binary search for `K > 4`.
    #[inline]
    pub(crate) fn interval_set_contains_inner(&self, word: Word, x: i64) -> Result<bool, RtError> {
        let ivs = self.interval_set_slice_inner(word)?;
        if ivs.len() <= RT_INTERVAL_LINEAR_LIMIT {
            return Ok(ivs.iter().any(|iv| iv.contains(x)));
        }
        let idx = ivs.partition_point(|iv| iv.hi < x);
        Ok(ivs.get(idx).is_some_and(|iv| iv.contains(x)))
    }

    /// Constant-time membership test over a live [`ObjTag::IntervalSet`] with
    /// zero secret-dependent early exits (`@cryptosafe` / `#secret` dynamic path).
    #[inline]
    pub(crate) fn interval_set_contains_ct_inner(
        &self,
        word: Word,
        x: i64,
    ) -> Result<bool, RtError> {
        let ivs = self.interval_set_slice_inner(word)?;
        let mut hit = 0u8;
        for iv in ivs {
            hit |= u8::from(iv.contains(x));
        }
        Ok(hit != 0)
    }

    /// Returns the number of disjoint coalesced intervals `K` in `O(1)`.
    #[inline]
    pub(crate) fn interval_set_count_inner(&self, word: Word) -> Result<u64, RtError> {
        Ok(self.interval_set_slice_inner(word)?.len() as u64)
    }

    /// Returns the exact total integer cardinality across all disjoint intervals.
    pub(crate) fn interval_set_total_len_inner(&self, word: Word) -> Result<u128, RtError> {
        let ivs = self.interval_set_slice_inner(word)?;
        Ok(ivs
            .iter()
            .fold(0u128, |acc, iv| acc.saturating_add(iv.width_u128())))
    }

    /// Converts a finite unit-step range into an owned interval set.
    pub fn interval_set_from_range_owned(
        &mut self,
        range: &OwnedWord,
    ) -> Result<OwnedWord, RtError> {
        let word = self.interval_set_from_range_inner(self.check_owned(range)?)?;
        Ok(OwnedWord::heap_word(self.heap_id(), word))
    }

    /// Collects intervals from integers, ranges, sets, and nested collections.
    pub fn interval_set_from_words_owned(
        &mut self,
        items: &[&OwnedWord],
    ) -> Result<OwnedWord, RtError> {
        let words = items
            .iter()
            .map(|item| self.check_owned(item))
            .collect::<Result<Vec<_>, _>>()?;
        let word = self.interval_set_from_words_inner(&words)?;
        Ok(OwnedWord::heap_word(self.heap_id(), word))
    }

    /// Builds the union of two heap-checked interval operands.
    pub fn interval_set_union_owned(
        &mut self,
        a: &OwnedWord,
        b: &OwnedWord,
    ) -> Result<OwnedWord, RtError> {
        let word = self.interval_set_union_inner(self.check_owned(a)?, self.check_owned(b)?)?;
        Ok(OwnedWord::heap_word(self.heap_id(), word))
    }

    /// Builds the intersection of two heap-checked interval operands.
    pub fn interval_set_intersect_owned(
        &mut self,
        a: &OwnedWord,
        b: &OwnedWord,
    ) -> Result<OwnedWord, RtError> {
        let word = self.interval_set_intersect_inner(self.check_owned(a)?, self.check_owned(b)?)?;
        Ok(OwnedWord::heap_word(self.heap_id(), word))
    }

    /// Builds the difference of two heap-checked interval operands.
    pub fn interval_set_diff_owned(
        &mut self,
        a: &OwnedWord,
        b: &OwnedWord,
    ) -> Result<OwnedWord, RtError> {
        let word = self.interval_set_diff_inner(self.check_owned(a)?, self.check_owned(b)?)?;
        Ok(OwnedWord::heap_word(self.heap_id(), word))
    }

    /// Converts a finite unit-step [`ObjTag::Range`] into a canonical 0- or
    /// 1-interval [`ObjTag::IntervalSet`].
    pub(crate) fn interval_set_from_range_inner(
        &mut self,
        range_word: Word,
    ) -> Result<Word, RtError> {
        let iv = self.extract_unit_range_interval(range_word)?;
        match iv {
            Some(x) => self.alloc_interval_set_normalized(&[x]),
            None => self.alloc_interval_set_normalized(&[]),
        }
    }

    /// Builds a canonical [`ObjTag::IntervalSet`] from a slice of `Int`,
    /// finite unit-step [`ObjTag::Range`], or [`ObjTag::IntervalSet`] words.
    pub(crate) fn interval_set_from_words_inner(
        &mut self,
        items: &[Word],
    ) -> Result<Word, RtError> {
        let mut ivs = Vec::with_capacity(items.len());
        for &w in items {
            self.collect_interval_word(w, &mut ivs)?;
        }
        coalesce_rt_intervals(&mut ivs);
        self.alloc_interval_set_normalized(&ivs)
    }

    /// Computes `a ∪ b` in `O(K_1 + K_2)` merge-pass time (accepting
    /// `ObjTag::IntervalSet`, finite unit-step `ObjTag::Range`, or `Int`).
    pub(crate) fn interval_set_union_inner(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        let sa = self.coerce_interval_vec(a)?;
        let sb = self.coerce_interval_vec(b)?;
        let merged = merge_union_slices(&sa, &sb);
        self.alloc_interval_set_normalized(&merged)
    }

    /// Computes `a ∩ b` in `O(K_1 + K_2)` two-pointer sweep time.
    pub(crate) fn interval_set_intersect_inner(
        &mut self,
        a: Word,
        b: Word,
    ) -> Result<Word, RtError> {
        let sa = self.coerce_interval_vec(a)?;
        let sb = self.coerce_interval_vec(b)?;
        let merged = merge_intersect_slices(&sa, &sb);
        self.alloc_interval_set_normalized(&merged)
    }

    /// Computes `a \ b` in `O(K_1 + K_2)` two-pointer subtraction time.
    pub(crate) fn interval_set_diff_inner(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        let sa = self.coerce_interval_vec(a)?;
        let sb = self.coerce_interval_vec(b)?;
        let merged = merge_diff_slices(&sa, &sb);
        self.alloc_interval_set_normalized(&merged)
    }

    fn coerce_interval_vec(&self, w: Word) -> Result<Vec<RtInterval>, RtError> {
        if let Some(n) = w.as_int() {
            return Ok(vec![RtInterval::singleton(n)]);
        }
        let hdr = self.header_inner(w)?;
        match hdr.tag {
            ObjTag::IntervalSet => Ok(self.interval_set_slice_inner(w)?.to_vec()),
            ObjTag::Range => Ok(self.extract_unit_range_interval(w)?.into_iter().collect()),
            actual => Err(RtError::TagMismatch {
                expected: ObjTag::IntervalSet,
                actual,
            }),
        }
    }

    fn collect_interval_word(&self, root: Word, out: &mut Vec<RtInterval>) -> Result<(), RtError> {
        let mut work = vec![root];
        while let Some(w) = work.pop() {
            if w.is_unit() {
                continue;
            }
            if let Some(n) = w.as_int() {
                out.push(RtInterval::singleton(n));
                continue;
            }
            let hdr = self.header_inner(w)?;
            match hdr.tag {
                ObjTag::IntervalSet => out.extend_from_slice(self.interval_set_slice_inner(w)?),
                ObjTag::Range => {
                    if let Some(iv) = self.extract_unit_range_interval(w)? {
                        out.push(iv);
                    }
                }
                ObjTag::FlatI64 => {
                    out.extend(
                        self.flat_i64_slice_inner(w)?
                            .iter()
                            .copied()
                            .map(RtInterval::singleton),
                    );
                }
                ObjTag::FlatF64 => work.extend(self.flat_to_words_inner(w)?.into_iter().rev()),
                ObjTag::Array => work.extend(self.array_items_inner(w)?.iter().rev().copied()),
                ObjTag::PVecRoot => work.extend(self.pvec_to_vec_inner(w)?.into_iter().rev()),
                ObjTag::PamSeq => work.extend(self.pam_seq_to_vec_inner(w)?.into_iter().rev()),
                actual => {
                    return Err(RtError::TagMismatch {
                        expected: ObjTag::IntervalSet,
                        actual,
                    });
                }
            }
        }
        Ok(())
    }

    /// Lexicographic canonical ordering over two live [`ObjTag::IntervalSet`] allocations.
    pub(crate) fn cmp_interval_sets(&self, a: NonNull<RcHeader>, b: NonNull<RcHeader>) -> Ordering {
        let sa = self.interval_set_slice_raw(a, self.header_ref(a).len as usize);
        let sb = self.interval_set_slice_raw(b, self.header_ref(b).len as usize);
        sa.cmp(sb)
    }

    fn extract_unit_range_interval(&self, w: Word) -> Result<Option<RtInterval>, RtError> {
        let body = self.range_body_inner(w)?;
        if (body.flags & RANGE_FLAG_OPEN) != 0 {
            return Err(RtError::InvalidRange {
                reason: "IntervalSet requires finite integer ranges",
            });
        }
        let inclusive = (body.flags & RANGE_FLAG_INCLUSIVE) != 0;
        if body.step == 1 {
            let hi = if inclusive {
                body.end
            } else if body.end == i64::MIN {
                return Ok(None);
            } else {
                body.end - 1
            };
            Ok(RtInterval::new(body.start, hi))
        } else if body.step == -1 {
            let lo = if inclusive {
                body.end
            } else if body.end == i64::MAX {
                return Ok(None);
            } else {
                body.end + 1
            };
            Ok(RtInterval::new(lo, body.start))
        } else {
            Err(RtError::InvalidRange {
                reason: "IntervalSet requires unit-step integer ranges",
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cancel_group_clone::snapshot_word;
    use crate::cancel_group_clone_mat::materialize_word;

    #[test]
    fn interval_set_cross_heap_snapshot_and_materialize_roundtrip() {
        let mut h1 = RtHeap::default();
        let mut h2 = RtHeap::default();
        let w = h1
            .alloc_interval_set(&[(0, 10), (20, 30)])
            .expect("live interval set");
        let snapped = snapshot_word(&h1, w);
        let cloned = materialize_word(&mut h2, snapped);
        assert_eq!(h2.interval_set_count_inner(cloned).ok(), Some(2));
        assert_eq!(h2.interval_set_total_len_inner(cloned).ok(), Some(22));
        let bytes = h1.alloc_bytes(b"interval").expect("byte slice");
        let buf = h1.bytes_backing_word_inner(bytes).expect("backing buffer");
        let cloned_bytes = materialize_word(&mut h2, snapshot_word(&h1, buf));
        assert_eq!(
            h2.bytes_as_slice_inner(cloned_bytes).ok(),
            Some(b"interval".as_slice())
        );
        let pam = h1.alloc_pam_seq_empty().expect("empty sequence");
        let cloned_pam = materialize_word(&mut h2, snapshot_word(&h1, pam));
        assert_eq!(
            h2.pam_seq_to_vec_inner(cloned_pam)
                .expect("cloned sequence"),
            Vec::<Word>::new()
        );
        for word in [w, bytes, pam] {
            h1.release_live(word);
        }
        for word in [cloned, cloned_bytes, cloned_pam] {
            h2.release_live(word);
        }
        assert_eq!((h1.live_objects(), h2.live_objects()), (0, 0));
    }
}
