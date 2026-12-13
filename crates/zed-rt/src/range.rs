//! Exact integer range values (`ObjTag::Range`) with `O(1)` length, indexing,
//! membership, slicing, and overflow-safe iteration.
//!
//! Supports inclusive (`a..=b`), exclusive (`a..<b`), positive and negative non-zero
//! steps, and open-ended ranges (`a..` with positive or negative step). All boundary
//! arithmetic uses `i128` intermediates so even `i64::MIN..=i64::MAX` never overflows.

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_coll::{RANGE_FLAG_INCLUSIVE, RANGE_FLAG_OPEN, RangeBody};
use crate::word::Word;

/// Exact zero-allocation iterator over a finite or open-ended [`ObjTag::Range`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RangeIter {
    body: RangeBody,
    next_idx: Option<u64>,
    finite_len: Option<u128>,
}

impl RangeIter {
    /// Returns the number of remaining elements for finite ranges, `Some(0)` if
    /// exhausted (including open ranges that overflowed `i64`), or `None` for live open ranges.
    #[must_use]
    pub const fn remaining(&self) -> Option<u128> {
        match (self.finite_len, self.next_idx) {
            (_, None) => Some(0),
            (Some(total), Some(idx)) => Some(total.saturating_sub(idx as u128)),
            (None, Some(_)) => None,
        }
    }
}

impl Iterator for RangeIter {
    type Item = i64;

    fn next(&mut self) -> Option<Self::Item> {
        let idx = self.next_idx?;
        if let Some(total) = self.finite_len
            && u128::from(idx) >= total
        {
            self.next_idx = None;
            return None;
        }
        let Some(out) = range_value_at(self.body, idx) else {
            self.next_idx = None;
            return None;
        };
        self.next_idx = idx
            .checked_add(1)
            .filter(|&n| self.finite_len.is_some() || range_value_at(self.body, n).is_some());
        Some(out)
    }
}

pub(crate) fn exact_finite_len(body: RangeBody) -> Option<u128> {
    if (body.flags & RANGE_FLAG_OPEN) != 0 {
        return None;
    }
    let inclusive = (body.flags & RANGE_FLAG_INCLUSIVE) != 0;
    let start = i128::from(body.start);
    let end = i128::from(body.end);
    let step = i128::from(body.step);
    let count: u128 = if step == 1 {
        if inclusive {
            if start > end {
                0
            } else {
                (end - start) as u128 + 1
            }
        } else if start >= end {
            0
        } else {
            (end - start) as u128
        }
    } else if step > 0 {
        if inclusive {
            if start > end {
                0
            } else {
                ((end - start) / step) as u128 + 1
            }
        } else if start >= end {
            0
        } else {
            ((end - start - 1) / step) as u128 + 1
        }
    } else {
        let abs_step = -step;
        if inclusive {
            if start < end {
                0
            } else {
                ((start - end) / abs_step) as u128 + 1
            }
        } else if start <= end {
            0
        } else {
            ((start - end - 1) / abs_step) as u128 + 1
        }
    };
    Some(count)
}

/// Extensional lexicographic ordering key for `ObjTag::Range`:
/// `None` for empty ranges (`< Some(...)`), otherwise `(start, is_multi, step_if_multi, len_rank)`
/// where finite lengths `(0, len)` sort strictly before open `(1, 0)`.
pub(crate) fn range_extensional_key(body: RangeBody) -> Option<(i64, bool, i64, (u8, u128))> {
    let len = exact_finite_len(body);
    if len == Some(0) {
        return None;
    }
    let is_multi = len != Some(1);
    let step_key = if is_multi { body.step } else { 0 };
    let len_rank = match len {
        Some(n) => (0, n),
        None => (1, 0),
    };
    Some((body.start, is_multi, step_key, len_rank))
}

fn range_oob(idx: u128, len: u128) -> RtError {
    RtError::OutOfBounds {
        index: usize::try_from(idx).unwrap_or(usize::MAX),
        len: usize::try_from(len).unwrap_or(usize::MAX),
    }
}

fn range_value_at(body: RangeBody, idx: u64) -> Option<i64> {
    // Guaranteed overflow-free in i128: for all i64 start/step and u64 idx,
    // result lies in [-2^127, 2^127 - 2^64], strictly within i128::MIN..=i128::MAX.
    let val = i128::from(body.start) + i128::from(idx) * i128::from(body.step);
    i64::try_from(val).ok()
}

fn range_at_or_oob(body: RangeBody, idx: u64, len: u128) -> Result<i64, RtError> {
    range_value_at(body, idx).ok_or_else(|| range_oob(u128::from(idx), len))
}

impl RtHeap {
    /// Allocates a finite range (`start..<end` or `start..=end`) with non-zero `step`.
    pub fn alloc_range(
        &mut self,
        start: i64,
        end: i64,
        step: i64,
        inclusive: bool,
    ) -> Result<Word, RtError> {
        if step == 0 {
            return Err(RtError::InvalidRange {
                reason: "range step must be non-zero",
            });
        }
        let flags = if inclusive { RANGE_FLAG_INCLUSIVE } else { 0 };
        self.alloc_range_raw(RangeBody {
            start,
            end,
            step,
            flags,
        })
    }

    /// Allocates an open-ended range (`start..` with non-zero positive or negative `step`).
    pub fn alloc_range_open(&mut self, start: i64, step: i64) -> Result<Word, RtError> {
        if step == 0 {
            return Err(RtError::InvalidRange {
                reason: "open range step must be non-zero",
            });
        }
        self.alloc_range_raw(RangeBody {
            start,
            end: 0,
            step,
            flags: RANGE_FLAG_OPEN,
        })
    }

    fn alloc_range_raw(&mut self, body: RangeBody) -> Result<Word, RtError> {
        let ptr = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::Range,
            aux: 0,
            flags: 0,
            len: 0,
            cap: 0,
            reserved: 0,
        })?;
        Self::write_range_body_at(ptr, body);
        Ok(Self::word_from_ptr(ptr))
    }

    /// Reads the [`RangeBody`] of a live [`ObjTag::Range`] allocation.
    pub(crate) fn range_body_inner(&self, word: Word) -> Result<RangeBody, RtError> {
        let ptr = Self::ptr_of(word)?;
        let hdr = self.header_inner(word)?;
        if hdr.tag != ObjTag::Range {
            return Err(RtError::TagMismatch {
                expected: ObjTag::Range,
                actual: hdr.tag,
            });
        }
        Ok(*self.range_body_ref(ptr))
    }

    /// Returns `true` iff `word` is an unbounded open-ended range (`a..`).
    pub(crate) fn range_is_open_inner(&self, word: Word) -> Result<bool, RtError> {
        Ok((self.range_body_inner(word)?.flags & RANGE_FLAG_OPEN) != 0)
    }

    /// Returns the exact cardinality of a finite range (`Some(len)`), or `None` if open.
    ///
    /// Uses `u128` so even `i64::MIN..=i64::MAX` (`2^64`) is exact with zero overflow.
    pub(crate) fn range_len_inner(&self, word: Word) -> Result<Option<u128>, RtError> {
        Ok(exact_finite_len(self.range_body_inner(word)?))
    }

    /// Computes element `idx` of a finite or open range in `O(1)` time.
    pub(crate) fn range_get_inner(&self, word: Word, idx: u64) -> Result<i64, RtError> {
        let body = self.range_body_inner(word)?;
        let idx_u128 = u128::from(idx);
        if let Some(len) = exact_finite_len(body)
            && idx_u128 >= len
        {
            return Err(range_oob(idx_u128, len));
        }
        range_at_or_oob(body, idx, usize::MAX as u128)
    }

    /// Tests whether `value` belongs to this range in `O(1)` time (checking bounds and stride).
    pub(crate) fn range_contains_inner(&self, word: Word, value: i64) -> Result<bool, RtError> {
        let body = self.range_body_inner(word)?;
        let start = i128::from(body.start);
        let end = i128::from(body.end);
        let step = i128::from(body.step);
        let v = i128::from(value);
        let is_open = (body.flags & RANGE_FLAG_OPEN) != 0;
        let inclusive = (body.flags & RANGE_FLAG_INCLUSIVE) != 0;
        if step > 0 {
            if v < start {
                return Ok(false);
            }
            if !is_open && (if inclusive { v > end } else { v >= end }) {
                return Ok(false);
            }
            Ok((v - start) % step == 0)
        } else {
            if v > start {
                return Ok(false);
            }
            if !is_open && (if inclusive { v < end } else { v <= end }) {
                return Ok(false);
            }
            Ok((start - v) % (-step) == 0)
        }
    }

    /// Slices a finite or open range by ordinal indices `[sub_start..sub_end]` in `O(1)`.
    ///
    /// - `sub_end = Some(e)` yields a finite range (including prefix slices of open ranges).
    /// - `sub_end = None` yields the suffix from `sub_start` onward (remaining open if input
    ///   is open, or finite through the original end if input is finite).
    pub(crate) fn range_slice_inner(
        &mut self,
        word: Word,
        sub_start: u64,
        sub_end: Option<u64>,
    ) -> Result<Word, RtError> {
        let body = self.range_body_inner(word)?;
        let s = u128::from(sub_start);
        if let Some(total) = exact_finite_len(body) {
            let e = match sub_end {
                Some(end_idx) => u128::from(end_idx),
                None => total,
            };
            if s > e || e > total {
                return Err(range_oob(e.max(s), total));
            }
            if s == e {
                return self.alloc_range(0, 0, 1, false);
            }
            let new_start = range_at_or_oob(body, sub_start, total)?;
            let new_end = range_at_or_oob(body, (e - 1) as u64, total)?;
            return self.alloc_range(new_start, new_end, body.step, true);
        }
        // Open-ended range slicing.
        match sub_end {
            None => {
                let new_start = range_at_or_oob(body, sub_start, usize::MAX as u128)?;
                self.alloc_range_open(new_start, body.step)
            }
            Some(end_idx) => {
                if sub_start > end_idx {
                    return Err(range_oob(s, u128::from(end_idx)));
                }
                if sub_start == end_idx {
                    return self.alloc_range(0, 0, 1, false);
                }
                let new_start = range_at_or_oob(body, sub_start, usize::MAX as u128)?;
                let new_end = range_at_or_oob(body, end_idx - 1, usize::MAX as u128)?;
                self.alloc_range(new_start, new_end, body.step, true)
            }
        }
    }

    /// Creates a zero-allocation exact [`RangeIter`] over a live [`ObjTag::Range`].
    pub(crate) fn range_iter_inner(&self, word: Word) -> Result<RangeIter, RtError> {
        let body = self.range_body_inner(word)?;
        Ok(RangeIter {
            body,
            next_idx: Some(0),
            finite_len: exact_finite_len(body),
        })
    }
}
