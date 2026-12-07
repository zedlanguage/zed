//! Canonical `O(K log K)` normalization and `O(K_1 + K_2)` merge-pass set
//! algebra helpers for [`ZirInterval`] slices (`design/05-04 §5c`).

#![forbid(unsafe_code)]

use crate::interval_set::ZirInterval;

/// Sorts and coalesces `ivs` into minimal disjoint non-adjacent closed intervals.
pub fn normalize_zir_intervals(ivs: &mut Vec<ZirInterval>) {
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

/// Computes canonical `O(K_1 + K_2)` interval-set union.
#[must_use]
pub fn zir_intervals_union(a: &[ZirInterval], b: &[ZirInterval]) -> Vec<ZirInterval> {
    let mut out: Vec<ZirInterval> = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.len() || j < b.len() {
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

/// Computes canonical `O(K_1 + K_2)` interval-set intersection.
#[must_use]
pub fn zir_intervals_intersect(a: &[ZirInterval], b: &[ZirInterval]) -> Vec<ZirInterval> {
    let mut out: Vec<ZirInterval> = Vec::with_capacity(a.len().min(b.len()));
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.len() && j < b.len() {
        let lo = a[i].lo.max(b[j].lo);
        let hi = a[i].hi.min(b[j].hi);
        if lo <= hi {
            out.push(ZirInterval { lo, hi });
        }
        if a[i].hi < b[j].hi {
            i += 1;
        } else {
            j += 1;
        }
    }
    out
}

/// Computes canonical `O(K_1 + K_2)` interval-set difference `a \ b`.
#[must_use]
pub fn zir_intervals_diff(a: &[ZirInterval], b: &[ZirInterval]) -> Vec<ZirInterval> {
    if a.is_empty() || b.is_empty() {
        return a.to_vec();
    }
    let mut out: Vec<ZirInterval> = Vec::with_capacity(a.len());
    let mut j = 0usize;
    for &iv in a {
        let mut cur_lo = iv.lo;
        let mut done = false;
        while j < b.len() && b[j].hi < cur_lo {
            j += 1;
        }
        let mut k = j;
        while k < b.len() && b[k].lo <= iv.hi {
            if b[k].lo > cur_lo {
                out.push(ZirInterval {
                    lo: cur_lo,
                    hi: b[k].lo - 1,
                });
            }
            if b[k].hi >= iv.hi || b[k].hi == i64::MAX {
                done = true;
                break;
            }
            cur_lo = b[k].hi + 1;
            k += 1;
        }
        if !done && cur_lo <= iv.hi {
            out.push(ZirInterval {
                lo: cur_lo,
                hi: iv.hi,
            });
        }
    }
    out
}
