//! Abelian group, ring, linear lifting, distinct projection, and bilinear
//! merge-join operations over canonical [`ZBatch`] deltas (`design/03-05 §5.3`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use crate::zset::{ZBatch, ZEntry, ZSetError};

impl<K: Clone + Ord, V: Clone + Ord> ZBatch<K, V> {
    /// Returns the additive inverse `-self` (`weight -> -weight`) with checked `i64`
    /// negation (failing with [`ZSetError::WeightOverflow`] on `i64::MIN`).
    pub fn negate(&self) -> Result<Self, ZSetError> {
        let mut out = Vec::with_capacity(self.entries.len());
        for entry in &self.entries {
            let neg_w = entry
                .weight
                .checked_neg()
                .ok_or(ZSetError::WeightOverflow)?;
            out.push(ZEntry {
                key: entry.key.clone(),
                val: entry.val.clone(),
                weight: neg_w,
            });
        }
        Ok(Self::from_canonical_vec(out))
    }

    /// Adds two Z-set deltas (`self + rhs`) in `O(|self| + |rhs|)` time using
    /// checked `i64` addition and eliminating zero-weight cancellations.
    pub fn add(&self, rhs: &Self) -> Result<Self, ZSetError> {
        merge_batches(&self.entries, &rhs.entries, false)
    }

    /// Subtracts two Z-set deltas (`self - rhs`) in `O(|self| + |rhs|)` time using
    /// checked `i64` subtraction/negation and eliminating zero-weight cancellations.
    pub fn sub(&self, rhs: &Self) -> Result<Self, ZSetError> {
        merge_batches(&self.entries, &rhs.entries, true)
    }

    /// Scales every entry weight by `factor` using checked `i64` multiplication.
    ///
    /// Scaling by `0` returns [`Self::empty`] immediately with zero heap allocation.
    pub fn scale(&self, factor: i64) -> Result<Self, ZSetError> {
        if factor == 0 || self.entries.is_empty() {
            return Ok(Self::empty());
        }
        let mut out = Vec::with_capacity(self.entries.len());
        for entry in &self.entries {
            let scaled = entry
                .weight
                .checked_mul(factor)
                .ok_or(ZSetError::WeightOverflow)?;
            out.push(ZEntry {
                key: entry.key.clone(),
                val: entry.val.clone(),
                weight: scaled,
            });
        }
        Ok(Self::from_canonical_vec(out))
    }

    /// Linearly filters entries (`where`, `L^Δ = L`) in `O(|self|)` time without re-sorting.
    #[must_use]
    pub fn filter(&self, mut pred: impl FnMut(&K, &V) -> bool) -> Self {
        let mut out = Vec::new();
        for entry in &self.entries {
            if pred(&entry.key, &entry.val) {
                out.push(entry.clone());
            }
        }
        Self::from_canonical_vec(out)
    }

    /// Linearly maps every `(key, val)` pair (`L^Δ = L`) and consolidates collisions
    /// with checked `i64` weight addition.
    pub fn map_keys_values<K2: Ord, V2: Ord>(
        &self,
        mut f: impl FnMut(&K, &V) -> (K2, V2),
    ) -> Result<ZBatch<K2, V2>, ZSetError> {
        let mut mapped = Vec::with_capacity(self.entries.len());
        for entry in &self.entries {
            let (k2, v2) = f(&entry.key, &entry.val);
            mapped.push(ZEntry {
                key: k2,
                val: v2,
                weight: entry.weight,
            });
        }
        ZBatch::from_unsorted(mapped)
    }

    /// Linearly maps values while preserving keys, consolidating duplicate `(key, v2)`
    /// entries within each key group with checked `i64` addition.
    pub fn map_values<V2: Ord>(
        &self,
        mut f: impl FnMut(&K, &V) -> V2,
    ) -> Result<ZBatch<K, V2>, ZSetError> {
        self.map_keys_values(|k, v| (k.clone(), f(k, v)))
    }

    /// Retains only entries with strictly positive weights (`w > 0`).
    #[must_use]
    pub fn positive_part(&self) -> Self {
        let mut out = Vec::new();
        for entry in &self.entries {
            if entry.weight > 0 {
                out.push(entry.clone());
            }
        }
        Self::from_canonical_vec(out)
    }

    /// Projects this Z-set onto its exact set semantics (`distinct(x)`: `w > 0 -> +1`,
    /// `w <= 0 -> 0`) in `O(|self|)` time without re-sorting.
    #[must_use]
    pub fn distinct_batch(&self) -> Self {
        let mut out = Vec::new();
        for entry in &self.entries {
            if entry.weight > 0 {
                out.push(ZEntry {
                    key: entry.key.clone(),
                    val: entry.val.clone(),
                    weight: 1,
                });
            }
        }
        Self::from_canonical_vec(out)
    }

    /// Bilinear equijoin `self ⋈ rhs` on key `K`, emitting `(k, (va, vb), wa * wb)`
    /// in `O(|self| + |rhs| + |out|)` time with checked `i64` weight multiplication.
    ///
    /// Because both inputs are strictly sorted by `(key, val)` with non-zero weights,
    /// the Cartesian product per matching key group is already strictly sorted and
    /// consolidated with zero re-sorting required.
    pub fn bilinear_join<V2: Clone + Ord>(
        &self,
        rhs: &ZBatch<K, V2>,
    ) -> Result<ZBatch<K, (V, V2)>, ZSetError> {
        let a = &self.entries;
        let b = &rhs.entries;
        let mut out: Vec<ZEntry<K, (V, V2)>> = Vec::new();
        let (mut i, mut j) = (0usize, 0usize);
        while i < a.len() && j < b.len() {
            match a[i].key.cmp(&b[j].key) {
                Ordering::Less => i += 1,
                Ordering::Greater => j += 1,
                Ordering::Equal => {
                    let i_end = advance_key_group(a, i);
                    let j_end = advance_key_group(b, j);
                    emit_key_group_join(&a[i..i_end], &b[j..j_end], &mut out)?;
                    i = i_end;
                    j = j_end;
                }
            }
        }
        Ok(ZBatch::from_canonical_vec(out))
    }

    /// Semijoin retaining entries of `self` whose key `K` appears in `rhs`, in
    /// `O(|self| + |rhs|)` time.
    #[must_use]
    pub fn semijoin<V2>(&self, rhs: &ZBatch<K, V2>) -> Self {
        let a = &self.entries;
        let b = &rhs.entries;
        let mut out = Vec::new();
        let (mut i, mut j) = (0usize, 0usize);
        while i < a.len() && j < b.len() {
            match a[i].key.cmp(&b[j].key) {
                Ordering::Less => i += 1,
                Ordering::Greater => j += 1,
                Ordering::Equal => {
                    let i_end = advance_key_group(a, i);
                    let j_end = advance_key_group(b, j);
                    out.extend(a[i..i_end].iter().cloned());
                    i = i_end;
                    j = j_end;
                }
            }
        }
        Self::from_canonical_vec(out)
    }
}

fn advance_key_group<K: Eq, V>(slice: &[ZEntry<K, V>], start: usize) -> usize {
    let key = &slice[start].key;
    let mut end = start + 1;
    while end < slice.len() && slice[end].key == *key {
        end += 1;
    }
    end
}

fn emit_key_group_join<K: Clone, V1: Clone, V2: Clone>(
    left: &[ZEntry<K, V1>],
    right: &[ZEntry<K, V2>],
    out: &mut Vec<ZEntry<K, (V1, V2)>>,
) -> Result<(), ZSetError> {
    out.reserve(left.len().saturating_mul(right.len()));
    for ea in left {
        for eb in right {
            let w = ea
                .weight
                .checked_mul(eb.weight)
                .ok_or(ZSetError::WeightOverflow)?;
            out.push(ZEntry {
                key: ea.key.clone(),
                val: (ea.val.clone(), eb.val.clone()),
                weight: w,
            });
        }
    }
    Ok(())
}

fn merge_batches<K: Clone + Ord, V: Clone + Ord>(
    a: &[ZEntry<K, V>],
    b: &[ZEntry<K, V>],
    subtract: bool,
) -> Result<ZBatch<K, V>, ZSetError> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.len() && j < b.len() {
        let ord = a[i]
            .key
            .cmp(&b[j].key)
            .then_with(|| a[i].val.cmp(&b[j].val));
        match ord {
            Ordering::Less => {
                out.push(a[i].clone());
                i += 1;
            }
            Ordering::Greater => {
                push_rhs_entry(&mut out, &b[j], subtract)?;
                j += 1;
            }
            Ordering::Equal => {
                let sum = if subtract {
                    a[i].weight.checked_sub(b[j].weight)
                } else {
                    a[i].weight.checked_add(b[j].weight)
                }
                .ok_or(ZSetError::WeightOverflow)?;
                if sum != 0 {
                    out.push(ZEntry {
                        key: a[i].key.clone(),
                        val: a[i].val.clone(),
                        weight: sum,
                    });
                }
                i += 1;
                j += 1;
            }
        }
    }
    while i < a.len() {
        out.push(a[i].clone());
        i += 1;
    }
    while j < b.len() {
        push_rhs_entry(&mut out, &b[j], subtract)?;
        j += 1;
    }
    Ok(ZBatch::from_canonical_vec(out))
}

#[inline]
fn push_rhs_entry<K: Clone, V: Clone>(
    out: &mut Vec<ZEntry<K, V>>,
    entry: &ZEntry<K, V>,
    subtract: bool,
) -> Result<(), ZSetError> {
    let w = if subtract {
        entry
            .weight
            .checked_neg()
            .ok_or(ZSetError::WeightOverflow)?
    } else {
        entry.weight
    };
    out.push(ZEntry {
        key: entry.key.clone(),
        val: entry.val.clone(),
        weight: w,
    });
    Ok(())
}
