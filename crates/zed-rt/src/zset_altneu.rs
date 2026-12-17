//! Dual-version `AltNeu<K, V>` state and linear `k`-term incremental equijoins
//! (`design/03-05 §5.3`).
//!
//! For a `k`-way equijoin `R_0 ⋈ ... ⋈ R_{k-1}`, `AltNeu` maintains both the
//! previous-wave snapshot `old` (`R_i^{old}`) and current-wave state `new`
//! (`R_i^{new} = R_i^{old} + ΔR_i`) with `O(1)` persistent root sharing on
//! [`AltNeu::commit`] and [`AltNeu::rollback`].
//!
//! The incremental join delta telescopes into exactly `k` linear terms instead
//! of `2^k - 1`:
//! `Δ(R_0 ⋈ ... ⋈ R_{k-1}) = Σ_i (R_0^{new} ⋈ ... ⋈ R_{i-1}^{new} ⋈ ΔR_i`
//! `⋈ R_{i+1}^{old} ⋈ ... ⋈ R_{k-1}^{old})`.

#![forbid(unsafe_code)]

use crate::zset::{ZBatch, ZEntry, ZSetError};
use crate::zset_trace::{ZArrangement, advance_key_group};

/// Dual-version persistent arrangement tracking `old` (previous wave) and `new`
/// (current wave) states for linear `k`-way incremental joins (`design/03-05 §5.3`).
pub struct AltNeu<K, V> {
    old: ZArrangement<K, V>,
    new: ZArrangement<K, V>,
}

impl<K, V> Default for AltNeu<K, V> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V> AltNeu<K, V> {
    /// Creates an empty `AltNeu` pair with zero heap allocations.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            old: ZArrangement::new(),
            new: ZArrangement::new(),
        }
    }

    /// Wraps an existing arrangement as both `old` and `new` via `O(1)` root sharing.
    pub fn from_arrangement(arr: ZArrangement<K, V>) -> Result<Self, ZSetError> {
        let shared = arr.share()?;
        Ok(Self {
            old: arr,
            new: shared,
        })
    }

    /// Borrows the previous-wave arrangement `R^{old}`.
    #[inline]
    #[must_use]
    pub const fn old(&self) -> &ZArrangement<K, V> {
        &self.old
    }

    /// Borrows the current-wave arrangement `R^{new}`.
    #[inline]
    #[must_use]
    pub const fn new_state(&self) -> &ZArrangement<K, V> {
        &self.new
    }

    /// Advances `old` to match `new` in `O(1)` time via persistent root sharing.
    pub fn commit(&mut self) -> Result<(), ZSetError> {
        self.old = self.new.share()?;
        Ok(())
    }

    /// Reverts any staged delta by resetting `new` to `old` in `O(1)` time.
    pub fn rollback(&mut self) -> Result<(), ZSetError> {
        self.new = self.old.share()?;
        Ok(())
    }
}

impl<K: Clone + Ord, V: Clone + Ord> AltNeu<K, V> {
    /// Integrates `delta` into `new` while keeping `old` persistently unmodified
    /// for the current wave's `AltNeu` telescoping join terms.
    pub fn stage_delta(&mut self, delta: &ZBatch<K, V>) -> Result<(), ZSetError> {
        self.new.integrate(delta)
    }
}

/// Linear 2-term incremental 2-way equijoin delta:
/// `Δ(A ⋈ B) = (ΔA ⋈ B^{old}) + (A^{new} ⋈ ΔB)`.
///
/// Assumes callers have already staged `da` into `a` and `db` into `b` for the
/// current wave (so `a.new_state() = a.old() + da` and `b.new_state() = b.old() + db`).
pub fn altneu_join2_delta<K, V1, V2>(
    a: &AltNeu<K, V1>,
    da: &ZBatch<K, V1>,
    b: &AltNeu<K, V2>,
    db: &ZBatch<K, V2>,
) -> Result<ZBatch<K, (V1, V2)>, ZSetError>
where
    K: Clone + Ord,
    V1: Clone + Ord,
    V2: Clone + Ord,
{
    let t0 = if da.is_empty() {
        ZBatch::empty()
    } else {
        b.old().stream_join(da)?
    };
    let t1 = if db.is_empty() {
        ZBatch::empty()
    } else {
        a.new_state().stream_join_right(db)?
    };
    t0.add(&t1)
}

/// Linear 3-term incremental 3-way equijoin delta:
/// `Δ(A ⋈ B ⋈ C) = (ΔA ⋈ B^{old} ⋈ C^{old}) + (A^{new} ⋈ ΔB ⋈ C^{old}) + (A^{new} ⋈ B^{new} ⋈ ΔC)`.
///
/// Assumes callers have already staged `da`, `db`, `dc` into `a`, `b`, `c`.
pub fn altneu_join3_delta<K, V1, V2, V3>(
    a: &AltNeu<K, V1>,
    da: &ZBatch<K, V1>,
    b: &AltNeu<K, V2>,
    db: &ZBatch<K, V2>,
    c: &AltNeu<K, V3>,
    dc: &ZBatch<K, V3>,
) -> Result<ZBatch<K, (V1, V2, V3)>, ZSetError>
where
    K: Clone + Ord,
    V1: Clone + Ord,
    V2: Clone + Ord,
    V3: Clone + Ord,
{
    let t0 = if da.is_empty() {
        ZBatch::empty()
    } else {
        let ab = b.old().stream_join(da)?;
        let abc = c.old().stream_join(&ab)?;
        flatten_left_triple(abc)
    };
    let t1 = if db.is_empty() {
        ZBatch::empty()
    } else {
        let ab = a.new_state().stream_join_right(db)?;
        let abc = c.old().stream_join(&ab)?;
        flatten_left_triple(abc)
    };
    let t2 = if dc.is_empty() {
        ZBatch::empty()
    } else {
        let bc = b.new_state().stream_join_right(dc)?;
        let abc = a.new_state().stream_join_right(&bc)?;
        flatten_right_triple(abc)
    };
    let partial = t0.add(&t1)?;
    partial.add(&t2)
}

/// Borrowed `(relation, delta)` pair passed to [`altneu_join_k_delta`].
pub type AltNeuInput<'a, K, V> = (&'a AltNeu<K, V>, &'a ZBatch<K, V>);

/// General linear `k`-term incremental `k`-way equijoin delta over homogeneous
/// relations `R_0, ..., R_{k-1}`:
/// `Σ_{i=0}^{k-1} (R_0^{new} ⋈ ... ⋈ R_{i-1}^{new} ⋈ ΔR_i ⋈ R_{i+1}^{old} ⋈ ... ⋈ R_{k-1}^{old})`.
///
/// Skips any empty `ΔR_i` term in `O(1)` and performs zero re-sorting per term.
pub fn altneu_join_k_delta<K, V>(
    inputs: &[AltNeuInput<'_, K, V>],
) -> Result<ZBatch<K, Vec<V>>, ZSetError>
where
    K: Clone + Ord,
    V: Clone + Ord,
{
    if inputs.is_empty() {
        return Ok(ZBatch::empty());
    }
    if inputs.len() == 1 {
        let out = inputs[0]
            .1
            .entries()
            .iter()
            .map(|e| ZEntry {
                key: e.key.clone(),
                val: vec![e.val.clone()],
                weight: e.weight,
            })
            .collect();
        return Ok(ZBatch::from_canonical_vec(out));
    }

    let mut total: ZBatch<K, Vec<V>> = ZBatch::empty();
    let mut slots: Vec<Vec<(V, i64)>> = vec![Vec::new(); inputs.len()];
    for (term_idx, &(_, delta_i)) in inputs.iter().enumerate() {
        if delta_i.is_empty() {
            continue;
        }
        let term = eval_k_way_term(inputs, term_idx, delta_i, &mut slots)?;
        total = total.add(&term)?;
    }
    Ok(total)
}

fn eval_k_way_term<K: Clone + Ord, V: Clone + Ord>(
    inputs: &[AltNeuInput<'_, K, V>],
    term_idx: usize,
    delta_i: &ZBatch<K, V>,
    slots: &mut [Vec<(V, i64)>],
) -> Result<ZBatch<K, Vec<V>>, ZSetError> {
    let entries = delta_i.entries();
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < entries.len() {
        let end = advance_key_group(entries, i);
        let key = &entries[i].key;
        if all_other_relations_have_key(inputs, term_idx, key) {
            fill_relation_slots(inputs, term_idx, key, &entries[i..end], slots)?;
            emit_k_way_product(key, slots, &mut out)?;
        }
        i = end;
    }
    Ok(ZBatch::from_canonical_vec(out))
}

fn all_other_relations_have_key<K: Clone + Ord, V: Clone + Ord>(
    inputs: &[AltNeuInput<'_, K, V>],
    term_idx: usize,
    key: &K,
) -> bool {
    for (j, &(rel, _)) in inputs.iter().enumerate() {
        if j == term_idx {
            continue;
        }
        let arr = if j < term_idx {
            rel.new_state()
        } else {
            rel.old()
        };
        if !arr.has_key(key) {
            return false;
        }
    }
    true
}

fn fill_relation_slots<K: Clone + Ord, V: Clone + Ord>(
    inputs: &[AltNeuInput<'_, K, V>],
    term_idx: usize,
    key: &K,
    delta_group: &[ZEntry<K, V>],
    slots: &mut [Vec<(V, i64)>],
) -> Result<(), ZSetError> {
    for (j, &(rel, _)) in inputs.iter().enumerate() {
        if j == term_idx {
            slots[j].clear();
            for e in delta_group {
                slots[j].push((e.val.clone(), e.weight));
            }
        } else {
            let arr = if j < term_idx {
                rel.new_state()
            } else {
                rel.old()
            };
            arr.collect_key_matches(key, &mut slots[j])?;
        }
    }
    Ok(())
}

/// Iteratively emits the Cartesian product across `slots[0..k]` in strict
/// lexicographic ascending order with checked `i64` weight multiplication.
fn emit_k_way_product<K: Clone, V: Clone>(
    key: &K,
    slots: &[Vec<(V, i64)>],
    out: &mut Vec<ZEntry<K, Vec<V>>>,
) -> Result<(), ZSetError> {
    let k = slots.len();
    let mut indices = vec![0usize; k];
    loop {
        let mut tuple = Vec::with_capacity(k);
        let mut weight = 1i64;
        for (slot, &idx) in slots.iter().zip(indices.iter()) {
            let (v, w) = &slot[idx];
            weight = weight.checked_mul(*w).ok_or(ZSetError::WeightOverflow)?;
            tuple.push(v.clone());
        }
        out.push(ZEntry {
            key: key.clone(),
            val: tuple,
            weight,
        });
        let mut pos = k;
        while pos > 0 {
            pos -= 1;
            indices[pos] += 1;
            if indices[pos] < slots[pos].len() {
                break;
            }
            if pos == 0 {
                return Ok(());
            }
            indices[pos] = 0;
        }
    }
}

fn flatten_left_triple<K, V1, V2, V3>(batch: ZBatch<K, ((V1, V2), V3)>) -> ZBatch<K, (V1, V2, V3)> {
    let entries = batch
        .into_entries()
        .into_iter()
        .map(|e| ZEntry {
            key: e.key,
            val: (e.val.0.0, e.val.0.1, e.val.1),
            weight: e.weight,
        })
        .collect();
    ZBatch::from_canonical_vec(entries)
}

fn flatten_right_triple<K, V1, V2, V3>(
    batch: ZBatch<K, (V1, (V2, V3))>,
) -> ZBatch<K, (V1, V2, V3)> {
    let entries = batch
        .into_entries()
        .into_iter()
        .map(|e| ZEntry {
            key: e.key,
            val: (e.val.0, e.val.1.0, e.val.1.1),
            weight: e.weight,
        })
        .collect();
    ZBatch::from_canonical_vec(entries)
}
