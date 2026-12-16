//! `O(|delta|)` incremental witness counters for DBSP `Stream` / `ZSet`
//! collection quantifiers (`.any`, `.all`, `.none`) with zero full rescans
//! (`design/03-03 §3.4.1`).
//!
//! Each counter maintains:
//! - `total_present`: number of distinct keys with strictly positive net weight,
//! - `witness_count`: number of present keys satisfying predicate `P`,
//! - `weights`: sparse map of non-zero net multiplicities per key.
//!
//! Every delta step updates only the keys present in `delta` (`O(|delta|)`),
//! never scanning the accumulated relation. Quantifier queries answer in `O(1)`:
//! - `any`: `witness_count > 0` (empty -> `false`)
//! - `none`: `witness_count == 0` (empty -> `true`)
//! - `all`: `witness_count == total_present` (empty -> `true`)

#![forbid(unsafe_code)]

use std::collections::HashMap;
use std::hash::Hash;

use crate::zset::ZBatch;

/// Quantifier mode evaluated in `O(1)` from a [`DbspWitnessCounter`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DbspQuantKind {
    /// Existential quantifier (`m.any(p)`): `witness_count > 0`, empty -> `false`.
    Any,
    /// Universal quantifier (`m.all(p)`): `witness_count == total_present`, empty -> `true`.
    All,
    /// Negated existential (`m.none(p)`): `witness_count == 0`, empty -> `true`.
    None,
}

/// Incremental `O(|delta|)` witness counter over a `ZSet` / DBSP `Stream`.
pub struct DbspWitnessCounter<K, P> {
    weights: HashMap<K, i64>,
    total_present: usize,
    witness_count: usize,
    pred: P,
}

impl<K, P> DbspWitnessCounter<K, P>
where
    K: Eq + Hash + Clone,
    P: Fn(&K) -> bool,
{
    /// Creates an empty witness counter for predicate `pred`.
    #[must_use]
    pub fn new(pred: P) -> Self {
        Self {
            weights: HashMap::new(),
            total_present: 0,
            witness_count: 0,
            pred,
        }
    }

    /// Creates an empty witness counter with pre-reserved key capacity.
    #[must_use]
    pub fn with_capacity(capacity: usize, pred: P) -> Self {
        Self {
            weights: HashMap::with_capacity(capacity),
            total_present: 0,
            witness_count: 0,
            pred,
        }
    }

    /// Integrates a single signed `(key, delta_weight)` update in `O(1)` amortized time.
    pub fn apply_entry(&mut self, key: K, delta_weight: i64) {
        if delta_weight == 0 {
            return;
        }
        let old_w = self.weights.get(&key).copied().unwrap_or(0);
        let new_w = old_w.saturating_add(delta_weight);
        let was_present = old_w > 0;
        let is_present = new_w > 0;
        if was_present != is_present {
            let matched = (self.pred)(&key);
            if is_present {
                self.total_present += 1;
                if matched {
                    self.witness_count += 1;
                }
            } else {
                self.total_present = self.total_present.saturating_sub(1);
                if matched {
                    self.witness_count = self.witness_count.saturating_sub(1);
                }
            }
        }
        if new_w == 0 {
            self.weights.remove(&key);
        } else {
            self.weights.insert(key, new_w);
        }
    }

    /// Integrates a batch of signed `(key, delta_weight)` entries in `O(|delta|)` time.
    pub fn apply_delta(&mut self, delta: &[(K, i64)]) {
        for (k, w) in delta {
            self.apply_entry(k.clone(), *w);
        }
    }

    /// Queries the quantifier value in `O(1)` without scanning the relation.
    #[must_use]
    pub const fn query(&self, kind: DbspQuantKind) -> bool {
        match kind {
            DbspQuantKind::Any => self.witness_count > 0,
            DbspQuantKind::All => self.witness_count == self.total_present,
            DbspQuantKind::None => self.witness_count == 0,
        }
    }

    /// Applies `delta` in `O(|delta|)` and returns the updated quantifier value.
    pub fn step_delta(&mut self, delta: &[(K, i64)], kind: DbspQuantKind) -> bool {
        self.apply_delta(delta);
        self.query(kind)
    }

    /// Returns the number of distinct keys currently present (`weight > 0`).
    #[must_use]
    pub const fn present_count(&self) -> usize {
        self.total_present
    }

    /// Returns the number of present keys satisfying `pred`.
    #[must_use]
    pub const fn witness_count(&self) -> usize {
        self.witness_count
    }
}

impl<P> DbspWitnessCounter<i64, P>
where
    P: Fn(&i64) -> bool,
{
    /// Integrates a DBSP [`ZBatch<i64, i64>`] in `O(|delta|)` time and returns the
    /// updated quantifier value.
    pub fn step_zbatch(&mut self, batch: &ZBatch<i64, i64>, kind: DbspQuantKind) -> bool {
        for entry in batch.entries() {
            self.apply_entry(entry.key, entry.weight);
        }
        self.query(kind)
    }
}
