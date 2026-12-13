//! Shared batch oracles and deterministic generators for the `ZedPL/zedc#7` /
//! `ZedPL/zedc#8` DBSP differential tests (test-only support module).

use std::collections::{BTreeMap, BTreeSet};

use zed_rt::{ZBatch, ZEntry};

/// Signed Z-set snapshot keyed by `(key, val)`.
pub type ZMap = BTreeMap<(i64, i64), i64>;

/// Deterministic xorshift64* generator (no external crates).
pub struct Rng(u64);

impl Rng {
    /// Seeds the generator (forced odd so the state is never zero).
    pub const fn new(seed: u64) -> Self {
        Self(seed | 1)
    }

    /// Returns the next pseudo-random 64-bit value.
    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    /// Returns a pseudo-random value in `0..n`.
    pub fn below(&mut self, n: u64) -> i64 {
        i64::try_from(self.next_u64() % n).unwrap_or(0)
    }
}

/// Builds a canonical batch from `(k, v, w)` triples (test inputs never overflow;
/// an overflow would surface as an empty batch and fail the caller's comparison).
pub fn zb(entries: &[(i64, i64, i64)]) -> ZBatch<i64, i64> {
    ZBatch::from_unsorted(entries.iter().map(|&(k, v, w)| ZEntry::new(k, v, w))).unwrap_or_default()
}

/// Signed `(k, v, w)` triples of one test wave.
pub type Triples = Vec<(i64, i64, i64)>;

/// Adds `delta` into `acc` (dropping zero weights).
pub fn integrate(acc: &mut ZMap, delta: &ZBatch<i64, i64>) {
    for e in delta.entries() {
        let slot = acc.entry((e.key, e.val)).or_insert(0);
        *slot += e.weight;
        if *slot == 0 {
            acc.remove(&(e.key, e.val));
        }
    }
}

/// Converts a snapshot map into a canonical batch.
pub fn map_to_batch(m: &ZMap) -> ZBatch<i64, i64> {
    let v: Vec<(i64, i64, i64)> = m.iter().map(|(&(k, v), &w)| (k, v, w)).collect();
    zb(&v)
}

/// Returns `new - old` as a canonical batch.
pub fn map_diff(new: &ZMap, old: &ZMap) -> ZBatch<i64, i64> {
    let mut out = new.clone();
    for (kv, w) in old {
        let slot = out.entry(*kv).or_insert(0);
        *slot -= *w;
        if *slot == 0 {
            out.remove(kv);
        }
    }
    map_to_batch(&out)
}

/// Returns `distinct(m)` (`w > 0 -> 1`).
pub fn distinct(m: &ZMap) -> ZMap {
    m.iter()
        .filter(|(_, w)| **w > 0)
        .map(|(kv, _)| (*kv, 1))
        .collect()
}

/// Batch reference `P[c] = S + π(X[c-1] ⋈ E)`, `X = distinct(P)`, iterated from scratch
/// until `P[c + 1] == P[c]`; `None` if `cap` iterations do not converge.
pub fn reach_batch(seeds: &ZMap, edges: &ZMap, cap: usize) -> Option<ZMap> {
    let mut p = seeds.clone();
    for _ in 0..cap {
        let x = distinct(&p);
        let mut next = seeds.clone();
        for &(u, payload) in x.keys() {
            for (&(src, dst), &we) in edges.range((u, i64::MIN)..=(u, i64::MAX)) {
                debug_assert_eq!(src, u);
                let slot = next.entry((dst, payload)).or_insert(0);
                *slot += we;
                if *slot == 0 {
                    next.remove(&(dst, payload));
                }
            }
        }
        if next == p {
            return Some(distinct(&p));
        }
        p = next;
    }
    None
}

/// Plain BFS set reachability (for `{0, 1}`-weight inputs).
pub fn reach_bfs(seeds: &BTreeSet<(i64, i64)>, edges: &BTreeSet<(i64, i64)>) -> ZMap {
    let mut seen: BTreeSet<(i64, i64)> = seeds.clone();
    let mut stack: Vec<(i64, i64)> = seeds.iter().copied().collect();
    while let Some((u, p)) = stack.pop() {
        for &(_, v) in edges.range((u, i64::MIN)..=(u, i64::MAX)) {
            if seen.insert((v, p)) {
                stack.push((v, p));
            }
        }
    }
    seen.into_iter().map(|kv| (kv, 1)).collect()
}

/// Toggles membership of `kv` in a `{0, 1}` set, returning the signed delta entry.
pub fn toggle(set: &mut BTreeSet<(i64, i64)>, kv: (i64, i64)) -> (i64, i64, i64) {
    if set.remove(&kv) {
        (kv.0, kv.1, -1)
    } else {
        set.insert(kv);
        (kv.0, kv.1, 1)
    }
}
