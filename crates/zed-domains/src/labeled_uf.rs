//! PLDI 2025 weighted/labeled path-compressing union-find for exact integer
//! difference equalities (`x = y + c`) and `O(alpha(n))` BCE propagation.
//!
//! Each node `v` stores `(parent[v], offset[v])` maintaining
//! `val(v) == val(parent[v]) + offset[v]` with checked `i128` arithmetic
//! (overflow fails closed with [`UnionOutcome::Overflow`] without corrupting
//! state). Each class root also carries an optional closed interval `[lo, hi]`
//! so scalar bounds and BCE proofs (`0 <= idx < len`) propagate in `O(alpha(n))`.

use zed_hash::FastHashMap;

use crate::constraint::VarId;

/// Concrete witness for a contradiction that sends [`LabeledUf`] to bottom.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UfContradiction {
    /// Variables in the same class have `lhs - rhs == existing_offset`,
    /// contradicting the newly asserted `lhs - rhs == new_offset`.
    OffsetMismatch {
        /// Left-hand variable `x` in `x = y + c`.
        lhs: VarId,
        /// Right-hand variable `y` in `x = y + c`.
        rhs: VarId,
        /// Previously implied difference `x - y`.
        existing_offset: i128,
        /// Conflicting newly asserted difference `x - y`.
        new_offset: i128,
    },
    /// Tightened scalar lower bound strictly exceeds upper bound (`lo > hi`).
    BoundConflict {
        /// Representative variable where the empty interval was observed.
        var: VarId,
        /// Tightened lower bound.
        lo: i128,
        /// Tightened upper bound.
        hi: i128,
    },
}

/// Result of asserting a difference equality, constant, or bound into [`LabeledUf`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnionOutcome {
    /// Two distinct classes were merged (or a root bound was tightened).
    Merged,
    /// The constraint was already entailed by existing facts.
    Redundant,
    /// The constraint contradicts existing facts; the domain is now bottom.
    Contradiction(UfContradiction),
    /// An intermediate `i128` calculation overflowed; state is unchanged.
    Overflow,
}

/// Optional closed integer interval `[lo, hi]` attached to a class root.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct RootBounds {
    lo: Option<i128>,
    hi: Option<i128>,
}

impl RootBounds {
    fn shift(self, delta: i128) -> Option<Self> {
        let lo = match self.lo {
            Some(v) => Some(v.checked_add(delta)?),
            None => None,
        };
        let hi = match self.hi {
            Some(v) => Some(v.checked_add(delta)?),
            None => None,
        };
        Some(Self { lo, hi })
    }

    fn intersect(self, other: Self) -> Self {
        let lo = match (self.lo, other.lo) {
            (Some(a), Some(b)) => Some(a.max(b)),
            (a, b) => a.or(b),
        };
        let hi = match (self.hi, other.hi) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
        Self { lo, hi }
    }

    fn is_empty(self) -> Option<(i128, i128)> {
        match (self.lo, self.hi) {
            (Some(lo), Some(hi)) if lo > hi => Some((lo, hi)),
            _ => None,
        }
    }
}

/// Weighted/labeled path-compressing union-find tracking exact `x = y + c`
/// equalities and per-class integer bounds over `VarId(0..var_count)`.
#[derive(Clone, Debug, Default)]
pub struct LabeledUf {
    parent: Vec<u32>,
    offset: Vec<i128>,
    rank: Vec<u8>,
    bounds: Vec<RootBounds>,
    bottom: Option<UfContradiction>,
}

/// Computes `c + oy - ox` in `i128` without spurious intermediate overflow.
#[inline]
fn checked_delta(c: i128, oy: i128, ox: i128) -> Option<i128> {
    c.checked_add(oy)
        .and_then(|s| s.checked_sub(ox))
        .or_else(|| c.checked_sub(ox).and_then(|d| d.checked_add(oy)))
        .or_else(|| oy.checked_sub(ox).and_then(|d| d.checked_add(c)))
}

impl LabeledUf {
    /// Creates a top (unconstrained) labeled union-find over `0..var_count`.
    #[must_use]
    pub fn new(var_count: usize) -> Self {
        let parent = (0..var_count)
            .map(|i| u32::try_from(i).unwrap_or(u32::MAX))
            .collect();
        Self {
            parent,
            offset: vec![0; var_count],
            rank: vec![0; var_count],
            bounds: vec![RootBounds::default(); var_count],
            bottom: None,
        }
    }

    /// Resets all variables to singleton unconstrained classes in place without
    /// reallocating backing storage.
    pub fn reset(&mut self) {
        for (i, p) in self.parent.iter_mut().enumerate() {
            *p = u32::try_from(i).unwrap_or(u32::MAX);
        }
        self.offset.fill(0);
        self.rank.fill(0);
        self.bounds.fill(RootBounds::default());
        self.bottom = None;
    }

    /// Returns the number of tracked variables.
    #[must_use]
    pub fn var_count(&self) -> usize {
        self.parent.len()
    }

    /// Ensures `var` is within bounds, growing the forest with fresh singletons.
    pub fn ensure_var(&mut self, var: VarId) {
        let target = (var.0 as usize).saturating_add(1);
        if target <= self.parent.len() {
            return;
        }
        let start = self.parent.len();
        self.parent.reserve(target - start);
        self.offset.resize(target, 0);
        self.rank.resize(target, 0);
        self.bounds.resize(target, RootBounds::default());
        for i in start..target {
            self.parent.push(u32::try_from(i).unwrap_or(u32::MAX));
        }
    }

    /// Returns `true` if a contradiction has been detected (abstract bottom).
    #[must_use]
    pub const fn is_bottom(&self) -> bool {
        self.bottom.is_some()
    }

    /// Returns the contradiction witness if this state is bottom.
    #[must_use]
    pub const fn contradiction(&self) -> Option<UfContradiction> {
        self.bottom
    }

    /// Iterative, zero-allocation two-pass path-compressing `find`.
    /// Returns `Some((root, off))` with `val(v) == val(root) + off`.
    fn find_root(&mut self, v: u32) -> Option<(u32, i128)> {
        if (v as usize) >= self.parent.len() {
            return None;
        }
        let mut cur = v;
        let mut total_off: i128 = 0;
        loop {
            let p = self.parent[cur as usize];
            if p == cur {
                break;
            }
            total_off = total_off.checked_add(self.offset[cur as usize])?;
            cur = p;
        }
        let root = cur;
        let mut node = v;
        let mut rem_off = total_off;
        while node != root {
            let next = self.parent[node as usize];
            let edge_off = self.offset[node as usize];
            self.parent[node as usize] = root;
            self.offset[node as usize] = rem_off;
            let Some(next_rem) = rem_off.checked_sub(edge_off) else {
                break;
            };
            rem_off = next_rem;
            node = next;
        }
        Some((root, total_off))
    }

    /// Non-mutating read-only `find` used by [`Self::join`].
    fn find_root_ref(&self, v: u32) -> Option<(u32, i128)> {
        if (v as usize) >= self.parent.len() {
            return None;
        }
        let mut cur = v;
        let mut total_off: i128 = 0;
        loop {
            let p = self.parent[cur as usize];
            if p == cur {
                return Some((cur, total_off));
            }
            total_off = total_off.checked_add(self.offset[cur as usize])?;
            cur = p;
        }
    }

    /// Asserts exact difference equality `lhs = rhs + offset` (`lhs - rhs = offset`).
    pub fn union_offset(&mut self, lhs: VarId, rhs: VarId, offset: i128) -> UnionOutcome {
        if let Some(c) = self.bottom {
            return UnionOutcome::Contradiction(c);
        }
        self.ensure_var(lhs);
        self.ensure_var(rhs);
        let (Some((rx, ox)), Some((ry, oy))) = (self.find_root(lhs.0), self.find_root(rhs.0))
        else {
            return UnionOutcome::Overflow;
        };
        if rx == ry {
            let Some(existing) = ox.checked_sub(oy) else {
                return UnionOutcome::Overflow;
            };
            if existing == offset {
                return UnionOutcome::Redundant;
            }
            let witness = UfContradiction::OffsetMismatch {
                lhs,
                rhs,
                existing_offset: existing,
                new_offset: offset,
            };
            self.bottom = Some(witness);
            return UnionOutcome::Contradiction(witness);
        }
        let Some(delta) = checked_delta(offset, oy, ox) else {
            return UnionOutcome::Overflow;
        };
        let (child, parent, child_off) = if self.rank[rx as usize] < self.rank[ry as usize] {
            (rx, ry, delta)
        } else {
            let Some(neg_delta) = delta.checked_neg() else {
                return UnionOutcome::Overflow;
            };
            (ry, rx, neg_delta)
        };
        let Some(shifted_child) = child_off
            .checked_neg()
            .and_then(|neg| self.bounds[child as usize].shift(neg))
        else {
            return UnionOutcome::Overflow;
        };
        let merged_bounds = self.bounds[parent as usize].intersect(shifted_child);
        if let Some((lo, hi)) = merged_bounds.is_empty() {
            let witness = UfContradiction::BoundConflict { var: lhs, lo, hi };
            self.bottom = Some(witness);
            return UnionOutcome::Contradiction(witness);
        }
        self.parent[child as usize] = parent;
        self.offset[child as usize] = child_off;
        self.bounds[parent as usize] = merged_bounds;
        if self.rank[rx as usize] == self.rank[ry as usize] {
            self.rank[parent as usize] = self.rank[parent as usize].saturating_add(1);
        }
        UnionOutcome::Merged
    }

    /// Asserts exact variable equality `lhs = rhs` (offset `0`).
    pub fn union_eq(&mut self, lhs: VarId, rhs: VarId) -> UnionOutcome {
        self.union_offset(lhs, rhs, 0)
    }

    /// Asserts scalar bounds `lo <= var <= hi` (`None` means unbounded).
    pub fn constrain_bounds(
        &mut self,
        var: VarId,
        lo: Option<i128>,
        hi: Option<i128>,
    ) -> UnionOutcome {
        if let Some(c) = self.bottom {
            return UnionOutcome::Contradiction(c);
        }
        self.ensure_var(var);
        let Some((root, off)) = self.find_root(var.0) else {
            return UnionOutcome::Overflow;
        };
        let Some(shifted) = off
            .checked_neg()
            .and_then(|neg| (RootBounds { lo, hi }).shift(neg))
        else {
            return UnionOutcome::Overflow;
        };
        let prev = self.bounds[root as usize];
        let next = prev.intersect(shifted);
        if let Some((b_lo, b_hi)) = next.is_empty() {
            let witness = UfContradiction::BoundConflict {
                var,
                lo: b_lo,
                hi: b_hi,
            };
            self.bottom = Some(witness);
            return UnionOutcome::Contradiction(witness);
        }
        self.bounds[root as usize] = next;
        if next == prev {
            UnionOutcome::Redundant
        } else {
            UnionOutcome::Merged
        }
    }

    /// Binds `var` to an exact constant `val(var) == value`.
    pub fn bind_const(&mut self, var: VarId, value: i128) -> UnionOutcome {
        self.constrain_bounds(var, Some(value), Some(value))
    }

    /// Returns canonical `(root, off)` with `var = root + off`, or `None`.
    pub fn canonical_repr(&mut self, var: VarId) -> Option<(VarId, i128)> {
        if self.is_bottom() {
            return None;
        }
        let (r, off) = self.find_root(var.0)?;
        Some((VarId(r), off))
    }

    /// Returns `Some(c)` iff `lhs = rhs + c` (`lhs - rhs = c`) is implied.
    pub fn diff(&mut self, lhs: VarId, rhs: VarId) -> Option<i128> {
        if self.is_bottom() {
            return None;
        }
        let (rx, ox) = self.find_root(lhs.0)?;
        let (ry, oy) = self.find_root(rhs.0)?;
        if rx == ry {
            return ox.checked_sub(oy);
        }
        let (cx, cy) = (self.bounds[rx as usize], self.bounds[ry as usize]);
        match (cx.lo, cx.hi, cy.lo, cy.hi) {
            (Some(lx), Some(hx), Some(ly), Some(hy)) if lx == hx && ly == hy => {
                lx.checked_add(ox)?.checked_sub(ly.checked_add(oy)?)
            }
            _ => None,
        }
    }

    /// Returns `true` iff `lhs == rhs` is proven (or the domain is bottom).
    pub fn are_equal(&mut self, lhs: VarId, rhs: VarId) -> bool {
        self.is_bottom() || self.diff(lhs, rhs) == Some(0)
    }

    /// Returns `Some((lo, hi))` for `var` in `O(alpha(n))`, or `None` if bottom.
    pub fn bounds_of(&mut self, var: VarId) -> Option<(Option<i128>, Option<i128>)> {
        if self.is_bottom() {
            return None;
        }
        let (root, off) = self.find_root(var.0)?;
        let shifted = self.bounds[root as usize].shift(off)?;
        Some((shifted.lo, shifted.hi))
    }

    /// Returns `Some(k)` iff `var` is proven equal to constant `k`.
    pub fn const_of(&mut self, var: VarId) -> Option<i128> {
        match self.bounds_of(var)? {
            (Some(lo), Some(hi)) if lo == hi => Some(lo),
            _ => None,
        }
    }

    /// Proves `lhs <= rhs` in `O(alpha(n))` using offset classes or scalar bounds.
    pub fn prove_le(&mut self, lhs: VarId, rhs: VarId) -> bool {
        if self.is_bottom() {
            return true;
        }
        if let Some(d) = self.diff(lhs, rhs) {
            return d <= 0;
        }
        matches!(
            (self.bounds_of(lhs), self.bounds_of(rhs)),
            (Some((_, Some(hi_l))), Some((Some(lo_r), _))) if hi_l <= lo_r
        )
    }

    /// Proves `lhs < rhs` in `O(alpha(n))` using offset classes or scalar bounds.
    pub fn prove_lt(&mut self, lhs: VarId, rhs: VarId) -> bool {
        if self.is_bottom() {
            return true;
        }
        if let Some(d) = self.diff(lhs, rhs) {
            return d < 0;
        }
        matches!(
            (self.bounds_of(lhs), self.bounds_of(rhs)),
            (Some((_, Some(hi_l))), Some((Some(lo_r), _))) if hi_l < lo_r
        )
    }

    /// Proves array bounds-check safety `0 <= idx < len` in `O(alpha(n))`.
    pub fn prove_in_bounds(&mut self, idx: VarId, len: VarId) -> bool {
        if self.is_bottom() {
            return true;
        }
        matches!(self.bounds_of(idx), Some((Some(lo), _)) if lo >= 0) && self.prove_lt(idx, len)
    }

    /// Conjunction (meet) of two labeled union-find states in `O(n alpha(n))`.
    #[must_use]
    pub fn meet(&self, other: &Self) -> Self {
        if self.is_bottom() {
            return self.clone();
        }
        if other.is_bottom() {
            return other.clone();
        }
        let n = self.var_count().max(other.var_count());
        let mut out = self.clone();
        if n > out.var_count() {
            out.ensure_var(VarId(u32::try_from(n - 1).unwrap_or(u32::MAX)));
        }
        for i in 0..other.var_count() {
            let v = u32::try_from(i).unwrap_or(u32::MAX);
            let p = other.parent[i];
            if p != v {
                let _ = out.union_offset(VarId(v), VarId(p), other.offset[i]);
            } else {
                let b = other.bounds[i];
                if b.lo.is_some() || b.hi.is_some() {
                    let _ = out.constrain_bounds(VarId(v), b.lo, b.hi);
                }
            }
            if out.is_bottom() {
                return out;
            }
        }
        out
    }

    /// Disjunction (abstract join) of two labeled union-find states in `O(n alpha(n))`.
    /// Preserves every offset equality `u = v + c` and scalar bound `[lo, hi]`
    /// holding in both `self` and `other`.
    #[must_use]
    pub fn join(&self, other: &Self) -> Self {
        if self.is_bottom() {
            return other.clone();
        }
        if other.is_bottom() {
            return self.clone();
        }
        let n = self.var_count().min(other.var_count());
        let mut out = Self::new(self.var_count().max(other.var_count()));
        let mut buckets: FastHashMap<(u32, u32, i128), (u32, i128)> =
            FastHashMap::with_capacity_and_hasher(n, Default::default());
        for i in 0..n {
            let v = u32::try_from(i).unwrap_or(u32::MAX);
            let (Some((r1, o1)), Some((r2, o2))) = (self.find_root_ref(v), other.find_root_ref(v))
            else {
                continue;
            };
            if let Some(delta_key) = o1.checked_sub(o2) {
                let key = (r1, r2, delta_key);
                if let Some(&(rep, rep_o1)) = buckets.get(&key) {
                    if let Some(rel) = o1.checked_sub(rep_o1) {
                        let _ = out.union_offset(VarId(v), VarId(rep), rel);
                    }
                } else {
                    buckets.insert(key, (v, o1));
                }
            }
            if let (Some(b1), Some(b2)) = (
                self.bounds[r1 as usize].shift(o1),
                other.bounds[r2 as usize].shift(o2),
            ) {
                let j_lo = b1.lo.zip(b2.lo).map(|(a, b)| a.min(b));
                let j_hi = b1.hi.zip(b2.hi).map(|(a, b)| a.max(b));
                if j_lo.is_some() || j_hi.is_some() {
                    let _ = out.constrain_bounds(VarId(v), j_lo, j_hi);
                }
            }
        }
        out
    }
}

#[cfg(test)]
#[path = "labeled_uf_tests.rs"]
mod tests;
