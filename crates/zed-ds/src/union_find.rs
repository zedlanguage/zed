//! Iterative disjoint-set union-find with path halving and union by rank.
//!
//! Reference: R. E. Tarjan and J. van Leeuwen, "Worst-case analysis of set
//! union algorithms", JACM 31(2), 1984, pp. 245–281, doi:10.1145/62.2160
//! (checked 2026-11-29): path halving with union by rank yields amortized
//! `O(alpha(n))` per `find`/`union` with zero recursion and `O(log n)`
//! worst-case height for immutable reads.

use crate::DsError;

/// Disjoint-set forest over dense element IDs `0..len`.
///
/// Equal-rank merges deterministically select the smaller root ID as canonical.
/// [`PartialEq`] compares mathematical equivalence-class partitions without
/// mutating internal parent pointers, so path halving and union order never
/// affect equality.
#[derive(Clone, Debug, Default)]
pub struct UnionFind {
    parent: Vec<u32>,
    rank: Vec<u8>,
}

impl PartialEq for UnionFind {
    fn eq(&self, other: &Self) -> bool {
        let n = self.parent.len();
        if n != other.parent.len() {
            return false;
        }
        let mut self_min = vec![u32::MAX; n];
        let mut other_min = vec![u32::MAX; n];
        for raw in 0..n {
            let elem = u32::try_from(raw).unwrap_or(u32::MAX);
            let ra = self.find_immutable(elem) as usize;
            let rb = other.find_immutable(elem) as usize;
            if self_min[ra] == u32::MAX {
                self_min[ra] = elem;
            }
            if other_min[rb] == u32::MAX {
                other_min[rb] = elem;
            }
            if self_min[ra] != other_min[rb] {
                return false;
            }
        }
        true
    }
}

impl Eq for UnionFind {}

impl UnionFind {
    /// Creates an empty union-find forest.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            parent: Vec::new(),
            rank: Vec::new(),
        }
    }

    /// Creates a union-find forest of `n` singleton sets `0..n` (clamped to `u32::MAX`,
    /// reserving `u32::MAX` as sentinel so valid IDs span `0..=u32::MAX - 1`).
    #[must_use]
    pub fn with_len(n: usize) -> Self {
        let len = clamp_uf_len(n);
        let parent = (0..len)
            .map(|i| u32::try_from(i).unwrap_or(u32::MAX - 1))
            .collect();
        let rank = vec![0u8; len];
        Self { parent, rank }
    }

    /// Returns the number of elements in the forest.
    #[must_use]
    pub fn len(&self) -> usize {
        self.parent.len()
    }

    /// Returns `true` when the forest contains no elements.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.parent.is_empty()
    }

    /// Adds a new singleton element and returns its ID, reserving `u32::MAX` as sentinel.
    pub fn make_set(&mut self) -> Result<u32, DsError> {
        let id = checked_uf_next_id(self.parent.len())?;
        self.parent.push(id);
        self.rank.push(0);
        Ok(id)
    }

    /// Finds the canonical representative of `x` using iterative path halving.
    ///
    /// Out-of-range inputs return `x` unchanged without panicking.
    #[inline]
    pub fn find(&mut self, mut x: u32) -> u32 {
        let len = self.parent.len();
        if (x as usize) >= len {
            return x;
        }
        loop {
            let p = self.parent[x as usize];
            if p == x {
                return x;
            }
            let gp = self.parent[p as usize];
            self.parent[x as usize] = gp;
            x = gp;
        }
    }

    /// Finds the canonical representative of `x` without mutating the forest.
    ///
    /// Complexity: `O(log n)` worst case (rank bounds tree height to `<= log2 n`).
    #[must_use]
    #[inline]
    pub fn find_immutable(&self, mut x: u32) -> u32 {
        if (x as usize) >= self.parent.len() {
            return x;
        }
        loop {
            let p = self.parent[x as usize];
            if p == x {
                return x;
            }
            x = p;
        }
    }

    /// Merges the sets containing `a` and `b`, returning `(canonical_root, merged)`.
    ///
    /// `merged` is `true` iff `a` and `b` were previously in distinct sets.
    pub fn union_changed(&mut self, a: u32, b: u32) -> (u32, bool) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return (ra, false);
        }
        let (ia, ib) = (ra as usize, rb as usize);
        if ia >= self.parent.len() || ib >= self.parent.len() {
            return (ra.min(rb), false);
        }
        let rank_a = self.rank[ia];
        let rank_b = self.rank[ib];
        let (winner, loser) = if rank_a > rank_b {
            (ra, rb)
        } else if rank_b > rank_a {
            (rb, ra)
        } else {
            let w = ra.min(rb);
            let l = ra.max(rb);
            self.rank[w as usize] = self.rank[w as usize].saturating_add(1);
            (w, l)
        };
        self.parent[loser as usize] = winner;
        (winner, true)
    }

    /// Merges the sets containing `a` and `b`, returning the canonical root.
    pub fn union(&mut self, a: u32, b: u32) -> u32 {
        self.union_changed(a, b).0
    }

    /// Returns `true` when `a` and `b` belong to the same equivalence class.
    pub fn same_set(&mut self, a: u32, b: u32) -> bool {
        self.find(a) == self.find(b)
    }

    /// Partitions all elements `0..len` into deterministic sorted equivalence classes
    /// ordered by their least member.
    #[must_use]
    pub fn classes(&mut self) -> Vec<Vec<u32>> {
        let n = self.parent.len();
        let mut slot_of_root = vec![u32::MAX; n];
        let mut groups: Vec<Vec<u32>> = Vec::new();
        for raw in 0..n {
            let elem = u32::try_from(raw).unwrap_or(u32::MAX);
            let root = self.find(elem) as usize;
            let slot = if slot_of_root[root] == u32::MAX {
                let next = u32::try_from(groups.len()).unwrap_or(u32::MAX);
                slot_of_root[root] = next;
                groups.push(Vec::new());
                next as usize
            } else {
                slot_of_root[root] as usize
            };
            groups[slot].push(elem);
        }
        groups
    }
}

pub(crate) const fn clamp_uf_len(n: usize) -> usize {
    let max_len = u32::MAX as usize;
    if n > max_len { max_len } else { n }
}

fn checked_uf_next_id(len: usize) -> Result<u32, DsError> {
    let raw = u32::try_from(len).map_err(|_| DsError::CapacityOverflow { what: "union_find" })?;
    if raw == u32::MAX {
        return Err(DsError::CapacityOverflow { what: "union_find" });
    }
    Ok(raw)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn make_set_reserves_u32_max_sentinel() {
        assert_eq!(checked_uf_next_id(0), Ok(0));
        assert_eq!(
            checked_uf_next_id((u32::MAX - 1) as usize),
            Ok(u32::MAX - 1)
        );
        assert_eq!(
            checked_uf_next_id(u32::MAX as usize),
            Err(DsError::CapacityOverflow { what: "union_find" })
        );
        assert_eq!(clamp_uf_len(0), 0);
        assert_eq!(clamp_uf_len(u32::MAX as usize), u32::MAX as usize);
        assert_eq!(
            clamp_uf_len((u32::MAX as usize).saturating_add(1)),
            u32::MAX as usize
        );
        assert_eq!(
            checked_uf_next_id(usize::MAX),
            Err(DsError::CapacityOverflow { what: "union_find" })
        );
    }
}
