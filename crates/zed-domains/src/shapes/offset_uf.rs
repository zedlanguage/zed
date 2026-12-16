//! Strictly iterative `O((V + E) α(V))` integer-offset union-find for
//! difference equalities `x - y == c` (`val[x] == val[root(x)] + delta[x]`).

#![forbid(unsafe_code)]

use zed_num::Int;

use super::{ShapeWitness, SizeVarId};

/// Weighted disjoint-set forest tracking exact affine offsets `x - y == c`.
#[derive(Clone, Debug)]
pub(super) struct OffsetUnionFind {
    parent: Vec<u32>,
    rank: Vec<u8>,
    /// Exact invariant: `val[x] == val[parent[x]] + delta[x]`.
    delta: Vec<Int>,
}

impl OffsetUnionFind {
    pub(super) fn new(var_count: usize) -> Self {
        let parent = (0..var_count)
            .map(|i| u32::try_from(i).unwrap_or(u32::MAX))
            .collect();
        Self {
            parent,
            rank: vec![0; var_count],
            delta: vec![Int::zero(); var_count],
        }
    }

    /// Iteratively finds `(root, offset)` such that `val[x] == val[root] + offset`.
    pub(super) fn find(&mut self, x: SizeVarId) -> (SizeVarId, Int) {
        let mut path = Vec::new();
        let mut cur = x.0 as usize;
        while self.parent[cur] as usize != cur {
            path.push(cur);
            cur = self.parent[cur] as usize;
        }
        let root = u32::try_from(cur).unwrap_or(u32::MAX);
        for &node in path.iter().rev() {
            let p = self.parent[node] as usize;
            let combined = self.delta[node].add(&self.delta[p]);
            self.delta[node] = combined;
            self.parent[node] = root;
        }
        (SizeVarId(root), self.delta[x.0 as usize].clone())
    }

    /// Read-only iterative find (no path compression) for solved queries.
    pub(super) fn find_const(&self, x: SizeVarId) -> (SizeVarId, Int) {
        let mut cur = x.0 as usize;
        if cur >= self.parent.len() {
            return (x, Int::zero());
        }
        let mut acc = Int::zero();
        while self.parent[cur] as usize != cur {
            acc = acc.add(&self.delta[cur]);
            cur = self.parent[cur] as usize;
        }
        (SizeVarId(u32::try_from(cur).unwrap_or(u32::MAX)), acc)
    }

    /// Asserts exact integer difference `val[x] - val[y] == diff`.
    /// Returns a concrete contradiction witness when `x` and `y` already belong
    /// to the same equivalence class with a conflicting offset.
    pub(super) fn union_diff(
        &mut self,
        x: SizeVarId,
        y: SizeVarId,
        diff: &Int,
    ) -> Result<(), ShapeWitness> {
        let (rx, dx) = self.find(x);
        let (ry, dy) = self.find(y);
        if rx == ry {
            let existing = dx.sub(&dy);
            if existing != *diff {
                return Err(ShapeWitness::with_assignments(
                    vec![(x, dx), (y, dy)],
                    format!(
                        "inconsistent offset cycle: `{x} - {y}` is already `{existing}`, cannot also equal `{diff}`"
                    ),
                ));
            }
            return Ok(());
        }
        let ix = rx.0 as usize;
        let iy = ry.0 as usize;
        if self.rank[ix] < self.rank[iy] {
            // val[rx] - val[ry] == diff + dy - dx
            self.parent[ix] = ry.0;
            self.delta[ix] = diff.add(&dy).sub(&dx);
        } else {
            // val[ry] - val[rx] == dx - dy - diff
            self.parent[iy] = rx.0;
            self.delta[iy] = dx.sub(&dy).sub(diff);
            if self.rank[ix] == self.rank[iy] {
                self.rank[ix] = self.rank[ix].saturating_add(1);
            }
        }
        Ok(())
    }
}
