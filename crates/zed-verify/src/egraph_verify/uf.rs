#![forbid(unsafe_code)]

//! Strictly `O(alpha(N))` monotone e-class union-find for [`super::EGraphCert`].

use super::analysis::TermAnalysis;
use super::error::EGraphVerifyError;
use super::term::{CertNode, CertSort, CertTermId, SecretTaint};

/// Strictly `O(alpha(N))` e-class union-find propagating carrier sorts,
/// `@cryptosafe` secret taint, and IEEE float taint monotonically across proof steps.
pub(crate) struct EClassUnionFind {
    parent: Vec<usize>,
    rank: Vec<u8>,
    sort: Vec<CertSort>,
    secret: Vec<SecretTaint>,
    float_tainted: Vec<bool>,
}

impl EClassUnionFind {
    pub(crate) fn from_analysis(ta: &TermAnalysis) -> Self {
        let n = ta.sort.len();
        Self {
            parent: (0..n).collect(),
            rank: vec![0; n],
            sort: ta.sort.clone(),
            secret: ta.secret.clone(),
            float_tainted: ta.float_tainted.clone(),
        }
    }

    pub(crate) fn find(&mut self, mut x: usize) -> usize {
        let mut root = x;
        while self.parent[root] != root {
            root = self.parent[root];
        }
        while self.parent[x] != root {
            let next = self.parent[x];
            self.parent[x] = root;
            x = next;
        }
        root
    }

    pub(crate) fn find_ro(&self, mut x: usize) -> usize {
        while self.parent[x] != x {
            x = self.parent[x];
        }
        x
    }

    pub(crate) fn class_sort(&self, t: CertTermId) -> CertSort {
        self.sort[self.find_ro(t.0 as usize)]
    }

    pub(crate) fn class_secret(&self, t: CertTermId) -> SecretTaint {
        self.secret[self.find_ro(t.0 as usize)]
    }

    pub(crate) fn class_float(&self, t: CertTermId) -> bool {
        self.float_tainted[self.find_ro(t.0 as usize)]
    }

    /// Returns `true` if `t` or any direct child/grandchild belongs to a secret e-class.
    pub(crate) fn term_or_direct_children_secret(&self, terms: &[CertNode], t: CertTermId) -> bool {
        if self.class_secret(t).is_secret() {
            return true;
        }
        let mut sec = false;
        terms[t.0 as usize].for_each_child(|c| {
            if self.class_secret(c).is_secret() {
                sec = true;
            } else {
                terms[c.0 as usize].for_each_child(|gc| {
                    if self.class_secret(gc).is_secret() {
                        sec = true;
                    }
                });
            }
        });
        sec
    }

    /// Unions `lhs` and `rhs` after a verified step, rejecting cross-sort merges.
    pub(crate) fn union_checked(
        &mut self,
        step_idx: usize,
        lhs: CertTermId,
        rhs: CertTermId,
    ) -> Result<(), EGraphVerifyError> {
        let ra = self.find(lhs.0 as usize);
        let rb = self.find(rhs.0 as usize);
        let merged_sort =
            unify_sorts(self.sort[ra], self.sort[rb]).ok_or(EGraphVerifyError::SortMismatch {
                step: step_idx,
                lhs,
                rhs,
            })?;
        let merged_secret = self.secret[ra].join(self.secret[rb]);
        let merged_float = self.float_tainted[ra] || self.float_tainted[rb];
        if ra == rb {
            self.sort[ra] = merged_sort;
            self.secret[ra] = merged_secret;
            self.float_tainted[ra] = merged_float;
            return Ok(());
        }
        let (keep, drop) = if self.rank[ra] < self.rank[rb] {
            (rb, ra)
        } else {
            if self.rank[ra] == self.rank[rb] {
                self.rank[ra] = self.rank[ra].saturating_add(1);
            }
            (ra, rb)
        };
        self.parent[drop] = keep;
        self.sort[keep] = merged_sort;
        self.secret[keep] = merged_secret;
        self.float_tainted[keep] = merged_float;
        Ok(())
    }
}

/// Unifies two carrier sorts (`Opaque` refines to any single concrete sort;
/// distinct concrete sorts fail closed with `None`).
#[must_use]
pub(crate) const fn unify_sorts(a: CertSort, b: CertSort) -> Option<CertSort> {
    match (a, b) {
        (CertSort::Opaque, other) | (other, CertSort::Opaque) => Some(other),
        (x, y) if x as u8 == y as u8 => Some(x),
        _ => None,
    }
}
