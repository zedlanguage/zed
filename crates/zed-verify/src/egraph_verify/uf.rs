#![forbid(unsafe_code)]

//! Strictly `O(alpha(N))` monotone e-class union-find for [`super::EGraphCert`].

use super::analysis::TermAnalysis;
use super::error::EGraphVerifyError;
use super::term::{CertNode, CertSort, CertTermId, SecretTaint};

/// Strictly `O(alpha(N))` e-class union-find propagating carrier sorts,
/// `@cryptosafe` secret taint (to arbitrary term depth via upward parent links),
/// and IEEE float taint monotonically across proof steps.
pub(crate) struct EClassUnionFind {
    parent: Vec<usize>,
    rank: Vec<u8>,
    next_in_class: Vec<usize>,
    term_parents: Vec<Vec<usize>>,
    secret_propagated: Vec<bool>,
    float_propagated: Vec<bool>,
    sort: Vec<CertSort>,
    secret: Vec<SecretTaint>,
    float_tainted: Vec<bool>,
}

impl EClassUnionFind {
    pub(crate) fn from_analysis(terms: &[CertNode], ta: &TermAnalysis) -> Self {
        let n = ta.sort.len();
        let mut term_parents = vec![Vec::new(); n];
        for (pi, node) in terms.iter().enumerate() {
            node.for_each_child(|c| {
                let ci = c.0 as usize;
                if ci < n {
                    term_parents[ci].push(pi);
                }
            });
        }
        let secret_propagated = ta.secret.iter().map(|s| s.is_secret()).collect();
        let float_propagated = ta.float_tainted.clone();
        Self {
            parent: (0..n).collect(),
            rank: vec![0; n],
            next_in_class: (0..n).collect(),
            term_parents,
            secret_propagated,
            float_propagated,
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

    /// Propagates newly acquired secret taint upward along `term_parents` in
    /// strictly `O(|terms| + |edges|)` total amortized work across the replay.
    fn propagate_secret_from(&mut self, start_root: usize) {
        let mut queue = vec![start_root];
        while let Some(r) = queue.pop() {
            let mut cur = r;
            loop {
                if !self.secret_propagated[cur] {
                    self.secret_propagated[cur] = true;
                    let plen = self.term_parents[cur].len();
                    for idx in 0..plen {
                        let p = self.term_parents[cur][idx];
                        let pr = self.find(p);
                        if !self.secret[pr].is_secret() {
                            self.secret[pr] = SecretTaint::Secret;
                            queue.push(pr);
                        }
                    }
                }
                cur = self.next_in_class[cur];
                if cur == r {
                    break;
                }
            }
        }
    }

    /// Propagates newly acquired IEEE float taint upward along `term_parents` in
    /// strictly `O(|terms| + |edges|)` total amortized work across the replay.
    fn propagate_float_from(&mut self, start_root: usize) {
        let mut queue = vec![start_root];
        while let Some(r) = queue.pop() {
            let mut cur = r;
            loop {
                if !self.float_propagated[cur] {
                    self.float_propagated[cur] = true;
                    let plen = self.term_parents[cur].len();
                    for idx in 0..plen {
                        let p = self.term_parents[cur][idx];
                        let pr = self.find(p);
                        if !self.float_tainted[pr] {
                            self.float_tainted[pr] = true;
                            queue.push(pr);
                        }
                    }
                }
                cur = self.next_in_class[cur];
                if cur == r {
                    break;
                }
            }
        }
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
        let pub_side = if merged_secret.is_secret() {
            if !self.secret[ra].is_secret() {
                Some(ra)
            } else if !self.secret[rb].is_secret() {
                Some(rb)
            } else {
                None
            }
        } else {
            None
        };
        if let Some(ps) = pub_side {
            self.secret[ps] = SecretTaint::Secret;
            self.propagate_secret_from(ps);
        }
        let non_float_side = if merged_float {
            if !self.float_tainted[ra] {
                Some(ra)
            } else if !self.float_tainted[rb] {
                Some(rb)
            } else {
                None
            }
        } else {
            None
        };
        if let Some(nfs) = non_float_side {
            self.float_tainted[nfs] = true;
            self.propagate_float_from(nfs);
        }
        let ra = self.find(lhs.0 as usize);
        let rb = self.find(rhs.0 as usize);
        let (keep, drop) = if self.rank[ra] < self.rank[rb] {
            (rb, ra)
        } else {
            if self.rank[ra] == self.rank[rb] {
                self.rank[ra] = self.rank[ra].saturating_add(1);
            }
            (ra, rb)
        };
        self.parent[drop] = keep;
        self.next_in_class.swap(keep, drop);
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

#[inline]
pub(crate) fn sort_err(lhs: CertTermId, rhs: CertTermId) -> EGraphVerifyError {
    EGraphVerifyError::SortMismatch { step: 0, lhs, rhs }
}

/// Strictly `O(|terms| alpha(|terms|))` iterative union-find propagating carrier
/// sort equality, numeric, and IEEE float constraints across compound `Opaque`
/// nodes and variable slots before fact derivation.
pub(crate) struct SortUnionFind {
    parent: Vec<usize>,
    rank: Vec<u8>,
    sort: Vec<CertSort>,
    must_be_numeric: Vec<bool>,
    must_be_float: Vec<bool>,
}

impl SortUnionFind {
    pub(crate) fn new(n: usize) -> Self {
        Self {
            parent: (0..n).collect(),
            rank: vec![0; n],
            sort: vec![CertSort::Opaque; n],
            must_be_numeric: vec![false; n],
            must_be_float: vec![false; n],
        }
    }

    pub(crate) fn push_slot(&mut self, sort: CertSort) -> usize {
        let idx = self.parent.len();
        self.parent.push(idx);
        self.rank.push(0);
        self.sort.push(sort);
        self.must_be_numeric.push(false);
        self.must_be_float.push(false);
        idx
    }

    fn find(&mut self, mut x: usize) -> usize {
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

    fn apply_root(
        &mut self,
        root: usize,
        merged: Option<CertSort>,
        (num, flt): (bool, bool),
        pair: (CertTermId, CertTermId),
    ) -> Result<(), EGraphVerifyError> {
        let s = merged.ok_or_else(|| sort_err(pair.0, pair.1))?;
        let ok =
            matches!(s, CertSort::Opaque) || ((!flt || s.is_float()) && (!num || s.is_numeric()));
        if !ok {
            return Err(sort_err(pair.0, pair.1));
        }
        self.sort[root] = s;
        self.must_be_numeric[root] = num;
        self.must_be_float[root] = flt;
        Ok(())
    }

    pub(crate) fn set_class(
        &mut self,
        x: usize,
        req: CertSort,
        flags: (bool, bool),
        pair: (CertTermId, CertTermId),
    ) -> Result<(), EGraphVerifyError> {
        let r = self.find(x);
        let nf = (
            self.must_be_numeric[r] || flags.0,
            self.must_be_float[r] || flags.1,
        );
        self.apply_root(r, unify_sorts(self.sort[r], req), nf, pair)
    }

    pub(crate) fn set_exact(
        &mut self,
        x: usize,
        req: CertSort,
        me: CertTermId,
        peer: CertTermId,
    ) -> Result<(), EGraphVerifyError> {
        self.set_class(x, req, (false, false), (me, peer))
    }

    pub(crate) fn set_exact_all(
        &mut self,
        idx: usize,
        args: &[CertTermId],
        req: CertSort,
        me: CertTermId,
    ) -> Result<(), EGraphVerifyError> {
        self.set_exact(idx, req, me, me)?;
        for &c in args {
            self.set_exact(c.0 as usize, req, me, c)?;
        }
        Ok(())
    }

    pub(crate) fn union(
        &mut self,
        a: usize,
        b: usize,
        me: CertTermId,
        peer: CertTermId,
    ) -> Result<(), EGraphVerifyError> {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra == rb {
            return Ok(());
        }
        let nf = (
            self.must_be_numeric[ra] || self.must_be_numeric[rb],
            self.must_be_float[ra] || self.must_be_float[rb],
        );
        let (keep, drop) = if self.rank[ra] < self.rank[rb] {
            (rb, ra)
        } else {
            if self.rank[ra] == self.rank[rb] {
                self.rank[ra] = self.rank[ra].saturating_add(1);
            }
            (ra, rb)
        };
        self.apply_root(
            keep,
            unify_sorts(self.sort[ra], self.sort[rb]),
            nf,
            (me, peer),
        )?;
        self.parent[drop] = keep;
        Ok(())
    }

    pub(crate) fn resolve_sort(&mut self, x: usize) -> CertSort {
        let r = self.find(x);
        if self.sort[r] != CertSort::Opaque {
            self.sort[r]
        } else if self.must_be_float[r] {
            CertSort::F64
        } else {
            CertSort::Opaque
        }
    }
}
