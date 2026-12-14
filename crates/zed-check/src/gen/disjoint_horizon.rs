//! `O(depth)`-query ancestor branch-path trie horizon and Pigeonhole witness
//! cover trackers backing threshold-free `O(w log w)` piecewise and symbolic
//! split disjointness in [`super`].

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_span::Span;

use crate::gen_check::disjoint::{ExclusiveArm, PiecewiseCollision, ResidueEntry};

/// Returns `true` iff ancestor branch paths `a` and `b` share ANY enclosing
/// `branch_id` with differing `arm_idx` (`design/03-04 §4.6`).
#[must_use]
pub fn branch_paths_exclusive(a: &[ExclusiveArm], b: &[ExclusiveArm]) -> bool {
    for &x in a {
        for &y in b {
            if x.branch_id == y.branch_id && x.arm_idx != y.arm_idx {
                return true;
            }
        }
    }
    false
}

/// Branch-path prefix trie tracking the maximum `val` (`i128`) seen so far,
/// supporting `O(path.len())` queries for any earlier entry `(idx, span)` that
/// is NOT mutually exclusive with a query ancestor `path` and has `val >= min_val`.
#[derive(Default)]
pub(crate) struct ArmHorizon {
    unarmed: Option<(i128, usize, Span)>,
    by_branch: FastHashMap<u32, FastHashMap<u32, Box<ArmHorizon>>>,
    top1_branch: Option<(u32, i128, usize, Span)>,
    top2_branch: Option<(u32, i128, usize, Span)>,
}

impl ArmHorizon {
    pub(crate) fn insert(&mut self, path: &[ExclusiveArm], val: i128, idx: usize, span: Span) {
        let mut cur = self;
        for &ea in path {
            cur.update_branch_tops(ea.branch_id, val, idx, span);
            cur = cur
                .by_branch
                .entry(ea.branch_id)
                .or_default()
                .entry(ea.arm_idx)
                .or_default();
        }
        if cur.unarmed.is_none_or(|(v, _, _)| val > v) {
            cur.unarmed = Some((val, idx, span));
        }
    }

    fn update_branch_tops(&mut self, branch_id: u32, val: i128, idx: usize, span: Span) {
        if let Some((b1, v1, i1, s1)) = self.top1_branch {
            if b1 == branch_id {
                if val > v1 {
                    self.top1_branch = Some((branch_id, val, idx, span));
                }
                return;
            }
            if val > v1 {
                self.top2_branch = Some((b1, v1, i1, s1));
                self.top1_branch = Some((branch_id, val, idx, span));
                return;
            }
        } else {
            self.top1_branch = Some((branch_id, val, idx, span));
            return;
        }
        if self
            .top2_branch
            .is_none_or(|(b2, v2, _, _)| b2 != branch_id && val > v2)
            || self
                .top2_branch
                .is_some_and(|(b2, v2, _, _)| b2 == branch_id && val > v2)
        {
            self.top2_branch = Some((branch_id, val, idx, span));
        }
    }

    pub(crate) fn find_conflict(
        &self,
        min_val: i128,
        path: &[ExclusiveArm],
    ) -> Option<(usize, Span)> {
        let mut best: Option<(usize, Span)> = None;
        let mut consider = |cand: (i128, usize, Span)| {
            if cand.0 >= min_val && best.is_none_or(|(bi, _)| cand.1 < bi) {
                best = Some((cand.1, cand.2));
            }
        };
        let mut cur = self;
        for &ea in path {
            if let Some(u) = cur.unarmed {
                consider(u);
            }
            if let Some((b1, v1, i1, s1)) = cur.top1_branch
                && b1 != ea.branch_id
            {
                consider((v1, i1, s1));
            }
            if let Some((b2, v2, i2, s2)) = cur.top2_branch
                && b2 != ea.branch_id
            {
                consider((v2, i2, s2));
            }
            let Some(next) = cur
                .by_branch
                .get(&ea.branch_id)
                .and_then(|arms| arms.get(&ea.arm_idx))
            else {
                return best;
            };
            cur = next;
        }
        if let Some(u) = cur.unarmed {
            consider(u);
        }
        if let Some((_, v1, i1, s1)) = cur.top1_branch {
            consider((v1, i1, s1));
        }
        best
    }
}

/// Per-node Pigeonhole cover backing [`WitnessTrie`].
pub(super) trait WitnessNode: Default {
    type Key: Copy;
    type Query: Copy;
    fn insert_leaf(&mut self, key: Self::Key, idx: usize, span: Span);
    fn insert_branch(&mut self, branch_id: u32, key: Self::Key, idx: usize, span: Span);
    fn find_leaf(&self, q: Self::Query) -> Option<(usize, Span)>;
    fn find_branch(&self, excl_branch: Option<u32>, q: Self::Query) -> Option<(usize, Span)>;
}

/// `O(path.len())` branch-path witness trie parameterized by a bounded-size
/// Pigeonhole node cover [`WitnessNode`].
#[derive(Default)]
pub(super) struct WitnessTrie<N: WitnessNode> {
    node: N,
    by_branch: FastHashMap<u32, FastHashMap<u32, Box<WitnessTrie<N>>>>,
}

impl<N: WitnessNode> WitnessTrie<N> {
    pub(super) fn insert(&mut self, key: N::Key, path: &[ExclusiveArm], idx: usize, span: Span) {
        let mut cur = self;
        for &ea in path {
            cur.node.insert_branch(ea.branch_id, key, idx, span);
            cur = cur
                .by_branch
                .entry(ea.branch_id)
                .or_default()
                .entry(ea.arm_idx)
                .or_default();
        }
        cur.node.insert_leaf(key, idx, span);
    }

    pub(super) fn find_excluding(
        &self,
        q: N::Query,
        path: &[ExclusiveArm],
    ) -> Option<(usize, Span)> {
        let mut best: Option<(usize, Span)> = None;
        let mut consider = |hit: Option<(usize, Span)>| {
            if let Some(cand) = hit
                && best.is_none_or(|(bi, _)| cand.0 < bi)
            {
                best = Some(cand);
            }
        };
        let mut cur = self;
        for &ea in path {
            consider(cur.node.find_leaf(q));
            consider(cur.node.find_branch(Some(ea.branch_id), q));
            let Some(next) = cur
                .by_branch
                .get(&ea.branch_id)
                .and_then(|arms| arms.get(&ea.arm_idx))
            else {
                return best;
            };
            cur = next;
        }
        consider(cur.node.find_leaf(q));
        consider(cur.node.find_branch(None, q));
        best
    }
}

/// Bounded `<= 3` leaf / `<= 8` `(branch_id, sym)` Pigeonhole cover (`<= 3`
/// distinct `sym` per branch, `<= 2` branches per `sym`, `3 + 2 + 2 = 7 < 8`).
#[derive(Default)]
pub(super) struct DiagNode {
    leaf: Vec<(Option<SymId>, usize, Span)>,
    branches: Vec<(u32, Option<SymId>, usize, Span)>,
}

pub(super) type DiagWitnessTrie = WitnessTrie<DiagNode>;

impl WitnessNode for DiagNode {
    type Key = Option<SymId>;
    type Query = (Option<SymId>, Option<SymId>);

    fn insert_leaf(&mut self, sym: Option<SymId>, idx: usize, span: Span) {
        if self.leaf.len() < 3 && !self.leaf.iter().any(|e| e.0 == sym) {
            self.leaf.push((sym, idx, span));
        }
    }

    fn insert_branch(&mut self, branch_id: u32, sym: Option<SymId>, idx: usize, span: Span) {
        if self.branches.len() >= 8 {
            return;
        }
        let (mut rc, mut cc) = (0usize, 0usize);
        for &(b, s, _, _) in &self.branches {
            if b == branch_id && s == sym {
                return;
            }
            rc += usize::from(b == branch_id);
            cc += usize::from(s == sym);
        }
        if rc < 3 && cc < 2 {
            self.branches.push((branch_id, sym, idx, span));
        }
    }

    fn find_leaf(&self, (e1, e2): Self::Query) -> Option<(usize, Span)> {
        self.leaf
            .iter()
            .filter(|&&(s, _, _)| s != e1 && s != e2)
            .min_by_key(|&&(_, i, _)| i)
            .map(|&(_, i, sp)| (i, sp))
    }

    fn find_branch(&self, excl_b: Option<u32>, (e1, e2): Self::Query) -> Option<(usize, Span)> {
        self.branches
            .iter()
            .filter(|&&(b, s, _, _)| excl_b != Some(b) && s != e1 && s != e2)
            .min_by_key(|&&(_, _, i, _)| i)
            .map(|&(_, _, i, sp)| (i, sp))
    }
}

/// Bounded `<= 5` 2D `(lo, hi)` leaf cover and `<= 16` 3D `(branch_id, lo, hi)`
/// Pigeonhole cover (`<= 2` per 2D pair, `<= 5` per 1D coord, `5*3 = 15 < 16`).
#[derive(Clone, Copy)]
struct BranchPairEntry {
    branch: u32,
    lo: Option<SymId>,
    hi: Option<SymId>,
    idx: usize,
    span: Span,
}

#[derive(Default)]
pub(super) struct BridgeNode {
    leaf: Vec<(Option<SymId>, Option<SymId>, usize, Span)>,
    branches: Vec<BranchPairEntry>,
}

pub(super) type BridgeWitnessTrie = WitnessTrie<BridgeNode>;

impl WitnessNode for BridgeNode {
    type Key = (Option<SymId>, Option<SymId>);
    type Query = (Option<SymId>, Option<SymId>);

    fn insert_leaf(&mut self, (lo, hi): Self::Key, idx: usize, span: Span) {
        if self.leaf.len() >= 5 {
            return;
        }
        let (mut lc, mut hc) = (0usize, 0usize);
        for &(l, h, _, _) in &self.leaf {
            if l == lo && h == hi {
                return;
            }
            lc += usize::from(l == lo);
            hc += usize::from(h == hi);
        }
        if lc < 2 && hc < 2 {
            self.leaf.push((lo, hi, idx, span));
        }
    }

    fn insert_branch(&mut self, branch_id: u32, (lo, hi): Self::Key, idx: usize, span: Span) {
        if self.branches.len() >= 16 {
            return;
        }
        let (mut bl, mut bh, mut lh, mut bc, mut lc, mut hc) = (0, 0, 0, 0, 0, 0);
        for e in &self.branches {
            if e.branch == branch_id && e.lo == lo && e.hi == hi {
                return;
            }
            bl += usize::from(e.branch == branch_id && e.lo == lo);
            bh += usize::from(e.branch == branch_id && e.hi == hi);
            lh += usize::from(e.lo == lo && e.hi == hi);
            bc += usize::from(e.branch == branch_id);
            lc += usize::from(e.lo == lo);
            hc += usize::from(e.hi == hi);
        }
        if bl < 2 && bh < 2 && lh < 2 && bc < 5 && lc < 5 && hc < 5 {
            self.branches.push(BranchPairEntry {
                branch: branch_id,
                lo,
                hi,
                idx,
                span,
            });
        }
    }

    fn find_leaf(&self, (el, eh): Self::Query) -> Option<(usize, Span)> {
        self.leaf
            .iter()
            .filter(|&&(l, h, _, _)| l != el && h != eh)
            .min_by_key(|&&(_, _, i, _)| i)
            .map(|&(_, _, i, sp)| (i, sp))
    }

    fn find_branch(&self, excl_b: Option<u32>, (el, eh): Self::Query) -> Option<(usize, Span)> {
        self.branches
            .iter()
            .filter(|e| excl_b != Some(e.branch) && e.lo != el && e.hi != eh)
            .min_by_key(|e| e.idx)
            .map(|e| (e.idx, e.span))
    }
}

pub(super) fn sweep_crt_sorted(
    m_left: i64,
    left: &[ResidueEntry<'_>],
    m_right: i64,
    right: &[ResidueEntry<'_>],
    swapped: bool,
    hit_e2: &mut [bool],
    collisions: &mut Vec<PiecewiseCollision>,
) {
    let mut horizon = ArmHorizon::default();
    let mut prefix_max: Option<Vec<i64>> = None;
    let mut li = 0usize;
    for (ri, &er) in right.iter().enumerate() {
        while li < left.len() && (left[li].lo < er.lo || (!swapped && left[li].lo == er.lo)) {
            if !swapped || !hit_e2[li] {
                horizon.insert(left[li].path, i128::from(left[li].hi), li, left[li].span);
            }
            li += 1;
        }
        let Some((cand_i, _)) = horizon.find_conflict(i128::from(er.lo), er.path) else {
            continue;
        };
        if let Some((el_idx, witness)) =
            find_crt_match(m_left, left, m_right, er, cand_i, li, &mut prefix_max)
        {
            let el = left[el_idx];
            let (first_span, second_span) = if swapped {
                hit_e2[el_idx] = true;
                (er.span, el.span)
            } else {
                hit_e2[ri] = true;
                (el.span, er.span)
            };
            collisions.push(PiecewiseCollision {
                first_span,
                second_span,
                witness,
            });
        }
    }
}

fn find_crt_match(
    m_left: i64,
    left: &[ResidueEntry<'_>],
    m_right: i64,
    er: ResidueEntry<'_>,
    cand_i: usize,
    limit: usize,
    prefix_max: &mut Option<Vec<i64>>,
) -> Option<(usize, Option<i64>)> {
    let cand = left[cand_i];
    let lo = cand.lo.max(er.lo);
    let hi = cand.hi.min(er.hi);
    if let Some(w) = crt_witness_in_range(m_left, cand.rem, m_right, er.rem, lo, hi) {
        return Some((cand_i, w));
    }
    let pmax = prefix_max.get_or_insert_with(|| {
        let mut run = i64::MIN;
        left.iter()
            .map(|e| {
                run = run.max(e.hi);
                run
            })
            .collect()
    });
    let start = pmax[..limit].partition_point(|&mhi| mhi < er.lo);
    for (off, &el) in left[start..limit].iter().enumerate() {
        let abs_idx = start + off;
        if abs_idx == cand_i || el.hi < er.lo || branch_paths_exclusive(el.path, er.path) {
            continue;
        }
        let ilo = el.lo.max(er.lo);
        let ihi = el.hi.min(er.hi);
        if let Some(w) = crt_witness_in_range(m_left, el.rem, m_right, er.rem, ilo, ihi) {
            return Some((abs_idx, w));
        }
    }
    None
}

pub(super) fn first_congruent_in_range(lo: i64, hi: i64, modulus: i64, rem: i64) -> Option<i64> {
    if lo > hi || modulus <= 0 {
        return None;
    }
    let lo_rem = lo.rem_euclid(modulus);
    let delta = (rem.rem_euclid(modulus) - lo_rem).rem_euclid(modulus);
    let cand = i128::from(lo) + i128::from(delta);
    (cand <= i128::from(hi)).then(|| i64::try_from(cand).unwrap_or(hi))
}

pub(super) fn gcd_i64(a: i64, b: i64) -> i64 {
    let mut a = a.unsigned_abs();
    let mut b = b.unsigned_abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    i64::try_from(a).unwrap_or(i64::MAX).max(1)
}

fn extended_gcd(a: i128, b: i128) -> (i128, i128, i128) {
    let (mut old_r, mut r) = (a, b);
    let (mut old_s, mut s) = (1i128, 0i128);
    let (mut old_t, mut t) = (0i128, 1i128);
    while r != 0 {
        let q = old_r / r;
        let nr = old_r - q * r;
        old_r = r;
        r = nr;
        let ns = old_s - q * s;
        old_s = s;
        s = ns;
        let nt = old_t - q * t;
        old_t = t;
        t = nt;
    }
    (old_r, old_s, old_t)
}

pub(super) fn crt_witness_in_range(
    m1: i64,
    r1: i64,
    m2: i64,
    r2: i64,
    lo: i64,
    hi: i64,
) -> Option<Option<i64>> {
    let (m1w, r1w, m2w, r2w) = (
        i128::from(m1),
        i128::from(r1),
        i128::from(m2),
        i128::from(r2),
    );
    let (g, s, _) = extended_gcd(m1w, m2w);
    let diff = r2w - r1w;
    if diff % g != 0 {
        return None;
    }
    let m2_red = m2w / g;
    let lcm = m1w.saturating_mul(m2_red);
    if lcm <= 0 {
        return Some(None);
    }
    let k = ((diff / g) * s).rem_euclid(m2_red);
    let x0 = (r1w + m1w * k).rem_euclid(lcm);
    let lo_w = i128::from(lo);
    let hi_w = i128::from(hi);
    let delta = (x0 - lo_w.rem_euclid(lcm)).rem_euclid(lcm);
    let cand = lo_w + delta;
    if cand <= hi_w {
        Some(i64::try_from(cand).ok())
    } else {
        None
    }
}
