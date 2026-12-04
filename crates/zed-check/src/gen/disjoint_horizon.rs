//! `O(1)`-query exclusive-arm horizon and inclusion-exclusion counter trackers
//! backing threshold-free `O(w log w)` symbolic split disjointness in [`super`].

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_span::Span;

use crate::gen_check::disjoint::ExclusiveArm;

/// Tracks the maximum `val` (`i128`) seen so far across entries, supporting
/// `O(1)` queries for any entry `(idx, span)` that is NOT mutually exclusive
/// with a query `arm` and has `val >= min_val`.
#[derive(Default)]
pub(super) struct ArmHorizon {
    unarmed: Option<(i128, usize, Span)>,
    per_branch: FastHashMap<u32, FastHashMap<u32, (i128, usize, Span)>>,
    top1_branch: Option<(u32, i128, usize, Span)>,
    top2_branch: Option<(u32, i128, usize, Span)>,
}

impl ArmHorizon {
    pub(super) fn insert(&mut self, arm: Option<ExclusiveArm>, val: i128, idx: usize, span: Span) {
        let Some(ea) = arm else {
            if self.unarmed.is_none_or(|(v, _, _)| val > v) {
                self.unarmed = Some((val, idx, span));
            }
            return;
        };
        let arm_map = self.per_branch.entry(ea.branch_id).or_default();
        let update = arm_map
            .get(&ea.arm_idx)
            .is_none_or(|&(prev_v, _, _)| val > prev_v);
        if update {
            arm_map.insert(ea.arm_idx, (val, idx, span));
        }
        self.update_branch_tops(ea.branch_id, val, idx, span);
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

    pub(super) fn find_conflict(
        &self,
        min_val: i128,
        arm: Option<ExclusiveArm>,
    ) -> Option<(usize, Span)> {
        let mut best: Option<(usize, Span)> = None;
        let mut consider = |cand: (i128, usize, Span)| {
            if cand.0 >= min_val && best.is_none_or(|(bi, _)| cand.1 < bi) {
                best = Some((cand.1, cand.2));
            }
        };
        if let Some(u) = self.unarmed {
            consider(u);
        }
        match arm {
            None => {
                if let Some((_, v, i, s)) = self.top1_branch {
                    consider((v, i, s));
                }
            }
            Some(ea) => {
                if let Some((b1, v1, i1, s1)) = self.top1_branch
                    && b1 != ea.branch_id
                {
                    consider((v1, i1, s1));
                }
                if let Some((b2, v2, i2, s2)) = self.top2_branch
                    && b2 != ea.branch_id
                {
                    consider((v2, i2, s2));
                }
                if let Some(arm_map) = self.per_branch.get(&ea.branch_id)
                    && let Some(&same_arm) = arm_map.get(&ea.arm_idx)
                {
                    consider(same_arm);
                }
            }
        }
        best
    }
}

/// Two-top-key wrapper around [`ArmHorizon`] supporting `O(1)` conflict queries
/// that additionally exclude one forbidden `Option<SymId>` tag (`other_sym != excl`).
#[derive(Default)]
pub(super) struct KeyedArmHorizon {
    by_sym: FastHashMap<Option<SymId>, ArmHorizon>,
    top1_sym: Option<Option<SymId>>,
    top2_sym: Option<Option<SymId>>,
}

impl KeyedArmHorizon {
    pub(super) fn insert(
        &mut self,
        sym_tag: Option<SymId>,
        arm: Option<ExclusiveArm>,
        val: i128,
        idx: usize,
        span: Span,
    ) {
        self.by_sym
            .entry(sym_tag)
            .or_default()
            .insert(arm, val, idx, span);
        if self.top1_sym.is_none() {
            self.top1_sym = Some(sym_tag);
        } else if self.top1_sym != Some(sym_tag) && self.top2_sym.is_none() {
            self.top2_sym = Some(sym_tag);
        }
    }

    pub(super) fn find_conflict_excluding(
        &self,
        excluded_sym: Option<SymId>,
        min_val: i128,
        arm: Option<ExclusiveArm>,
    ) -> Option<(usize, Span)> {
        if self.by_sym.len() <= 2 {
            let mut best: Option<(usize, Span)> = None;
            for (&k, h) in &self.by_sym {
                if k == excluded_sym {
                    continue;
                }
                if let Some(hit) = h.find_conflict(min_val, arm)
                    && best.is_none_or(|(bi, _)| hit.0 < bi)
                {
                    best = Some(hit);
                }
            }
            return best;
        }
        // When `>= 3` distinct symbol tags are present, check `top1_sym`/`top2_sym`;
        // if neither conflicts (e.g. due to branch exclusivity), scan remaining keys
        // only when needed (bounded by distinct symbols at cut `s`).
        for cand_opt in [self.top1_sym, self.top2_sym] {
            if let Some(k) = cand_opt
                && k != excluded_sym
                && let Some(h) = self.by_sym.get(&k)
                && let Some(hit) = h.find_conflict(min_val, arm)
            {
                return Some(hit);
            }
        }
        let mut best: Option<(usize, Span)> = None;
        for (&k, h) in &self.by_sym {
            if k == excluded_sym || Some(k) == self.top1_sym || Some(k) == self.top2_sym {
                continue;
            }
            if let Some(hit) = h.find_conflict(min_val, arm)
                && best.is_none_or(|(bi, _)| hit.0 < bi)
            {
                best = Some(hit);
            }
        }
        best
    }
}

/// `O(1)` counter of entries that are NOT mutually exclusive with a query `arm`.
#[derive(Default)]
pub(super) struct ArmCounter {
    total: usize,
    by_branch: FastHashMap<u32, (usize, FastHashMap<u32, usize>)>,
}

impl ArmCounter {
    pub(super) fn insert(&mut self, arm: Option<ExclusiveArm>) {
        self.total += 1;
        if let Some(ea) = arm {
            let entry = self
                .by_branch
                .entry(ea.branch_id)
                .or_insert_with(|| (0, FastHashMap::default()));
            entry.0 += 1;
            *entry.1.entry(ea.arm_idx).or_insert(0) += 1;
        }
    }

    pub(super) fn count_non_exclusive(&self, arm: Option<ExclusiveArm>) -> usize {
        let Some(ea) = arm else {
            return self.total;
        };
        let Some((br_total, arm_counts)) = self.by_branch.get(&ea.branch_id) else {
            return self.total;
        };
        let same_arm = arm_counts.get(&ea.arm_idx).copied().unwrap_or(0);
        self.total - *br_total + same_arm
    }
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

pub(super) fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a.max(1)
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
