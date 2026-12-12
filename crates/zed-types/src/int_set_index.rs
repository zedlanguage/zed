//! Congruence-grouped and interval-indexed negative lookup structure for
//! `O((P + N) log(P + N))` integer difference queries (`S3-25`).

use zed_domains::{Bound, Congruence, IntDomain, Interval};
use zed_hash::{FastHashMap, FastHashSet};
use zed_num::{Int, Rat, floor_div};

use crate::int_set::{IntSpan, merge_int_spans, spans_contain};
use crate::int_set_cover::covers_all_sorted_indexed;

pub(crate) struct SpanCongEntry {
    pub(crate) span: IntSpan,
    pub(crate) cong: Congruence,
}

/// Static max-endpoint augmented binary tree over `(IntSpan, Congruence)` sorted
/// by `span.lo` (`O(N log N)` build, `O(log N + k log N)` overlap query).
pub(crate) struct SpanCongTree {
    pub(crate) entries: Vec<SpanCongEntry>,
    size: usize,
    max_hi: Vec<Bound>,
}

impl SpanCongTree {
    pub(crate) fn new(mut entries: Vec<SpanCongEntry>) -> Self {
        if entries.is_empty() {
            return Self {
                entries,
                size: 0,
                max_hi: Vec::new(),
            };
        }
        entries.sort_by(|a, b| a.span.lo.cmp(&b.span.lo));
        let size = entries.len().next_power_of_two();
        let mut max_hi = vec![Bound::NegInf; 2 * size];
        for (i, e) in entries.iter().enumerate() {
            max_hi[size + i] = e.span.hi.clone();
        }
        for i in (1..size).rev() {
            let left = &max_hi[2 * i];
            let right = &max_hi[2 * i + 1];
            max_hi[i] = if left >= right {
                left.clone()
            } else {
                right.clone()
            };
        }
        Self {
            entries,
            size,
            max_hi,
        }
    }

    pub(crate) fn any_contains(&self, x: &Int) -> bool {
        if self.size == 0 {
            return false;
        }
        let target = Bound::Finite(x.clone());
        let upper = self.entries.partition_point(|e| e.span.lo <= target);
        if upper == 0 {
            return false;
        }
        let mut stack = vec![(1usize, 0usize, self.size)];
        while let Some((node, l, r)) = stack.pop() {
            if l >= upper || self.max_hi[node] < target {
                continue;
            }
            if r - l == 1 {
                if self.entries[l].cong.contains(x) {
                    return true;
                }
                continue;
            }
            let mid = (l + r) / 2;
            if mid < upper {
                stack.push((2 * node + 1, mid, r));
            }
            stack.push((2 * node, l, mid));
        }
        false
    }

    pub(crate) fn query_overlapping(&self, span: &IntSpan, out: &mut Vec<usize>) {
        out.clear();
        if self.size == 0 {
            return;
        }
        let upper = self.entries.partition_point(|e| e.span.lo <= span.hi);
        if upper == 0 {
            return;
        }
        let mut stack = vec![(1usize, 0usize, self.size)];
        while let Some((node, l, r)) = stack.pop() {
            if l >= upper || self.max_hi[node] < span.lo {
                continue;
            }
            if r - l == 1 {
                out.push(l);
                continue;
            }
            let mid = (l + r) / 2;
            if mid < upper {
                stack.push((2 * node + 1, mid, r));
            }
            stack.push((2 * node, l, mid));
        }
    }
}

const HEAVY_BOUNDED_MOD_MIN_RESIDUES: usize = 4;

pub(crate) struct NegCongIndex {
    pub(crate) by_cong: FastHashMap<Congruence, Vec<IntSpan>>,
    unbounded_by_mod: Vec<(Int, FastHashSet<Int>)>,
    pub(crate) unbounded_congs: Vec<Congruence>,
    bounded_heavy_by_mod: Vec<(Int, FastHashMap<Int, Vec<IntSpan>>)>,
    bounded_light_tree: SpanCongTree,
    pub(crate) bounded_tree: SpanCongTree,
}

impl NegCongIndex {
    pub(crate) fn build(neg_congs: &[&IntDomain]) -> Self {
        let mut by_cong: FastHashMap<Congruence, Vec<IntSpan>> = FastHashMap::default();
        let mut order: Vec<Congruence> = Vec::new();
        for d in neg_congs {
            if let Some(sp) = IntSpan::from_interval(d.interval()) {
                let c = d.congruence().clone();
                let entry = by_cong.entry(c.clone()).or_insert_with(|| {
                    order.push(c);
                    Vec::new()
                });
                entry.push(sp);
            }
        }
        let mut unbounded_map: FastHashMap<Int, FastHashSet<Int>> = FastHashMap::default();
        let mut unbounded_congs = Vec::new();
        let mut bounded_entries = Vec::new();
        let mut bounded_mod_map: FastHashMap<Int, FastHashMap<Int, Vec<IntSpan>>> =
            FastHashMap::default();
        for c in order {
            if let Some(spans) = by_cong.get_mut(&c) {
                merge_int_spans(spans);
                if !c.modulus.is_zero()
                    && spans.len() == 1
                    && spans[0].lo == Bound::NegInf
                    && spans[0].hi == Bound::PosInf
                {
                    unbounded_map
                        .entry(c.modulus.clone())
                        .or_default()
                        .insert(c.residue.clone());
                    unbounded_congs.push(c);
                } else {
                    for sp in spans.iter() {
                        bounded_entries.push(SpanCongEntry {
                            span: sp.clone(),
                            cong: c.clone(),
                        });
                    }
                    bounded_mod_map
                        .entry(c.modulus.clone())
                        .or_default()
                        .insert(c.residue.clone(), spans.clone());
                }
            }
        }
        let mut unbounded_by_mod: Vec<(Int, FastHashSet<Int>)> =
            unbounded_map.into_iter().collect();
        unbounded_by_mod.sort_by(|a, b| {
            if a.1.len() == b.1.len() {
                return a.0.cmp(&b.0);
            }
            let lhs = b.1.len() as u128;
            let rhs = a.1.len() as u128;
            Int::from(lhs)
                .mul(&a.0)
                .cmp(&Int::from(rhs).mul(&b.0))
                .then_with(|| a.0.cmp(&b.0))
        });
        let (bounded_heavy_by_mod, light_entries) = split_bounded_mod_map(bounded_mod_map);
        Self {
            by_cong,
            unbounded_by_mod,
            unbounded_congs,
            bounded_heavy_by_mod,
            bounded_light_tree: SpanCongTree::new(light_entries),
            bounded_tree: SpanCongTree::new(bounded_entries),
        }
    }

    pub(crate) fn contains_elem(&self, x: &Int) -> bool {
        for (m, residues) in &self.unbounded_by_mod {
            if x.rem_positive(m)
                .ok()
                .is_some_and(|r| residues.contains(&r))
            {
                return true;
            }
        }
        for (m, res_map) in &self.bounded_heavy_by_mod {
            let hit = if m.is_zero() {
                res_map.get(x).is_some_and(|spans| spans_contain(spans, x))
            } else {
                x.rem_positive(m)
                    .ok()
                    .and_then(|r| res_map.get(&r))
                    .is_some_and(|spans| spans_contain(spans, x))
            };
            if hit {
                return true;
            }
        }
        self.bounded_light_tree.any_contains(x)
    }

    /// Checks whether every sorted, deduplicated integer in `uncovered` is
    /// covered by `self` using prefix small-LCM tables, arithmetic-progression
    /// `egcd` index stepping, and a modulus-grouped bounded sweep-line.
    pub(crate) fn covers_all_sorted(&self, uncovered: &[&Int]) -> bool {
        covers_all_sorted_indexed(
            uncovered,
            &self.unbounded_by_mod,
            &self.bounded_tree.entries,
        )
    }
}

type BoundedModMap = FastHashMap<Int, FastHashMap<Int, Vec<IntSpan>>>;
type BoundedHeavyByMod = Vec<(Int, FastHashMap<Int, Vec<IntSpan>>)>;

fn split_bounded_mod_map(
    bounded_mod_map: BoundedModMap,
) -> (BoundedHeavyByMod, Vec<SpanCongEntry>) {
    let mut bounded_heavy_by_mod = Vec::new();
    let mut light_entries = Vec::new();
    for (m, res_map) in bounded_mod_map {
        if res_map.len() >= HEAVY_BOUNDED_MOD_MIN_RESIDUES {
            bounded_heavy_by_mod.push((m, res_map));
        } else {
            for (r, spans) in res_map {
                let cong = Congruence::new(m.clone(), r);
                for sp in spans {
                    light_entries.push(SpanCongEntry {
                        span: sp,
                        cong: cong.clone(),
                    });
                }
            }
        }
    }
    bounded_heavy_by_mod.sort_by(|a, b| b.1.len().cmp(&a.1.len()).then_with(|| a.0.cmp(&b.0)));
    (bounded_heavy_by_mod, light_entries)
}

pub(crate) fn count_class_in_interval(lo: &Int, hi: &Int, m: &Int, r: &Int) -> Int {
    if m.is_zero() {
        return Int::from(u64::from(r >= lo && r <= hi));
    }
    let offset = r.sub(lo).rem_positive(m).unwrap_or_default();
    let first = lo.add(&offset);
    if first > *hi {
        return Int::zero();
    }
    floor_div(&hi.sub(&first), m)
        .unwrap_or_default()
        .add(&Int::one())
}

pub(crate) fn is_unbounded(iv: &Interval) -> bool {
    matches!(
        (iv.lo(), iv.hi()),
        (Some(Bound::NegInf), _) | (_, Some(Bound::PosInf))
    )
}

pub(crate) fn is_divisor_chain(congs: &[Congruence]) -> bool {
    let mut mods: Vec<&Int> = congs.iter().map(|c| &c.modulus).collect();
    mods.sort();
    mods.dedup();
    if mods.first().is_some_and(|m| m.is_zero()) {
        return false;
    }
    mods.windows(2)
        .all(|w| w[1].rem_positive(w[0]).is_ok_and(|r| r.is_zero()))
}

pub(crate) type DivisorChainClasses = (
    Vec<(Int, Int)>,
    Rat,
    FastHashMap<Int, FastHashSet<Int>>,
    Vec<Int>,
);

pub(crate) fn divisor_chain_fresh_classes(
    base: &Congruence,
    effective: &[Congruence],
) -> DivisorChainClasses {
    let mut by_mod: FastHashMap<Int, FastHashSet<Int>> = FastHashMap::default();
    let mut mods: Vec<Int> = Vec::new();
    for c in effective {
        let entry = by_mod.entry(c.modulus.clone()).or_insert_with(|| {
            mods.push(c.modulus.clone());
            FastHashSet::default()
        });
        entry.insert(c.residue.clone());
    }
    mods.sort();
    let mut fresh = Vec::new();
    let mut covered_frac = Rat::zero();
    let mut prior_mods: Vec<&Int> = Vec::new();
    for m in &mods {
        let Some(residues) = by_mod.get(m) else {
            continue;
        };
        let mut fresh_count = 0u64;
        for r in residues {
            let already = prior_mods.iter().any(|pm| {
                r.rem_positive(pm)
                    .ok()
                    .and_then(|pr| by_mod.get(*pm).map(|s| s.contains(&pr)))
                    .unwrap_or(false)
            });
            if !already {
                fresh.push((m.clone(), r.clone()));
                fresh_count += 1;
            }
        }
        if fresh_count > 0 {
            let denom = floor_div(m, &base.modulus).unwrap_or_else(|_| Int::one());
            if let Ok(share) = Rat::new(Int::from(fresh_count), denom) {
                covered_frac = covered_frac.add(&share);
            }
        }
        prior_mods.push(m);
    }
    (fresh, covered_frac, by_mod, mods)
}

pub(crate) fn combined_density_lt_one(base: &Congruence, effective: &[Congruence]) -> bool {
    let mut sum = Rat::zero();
    for c in effective {
        if c.modulus.is_zero() {
            continue;
        }
        let Ok(step) = floor_div(&c.modulus, &base.modulus) else {
            return false;
        };
        let Ok(share) = Rat::new(Int::one(), step) else {
            return false;
        };
        sum = sum.add(&share);
        if sum >= Rat::one() {
            return false;
        }
    }
    sum < Rat::one()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn count_class_and_density_handle_singleton_zero_modulus() {
        let lo = Int::from(10);
        let hi = Int::from(20);
        let zero = Int::zero();
        assert_eq!(
            count_class_in_interval(&lo, &hi, &zero, &Int::from(9)),
            Int::zero()
        );
        assert_eq!(
            count_class_in_interval(&lo, &hi, &zero, &Int::from(10)),
            Int::one()
        );
        assert_eq!(
            count_class_in_interval(&lo, &hi, &zero, &Int::from(15)),
            Int::one()
        );
        assert_eq!(
            count_class_in_interval(&lo, &hi, &zero, &Int::from(20)),
            Int::one()
        );
        assert_eq!(
            count_class_in_interval(&lo, &hi, &zero, &Int::from(21)),
            Int::zero()
        );

        let base = Congruence::new(Int::from(2), Int::zero());
        let eff = [Congruence::singleton(Int::from(4))];
        assert!(combined_density_lt_one(&base, &eff));

        // `>= HEAVY_BOUNDED_MOD_MIN_RESIDUES` (4) modulus-0 singletons promote to
        // `bounded_heavy_by_mod` and must hit/miss accurately via `contains_elem`.
        let doms: Vec<IntDomain> = (1..=6)
            .map(|k| IntDomain::singleton(Int::from(k)))
            .collect();
        let refs: Vec<&IntDomain> = doms.iter().collect();
        let idx = NegCongIndex::build(&refs);
        assert!(idx.bounded_heavy_by_mod.iter().any(|(m, _)| m.is_zero()));
        for k in 1..=6 {
            assert!(idx.contains_elem(&Int::from(k)), "missing singleton {k}");
        }
        assert!(!idx.contains_elem(&Int::from(0)));
        assert!(!idx.contains_elem(&Int::from(7)));
        let zero_res: FastHashSet<Int> = [Int::from(2)].into_iter().collect();
        let pos_res: FastHashSet<Int> = [Int::from(1)].into_iter().collect();
        let mods = [(Int::zero(), zero_res), (Int::from(3), pos_res)];
        assert!(crate::int_set_cover::point_covered_by_mods(
            &Int::from(2),
            &mods
        ));
        assert!(crate::int_set_cover::point_covered_by_mods(
            &Int::from(7),
            &mods
        ));
        assert!(!crate::int_set_cover::point_covered_by_mods(
            &Int::from(5),
            &mods
        ));
    }
}
