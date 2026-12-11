//! `O((P + N) log(P + N))` batch finite-element coverage for [`crate::int_set_index`]:
//! - Prefix small-LCM bitset table for dense/small-modulus families over arbitrary spans.
//! - Arithmetic-progression `egcd` index stepping for wide uniform grids (`span_width >> m * P`).
//! - Span-bounded sweep-line maintaining active residues grouped by modulus (`active_by_mod`).

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use zed_domains::Bound;
use zed_hash::{FastHashMap, FastHashSet};
use zed_num::{Int, egcd, floor_div, lcm_checked};

use crate::int_set_index::SpanCongEntry;

/// Evaluates whether every sorted, deduplicated integer in `uncovered` is
/// covered by either `unbounded_by_mod` or bounded `entries` (pre-sorted by
/// `span.lo`) without quadratic `Θ(P * G)` or `Θ(P * B)` fallback cliffs.
pub(crate) fn covers_all_sorted_indexed(
    uncovered: &[&Int],
    unbounded_by_mod: &[(Int, FastHashSet<Int>)],
    bounded_entries: &[SpanCongEntry],
) -> bool {
    if uncovered.is_empty() {
        return true;
    }
    if unbounded_by_mod.is_empty() {
        return bounded_sweep_covers_all(uncovered, bounded_entries);
    }

    // Step 1: Collapse any small-LCM prefix into an O(1) bitset table.
    let budget = 4096usize.max(4 * (uncovered.len() + unbounded_by_mod.len()));
    let (rem_after_lcm, next_mod_idx) = apply_small_lcm_prefix(uncovered, unbounded_by_mod, budget);
    if rem_after_lcm.is_empty() {
        return true;
    }
    let tail_mods = &unbounded_by_mod[next_mod_idx..];
    if tail_mods.is_empty() {
        return bounded_sweep_covers_all(&rem_after_lcm, bounded_entries);
    }
    // Step 2: Arithmetic-progression `egcd(d, m)` stepping in `O(1 + P / (m / g))`.
    if let Some(step) = detect_arithmetic_progression(&rem_after_lcm) {
        let after_ap = filter_ap_by_moduli(&rem_after_lcm, &step, tail_mods);
        if after_ap.is_empty() {
            return true;
        }
        return bounded_sweep_covers_all(&after_ap, bounded_entries);
    }
    // Step 3: Non-AP elements: probe endpoints first, then filter.
    if bounded_entries.is_empty()
        && rem_after_lcm.len() > 4
        && tail_mods.len() > 4
        && (!point_covered_by_mods(rem_after_lcm[0], tail_mods)
            || !point_covered_by_mods(rem_after_lcm[rem_after_lcm.len() - 1], tail_mods))
    {
        return false;
    }

    let after_unbounded = filter_general_by_moduli(&rem_after_lcm, tail_mods);
    if after_unbounded.is_empty() {
        return true;
    }
    bounded_sweep_covers_all(&after_unbounded, bounded_entries)
}

fn apply_small_lcm_prefix<'a>(
    uncovered: &[&'a Int],
    unbounded_by_mod: &[(Int, FastHashSet<Int>)],
    budget: usize,
) -> (Vec<&'a Int>, usize) {
    let mut lcm = Int::one();
    let mut prefix_len = 0usize;
    let mut final_lcm = 1usize;
    for (idx, (m, _)) in unbounded_by_mod.iter().enumerate() {
        let Ok(next) = lcm_checked(&lcm, m, 32) else {
            break;
        };
        let Some(next_u) = int_to_usize_exact(&next) else {
            break;
        };
        if next_u == 0 || next_u > budget {
            break;
        }
        let mut mark_work = 0usize;
        let mut fits = true;
        for (mi, ri) in &unbounded_by_mod[..=idx] {
            let mi_u = int_to_usize_exact(mi).unwrap_or(1).max(1);
            mark_work = mark_work.saturating_add(ri.len().saturating_mul(next_u / mi_u));
            if mark_work > budget {
                fits = false;
                break;
            }
        }
        if !fits {
            break;
        }
        lcm = next;
        final_lcm = next_u;
        prefix_len = idx + 1;
    }
    if prefix_len < 2 {
        return (uncovered.to_vec(), 0);
    }
    let mut table = vec![false; final_lcm];
    for (mi, ri) in &unbounded_by_mod[..prefix_len] {
        let m_u = int_to_usize_exact(mi).unwrap_or(1).max(1);
        for r in ri {
            let mut pos = int_to_usize_exact(r).unwrap_or(final_lcm);
            while pos < final_lcm {
                table[pos] = true;
                pos += m_u;
            }
        }
    }
    let lcm_int = Int::from(final_lcm as u64);
    let rem = uncovered
        .iter()
        .copied()
        .filter(|x| {
            !x.rem_positive(&lcm_int)
                .ok()
                .and_then(|r| int_to_usize_exact(&r))
                .is_some_and(|idx| table[idx])
        })
        .collect();
    (rem, prefix_len)
}

fn detect_arithmetic_progression(sorted: &[&Int]) -> Option<Int> {
    if sorted.len() < 3 {
        return None;
    }
    let step = sorted[1].sub(sorted[0]);
    for w in sorted.windows(2).skip(1) {
        if w[1].sub(w[0]) != step {
            return None;
        }
    }
    Some(step)
}

fn filter_ap_by_moduli<'a>(
    sorted: &[&'a Int],
    step: &Int,
    moduli: &[(Int, FastHashSet<Int>)],
) -> Vec<&'a Int> {
    let n = sorted.len();
    let n_int = Int::from(n as u64);
    let x0 = sorted[0];
    let step_i64 = step.to_i64().map(i128::from);
    let x0_i64 = x0.to_i64().map(i128::from);
    let mut alive = vec![true; n];
    let mut alive_count = n;
    for (m, residues) in moduli {
        if alive_count == 0 {
            return Vec::new();
        }
        if let (Some(d_i), Some(x0_i), Some(m_raw)) = (step_i64, x0_i64, m.to_i64())
            && try_filter_ap_i128(
                d_i,
                x0_i,
                i128::from(m_raw),
                residues,
                &mut alive,
                &mut alive_count,
            )
        {
            continue;
        }
        filter_ap_bigint_mod(
            sorted,
            step,
            &n_int,
            x0,
            m,
            residues,
            &mut alive,
            &mut alive_count,
        );
    }
    sorted
        .iter()
        .enumerate()
        .filter_map(|(i, &x)| alive[i].then_some(x))
        .collect()
}

fn try_filter_ap_i128(
    d_i: i128,
    x0_i: i128,
    m_i: i128,
    residues: &FastHashSet<Int>,
    alive: &mut [bool],
    alive_count: &mut usize,
) -> bool {
    if m_i <= 0 || d_i <= 0 || residues.iter().any(|r| r.to_i64().is_none()) {
        return false;
    }
    let n = alive.len();
    let (g, s) = egcd_i128(d_i, m_i);
    let idx_step_i = m_i / g;
    let steps_per_res = (n as i128) / idx_step_i + 1;
    if steps_per_res.saturating_mul(residues.len() as i128) > *alive_count as i128 {
        return false;
    }
    let idx_step = usize::try_from(idx_step_i).unwrap_or(usize::MAX);
    for r in residues {
        let Some(r_raw) = r.to_i64() else {
            return false;
        };
        let r_i = i128::from(r_raw);
        let diff = r_i - x0_i;
        if diff.rem_euclid(g) != 0 {
            continue;
        }
        let q = diff.div_euclid(g);
        let k0 = (q.rem_euclid(idx_step_i) * s.rem_euclid(idx_step_i)).rem_euclid(idx_step_i);
        let mut k = usize::try_from(k0).unwrap_or(n);
        while k < n {
            if alive[k] {
                alive[k] = false;
                *alive_count -= 1;
            }
            k = k.saturating_add(idx_step);
        }
    }
    true
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal AP congruence bigint helper mutating alive mask in place"
)]
fn filter_ap_bigint_mod(
    sorted: &[&Int],
    step: &Int,
    n_int: &Int,
    x0: &Int,
    m: &Int,
    residues: &FastHashSet<Int>,
    alive: &mut [bool],
    alive_count: &mut usize,
) {
    if m.is_zero() {
        for r in residues {
            if let Ok(idx) = sorted.binary_search_by(|x| (*x).cmp(r))
                && alive[idx]
            {
                alive[idx] = false;
                *alive_count -= 1;
            }
        }
        return;
    }
    let n = sorted.len();
    let (g, s, _) = egcd(step, m);
    let idx_step_int = match floor_div(m, &g) {
        Ok(v) => v,
        Err(_) => Int::one(),
    };
    let steps_per_res = floor_div(n_int, &idx_step_int)
        .unwrap_or_default()
        .add(&Int::one());
    let work = steps_per_res.mul(&Int::from(residues.len() as u64));
    if work <= Int::from(*alive_count as u64) {
        let idx_step = int_to_usize_exact(&idx_step_int).unwrap_or(usize::MAX);
        for r in residues {
            let diff = r.sub(x0);
            if !diff.rem_positive(&g).is_ok_and(|z| z.is_zero()) {
                continue;
            }
            let q = floor_div(&diff, &g).unwrap_or_default();
            let k0_int = q.mul(&s).rem_positive(&idx_step_int).unwrap_or_default();
            let Some(mut k) = int_to_usize_exact(&k0_int) else {
                continue;
            };
            while k < n {
                if alive[k] {
                    alive[k] = false;
                    *alive_count -= 1;
                }
                k = k.saturating_add(idx_step);
            }
        }
    } else {
        for (idx, x) in sorted.iter().enumerate() {
            if alive[idx]
                && x.rem_positive(m)
                    .ok()
                    .is_some_and(|r| residues.contains(&r))
            {
                alive[idx] = false;
                *alive_count -= 1;
            }
        }
    }
}

fn egcd_i128(a: i128, b: i128) -> (i128, i128) {
    let (mut old_r, mut r) = (a, b);
    let (mut old_s, mut s) = (1i128, 0i128);
    while r != 0 {
        let q = old_r.div_euclid(r);
        let next_r = old_r - q * r;
        let next_s = old_s - q * s;
        old_r = r;
        r = next_r;
        old_s = s;
        s = next_s;
    }
    (old_r, old_s)
}

fn filter_general_by_moduli<'a>(
    sorted: &[&'a Int],
    moduli: &[(Int, FastHashSet<Int>)],
) -> Vec<&'a Int> {
    let x_min = sorted[0];
    let x_max = sorted[sorted.len() - 1];
    let span_width = x_max.sub(x_min);
    let mut rem: FastHashSet<&'a Int> = sorted.iter().copied().collect();
    for (m, residues) in moduli {
        if rem.is_empty() {
            return Vec::new();
        }
        if m.is_zero() {
            for r in residues {
                rem.remove(r);
            }
            continue;
        }
        let steps_per_res = floor_div(&span_width, m)
            .unwrap_or_default()
            .add(&Int::one());
        let res_work = steps_per_res.mul(&Int::from(residues.len() as u64));
        if res_work <= Int::from(rem.len() as u64) {
            for r in residues {
                let offset = r.sub(x_min).rem_positive(m).unwrap_or_default();
                let mut cand = x_min.add(&offset);
                while cand <= *x_max {
                    rem.remove(&cand);
                    cand = cand.add(m);
                }
            }
        } else {
            rem.retain(|x| {
                !x.rem_positive(m)
                    .ok()
                    .is_some_and(|r| residues.contains(&r))
            });
        }
    }
    if rem.is_empty() {
        return Vec::new();
    }
    sorted.iter().copied().filter(|x| rem.contains(x)).collect()
}

pub(crate) fn point_covered_by_mods(x: &Int, moduli: &[(Int, FastHashSet<Int>)]) -> bool {
    moduli.iter().any(|(m, residues)| {
        if m.is_zero() {
            residues.contains(x)
        } else {
            x.rem_positive(m)
                .ok()
                .is_some_and(|r| residues.contains(&r))
        }
    })
}

/// `O((P + B) log(P + B))` sorted sweep-line maintaining active bounded
/// congruences grouped by modulus (`m -> residue -> active_count`).
pub(crate) fn bounded_sweep_covers_all(
    sorted_uncovered: &[&Int],
    entries: &[SpanCongEntry],
) -> bool {
    if sorted_uncovered.is_empty() {
        return true;
    }
    if entries.is_empty() {
        return false;
    }
    let mut active_by_mod: FastHashMap<&Int, FastHashMap<&Int, usize>> = FastHashMap::default();
    let mut end_heap: BinaryHeap<Reverse<(Bound, usize)>> = BinaryHeap::new();
    let mut e_idx = 0usize;

    for &x in sorted_uncovered {
        let xb = Bound::Finite(x.clone());
        while e_idx < entries.len() && entries[e_idx].span.lo <= xb {
            let entry = &entries[e_idx];
            if entry.span.hi >= xb {
                end_heap.push(Reverse((entry.span.hi.clone(), e_idx)));
                *active_by_mod
                    .entry(&entry.cong.modulus)
                    .or_default()
                    .entry(&entry.cong.residue)
                    .or_insert(0) += 1;
            }
            e_idx += 1;
        }
        while let Some(Reverse((hi, _))) = end_heap.peek() {
            if *hi >= xb {
                break;
            }
            if let Some(Reverse((_, expired_idx))) = end_heap.pop()
                && let Some(entry) = entries.get(expired_idx)
                && let Some(res_map) = active_by_mod.get_mut(&entry.cong.modulus)
                && let Some(cnt) = res_map.get_mut(&entry.cong.residue)
            {
                *cnt -= 1;
                if *cnt == 0 {
                    res_map.remove(&entry.cong.residue);
                }
                if res_map.is_empty() {
                    active_by_mod.remove(&entry.cong.modulus);
                }
            }
        }
        let covered = active_by_mod.iter().any(|(m, res_map)| {
            if m.is_zero() {
                res_map.contains_key(x)
            } else {
                x.rem_positive(m)
                    .ok()
                    .is_some_and(|r| res_map.contains_key(&r))
            }
        });
        if !covered {
            return false;
        }
    }
    true
}

fn int_to_usize_exact(n: &Int) -> Option<usize> {
    n.to_i64().and_then(|v| usize::try_from(v).ok())
}

#[cfg(test)]
mod tests {
    use super::{Bound, bounded_sweep_covers_all};
    use crate::int_set::IntSpan;
    use crate::int_set_index::{NegCongIndex, SpanCongEntry};
    use zed_domains::{Congruence, IntDomain};
    use zed_num::Int;

    #[test]
    fn bounded_sweep_and_index_handle_singleton_zero_modulus() {
        let span = IntSpan {
            lo: Bound::Finite(Int::zero()),
            hi: Bound::Finite(Int::from(10)),
        };
        let entries = vec![SpanCongEntry {
            span,
            cong: Congruence::singleton(Int::from(5)),
        }];
        let (five, six, twelve) = (Int::from(5), Int::from(6), Int::from(12));
        assert!(
            bounded_sweep_covers_all(&[], &entries) && bounded_sweep_covers_all(&[&five], &entries)
        );
        assert!(
            !bounded_sweep_covers_all(&[&five, &six], &entries)
                && !bounded_sweep_covers_all(&[&five, &twelve], &entries)
        );
        let dom = IntDomain::singleton(Int::from(5));
        let idx = NegCongIndex::build(&[&dom]);
        assert!(idx.contains_elem(&five) && !idx.contains_elem(&six));
        assert!(idx.covers_all_sorted(&[&five]) && !idx.covers_all_sorted(&[&five, &six]));
    }

    #[test]
    fn ap_and_general_filters_handle_zero_modulus_and_bigint_residues() {
        use zed_hash::FastHashSet;
        let big_res: FastHashSet<Int> = [Int::pow2(80)].into_iter().collect();
        let (mut alive, mut cnt) = ([true, true, true], 3);
        assert!(!super::try_filter_ap_i128(
            1, 0, 0, &big_res, &mut alive, &mut cnt
        ));
        assert!(!super::try_filter_ap_i128(
            1, 0, 10, &big_res, &mut alive, &mut cnt
        ));
        assert_eq!(cnt, 3);
        let pts = [Int::from(0), Int::from(2), Int::from(4)];
        let refs: Vec<&Int> = pts.iter().collect();
        let zero_res: FastHashSet<Int> = [Int::from(2)].into_iter().collect();
        let mods = [(Int::zero(), zero_res.clone())];
        assert_eq!(
            super::filter_ap_by_moduli(&refs, &Int::from(2), &mods),
            vec![&pts[0], &pts[2]]
        );
        assert_eq!(
            super::apply_small_lcm_prefix(&refs, &[(Int::pow2(70), zero_res)], 4096).1,
            0
        );
        assert_eq!(
            super::filter_general_by_moduli(&refs, &mods),
            vec![&pts[0], &pts[2]]
        );
    }
}
