//! Direct condensed-SCC cross-edge map construction and integer diagonal bound
//! application helpers for [`crate::utvpi_tight`].

use zed_hash::FastHashMap;
use zed_num::{Int, floor_div};

use crate::interval::Interval;

/// Builds an `O(|cross|)` minimum-reduced-weight map `(src_scc, dst_scc) -> min_rw`
/// for direct condensed cross edges. Callers only perform keyed lookups in
/// deterministic variable order (never iterating the map), preserving strict
/// bit-for-bit determinism.
pub(crate) fn build_direct_cross_map(
    cross: &[(u32, u32, &Int)],
    comp_of: &[u32],
    potentials: &[Int],
) -> FastHashMap<(u32, u32), Int> {
    let mut map: FastHashMap<(u32, u32), Int> = FastHashMap::default();
    map.reserve(cross.len());
    for &(u, v, w) in cross {
        let cu = comp_of[u as usize];
        let cv = comp_of[v as usize];
        let rw = w.add(&potentials[u as usize]).sub(&potentials[v as usize]);
        map.entry((cu, cv))
            .and_modify(|cur| {
                if rw < *cur {
                    *cur = rw.clone();
                }
            })
            .or_insert(rw);
    }
    map
}

/// Applies a derived diagonal bound `2 * x_i <= dist` (`for_upper == true`) or
/// `-2 * x_i <= dist` (`for_upper == false`) with exact integer floor tightening.
pub(crate) fn apply_diag_bound(
    bounds: &mut [Interval],
    i: usize,
    dist: &Int,
    two: &Int,
    for_upper: bool,
) -> bool {
    let half = floor_div(dist, two).unwrap_or_default();
    let tightened = if for_upper {
        bounds[i].meet(&Interval::at_most(half))
    } else {
        bounds[i].meet(&Interval::at_least(half.neg()))
    };
    if tightened != bounds[i] {
        bounds[i] = tightened;
        true
    } else {
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn direct_cross_map_keeps_minimum_and_apply_diag_reports_changes() {
        let w5 = Int::from(5);
        let w2 = Int::from(2);
        let w9 = Int::from(9);
        let pots = [Int::zero(), Int::zero(), Int::zero(), Int::zero()];
        let comp_of = [0u32, 1, 0, 1];
        let cross = [(0u32, 1u32, &w5), (2, 3, &w2), (0, 3, &w9)];
        let map = build_direct_cross_map(&cross, &comp_of, &pots);
        assert_eq!(map.get(&(0, 1)), Some(&Int::from(2)));
        assert_eq!(map.get(&(1, 0)), None);

        let two = Int::from(2);
        let mut bounds = vec![Interval::at_most(Int::from(3))];
        assert!(apply_diag_bound(&mut bounds, 0, &Int::from(4), &two, true));
        assert_eq!(bounds[0], Interval::at_most(Int::from(2)));
        assert!(!apply_diag_bound(&mut bounds, 0, &Int::from(6), &two, true));
        assert!(apply_diag_bound(
            &mut bounds,
            0,
            &Int::from(-2),
            &two,
            false
        ));
        assert_eq!(bounds[0], Interval::from_i64(1, 2));
    }
}
