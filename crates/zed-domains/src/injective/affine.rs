//! Sparse `O((m + d + nnz) log(m + d))` integer affine rank analysis (Catalog
//! Entry 8): Kahn degree-1 row peeling, `UnionFind` component partitioning,
//! exact `O(V + E)` rational gain-graph cycle check for 2-variable-per-row
//! components, and deterministic [`DomainRefusal::coupled_dense_system`] refusal
//! for irreducible `>= 3`-variable cyclic cores.

use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};

use zed_ds::UnionFind;
use zed_num::{DEFAULT_CRT_MAX_BITS, Int, Rat, lcm_checked};

use crate::injective::eval::{default_witness_vec, pick_two_ints_with_diff, verify_collision_pair};
use crate::injective::{
    CatalogEntry, CheckMode, EdgeInvertibility, INJECTIVITY_CATALOG_VERSION, InjectivityOutcome,
    InjectivityRefusal, InjectivityWitness, KeyDomain, KeyExpr, WitnessDetail, WitnessVal,
};
use crate::refusal::DomainRefusal;

/// Sparse linear row `(terms: sorted (active_col, nonzero_coeff))`.
#[derive(Clone, Debug)]
pub(crate) struct AffineRow {
    pub(crate) terms: Vec<(usize, Int)>,
}

struct ResidualSystem {
    unpeeled_cols: Vec<usize>,
    rem_rows: Vec<Vec<(usize, Int)>>,
    col_deg: Vec<usize>,
}

/// Checks Catalog Entry 8 (`k -> A * k + b` full column rank) on a sparse
/// integer matrix over `active_coords`.
pub(crate) fn check_full_column_rank_affine(
    expr: &KeyExpr,
    rows: &[AffineRow],
    active_coords: &[u32],
    domains: &[KeyDomain],
    mode: CheckMode,
) -> InjectivityOutcome {
    let d = active_coords.len();
    let (col_fixed, fixed_count, all_unit_pivots) = peel_degree_one_rows(d, rows);
    if fixed_count == d {
        let unimodular = rows.len() == d && all_unit_pivots;
        return InjectivityOutcome::Proven(full_rank_witness(d, rows.len(), unimodular));
    }

    let residual = build_residual_system(d, &col_fixed, rows);
    for (rc, &deg) in residual.col_deg.iter().enumerate() {
        if deg == 0 {
            let mut kernel = vec![Int::zero(); d];
            kernel[residual.unpeeled_cols[rc]] = Int::one();
            return kernel_to_outcome(
                expr,
                &kernel,
                active_coords,
                domains,
                "zero-degree column",
                mode,
            );
        }
    }
    analyze_residual_components(
        expr,
        d,
        &residual.unpeeled_cols,
        &residual.rem_rows,
        active_coords,
        domains,
        rows.len(),
        mode,
    )
}

fn build_residual_system(d: usize, col_fixed: &[bool], rows: &[AffineRow]) -> ResidualSystem {
    let mut unpeeled_cols = Vec::new();
    let mut global_to_rem = vec![usize::MAX; d];
    for (c, &fixed) in col_fixed.iter().enumerate() {
        if !fixed {
            global_to_rem[c] = unpeeled_cols.len();
            unpeeled_cols.push(c);
        }
    }
    let rem_d = unpeeled_cols.len();
    let mut rem_rows = Vec::new();
    let mut col_deg = vec![0usize; rem_d];
    for row in rows {
        let mut r_terms = Vec::new();
        for (c, coeff) in &row.terms {
            let rc = global_to_rem[*c];
            if rc != usize::MAX && !coeff.is_zero() {
                r_terms.push((rc, coeff.clone()));
                col_deg[rc] += 1;
            }
        }
        if !r_terms.is_empty() {
            rem_rows.push(r_terms);
        }
    }
    ResidualSystem {
        unpeeled_cols,
        rem_rows,
        col_deg,
    }
}

fn peel_degree_one_rows(d: usize, rows: &[AffineRow]) -> (Vec<bool>, usize, bool) {
    let mut col_rows: Vec<Vec<usize>> = vec![Vec::new(); d];
    let mut row_rem: Vec<usize> = Vec::with_capacity(rows.len());
    let mut heap: BinaryHeap<Reverse<usize>> = BinaryHeap::new();

    for (r_idx, row) in rows.iter().enumerate() {
        let mut active = 0usize;
        for (c, coeff) in &row.terms {
            if !coeff.is_zero() {
                col_rows[*c].push(r_idx);
                active += 1;
            }
        }
        row_rem.push(active);
        if active == 1 {
            heap.push(Reverse(r_idx));
        }
    }

    let mut col_fixed = vec![false; d];
    let mut fixed_count = 0usize;
    let mut all_unit_pivots = true;
    while let Some(Reverse(r_idx)) = heap.pop() {
        if row_rem[r_idx] != 1 {
            continue;
        }
        let Some((pivot_col, pivot_coeff)) = rows[r_idx]
            .terms
            .iter()
            .find(|(c, coeff)| !coeff.is_zero() && !col_fixed[*c])
        else {
            continue;
        };
        let pivot_col = *pivot_col;
        all_unit_pivots &= pivot_coeff.abs() == Int::one();
        col_fixed[pivot_col] = true;
        fixed_count += 1;
        for &r2 in &col_rows[pivot_col] {
            row_rem[r2] = row_rem[r2].saturating_sub(1);
            if row_rem[r2] == 1 {
                heap.push(Reverse(r2));
            }
        }
    }
    (col_fixed, fixed_count, all_unit_pivots)
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal helper passing disjoint slice references without cloning"
)]
fn analyze_residual_components(
    expr: &KeyExpr,
    d: usize,
    unpeeled_cols: &[usize],
    rem_rows: &[Vec<(usize, Int)>],
    active_coords: &[u32],
    domains: &[KeyDomain],
    total_rows: usize,
    mode: CheckMode,
) -> InjectivityOutcome {
    let rem_d = unpeeled_cols.len();
    let mut uf = UnionFind::with_len(rem_d);
    for r_terms in rem_rows {
        let first = u32::try_from(r_terms[0].0).unwrap_or(u32::MAX);
        for &(c, _) in &r_terms[1..] {
            let cu = u32::try_from(c).unwrap_or(u32::MAX);
            uf.union(first, cu);
        }
    }
    let mut comp_cols: Vec<Vec<usize>> = vec![Vec::new(); rem_d];
    for rc in 0..rem_d {
        let root = uf.find(u32::try_from(rc).unwrap_or(u32::MAX)) as usize;
        comp_cols[root].push(rc);
    }
    let mut comp_rows: Vec<Vec<usize>> = vec![Vec::new(); rem_d];
    for (r_idx, r_terms) in rem_rows.iter().enumerate() {
        let root = uf.find(u32::try_from(r_terms[0].0).unwrap_or(u32::MAX)) as usize;
        comp_rows[root].push(r_idx);
    }

    let mut rem_to_local = vec![usize::MAX; rem_d];
    for root in 0..rem_d {
        if comp_cols[root].is_empty() {
            continue;
        }
        if let Some(early) = check_single_component(
            expr,
            d,
            unpeeled_cols,
            &comp_cols[root],
            &comp_rows[root],
            rem_rows,
            active_coords,
            domains,
            &mut rem_to_local,
            mode,
        ) {
            return early;
        }
    }
    InjectivityOutcome::Proven(full_rank_witness(d, total_rows, false))
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal helper passing disjoint slice references without cloning"
)]
fn check_single_component(
    expr: &KeyExpr,
    d: usize,
    unpeeled_cols: &[usize],
    cols: &[usize],
    row_ids: &[usize],
    rem_rows: &[Vec<(usize, Int)>],
    active_coords: &[u32],
    domains: &[KeyDomain],
    rem_to_local: &mut [usize],
    mode: CheckMode,
) -> Option<InjectivityOutcome> {
    let all_two_var = row_ids.iter().all(|&ri| rem_rows[ri].len() <= 2);
    if all_two_var {
        let res = check_two_var_component(d, unpeeled_cols, cols, row_ids, rem_rows, rem_to_local);
        return match res {
            TwoVarResult::FullRank => None,
            TwoVarResult::Kernel(k) => Some(kernel_to_outcome(
                expr,
                &k,
                active_coords,
                domains,
                "linearly dependent affine rows",
                mode,
            )),
            TwoVarResult::Refused(dr) => Some(InjectivityOutcome::Refused(InjectivityRefusal {
                nearest_entry: CatalogEntry::FullColumnRankAffine,
                domain_refusal: Some(dr),
                reason: "exact gain ratio exceeded bit-width bound in affine rank check"
                    .to_string(),
                repair_hint: "factor the affine map or attach a verified `@injective` witness",
            })),
        };
    }
    if row_ids.len() < cols.len() {
        return Some(InjectivityOutcome::Refused(InjectivityRefusal {
            nearest_entry: CatalogEntry::FullColumnRankAffine,
            domain_refusal: None,
            reason: format!(
                "affine component has {} rows for {} active coordinates (rank deficient)",
                row_ids.len(),
                cols.len()
            ),
            repair_hint: "widen with `.group(...)`, add a reducer `><`, or preserve dropped coordinates",
        }));
    }
    let dr = DomainRefusal::coupled_dense_system(format!(
        "coupled multi-variable affine core ({} rows, {} coordinates) with >=3-variable rows",
        row_ids.len(),
        cols.len()
    ));
    Some(InjectivityOutcome::Refused(InjectivityRefusal {
        nearest_entry: CatalogEntry::FullColumnRankAffine,
        domain_refusal: Some(dr),
        reason: "dense coupled multi-variable affine core lies outside the tractable `O(n log n)` fragment".to_string(),
        repair_hint: "decompose into triangular/2-variable affine steps or supply a verified `@injective` proof",
    }))
}

enum TwoVarResult {
    FullRank,
    Kernel(Vec<Int>),
    Refused(DomainRefusal),
}

fn check_two_var_component(
    d: usize,
    unpeeled_cols: &[usize],
    cols: &[usize],
    row_ids: &[usize],
    rem_rows: &[Vec<(usize, Int)>],
    rem_to_local: &mut [usize],
) -> TwoVarResult {
    let local_n = cols.len();
    for (li, &rc) in cols.iter().enumerate() {
        rem_to_local[rc] = li;
    }
    let result = solve_two_var_local(
        d,
        unpeeled_cols,
        cols,
        row_ids,
        rem_rows,
        rem_to_local,
        local_n,
    );
    for &rc in cols {
        rem_to_local[rc] = usize::MAX;
    }
    result
}

fn solve_two_var_local(
    d: usize,
    unpeeled_cols: &[usize],
    cols: &[usize],
    row_ids: &[usize],
    rem_rows: &[Vec<(usize, Int)>],
    rem_to_local: &[usize],
    local_n: usize,
) -> TwoVarResult {
    let mut adj: Vec<Vec<(usize, Rat)>> = vec![Vec::new(); local_n];
    for &ri in row_ids {
        let r = &rem_rows[ri];
        let u = rem_to_local[r[0].0];
        let v = rem_to_local[r[1].0];
        let (a, b) = (&r[0].1, &r[1].1);
        let w_uv = Rat::new(a.neg(), b.clone()).unwrap_or(Rat::zero());
        let w_vu = Rat::new(b.neg(), a.clone()).unwrap_or(Rat::zero());
        adj[u].push((v, w_uv));
        adj[v].push((u, w_vu));
    }

    let mut phi: Vec<Option<Rat>> = vec![None; local_n];
    let mut queue = VecDeque::new();
    phi[0] = Some(Rat::one());
    queue.push_back(0);

    while let Some(u) = queue.pop_front() {
        let pu = phi[u].clone().unwrap_or(Rat::one());
        for (v, w) in &adj[u] {
            let expected = pu.mul(w);
            if expected.num_ref().bit_len() > DEFAULT_CRT_MAX_BITS
                || expected.den_ref().bit_len() > DEFAULT_CRT_MAX_BITS
            {
                return TwoVarResult::Refused(DomainRefusal::modulus_overflow(
                    DEFAULT_CRT_MAX_BITS,
                ));
            }
            if let Some(pv) = &phi[*v] {
                if *pv != expected {
                    return TwoVarResult::FullRank;
                }
            } else {
                phi[*v] = Some(expected);
                queue.push_back(*v);
            }
        }
    }

    match clear_kernel_denominators(d, unpeeled_cols, cols, &phi) {
        Ok(k) => TwoVarResult::Kernel(k),
        Err(dr) => TwoVarResult::Refused(dr),
    }
}

fn clear_kernel_denominators(
    d: usize,
    unpeeled_cols: &[usize],
    cols: &[usize],
    phi: &[Option<Rat>],
) -> Result<Vec<Int>, DomainRefusal> {
    let mut common_den = Int::one();
    for r in phi.iter().flatten() {
        let Ok(next) = lcm_checked(&common_den, r.den_ref(), DEFAULT_CRT_MAX_BITS) else {
            return Err(DomainRefusal::modulus_overflow(DEFAULT_CRT_MAX_BITS));
        };
        common_den = next;
    }
    let mut kernel = vec![Int::zero(); d];
    let mut g = Int::zero();
    for (li, &rc) in cols.iter().enumerate() {
        if let Some(r) = &phi[li] {
            let scale = common_den.div_floor(r.den_ref()).unwrap_or(Int::one());
            let val = r.num_ref().mul(&scale);
            g = g.gcd(&val);
            kernel[unpeeled_cols[rc]] = val;
        }
    }
    if g > Int::one() {
        for v in &mut kernel {
            if !v.is_zero()
                && let Ok(q) = v.div_floor(&g)
            {
                *v = q;
            }
        }
    }
    Ok(kernel)
}

fn kernel_to_outcome(
    expr: &KeyExpr,
    kernel: &[Int],
    active_coords: &[u32],
    domains: &[KeyDomain],
    reason: &str,
    mode: CheckMode,
) -> InjectivityOutcome {
    if mode.wants_collision() {
        let mut k1 = default_witness_vec(domains);
        let mut k2 = k1.clone();
        let mut fits = true;
        for (local_idx, &coord) in active_coords.iter().enumerate() {
            let step = &kernel[local_idx];
            if step.is_zero() {
                continue;
            }
            if let Some((a, b)) = pick_two_ints_with_diff(&domains[coord as usize], step) {
                k1[coord as usize] = WitnessVal::Int(a);
                k2[coord as usize] = WitnessVal::Int(b);
            } else {
                fits = false;
                break;
            }
        }
        if fits
            && let Some(col) =
                verify_collision_pair(expr, k1, k2, CatalogEntry::FullColumnRankAffine, reason)
        {
            return InjectivityOutcome::Collision(col);
        }
    }
    InjectivityOutcome::Refused(InjectivityRefusal {
        nearest_entry: CatalogEntry::FullColumnRankAffine,
        domain_refusal: None,
        reason: format!("integer affine matrix is rank deficient ({reason})"),
        repair_hint: "widen with `.group(...)`, reduce with `><`, or use a full-column-rank map",
    })
}

fn full_rank_witness(rank: usize, rows: usize, unimodular: bool) -> InjectivityWitness {
    let invertibility = if unimodular {
        EdgeInvertibility::Bijective
    } else {
        EdgeInvertibility::Injective
    };
    InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::FullColumnRankAffine,
        invertibility,
        requires_collision_atom: false,
        sub_witnesses: Vec::new(),
        detail: WitnessDetail::AffineRank { rank, rows },
    }
}
