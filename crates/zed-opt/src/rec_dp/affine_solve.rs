//! Exact `d`-dimensional separating-hyperplane normal solver backing
//! [`super::affine_wf`] (`Wave O22A`).
//!
//! Solves `exists n in Z^d : forall k, n . d_k >= 1` for constant dependence
//! vectors `d_k = p - p_src` (components may be positive, zero, or negative):
//! an exact `O(m)` sign scan for `d == 1`, an exact `O(m)` `i128` open-cone
//! intersection for `d == 2`, canonical axis / all-ones / sum-vector candidates
//! for `d >= 3`, and an exact rational Phase-I Simplex (Bland's rule) fallback.
//! The candidate order mirrors the frontend `IndexedDef` hyperplane solver so
//! the recursive and indexed wavefront paths certify identical normals.

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use zed_num::{Int, Rat};

/// Returns a primitive normal `n` with `n . d_k >= 1` for every `d_k`, or
/// `None` when no separating hyperplane exists (`0 in conv{d_k}`), a vector is
/// zero, or a vector length differs from `dims`.
#[must_use]
pub(crate) fn solve_normal(dims: usize, deps: &[Vec<i64>]) -> Option<Vec<i64>> {
    if dims == 0 {
        return None;
    }
    if deps.is_empty() {
        return Some(vec![1; dims]);
    }
    if deps
        .iter()
        .any(|d| d.len() != dims || d.iter().all(|&c| c == 0))
    {
        return None;
    }
    match dims {
        1 => solve_1d(deps),
        2 => solve_2d(deps),
        _ => solve_nd(dims, deps),
    }
}

fn solve_1d(deps: &[Vec<i64>]) -> Option<Vec<i64>> {
    let pos = deps.iter().any(|d| d[0] > 0);
    let neg = deps.iter().any(|d| d[0] < 0);
    match (pos, neg) {
        (true, false) => Some(vec![1]),
        (false, true) => Some(vec![-1]),
        _ => None,
    }
}

/// Exact `O(m)` 2D pointed-cone intersection: all `d_k` must lie in a strictly
/// pointed cone with extreme rays `(u, v)`; then `n = (v.y - u.y, u.x - v.x)`
/// satisfies `n . u = n . v = cross(u, v) >= 1` and hence `n . d_k >= 1`.
fn solve_2d(deps: &[Vec<i64>]) -> Option<Vec<i64>> {
    let mut u = (i128::from(deps[0][0]), i128::from(deps[0][1]));
    let mut v = u;
    for d_vec in deps.iter().skip(1) {
        let d = (i128::from(d_vec[0]), i128::from(d_vec[1]));
        let c_ud = cross2_cmp(u, d);
        let c_dv = cross2_cmp(d, v);
        if (c_ud == Ordering::Equal && dot2(u, d) < 0)
            || (c_dv == Ordering::Equal && dot2(v, d) < 0)
        {
            return None;
        }
        if cross2_cmp(u, v) == Ordering::Equal {
            match c_ud {
                Ordering::Greater => v = d,
                Ordering::Less => u = d,
                Ordering::Equal => {}
            }
            continue;
        }
        if c_ud != Ordering::Less && c_dv != Ordering::Less {
            continue;
        }
        if c_ud == Ordering::Less && c_dv == Ordering::Greater {
            u = d;
        } else if c_dv == Ordering::Less && c_ud == Ordering::Greater {
            v = d;
        } else {
            return None;
        }
    }
    extract_2d_normal(u, v, deps)
}

fn extract_2d_normal(u: (i128, i128), v: (i128, i128), deps: &[Vec<i64>]) -> Option<Vec<i64>> {
    const CANON_2D: [(i64, i64); 8] = [
        (1, 0),
        (0, 1),
        (-1, 0),
        (0, -1),
        (1, 1),
        (-1, 1),
        (1, -1),
        (-1, -1),
    ];
    for (nx, ny) in CANON_2D {
        if verify_normal(&[nx, ny], deps) {
            return Some(vec![nx, ny]);
        }
    }
    let raw = if cross2_cmp(u, v) == Ordering::Greater {
        (v.1 - u.1, u.0 - v.0)
    } else {
        u
    };
    let g = i128::try_from(gcd_u128(raw.0.unsigned_abs(), raw.1.unsigned_abs()).max(1)).ok()?;
    let n = vec![
        i64::try_from(raw.0 / g).ok()?,
        i64::try_from(raw.1 / g).ok()?,
    ];
    verify_normal(&n, deps).then_some(n)
}

fn solve_nd(dims: usize, deps: &[Vec<i64>]) -> Option<Vec<i64>> {
    if let Some(n) = canonical_nd_normal(dims, deps) {
        return Some(n);
    }
    let rays = normalized_unique_rays(deps);
    solve_simplex_nd(dims, &rays).filter(|n| verify_normal(n, deps))
}

fn canonical_nd_normal(dims: usize, deps: &[Vec<i64>]) -> Option<Vec<i64>> {
    let mut cand = vec![0i64; dims];
    for axis in 0..dims {
        for sign in [1i64, -1] {
            cand.fill(0);
            cand[axis] = sign;
            if verify_normal(&cand, deps) {
                return Some(cand);
            }
        }
    }
    for sign in [1i64, -1] {
        cand.fill(sign);
        if verify_normal(&cand, deps) {
            return Some(cand);
        }
    }
    let mut sums = vec![0i128; dims];
    for d in deps {
        for (s, &c) in sums.iter_mut().zip(d) {
            *s = s.saturating_add(i128::from(c));
        }
    }
    let g = sums
        .iter()
        .fold(0u128, |acc, &s| gcd_u128(acc, s.unsigned_abs()));
    let g = i128::try_from(g).ok().filter(|&g| g > 0)?;
    let n = sums
        .iter()
        .map(|&s| i64::try_from(s / g).ok())
        .collect::<Option<Vec<i64>>>()?;
    verify_normal(&n, deps).then_some(n)
}

/// Primitive (gcd-reduced) rays of `deps`, sorted and deduplicated.
fn normalized_unique_rays(deps: &[Vec<i64>]) -> Vec<Vec<i64>> {
    let mut out: Vec<Vec<i64>> = deps
        .iter()
        .map(|d| {
            let g = d
                .iter()
                .fold(0u64, |acc, &c| gcd_u64(acc, c.unsigned_abs()))
                .max(1);
            let g = i64::try_from(g).unwrap_or(1);
            d.iter().map(|&c| c / g).collect()
        })
        .collect();
    out.sort();
    out.dedup();
    out
}

/// Exact rational Simplex LP for `max t` s.t. `n . r_k - t >= 0`,
/// `n_j = p_j - q_j`, `sum (p_j + q_j) <= 1`, `0 <= t <= 1` (`p, q >= 0`).
fn solve_simplex_nd(dims: usize, rays: &[Vec<i64>]) -> Option<Vec<i64>> {
    let (n_vars, t_col, m_rows) = (2 * dims + 1, 2 * dims, rays.len() + 2);
    let total_cols = n_vars + m_rows;
    let rhs_col = total_cols;
    let mut tab = vec![vec![Rat::zero(); total_cols + 1]; m_rows + 1];
    let mut basis: Vec<usize> = (n_vars..total_cols).collect();
    for (k, ray) in rays.iter().enumerate() {
        for (j, &c) in ray.iter().enumerate() {
            let r = Rat::from_int(Int::from(c));
            tab[k][j] = r.neg();
            tab[k][dims + j] = r;
        }
        tab[k][t_col] = Rat::one();
        tab[k][n_vars + k] = Rat::one();
    }
    let norm_row = rays.len();
    tab[norm_row][..2 * dims].fill(Rat::one());
    tab[norm_row][n_vars + norm_row] = Rat::one();
    tab[norm_row][rhs_col] = Rat::one();
    let t_row = rays.len() + 1;
    tab[t_row][t_col] = Rat::one();
    tab[t_row][n_vars + t_row] = Rat::one();
    tab[t_row][rhs_col] = Rat::one();
    tab[m_rows][t_col] = Rat::one().neg();
    // Bland's rule terminates; the pivot cap is a deterministic refusal guard.
    let max_pivots = (m_rows + total_cols).saturating_mul(64).max(256);
    for _ in 0..max_pivots {
        let Some(enter) = (0..total_cols).find(|&c| tab[m_rows][c].is_negative()) else {
            break;
        };
        let leave = bland_leave_row(&tab, &basis, enter, m_rows, rhs_col)?;
        pivot_tableau(&mut tab, leave, enter);
        basis[leave] = enter;
    }
    if !tab[m_rows][rhs_col].is_positive() {
        return None;
    }
    let mut vals = vec![Rat::zero(); n_vars];
    for (r, &b_col) in basis.iter().enumerate() {
        if b_col < n_vars {
            vals[b_col] = tab[r][rhs_col].clone();
        }
    }
    let n_rats: Vec<Rat> = (0..dims).map(|j| vals[j].sub(&vals[dims + j])).collect();
    scale_rats_to_int_normal(&n_rats)
}

fn bland_leave_row(
    tab: &[Vec<Rat>],
    basis: &[usize],
    enter: usize,
    m_rows: usize,
    rhs_col: usize,
) -> Option<usize> {
    let mut best: Option<(usize, Rat)> = None;
    for r in 0..m_rows {
        if !tab[r][enter].is_positive() {
            continue;
        }
        let ratio = tab[r][rhs_col].div(&tab[r][enter]).ok()?;
        let replace = match &best {
            None => true,
            Some((br, best_rat)) => {
                ratio < *best_rat || (ratio == *best_rat && basis[r] < basis[*br])
            }
        };
        if replace {
            best = Some((r, ratio));
        }
    }
    best.map(|(r, _)| r)
}

fn pivot_tableau(tab: &mut [Vec<Rat>], leave: usize, enter: usize) {
    let piv = tab[leave][enter].clone();
    for cell in &mut tab[leave] {
        if !cell.is_zero()
            && let Ok(q) = cell.div(&piv)
        {
            *cell = q;
        }
    }
    let cols = tab[leave].len();
    for r in 0..tab.len() {
        if r == leave || tab[r][enter].is_zero() {
            continue;
        }
        let factor = tab[r][enter].clone();
        for c in 0..cols {
            let delta = factor.mul(&tab[leave][c]);
            tab[r][c] = tab[r][c].sub(&delta);
        }
    }
}

fn scale_rats_to_int_normal(rats: &[Rat]) -> Option<Vec<i64>> {
    let lcm_den = rats.iter().fold(Int::one(), |acc, r| acc.lcm(&r.den()));
    let mut scaled: Vec<Int> = Vec::with_capacity(rats.len());
    let mut g = Int::zero();
    for r in rats {
        let mult = lcm_den.div_floor(&r.den()).ok()?;
        let val = r.num().mul(&mult);
        g = g.gcd(&val.abs());
        scaled.push(val);
    }
    if g.is_zero() {
        return None;
    }
    scaled
        .into_iter()
        .map(|v| v.div_floor(&g).ok().and_then(|q| q.to_i64()))
        .collect()
}

/// Exact `n . d` in `i128` (`None` on overflow or length mismatch).
#[must_use]
pub(crate) fn dot_i128(normal: &[i64], dep: &[i64]) -> Option<i128> {
    if normal.len() != dep.len() {
        return None;
    }
    normal.iter().zip(dep).try_fold(0i128, |acc, (&a, &b)| {
        i128::from(a)
            .checked_mul(i128::from(b))
            .and_then(|p| acc.checked_add(p))
    })
}

/// Verifies `n . d_k >= 1` for every `d_k` (fail-closed on overflow/mismatch).
#[must_use]
pub(crate) fn verify_normal(normal: &[i64], deps: &[Vec<i64>]) -> bool {
    deps.iter()
        .all(|d| dot_i128(normal, d).is_some_and(|v| v >= 1))
}

/// Exact 2D cross-product sign: `|a.0 * b.1 - a.1 * b.0| <= 2^127 - 2^63`
/// for `i64`-bounded inputs, so the `i128` arithmetic is overflow-free.
const fn cross2_cmp(a: (i128, i128), b: (i128, i128)) -> Ordering {
    let lhs = a.0 * b.1;
    let rhs = a.1 * b.0;
    if lhs < rhs {
        Ordering::Less
    } else if lhs > rhs {
        Ordering::Greater
    } else {
        Ordering::Equal
    }
}

/// Exact 2D dot product sign proxy (`|a.0 b.0 + a.1 b.1| <= 2^127` for
/// `i64`-bounded inputs; saturates only beyond the representable range).
fn dot2(a: (i128, i128), b: (i128, i128)) -> i128 {
    (a.0 * b.0).saturating_add(a.1 * b.1)
}

pub(crate) const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

pub(crate) const fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}
