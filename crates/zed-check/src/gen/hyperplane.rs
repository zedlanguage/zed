//! General `d`-dimensional hyperplane wavefront acyclicity solver for
//! multi-dimensional `IndexedDef` recurrences (`design/03-04 §4.1–§4.2`).
//!
//! Given dependence vectors `d_k = p - p_src ∈ Z^d` (so reading `a[p + off]`
//! yields `d_k = -off`), finds an integer hyperplane normal `n ∈ Z^d` such that
//! `n · d_k >= 1` for every `k` — certifying a strict causal evaluation order
//! (`n · p_src < n · p`) in `O(m)` time for `d <= 2` and canonical `d >= 3`
//! stencils, with exact rational Phase-I Simplex (Bland's rule) for arbitrary
//! higher-dimensional cones.

use zed_hash::FastHashSet;
use zed_num::{Int, Rat};

/// Certified integer hyperplane wavefront normal `n ∈ Z^d` satisfying
/// `n · d_k >= 1` for every dependence vector `d_k = p - p_src`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HyperplaneWitness {
    /// Primitive integer normal vector `n ∈ Z^d`.
    pub normal: Vec<i64>,
}

/// Exact outcome of `d`-dimensional hyperplane wavefront acyclicity analysis.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HyperplaneOutcome {
    /// Certified acyclic under wavefront normal `n`.
    Acyclic(HyperplaneWitness),
    /// Direct zero-offset self-cycle (`d_k == 0`) at `read_idx`.
    ZeroSelfCycle {
        /// Index of the offending self-read.
        read_idx: usize,
    },
    /// No separating hyperplane exists (`0 ∈ conv{d_k}` — cyclic recurrence).
    Infeasible {
        /// Indices of reads witnessing the infeasibility.
        conflict_reads: Vec<usize>,
    },
}

/// Solves `∃ n ∈ Z^d : ∀ k, n · d_k >= 1` fail-closed for `d`-dimensional
/// dependence vectors `deps` (`d_k = p - p_src = -offset_k`).
#[must_use]
pub fn solve_hyperplane_wavefront(dims: usize, deps: &[Vec<i64>]) -> HyperplaneOutcome {
    if dims == 0 {
        return HyperplaneOutcome::Infeasible {
            conflict_reads: Vec::new(),
        };
    }
    if deps.is_empty() {
        return HyperplaneOutcome::Acyclic(HyperplaneWitness {
            normal: vec![1; dims],
        });
    }
    for (idx, d) in deps.iter().enumerate() {
        if d.len() != dims {
            return HyperplaneOutcome::Infeasible {
                conflict_reads: vec![idx],
            };
        }
        if d.iter().all(|&c| c == 0) {
            return HyperplaneOutcome::ZeroSelfCycle { read_idx: idx };
        }
    }
    match dims {
        1 => solve_1d(deps),
        2 => solve_2d(deps),
        _ => solve_nd(dims, deps),
    }
}

fn solve_1d(deps: &[Vec<i64>]) -> HyperplaneOutcome {
    let mut first_pos: Option<usize> = None;
    let mut first_neg: Option<usize> = None;
    for (idx, d) in deps.iter().enumerate() {
        if d[0] > 0 {
            first_pos.get_or_insert(idx);
        } else {
            first_neg.get_or_insert(idx);
        }
        if let (Some(p), Some(n)) = (first_pos, first_neg) {
            return HyperplaneOutcome::Infeasible {
                conflict_reads: vec![p, n],
            };
        }
    }
    let dir = if first_pos.is_some() { 1 } else { -1 };
    HyperplaneOutcome::Acyclic(HyperplaneWitness { normal: vec![dir] })
}

/// Exact `O(m)` 2D open-half-plane cone intersection using `i128` cross products.
///
/// A common `n ∈ Z^2` with `n · d_k >= 1` exists iff all nonzero `d_k` lie in a
/// strictly pointed cone spanned by extreme rays `(u, v)` with `cross(u, v) >= 0`
/// and no antiparallel pair. When `cross(u, v) > 0`, `n = (v.y - u.y, u.x - v.x)`
/// satisfies `n · u = n · v = cross(u, v) >= 1` and therefore `n · d_k >= 1` for
/// every `d_k` in the cone.
fn solve_2d(deps: &[Vec<i64>]) -> HyperplaneOutcome {
    let mut u = (i128::from(deps[0][0]), i128::from(deps[0][1]));
    let mut u_idx = 0usize;
    let mut v = u;
    let mut v_idx = 0usize;

    for (idx, d_vec) in deps.iter().enumerate().skip(1) {
        let d = (i128::from(d_vec[0]), i128::from(d_vec[1]));
        let c_ud = cross2(u, d);
        let c_dv = cross2(d, v);
        let c_uv = cross2(u, v);

        if (c_ud == 0 && dot2(u, d) < 0) || (c_dv == 0 && dot2(v, d) < 0) {
            let other = if c_ud == 0 && dot2(u, d) < 0 {
                u_idx
            } else {
                v_idx
            };
            return HyperplaneOutcome::Infeasible {
                conflict_reads: vec![other, idx],
            };
        }
        if c_uv == 0 {
            if c_ud > 0 {
                v = d;
                v_idx = idx;
            } else if c_ud < 0 {
                u = d;
                u_idx = idx;
            }
            continue;
        }
        if c_ud >= 0 && c_dv >= 0 {
            continue;
        }
        if c_ud < 0 && c_dv > 0 {
            u = d;
            u_idx = idx;
        } else if c_dv < 0 && c_ud > 0 {
            v = d;
            v_idx = idx;
        } else {
            return HyperplaneOutcome::Infeasible {
                conflict_reads: vec![u_idx, v_idx, idx],
            };
        }
    }

    extract_2d_normal(u, v, u_idx, v_idx, deps)
}

fn extract_2d_normal(
    u: (i128, i128),
    v: (i128, i128),
    u_idx: usize,
    v_idx: usize,
    deps: &[Vec<i64>],
) -> HyperplaneOutcome {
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
        let n = (i128::from(nx), i128::from(ny));
        if dot2(n, u) >= 1 && dot2(n, v) >= 1 && verify_normal(&[nx, ny], deps) {
            return HyperplaneOutcome::Acyclic(HyperplaneWitness {
                normal: vec![nx, ny],
            });
        }
    }
    let raw = if cross2(u, v) > 0 {
        (v.1 - u.1, u.0 - v.0)
    } else {
        u
    };
    let g = gcd_u128(raw.0.unsigned_abs(), raw.1.unsigned_abs()).max(1);
    let nx = i64::try_from(raw.0 / g as i128).ok();
    let ny = i64::try_from(raw.1 / g as i128).ok();
    if let (Some(nx), Some(ny)) = (nx, ny)
        && verify_normal(&[nx, ny], deps)
    {
        return HyperplaneOutcome::Acyclic(HyperplaneWitness {
            normal: vec![nx, ny],
        });
    }
    HyperplaneOutcome::Infeasible {
        conflict_reads: vec![u_idx, v_idx],
    }
}

fn solve_nd(dims: usize, deps: &[Vec<i64>]) -> HyperplaneOutcome {
    if let Some(w) = try_canonical_nd_normals(dims, deps) {
        return HyperplaneOutcome::Acyclic(w);
    }
    let unique_rays = deduplicate_normalized_rays(deps);
    if let Some(normal) = solve_simplex_nd(dims, &unique_rays)
        && verify_normal(&normal, deps)
    {
        return HyperplaneOutcome::Acyclic(HyperplaneWitness { normal });
    }
    HyperplaneOutcome::Infeasible {
        conflict_reads: (0..deps.len().min(dims + 1)).collect(),
    }
}

fn try_canonical_nd_normals(dims: usize, deps: &[Vec<i64>]) -> Option<HyperplaneWitness> {
    let mut cand = vec![0i64; dims];
    for axis in 0..dims {
        for sign in [1i64, -1] {
            cand.fill(0);
            cand[axis] = sign;
            if verify_normal(&cand, deps) {
                return Some(HyperplaneWitness { normal: cand });
            }
        }
    }
    for sign in [1i64, -1] {
        cand.fill(sign);
        if verify_normal(&cand, deps) {
            return Some(HyperplaneWitness { normal: cand });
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
    if g > 0
        && let Some(n) = sums
            .iter()
            .map(|&s| i64::try_from(s / g as i128).ok())
            .collect::<Option<Vec<i64>>>()
        && verify_normal(&n, deps)
    {
        return Some(HyperplaneWitness { normal: n });
    }
    None
}

fn deduplicate_normalized_rays(deps: &[Vec<i64>]) -> Vec<Vec<i64>> {
    let mut seen: FastHashSet<Vec<i64>> = FastHashSet::default();
    let mut out = Vec::new();
    for d in deps {
        let g = d
            .iter()
            .fold(0u128, |acc, &c| gcd_u128(acc, i128::from(c).unsigned_abs()))
            .max(1) as i128;
        let ray: Vec<i64> = d
            .iter()
            .map(|&c| i64::try_from(i128::from(c) / g).unwrap_or(c))
            .collect();
        if seen.insert(ray.clone()) {
            out.push(ray);
        }
    }
    out
}

/// Exact rational Simplex LP solver for `max t` s.t. `n · r_k - t >= 0`,
/// `n_j = p_j - q_j`, `sum (p_j + q_j) <= 1`, `0 <= t <= 1`.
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

    let max_pivots = (m_rows + total_cols).saturating_mul(64).max(256);
    for _ in 0..max_pivots {
        // Bland's rule: smallest column index with strictly negative reduced cost.
        let Some(enter) = (0..total_cols).find(|&c| tab[m_rows][c].is_negative()) else {
            break;
        };
        let mut best_row: Option<(usize, Rat)> = None;
        for r in 0..m_rows {
            if tab[r][enter].is_positive() {
                let ratio = tab[r][rhs_col].div(&tab[r][enter]).ok()?;
                let replace = match &best_row {
                    None => true,
                    Some((br, best_rat)) => {
                        ratio < *best_rat || (ratio == *best_rat && basis[r] < basis[*br])
                    }
                };
                if replace {
                    best_row = Some((r, ratio));
                }
            }
        }
        let (leave, _) = best_row?;
        pivot_tableau(&mut tab, leave, enter);
        basis[leave] = enter;
    }

    let opt_t = &tab[m_rows][rhs_col];
    if !opt_t.is_positive() {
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
    let mut lcm_den = 1u128;
    for r in rats {
        let d = r.den().to_i128()?.unsigned_abs().max(1);
        let g = gcd_u128(lcm_den, d).max(1);
        lcm_den = lcm_den.checked_mul(d / g)?;
    }
    let mut scaled: Vec<i128> = Vec::with_capacity(rats.len());
    let mut g = 0u128;
    for r in rats {
        let num = r.num().to_i128()?;
        let den = r.den().to_i128()?;
        let val = num.checked_mul((lcm_den / den.unsigned_abs()) as i128)?;
        g = gcd_u128(g, val.unsigned_abs());
        scaled.push(val);
    }
    if g == 0 {
        return None;
    }
    scaled
        .into_iter()
        .map(|v| i64::try_from(v / g as i128).ok())
        .collect()
}

/// One loop level in a certified signed-axis nested-loop wavefront schedule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedAxisStep {
    /// Source axis index in `0..dims`.
    pub axis: usize,
    /// `false` for ascending `lo..=hi`; `true` for descending `hi..=lo`.
    pub descending: bool,
}

/// Computes an exact `O(d^2 * m)` signed-axis loop schedule satisfying every
/// dependence vector `d_k = p - p_src` while respecting `(outer, inner)`
/// binder edges in `must_precede`. Returns `None` on cycles or oblique cones.
#[must_use]
pub fn solve_signed_axis_schedule(
    dims: usize,
    deps: &[Vec<i64>],
    must_precede: &[(usize, usize)],
) -> Option<Vec<SignedAxisStep>> {
    if dims == 0
        || deps
            .iter()
            .any(|d| d.len() != dims || d.iter().all(|&c| c == 0))
    {
        return None;
    }
    let (mut used, mut active, mut out) = (
        vec![false; dims],
        (0..deps.len()).collect::<Vec<_>>(),
        Vec::with_capacity(dims),
    );
    let can_pick =
        |ax: usize, u: &[bool]| !u[ax] && must_precede.iter().all(|&(a, b)| b != ax || u[a]);
    while out.len() < dims {
        let (ax, descending) = if active.is_empty() {
            ((0..dims).find(|&ax| can_pick(ax, &used))?, false)
        } else if let Some(hit) = pick_resolving_axis(dims, deps, &active, &used, &can_pick) {
            hit
        } else {
            let unblocker = (0..dims).find(|&ax| {
                can_pick(ax, &used)
                    && active.iter().all(|&idx| deps[idx][ax] == 0)
                    && must_precede.iter().any(|&(a, _)| a == ax)
            })?;
            (unblocker, false)
        };
        used[ax] = true;
        out.push(SignedAxisStep {
            axis: ax,
            descending,
        });
        active.retain(|&idx| deps[idx][ax] == 0);
    }
    Some(out)
}

fn pick_resolving_axis(
    dims: usize,
    deps: &[Vec<i64>],
    active: &[usize],
    used: &[bool],
    can_pick: &impl Fn(usize, &[bool]) -> bool,
) -> Option<(usize, bool)> {
    for descending in [false, true] {
        let sign = if descending { -1i128 } else { 1i128 };
        for ax in 0..dims {
            if !can_pick(ax, used) {
                continue;
            }
            let all_nonneg = active.iter().all(|&i| sign * i128::from(deps[i][ax]) >= 0);
            let any_pos = active.iter().any(|&i| sign * i128::from(deps[i][ax]) > 0);
            if all_nonneg && any_pos {
                return Some((ax, descending));
            }
        }
    }
    None
}

/// Verifies `n · d_k >= 1` for every dependence vector in `deps` using exact `i128`.
#[must_use]
pub fn verify_normal(normal: &[i64], deps: &[Vec<i64>]) -> bool {
    deps.iter().all(|d| {
        d.len() == normal.len()
            && normal
                .iter()
                .zip(d)
                .fold(0i128, |acc, (&a, &b)| acc + i128::from(a) * i128::from(b))
                >= 1
    })
}

#[inline]
const fn cross2(a: (i128, i128), b: (i128, i128)) -> i128 {
    a.0 * b.1 - a.1 * b.0
}

#[inline]
const fn dot2(a: (i128, i128), b: (i128, i128)) -> i128 {
    a.0 * b.0 + a.1 * b.1
}

const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}
