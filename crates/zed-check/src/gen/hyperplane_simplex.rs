//! Exact rational Phase-I Simplex solver (Bland's rule) for `d >= 3`
//! hyperplane wavefront separation backing [`super::hyperplane`].

use zed_num::{Int, Rat};

/// Exact rational Simplex LP solver for `max t` s.t. `n · r_k - t >= 0`,
/// `n_j = p_j - q_j`, `sum (p_j + q_j) <= 1`, `0 <= t <= 1`.
pub(super) fn solve_simplex_nd(dims: usize, rays: &[Vec<i64>]) -> Option<Vec<i64>> {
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
