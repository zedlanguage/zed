//! General `d`-dimensional hyperplane wavefront acyclicity solver for
//! multi-dimensional `IndexedDef` recurrences (`design/03-04 §4.1–§4.2`).
//!
//! Given dependence vectors `d_k = p - p_src ∈ Z^d` (so reading `a[p + off]`
//! yields `d_k = -off`), finds an integer hyperplane normal `n ∈ Z^d` such that
//! `n · d_k >= 1` for every `k` — certifying a strict causal evaluation order
//! (`n · p_src < n · p`) in `O(m)` time for `d <= 2` and canonical `d >= 3`
//! stencils, with exact rational Phase-I Simplex (Bland's rule) for arbitrary
//! higher-dimensional cones.

#[path = "hyperplane_simplex.rs"]
mod hyperplane_simplex;

use std::cmp::Ordering;

use zed_hash::FastHashSet;
use zed_num::Int;

use self::hyperplane_simplex::solve_simplex_nd;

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
        let c_ud = cross2_cmp(u, d);
        let c_dv = cross2_cmp(d, v);
        let c_uv = cross2_cmp(u, v);

        if (c_ud == Ordering::Equal && dot2_cmp(u, d) == Ordering::Less)
            || (c_dv == Ordering::Equal && dot2_cmp(v, d) == Ordering::Less)
        {
            let other = if c_ud == Ordering::Equal && dot2_cmp(u, d) == Ordering::Less {
                u_idx
            } else {
                v_idx
            };
            return HyperplaneOutcome::Infeasible {
                conflict_reads: vec![other, idx],
            };
        }
        if c_uv == Ordering::Equal {
            if c_ud == Ordering::Greater {
                v = d;
                v_idx = idx;
            } else if c_ud == Ordering::Less {
                u = d;
                u_idx = idx;
            }
            continue;
        }
        if c_ud != Ordering::Less && c_dv != Ordering::Less {
            continue;
        }
        if c_ud == Ordering::Less && c_dv == Ordering::Greater {
            u = d;
            u_idx = idx;
        } else if c_dv == Ordering::Less && c_ud == Ordering::Greater {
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
        if dot2_cmp(n, u) == Ordering::Greater
            && dot2_cmp(n, v) == Ordering::Greater
            && verify_normal(&[nx, ny], deps)
        {
            return HyperplaneOutcome::Acyclic(HyperplaneWitness {
                normal: vec![nx, ny],
            });
        }
    }
    let raw = if cross2_cmp(u, v) == Ordering::Greater {
        (v.1 - u.1, u.0 - v.0)
    } else {
        u
    };
    let g = i128::try_from(gcd_u128(raw.0.unsigned_abs(), raw.1.unsigned_abs()).max(1)).ok();
    let nx = g.and_then(|d| i64::try_from(raw.0 / d).ok());
    let ny = g.and_then(|d| i64::try_from(raw.1 / d).ok());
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
    if let Ok(g_i128) = i128::try_from(g)
        && g_i128 > 0
        && let Some(n) = sums
            .iter()
            .map(|&s| i64::try_from(s / g_i128).ok())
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

/// Verifies `n · d_k >= 1` for every dependence vector in `deps` using checked
/// `i128` arithmetic with an exact arbitrary-precision [`Int`] fallback.
#[must_use]
pub fn verify_normal(normal: &[i64], deps: &[Vec<i64>]) -> bool {
    deps.iter().all(|d| {
        if d.len() != normal.len() {
            return false;
        }
        let mut acc = 0i128;
        for (&a, &b) in normal.iter().zip(d) {
            let Some(next) = i128::from(a)
                .checked_mul(i128::from(b))
                .and_then(|p| acc.checked_add(p))
            else {
                return dot_nd_exact_pos(normal, d);
            };
            acc = next;
        }
        acc >= 1
    })
}

fn dot_nd_exact_pos(normal: &[i64], dep: &[i64]) -> bool {
    let sum = normal.iter().zip(dep).fold(Int::zero(), |acc, (&a, &b)| {
        acc.add(&Int::from(a).mul(&Int::from(b)))
    });
    sum >= Int::from(1)
}

/// Exact 2D cross-product sign for `i64`-bounded `i128` vectors:
/// `a.0 * b.1, a.1 * b.0 ∈ [-2^126 + 2^63, 2^126]`, so
/// `|a.0 * b.1 - a.1 * b.0| <= 2^127 - 2^63 < i128::MAX` (provably overflow-free).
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

fn dot2_cmp(a: (i128, i128), b: (i128, i128)) -> Ordering {
    if let (Some(p1), Some(p2)) = (a.0.checked_mul(b.0), a.1.checked_mul(b.1))
        && let Some(sum) = p1.checked_add(p2)
    {
        return sum.cmp(&0);
    }
    let p1 = Int::from(a.0).mul(&Int::from(b.0));
    let p2 = Int::from(a.1).mul(&Int::from(b.1));
    p1.add(&p2).cmp(&Int::zero())
}

const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

#[cfg(test)]
mod slice_d4_cov_tests {
    use super::*;

    #[test]
    fn exact_overflow_fallbacks_and_length_mismatch() {
        assert!(!verify_normal(&[1, 0], &[vec![1]]));
        assert!(verify_normal(
            &[i64::MAX, i64::MAX, i64::MAX],
            &[vec![i64::MAX, i64::MAX, i64::MAX]]
        ));
        assert!(!verify_normal(
            &[i64::MAX, i64::MAX, i64::MAX],
            &[vec![-i64::MAX, -i64::MAX, -i64::MAX]]
        ));
        assert_eq!(
            dot2_cmp((i128::MAX / 2, i128::MAX / 2), (4, 4)),
            Ordering::Greater
        );
        assert_eq!(
            dot2_cmp((i128::MAX / 2, i128::MAX / 2), (-4, -4)),
            Ordering::Less
        );
        assert_eq!(
            dot2_cmp((i128::MAX / 2, -(i128::MAX / 2)), (4, 4)),
            Ordering::Equal
        );
    }
}
