//! Exact falling-factorial Stirling residue decision procedure for universal
//! integer congruences `p(x) mod m == c` (`design/04-06 §3`, Rung 2 item 3).
//!
//! Any multivariate integer polynomial `P(x) = p(x) - c` expands uniquely in the
//! falling-factorial basis `sum_kappa c_kappa * prod_i x_i^{(kappa_i)}` via
//! Stirling numbers of the second kind `S(n, k)`. By the finite-difference
//! divisibility theorem, `m | P(x)` for all `x in Z^k` iff
//! `m | (c_kappa * prod_i kappa_i!)` for every multi-index `kappa`.
//! On failure, any minimal violating multi-index `kappa*` yields an exact
//! concrete refutation witness `x = kappa*` in the box `0..=kappa*`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::SymId;
use zed_num::Int;

/// Maximum per-variable degree supported before structural refusal (`anti-blowup`).
pub(crate) const MAX_STIRLING_DEGREE: u32 = 16;

/// Canonical multivariate sparse polynomial over `Int`:
/// monomial is sorted `(SymId::raw, exp > 0)` pairs.
pub(crate) type Monomial = Vec<(u32, u32)>;
pub(crate) type SparsePoly = BTreeMap<Monomial, Int>;

/// Result of the exact falling-factorial Stirling congruence test.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StirlingCongruenceResult {
    /// Universally proved: `m | (p(x) - c)` for every integer assignment `x`.
    Proved,
    /// Universally refuted with an exact minimal witness in `0..=kappa*`.
    Refuted {
        /// Concrete integer assignments `(var, value)` falsifying `p(x) mod m == c`.
        witness: Vec<(SymId, Int)>,
    },
    /// Exceeded deterministic degree or work ceiling `W`.
    ExceedsBound,
}

/// Computes the exact Stirling number of the second kind `S(n, k)` iteratively
/// using exact `zed_num::Int` arithmetic.
#[must_use]
pub fn stirling_second_kind(n: u32, k: u32) -> Int {
    if n == 0 && k == 0 {
        return Int::one();
    }
    if k == 0 || k > n {
        return Int::zero();
    }
    let ku = k as usize;
    let mut row = vec![Int::zero(); ku + 1];
    row[0] = Int::one();
    for _step in 1..=n {
        for j in (1..=ku).rev() {
            let scaled = row[j].mul(&Int::from(j as i64));
            row[j] = scaled.add(&row[j - 1]);
        }
        row[0] = Int::zero();
    }
    row[ku].clone()
}

/// Precomputes the lower-triangular table `table[n][k] = S(n, k)` for `0 <= k <= n <= max_deg`.
fn stirling_table(max_deg: u32) -> Vec<Vec<Int>> {
    let md = max_deg as usize;
    let mut table = Vec::with_capacity(md + 1);
    table.push(vec![Int::one()]);
    for n in 1..=md {
        let mut row = vec![Int::zero(); n + 1];
        for k in 1..=n {
            let prev_same = if k < n {
                table[n - 1][k].mul(&Int::from(k as i64))
            } else {
                Int::zero()
            };
            row[k] = prev_same.add(&table[n - 1][k - 1]);
        }
        table.push(row);
    }
    table
}

fn factorial_table(max_deg: u32) -> Vec<Int> {
    let md = max_deg as usize;
    let mut facs = Vec::with_capacity(md + 1);
    facs.push(Int::one());
    for i in 1..=md {
        let next = facs[i - 1].mul(&Int::from(i as i64));
        facs.push(next);
    }
    facs
}

/// Decides whether `p(x) mod m == c` holds universally over all integers `x`
/// for `m > 0`, returning either `Proved`, `Refuted { witness }` in `0..=kappa*`,
/// or `ExceedsBound` when degree or expansion work exceeds `work_bound`.
#[must_use]
pub fn decide_stirling_congruence(
    poly: &SparsePoly,
    modulus: &Int,
    expected_rem: &Int,
    var_syms: &[SymId],
    work_bound: u64,
) -> StirlingCongruenceResult {
    if *modulus <= Int::zero() {
        return StirlingCongruenceResult::ExceedsBound;
    }
    // Euclidean remainder lies strictly in `0..m`; any `c` outside `[0, m)` fails at `0`.
    if *expected_rem < Int::zero() || expected_rem >= modulus {
        let witness = var_syms.iter().map(|&v| (v, Int::zero())).collect();
        return StirlingCongruenceResult::Refuted { witness };
    }

    // Shift constant term: `P(x) = p(x) - c`.
    let mut shifted = poly.clone();
    subtract_const(&mut shifted, expected_rem);

    let mut max_deg = 0u32;
    for mono in shifted.keys() {
        for &(_, exp) in mono {
            if exp > MAX_STIRLING_DEGREE {
                return StirlingCongruenceResult::ExceedsBound;
            }
            if exp > max_deg {
                max_deg = exp;
            }
        }
    }

    let s_tbl = stirling_table(max_deg);
    let f_tbl = factorial_table(max_deg);
    let Some(ff_coeffs) = expand_falling_factorial(&shifted, &s_tbl, work_bound) else {
        return StirlingCongruenceResult::ExceedsBound;
    };

    // Collect every violating multi-index `kappa` where `m` does not divide `c_kappa * prod(kappa_i!)`.
    let mut violators: Vec<&Monomial> = Vec::new();
    for (kappa, coeff) in &ff_coeffs {
        if coeff.is_zero() {
            continue;
        }
        let mut prod = coeff.clone();
        for &(_, k) in kappa {
            prod = prod.mul(&f_tbl[k as usize]);
        }
        let rem_is_zero = prod
            .rem_euclid(modulus)
            .map(|r| r.is_zero())
            .unwrap_or(false);
        if !rem_is_zero {
            violators.push(kappa);
        }
    }

    if violators.is_empty() {
        return StirlingCongruenceResult::Proved;
    }

    // Pick a total-degree-minimal violating multi-index `kappa*` (guaranteed componentwise minimal!).
    let mut best = violators[0];
    let mut best_deg: u64 = total_degree(best);
    for &cand in &violators[1..] {
        let d = total_degree(cand);
        if d < best_deg || (d == best_deg && cand < best) {
            best = cand;
            best_deg = d;
        }
    }

    let witness = build_witness(best, var_syms);
    StirlingCongruenceResult::Refuted { witness }
}

fn subtract_const(poly: &mut SparsePoly, c: &Int) {
    if c.is_zero() {
        return;
    }
    let empty = Vec::new();
    let next = match poly.get(&empty) {
        Some(prev) => prev.sub(c),
        None => c.neg(),
    };
    if next.is_zero() {
        poly.remove(&empty);
    } else {
        poly.insert(empty, next);
    }
}

fn expand_falling_factorial(
    poly: &SparsePoly,
    s_tbl: &[Vec<Int>],
    work_bound: u64,
) -> Option<SparsePoly> {
    let mut out: SparsePoly = BTreeMap::new();
    let mut work: u64 = 0;

    for (mono, coeff) in poly {
        if coeff.is_zero() {
            continue;
        }
        // Iteratively build Cartesian expansion of `prod_i sum_{k=1..=e_i} S(e_i, k) x_i^{(k)}`.
        let mut cur: Vec<(Monomial, Int)> = vec![(Vec::new(), coeff.clone())];
        for &(var_raw, exp) in mono {
            let e = exp as usize;
            let next_cap = cur.len().checked_mul(e)?;
            work = work.saturating_add(next_cap as u64);
            if work > work_bound {
                return None;
            }
            let mut next = Vec::with_capacity(next_cap);
            for (prefix, c_acc) in &cur {
                for (k, s_val) in s_tbl[e].iter().enumerate().skip(1) {
                    if s_val.is_zero() {
                        continue;
                    }
                    let mut m = prefix.clone();
                    m.push((var_raw, k as u32));
                    next.push((m, c_acc.mul(s_val)));
                }
            }
            cur = next;
        }

        for (kappa, delta) in cur {
            let updated = match out.get(&kappa) {
                Some(prev) => prev.add(&delta),
                None => delta,
            };
            if updated.is_zero() {
                out.remove(&kappa);
            } else {
                out.insert(kappa, updated);
                if (out.len() as u64) > work_bound {
                    return None;
                }
            }
        }
    }
    Some(out)
}

fn total_degree(mono: &Monomial) -> u64 {
    mono.iter().map(|&(_, e)| u64::from(e)).sum()
}

fn build_witness(kappa: &Monomial, var_syms: &[SymId]) -> Vec<(SymId, Int)> {
    let mut out = Vec::with_capacity(var_syms.len().max(kappa.len()));
    for &sym in var_syms {
        let val = kappa
            .iter()
            .find(|&&(raw, _)| raw == sym.raw())
            .map_or_else(Int::zero, |&(_, k)| Int::from(i64::from(k)));
        out.push((sym, val));
    }
    for &(raw, k) in kappa {
        if !out.iter().any(|(s, _)| s.raw() == raw)
            && let Some(sym) = SymId::from_index(raw as usize)
        {
            out.push((sym, Int::from(i64::from(k))));
        }
    }
    out
}
