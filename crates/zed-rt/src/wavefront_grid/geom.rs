//! Reduced hyperplane geometry (`g = gcd(a, b)`, `a' = a/g`, `b' = b/g`) for
//! `O(1)` occupied-wave jumping and zero-waste coordinate enumeration,
//! plus deterministic heartbeat parallel slice evaluation.

use crate::heartbeat::{HeartbeatScheduler, WorkerCtx};
use crate::wavefront::{PAR_CELL_THRESHOLD, SkewSchedule2D};

/// Reduced hyperplane geometry `(a' = a / g, b' = b / g, g = gcd(a, b))` enabling
/// `O(1)` occupied-wave jumping and zero-waste coordinate enumeration.
#[derive(Clone, Copy)]
pub(crate) struct WaveGeom {
    rows: usize,
    cols: usize,
    pub(crate) g: u128,
    a: u128,
    b: u128,
    inv_a_mod_b: u128,
    max_w_prime: u128,
}

impl WaveGeom {
    pub(crate) fn new(rows: usize, cols: usize, schedule: SkewSchedule2D) -> Self {
        let a_raw = schedule.a as u128;
        let b_raw = schedule.b as u128;
        let g = gcd_u128(a_raw, b_raw);
        let a = a_raw / g;
        let b = b_raw / g;
        let inv_a_mod_b = if b == 1 { 0 } else { mod_inv_u128(a, b) };
        let max_w_prime = a * ((rows - 1) as u128) + b * ((cols - 1) as u128);
        Self {
            rows,
            cols,
            g,
            a,
            b,
            inv_a_mod_b,
            max_w_prime,
        }
    }

    fn row_bounds(self, w_prime: u128) -> (usize, usize) {
        let max_col = self.b * ((self.cols - 1) as u128);
        let r_min = if w_prime > max_col {
            (w_prime - max_col).div_ceil(self.a) as usize
        } else {
            0
        };
        let r_max = ((w_prime / self.a) as usize).min(self.rows - 1);
        (r_min, r_max)
    }

    fn col_bounds(self, w_prime: u128) -> (usize, usize) {
        let max_row = self.a * ((self.rows - 1) as u128);
        let c_min = if w_prime > max_row {
            (w_prime - max_row).div_ceil(self.b) as usize
        } else {
            0
        };
        let c_max = ((w_prime / self.b) as usize).min(self.cols - 1);
        (c_min, c_max)
    }

    fn first_matching_row(self, w_prime: u128, r_min: usize) -> usize {
        if self.b == 1 {
            return r_min;
        }
        let target = ((w_prime % self.b) * self.inv_a_mod_b) % self.b;
        let cur = (r_min as u128) % self.b;
        let delta = (target + self.b - cur) % self.b;
        r_min.saturating_add(delta as usize)
    }

    pub(crate) fn next_occupied_wave(self, w_cand: u128) -> Option<u128> {
        if w_cand > self.max_w_prime {
            return None;
        }
        let (r_min, r_max) = self.row_bounds(w_cand);
        if r_min > r_max {
            return (r_min < self.rows).then_some(self.a * (r_min as u128));
        }
        if self.b == 1 {
            return Some(w_cand);
        }
        let (c_min, c_max) = self.col_bounds(w_cand);
        if c_min > c_max {
            return (c_min < self.cols).then_some(self.b * (c_min as u128));
        }
        if self.a == 1 || self.first_matching_row(w_cand, r_min) <= r_max {
            return Some(w_cand);
        }
        let mut best: Option<u128> = None;
        if r_max + 1 < self.rows {
            best = Some(self.a * ((r_max + 1) as u128));
        }
        if c_max + 1 < self.cols {
            let cand = self.b * ((c_max + 1) as u128);
            best = Some(best.map_or(cand, |cur| cur.min(cand)));
        }
        let n = (r_max - r_min) as u128;
        let a_mod = self.a % self.b;
        let c0 =
            ((a_mod * ((r_min as u128) % self.b)) % self.b + self.b - (w_cand % self.b)) % self.b;
        let cand = w_cand + min_mod_residue(n, a_mod, c0, self.b);
        Some(best.map_or(cand, |cur| cur.min(cand)))
    }

    pub(crate) fn collect_wave_coords(self, w_prime: u128, out: &mut Vec<(usize, usize)>) {
        let (r_min, r_max) = self.row_bounds(w_prime);
        if r_min > r_max {
            return;
        }
        let step = self.b as usize;
        let mut r = self.first_matching_row(w_prime, r_min);
        while r <= r_max {
            let c = ((w_prime - self.a * (r as u128)) / self.b) as usize;
            out.push((r, c));
            match r.checked_add(step) {
                Some(next) => r = next,
                None => break,
            }
        }
    }
}

/// Computes `min_{0 <= x <= n} ((a * x + c) mod m)` in exact `O(log min(a, m - a))`
/// time and `O(1)` stack space via iterative Euclidean residue descent.
///
/// Precondition: `m >= 1`, `a < m`, `c < m`, and `m <= (1 << 63)` so intermediate
/// products stay strictly below `u128::MAX`.
fn min_mod_residue(mut n: u128, mut a: u128, mut c: u128, mut m: u128) -> u128 {
    let mut best = c;
    while n > 0 && a > 0 && best > 0 {
        if 2 * a <= m {
            let x1 = (m - c).div_ceil(a);
            if n < x1 {
                break;
            }
            let k = (n / m) * a + ((n % m) * a + c) / m;
            let a_next = (a - (m % a)) % a;
            let c_next = (c + a_next) % a;
            best = best.min(c_next);
            n = k - 1;
            m = a;
            a = a_next;
            c = c_next;
        } else {
            let d = m - a;
            if n <= c / d {
                best = best.min(c - n * d);
                break;
            }
            let v_end = ((a * (n % m)) % m + c) % m;
            best = best.min(v_end);
            let n1 = n + 1;
            let q = n1 / m;
            let r = n1 % m;
            let rd = r * d;
            let j = if rd > c {
                q * d + (rd - 1 - c) / m
            } else {
                (q - 1) * d + (m * d + rd - 1 - c) / m
            };
            let c_next = c % d;
            best = best.min(c_next);
            n = j;
            a = m % d;
            c = c_next;
            m = d;
        }
    }
    best
}

fn gcd_u128(mut x: u128, mut y: u128) -> u128 {
    while y != 0 {
        let r = x % y;
        x = y;
        y = r;
    }
    x
}

fn mod_inv_u128(a: u128, m: u128) -> u128 {
    let mut t = 0i128;
    let mut new_t = 1i128;
    let mut r = m as i128;
    let mut new_r = (a % m) as i128;
    while new_r != 0 {
        let q = r / new_r;
        (t, new_t) = (new_t, t - q * new_t);
        (r, new_r) = (new_r, r - q * new_r);
    }
    if t < 0 {
        (t + m as i128) as u128
    } else {
        t as u128
    }
}

/// Zero-allocation heartbeat work-stealing bisection over `out[0..]` starting at
/// logical index `base`, returning the lexicographically smallest `(cell_idx, atom_id)`
/// that failed across any worker schedule.
pub(crate) fn par_indexed_slice_mut<T, F>(
    sched: Option<&HeartbeatScheduler>,
    base: usize,
    out: &mut [T],
    f: &F,
) -> Option<(usize, u32)>
where
    T: Send,
    F: Fn(usize, &mut T) -> Option<u32> + Sync,
{
    if out.len() < PAR_CELL_THRESHOLD {
        return eval_indexed_seq(base, out, f);
    }
    match sched {
        Some(s) => s.scope(|ctx| par_indexed_ctx(ctx, base, out, f)),
        None => eval_indexed_seq(base, out, f),
    }
}

fn eval_indexed_seq<T, F>(base: usize, out: &mut [T], f: &F) -> Option<(usize, u32)>
where
    F: Fn(usize, &mut T) -> Option<u32>,
{
    let mut first_fail: Option<(usize, u32)> = None;
    for (off, slot) in out.iter_mut().enumerate() {
        if let Some(atom) = f(base + off, slot)
            && first_fail.is_none()
        {
            first_fail = Some((base + off, atom));
        }
    }
    first_fail
}

fn par_indexed_ctx<T, F>(
    ctx: &WorkerCtx<'_>,
    base: usize,
    slice: &mut [T],
    f: &F,
) -> Option<(usize, u32)>
where
    T: Send,
    F: Fn(usize, &mut T) -> Option<u32> + Sync,
{
    let mut stack: [Option<(usize, &mut [T])>; 64] = std::array::from_fn(|_| None);
    let mut top = 0usize;
    let mut cur_base = base;
    let mut cur = slice;
    let mut first_fail: Option<(usize, u32)> = None;

    loop {
        if cur.len() <= 1 {
            if let Some(item) = cur.first_mut()
                && let Some(atom) = f(cur_base, item)
            {
                first_fail = merge_first_fail(first_fail, Some((cur_base, atom)));
            }
            if top == 0 {
                return first_fail;
            }
            top -= 1;
            if let Some((nb, ns)) = stack[top].take() {
                cur_base = nb;
                cur = ns;
            }
        } else {
            let mid = cur.len() / 2;
            let (left, right) = std::mem::take(&mut cur).split_at_mut(mid);
            if ctx.should_promote() {
                let (lf, rf) = ctx.join_forced_promote(
                    |c| par_indexed_ctx(c, cur_base, left, f),
                    |c| par_indexed_ctx(c, cur_base + mid, right, f),
                );
                first_fail = merge_first_fail(first_fail, merge_first_fail(lf, rf));
                if top == 0 {
                    return first_fail;
                }
                top -= 1;
                if let Some((nb, ns)) = stack[top].take() {
                    cur_base = nb;
                    cur = ns;
                }
            } else {
                stack[top] = Some((cur_base + mid, right));
                top += 1;
                cur = left;
            }
        }
    }
}

#[inline]
pub(crate) fn merge_first_fail(
    a: Option<(usize, u32)>,
    b: Option<(usize, u32)>,
) -> Option<(usize, u32)> {
    match (a, b) {
        (Some(x), Some(y)) => Some(if x.0 <= y.0 { x } else { y }),
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn skew_geom_empty_wave_boundary_and_merge_order() {
        assert_eq!(merge_first_fail(Some((10, 1)), Some((3, 2))), Some((3, 2)));
        assert_eq!(merge_first_fail(Some((2, 1)), Some((9, 2))), Some((2, 1)));
        let s1 = SkewSchedule2D {
            a: 5,
            b: 3,
            min_wave_step: 1,
            tile_rows: 1,
            tile_cols: 1,
        };
        let g1 = WaveGeom::new(3, 10, s1);
        let mut coords = Vec::new();
        g1.collect_wave_coords(1_000, &mut coords);
        assert!(coords.is_empty());
        assert_eq!(g1.next_occupied_wave(5 * 2 + 3 * 9 + 1), None);
        assert_eq!(g1.next_occupied_wave(5 * 2 + 3 * 9), Some(37));
        assert!(g1.next_occupied_wave(5 * 2 + 3 * 8 + 1).is_some());

        let s2 = SkewSchedule2D {
            a: 3,
            b: 5,
            min_wave_step: 1,
            tile_rows: 1,
            tile_cols: 1,
        };
        let g2 = WaveGeom::new(10, 3, s2);
        assert_eq!(g2.next_occupied_wave(3 * 9 + 5 * 2 + 1), None);
        assert_eq!(g2.next_occupied_wave(3 * 9 + 5 * 2), Some(37));
        assert!(g2.next_occupied_wave(3 * 8 + 5 * 2 + 1).is_some());
    }

    #[test]
    fn min_mod_residue_matches_brute_force_and_coprime_wave_jumps() {
        for m in 2u128..=29 {
            for a in 0..m {
                for c in 0..m {
                    for n in [0u128, 1, 2, 3, 5, 11, 23, 47] {
                        let expected = (0..=n).map(|x| (a * x + c) % m).min().unwrap();
                        assert_eq!(
                            min_mod_residue(n, a, c, m),
                            expected,
                            "mismatch for n={n}, a={a}, c={c}, m={m}"
                        );
                    }
                }
            }
        }
        // Verify exact `next_occupied_wave` parity with brute force on coprime `(a, b)` grids.
        for (rows, cols, a, b) in [
            (17usize, 13usize, 11i64, 7i64),
            (19, 23, 1_000_003, 1_000_507),
        ] {
            let sched = SkewSchedule2D {
                a,
                b,
                min_wave_step: 1,
                tile_rows: 1,
                tile_cols: 1,
            };
            let geom = WaveGeom::new(rows, cols, sched);
            let mut waves: Vec<u128> = Vec::with_capacity(rows * cols);
            for r in 0..rows {
                for c in 0..cols {
                    waves.push(geom.a * (r as u128) + geom.b * (c as u128));
                }
            }
            waves.sort_unstable();
            waves.dedup();
            let mut got = Vec::new();
            let mut w = 0u128;
            while let Some(next_w) = geom.next_occupied_wave(w) {
                got.push(next_w);
                w = next_w + 1;
            }
            assert_eq!(got, waves);
        }
    }
}
