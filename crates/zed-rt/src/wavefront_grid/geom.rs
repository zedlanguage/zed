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
        if r_max - r_min <= c_max - c_min {
            for r in r_min..=r_max {
                let rem = w_cand - self.a * (r as u128);
                let c_next = rem.div_ceil(self.b);
                if c_next < self.cols as u128 {
                    let cand = self.a * (r as u128) + self.b * c_next;
                    best = Some(best.map_or(cand, |cur| cur.min(cand)));
                }
            }
        } else {
            for c in c_min..=c_max {
                let rem = w_cand - self.b * (c as u128);
                let r_next = rem.div_ceil(self.a);
                if r_next < self.rows as u128 {
                    let cand = self.a * r_next + self.b * (c as u128);
                    best = Some(best.map_or(cand, |cur| cur.min(cand)));
                }
            }
        }
        best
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
}
