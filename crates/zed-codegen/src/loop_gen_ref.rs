//! Pure sequential reference evaluators for all four [`crate::loop_gen::LoopExecPlan`]
//! strategies and body-bound [`LoopBodyProgram`] loops (`0` `unsafe`).

use std::collections::VecDeque;

use zed_rt::{CellOutcome, WavefrontError, edit_distance_memo_pull};

use crate::loop_gen::LoopGenError;
use crate::loop_gen_body::{LoopBodyKind, LoopBodyProgram};
use crate::loop_gen_body_ssa::eval_loop_body_ref;

#[inline]
pub(crate) fn check_stencil_threshold(
    val: i64,
    fail_threshold: Option<(i64, u32)>,
) -> CellOutcome<i64> {
    if let Some((lim, atom)) = fail_threshold
        && val > lim
    {
        CellOutcome::FailAtom(atom)
    } else {
        CellOutcome::Ok(val)
    }
}

#[inline]
pub(crate) fn combine_stencil_2d_vertical(
    horiz: i64,
    g: &[i64],
    rows: usize,
    cols: usize,
    r: usize,
    c: usize,
) -> i64 {
    let up = g[r.saturating_sub(1) * cols + c];
    let dn = g[(r + 1).min(rows - 1) * cols + c];
    let ctr = g[r * cols + c];
    horiz
        .wrapping_add(ctr.wrapping_mul(2))
        .wrapping_add(up)
        .wrapping_add(dn)
        / 8
}

/// Pure reference evaluator for `DirectRingBuffer` (`out[v] = prev1[v] + prev_k[v] + t + v + 1`)
/// with chronological negative boundary sentinels `sentinels` (ending at `frames[-1]`).
pub fn eval_direct_ring_ref(
    sentinels: &[Vec<i64>],
    lookback: u32,
    n_steps: usize,
) -> Result<Vec<i64>, LoopGenError> {
    let k = lookback as usize;
    if k == 0 || sentinels.len() < k || sentinels[0].is_empty() {
        return Err(LoopGenError::InvalidSpec {
            reason: "DirectRing requires >= lookback non-empty sentinel frames",
        });
    }
    let vars = sentinels[0].len();
    if sentinels.iter().any(|r| r.len() != vars) {
        return Err(LoopGenError::InvalidSpec {
            reason: "DirectRing sentinel rows must have uniform width",
        });
    }
    let mut ring: VecDeque<Vec<i64>> = sentinels[sentinels.len() - k..].iter().cloned().collect();
    for step in 0..n_steps {
        let mut next = vec![0i64; vars];
        if let (Some(p1), Some(pk)) = (ring.back(), ring.front()) {
            for v in 0..vars {
                next[v] = p1[v]
                    .wrapping_add(pk[v])
                    .wrapping_add(step as i64)
                    .wrapping_add((v + 1) as i64);
            }
        }
        ring.pop_front();
        ring.push_back(next);
    }
    Ok(ring.pop_back().unwrap_or_default())
}

/// Pure reference evaluator for a body-bound ZIR `DirectRing` loop.
pub fn eval_direct_ring_body_ref(
    body: &LoopBodyProgram,
    sentinels: &[Vec<i64>],
    lookback: u32,
    n_steps: usize,
) -> Result<Vec<i64>, LoopGenError> {
    if body.kind != LoopBodyKind::DirectRing {
        return Err(LoopGenError::InvalidSpec {
            reason: "expected DirectRing LoopBodyProgram",
        });
    }
    let k = lookback as usize;
    if k == 0 || sentinels.len() < k || sentinels[0].is_empty() {
        return Err(LoopGenError::InvalidSpec {
            reason: "DirectRing requires >= lookback non-empty sentinel frames",
        });
    }
    let vars = sentinels[0].len();
    if sentinels.iter().any(|r| r.len() != vars) {
        return Err(LoopGenError::InvalidSpec {
            reason: "DirectRing sentinel rows must have uniform width",
        });
    }
    let mut ring: VecDeque<Vec<i64>> = sentinels[sentinels.len() - k..].iter().cloned().collect();
    for step in 0..n_steps {
        let mut next = vec![0i64; vars];
        if let (Some(p1), Some(pk)) = (ring.back(), ring.front()) {
            for v in 0..vars {
                match eval_loop_body_ref(body, &[p1[v], pk[v], step as i64, v as i64])? {
                    CellOutcome::Ok(val) => next[v] = val,
                    CellOutcome::FailAtom(atom_id) => {
                        return Err(LoopGenError::Wavefront(WavefrontError::FailureAtom {
                            wave: step,
                            cell_idx: v,
                            atom_id,
                        }));
                    }
                }
            }
        }
        ring.pop_front();
        ring.push_back(next);
    }
    Ok(ring.pop_back().unwrap_or_default())
}

/// Pure sequential reference evaluator for Corpus `#26` 1D heat-diffusion stencil
/// across `steps` generations with deterministic leftmost failure-atom reporting.
pub fn eval_stencil_1d_ref(
    init: &[i64],
    weights: [i64; 3],
    divisor: i64,
    fail_threshold: Option<(i64, u32)>,
    steps: usize,
) -> Result<Vec<i64>, LoopGenError> {
    if init.is_empty() || divisor <= 0 {
        return Err(LoopGenError::InvalidSpec {
            reason: "1D stencil requires non-empty init and divisor >= 1",
        });
    }
    let len = init.len();
    let mut cur = init.to_vec();
    let mut next = vec![0i64; len];
    for wave in 0..steps {
        for i in 0..len {
            let lo = i.saturating_sub(1);
            let hi = (i + 1).min(len - 1);
            let num = cur[lo]
                .wrapping_mul(weights[0])
                .wrapping_add(cur[i].wrapping_mul(weights[1]))
                .wrapping_add(cur[hi].wrapping_mul(weights[2]));
            let val = num / divisor;
            match check_stencil_threshold(val, fail_threshold) {
                CellOutcome::Ok(v) => next[i] = v,
                CellOutcome::FailAtom(atom_id) => {
                    return Err(LoopGenError::Wavefront(WavefrontError::FailureAtom {
                        wave,
                        cell_idx: i,
                        atom_id,
                    }));
                }
            }
        }
        std::mem::swap(&mut cur, &mut next);
    }
    Ok(cur)
}

/// Pure reference evaluator for a body-bound ZIR 1D stencil loop.
pub fn eval_stencil_1d_body_ref(
    body: &LoopBodyProgram,
    init: &[i64],
    steps: usize,
) -> Result<Vec<i64>, LoopGenError> {
    if body.kind != LoopBodyKind::Stencil1D || init.is_empty() {
        return Err(LoopGenError::InvalidSpec {
            reason: "expected non-empty Stencil1D LoopBodyProgram",
        });
    }
    let len = init.len();
    let mut cur = init.to_vec();
    let mut next = vec![0i64; len];
    for wave in 0..steps {
        for i in 0..len {
            let lo = i.saturating_sub(1);
            let hi = (i + 1).min(len - 1);
            match eval_loop_body_ref(body, &[cur[lo], cur[i], cur[hi]])? {
                CellOutcome::Ok(v) => next[i] = v,
                CellOutcome::FailAtom(atom_id) => {
                    return Err(LoopGenError::Wavefront(WavefrontError::FailureAtom {
                        wave,
                        cell_idx: i,
                        atom_id,
                    }));
                }
            }
        }
        std::mem::swap(&mut cur, &mut next);
    }
    Ok(cur)
}

/// Pure reference evaluator for Corpus `#26` 2D heat-diffusion 5-point stencil.
pub fn eval_stencil_2d_ref(
    rows: usize,
    cols: usize,
    init: &[i64],
    steps: usize,
) -> Result<Vec<i64>, LoopGenError> {
    let Some(total) = rows.checked_mul(cols) else {
        return Err(LoopGenError::InvalidSpec {
            reason: "2D stencil dimensions overflow usize",
        });
    };
    if rows == 0 || cols == 0 || init.len() != total {
        return Err(LoopGenError::InvalidSpec {
            reason: "2D stencil dimensions do not match init buffer",
        });
    }
    let mut cur = init.to_vec();
    let mut next = vec![0i64; total];
    for _ in 0..steps {
        for r in 0..rows {
            for c in 0..cols {
                let up = r.saturating_sub(1);
                let dn = (r + 1).min(rows - 1);
                let lt = c.saturating_sub(1);
                let rt = (c + 1).min(cols - 1);
                let sum = cur[r * cols + c]
                    .wrapping_mul(4)
                    .wrapping_add(cur[up * cols + c])
                    .wrapping_add(cur[dn * cols + c])
                    .wrapping_add(cur[r * cols + lt])
                    .wrapping_add(cur[r * cols + rt]);
                next[r * cols + c] = sum / 8;
            }
        }
        std::mem::swap(&mut cur, &mut next);
    }
    Ok(cur)
}

/// Reference iterative top-down memoized pull DP for Corpus `#3` Levenshtein edit distance.
#[must_use]
pub fn eval_edit_distance_ref(a: &[u8], b: &[u8]) -> i64 {
    edit_distance_memo_pull(a, b)
}

/// Pure reference evaluator for a body-bound ZIR 2D wavefront DP loop.
pub fn eval_wavefront_2d_body_ref(
    body: &LoopBodyProgram,
    a: &[u8],
    b: &[u8],
) -> Result<i64, LoopGenError> {
    if body.kind != LoopBodyKind::Wavefront2D {
        return Err(LoopGenError::InvalidSpec {
            reason: "expected Wavefront2D LoopBodyProgram",
        });
    }
    let Some((rows, cols, total)) = a
        .len()
        .checked_add(1)
        .zip(b.len().checked_add(1))
        .and_then(|(r, c)| r.checked_mul(c).map(|t| (r, c, t)))
    else {
        return Err(LoopGenError::InvalidSpec {
            reason: "Wavefront2D grid dimensions overflow usize",
        });
    };
    let mut grid = vec![0i64; total];
    for r in 0..rows {
        for c in 0..cols {
            grid[r * cols + c] = if r == 0 {
                c as i64
            } else if c == 0 {
                r as i64
            } else {
                let up = grid[(r - 1) * cols + c];
                let left = grid[r * cols + (c - 1)];
                let diag = grid[(r - 1) * cols + (c - 1)];
                match eval_loop_body_ref(
                    body,
                    &[
                        i64::from(a[r - 1]),
                        i64::from(b[c - 1]),
                        up,
                        left,
                        diag,
                        r as i64,
                        c as i64,
                    ],
                )? {
                    CellOutcome::Ok(v) => v,
                    CellOutcome::FailAtom(atom_id) => {
                        return Err(LoopGenError::Wavefront(WavefrontError::FailureAtom {
                            wave: r + c,
                            cell_idx: r * cols + c,
                            atom_id,
                        }));
                    }
                }
            };
        }
    }
    Ok(grid[a.len() * cols + b.len()])
}

/// Pure sequential reference evaluator for `ParallelPatchUpdate` with deterministic
/// leftmost failure-atom reporting.
pub fn eval_parallel_patch_ref(
    input: &[i64],
    scale: i64,
    bias: i64,
    fail_on_val: Option<(i64, u32)>,
) -> Result<Vec<i64>, LoopGenError> {
    let mut out = Vec::with_capacity(input.len());
    for (idx, &v) in input.iter().enumerate() {
        if let Some((bad, atom)) = fail_on_val
            && v == bad
        {
            return Err(LoopGenError::Wavefront(WavefrontError::FailureAtom {
                wave: 0,
                cell_idx: idx,
                atom_id: atom,
            }));
        }
        out.push(v.wrapping_mul(scale).wrapping_add(bias));
    }
    Ok(out)
}

/// Pure sequential reference evaluator for a body-bound ZIR `ParallelPatch` loop.
pub fn eval_parallel_patch_body_ref(
    body: &LoopBodyProgram,
    input: &[i64],
) -> Result<Vec<i64>, LoopGenError> {
    if body.kind != LoopBodyKind::ParallelPatch {
        return Err(LoopGenError::InvalidSpec {
            reason: "expected ParallelPatch LoopBodyProgram",
        });
    }
    let mut out = Vec::with_capacity(input.len());
    for (idx, &v) in input.iter().enumerate() {
        match eval_loop_body_ref(body, &[v, idx as i64])? {
            CellOutcome::Ok(nv) => out.push(nv),
            CellOutcome::FailAtom(atom_id) => {
                return Err(LoopGenError::Wavefront(WavefrontError::FailureAtom {
                    wave: 0,
                    cell_idx: idx,
                    atom_id,
                }));
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod c3_cov_tests {
    use super::*;
    use crate::loop_gen_body::{BodyInst, LoopBodyKind, LoopBodyProgram, compute_loop_body_digest};

    #[test]
    fn eval_body_ref_failure_atom_paths() {
        let insts = vec![
            BodyInst::ConstInt(1),
            BodyInst::GuardFail {
                cond: 0,
                fail_on_true: true,
                atom_id: 9,
            },
        ];
        let zero = zed_hash::Digest([0; 32]);
        let d2 = compute_loop_body_digest(LoopBodyKind::Wavefront2D, 5, &insts, 0, true, zero);
        let b2 = LoopBodyProgram {
            kind: LoopBodyKind::Wavefront2D,
            param_count: 5,
            insts: insts.clone(),
            result_slot: 0,
            has_guard_fail: true,
            module_alpha_digest: zero,
            digest: d2,
        };
        assert!(eval_wavefront_2d_body_ref(&b2, b"ab", b"cd").is_err());
        let d1 = compute_loop_body_digest(LoopBodyKind::DirectRing, 1, &insts, 0, true, zero);
        let b1 = LoopBodyProgram {
            kind: LoopBodyKind::DirectRing,
            param_count: 1,
            insts,
            result_slot: 0,
            has_guard_fail: true,
            module_alpha_digest: zero,
            digest: d1,
        };
        assert!(eval_direct_ring_body_ref(&b1, &[vec![0]], 1, 2).is_err());
    }
}
