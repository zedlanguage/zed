//! Executable reference semantics of a lowered [`QuantKernelPlan`]: the fused
//! block-tiled unpack-in-register micro-kernel and the unfused scalar
//! reference (full dequantization into an `O(rows * cols)` buffer followed by
//! a scalar matrix-vector product).

#![forbid(unsafe_code)]

use zed_zir::ml_kernel::{QuantKernelPlan, ReductionOrder};

use crate::fold_plan_exec::reduce_canonical_tree;

/// Row-major block-quantized matrix operand.
#[derive(Clone, Copy, Debug)]
pub struct QuantOperand<'a> {
    /// Packed code words (`codes_per_word` codes per word, low bits first).
    pub words: &'a [i64],
    /// Block scales (one per `block` elements, or one per-tensor scale).
    pub scales: &'a [f64],
    /// Super-block scales for two-level formats (empty otherwise).
    pub super_scales: &'a [f64],
    /// Decode table for table-decoded formats (empty otherwise).
    pub lut: &'a [f64],
    /// Row count.
    pub rows: usize,
    /// Column count (multiple of `codes_per_word`, `block`, and `lanes`).
    pub cols: usize,
}

impl QuantOperand<'_> {
    /// Combined scale of global element `g`, computed exactly as the source
    /// writes it (`super * sub` for two-level scales).
    fn scale(&self, plan: &QuantKernelPlan, g: usize) -> f64 {
        let at = |xs: &[f64], blk: u32| {
            let i = if blk == 0 { 0 } else { g / blk as usize };
            xs.get(i).copied().unwrap_or(0.0)
        };
        if plan.super_block == 0 {
            at(self.scales, plan.block)
        } else {
            at(self.super_scales, plan.super_block) * at(self.scales, plan.block)
        }
    }

    /// Dequantized code value of global element `g` (before scaling).
    fn decode(&self, plan: &QuantKernelPlan, g: usize) -> f64 {
        let code = plan.codec.extract(self.words, g);
        if plan.codec.lut {
            usize::try_from(code)
                .ok()
                .and_then(|c| self.lut.get(c))
                .copied()
                .unwrap_or(0.0)
        } else {
            code as f64
        }
    }
}

/// Unfused scalar reference: dequantizes the whole matrix into an
/// `O(rows * cols)` buffer, then computes `y = W x` left to right.
#[must_use]
pub fn quant_gemv_reference(plan: &QuantKernelPlan, op: &QuantOperand<'_>, x: &[f64]) -> Vec<f64> {
    let total = op.rows * op.cols;
    let dense: Vec<f64> = (0..total)
        .map(|g| op.scale(plan, g) * op.decode(plan, g))
        .collect();
    (0..op.rows)
        .map(|r| {
            let row = dense.get(r * op.cols..(r + 1) * op.cols).unwrap_or(&[]);
            row.iter().zip(x).fold(0.0, |acc, (w, xv)| acc + w * xv)
        })
        .collect()
}

/// Zero-allocation fused GEMV writing directly into caller-provided `out` (`[rows]`).
/// Bit-identical to [`quant_gemv_fused`] with `partitions == 1`.
pub(crate) fn quant_gemv_fused_into(
    plan: &QuantKernelPlan,
    op: &QuantOperand<'_>,
    x: &[f64],
    out: &mut [f64],
) {
    for (r, slot) in out.iter_mut().take(op.rows).enumerate() {
        *slot = fused_row(plan, op, x, r);
    }
}

/// Fused micro-kernel: per row, per scale block, hoists the block scale once,
/// unpacks `lanes` codes per register tile, and accumulates in the plan's
/// deterministic order. Rows are split across `partitions` scoped threads;
/// every row's result is independent of the partition count.
#[must_use]
pub fn quant_gemv_fused(
    plan: &QuantKernelPlan,
    op: &QuantOperand<'_>,
    x: &[f64],
    partitions: usize,
) -> Vec<f64> {
    let parts = partitions.clamp(1, op.rows.max(1));
    let chunk = op.rows.div_ceil(parts);
    if parts == 1 {
        let mut out = vec![0.0; op.rows];
        quant_gemv_fused_into(plan, op, x, &mut out);
        return out;
    }
    std::thread::scope(|scope| {
        let handles: Vec<_> = (0..parts)
            .map(|p| {
                let lo = (p * chunk).min(op.rows);
                let hi = ((p + 1) * chunk).min(op.rows);
                scope.spawn(move || {
                    (lo..hi)
                        .map(|r| fused_row(plan, op, x, r))
                        .collect::<Vec<f64>>()
                })
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|h| h.join().unwrap_or_default())
            .collect()
    })
}

/// Maximum register tile width supported by the fused kernel.
const MAX_LANES: usize = 32;

fn fused_row(plan: &QuantKernelPlan, op: &QuantOperand<'_>, x: &[f64], r: usize) -> f64 {
    let lanes = (plan.lanes as usize).clamp(1, MAX_LANES);
    let block = if plan.block == 0 {
        lanes
    } else {
        plan.block as usize
    };
    let tile = Tile {
        base: r * op.cols,
        block,
        lanes,
    };
    let blocks = op.cols.div_ceil(block);
    match plan.order {
        ReductionOrder::SequentialLeftToRight => {
            (0..blocks).fold(0.0, |acc, b| block_accumulate(plan, op, x, tile, b, acc))
        }
        ReductionOrder::CanonicalBlockTree => {
            let parts: Vec<f64> = (0..blocks)
                .map(|b| block_accumulate(plan, op, x, tile, b, 0.0))
                .collect();
            reduce_canonical_tree(parts, |a, b| Ok::<f64, ()>(a + b))
                .ok()
                .flatten()
                .unwrap_or(0.0)
        }
    }
}

/// Row tile geometry of the fused kernel.
#[derive(Clone, Copy)]
struct Tile {
    base: usize,
    block: usize,
    lanes: usize,
}

/// Accumulates scale block `b` onto `init` in exact source order
/// (`acc = acc + (s * d) * x`), hoisting the block scale once and unpacking
/// `lanes` codes per register tile.
fn block_accumulate(
    plan: &QuantKernelPlan,
    op: &QuantOperand<'_>,
    x: &[f64],
    t: Tile,
    b: usize,
    init: f64,
) -> f64 {
    let block_col = b * t.block;
    let block_len = op.cols.saturating_sub(block_col).min(t.block);
    let start = t.base + block_col;
    let sb = plan.super_block as usize;
    let hoisted = (plan.block == 0
        || (t.base.is_multiple_of(t.block)
            && (sb == 0 || (t.base.is_multiple_of(sb) && sb.is_multiple_of(t.block)))))
    .then(|| op.scale(plan, start));
    let mut acc = init;
    let mut reg = [0.0f64; MAX_LANES];
    for tile in (0..block_len).step_by(t.lanes) {
        let step = t.lanes.min(block_len - tile);
        for (l, slot) in reg.iter_mut().take(step).enumerate() {
            *slot = op.decode(plan, start + tile + l);
        }
        if let (Some(s), Some(x_tile)) = (hoisted, x.get(block_col + tile..block_col + tile + step))
        {
            for (&d, &xv) in reg.iter().take(step).zip(x_tile) {
                acc += s * d * xv;
            }
        } else {
            for (l, d) in reg.iter().take(step).enumerate() {
                let s = hoisted.unwrap_or_else(|| op.scale(plan, start + tile + l));
                let xv = x.get(block_col + tile + l).copied().unwrap_or(0.0);
                acc += s * d * xv;
            }
        }
    }
    acc
}
