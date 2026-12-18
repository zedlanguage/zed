//! Executable reference semantics of a lowered [`QuantKernelPlan`]: the fused
//! block-tiled unpack-in-register micro-kernel and the unfused scalar
//! reference (full dequantization into an `O(rows * cols)` buffer followed by
//! a scalar matrix-vector product).

#![forbid(unsafe_code)]

use zed_zir::ml_kernel::{QuantKernelPlan, ReductionOrder};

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

#[inline]
const fn index_by_block(g: usize, blk: u32) -> usize {
    if blk == 0 {
        0
    } else if blk.is_power_of_two() {
        g >> blk.trailing_zeros()
    } else {
        g / blk as usize
    }
}

impl QuantOperand<'_> {
    /// Combined scale of global element `g`, computed exactly as the source
    /// writes it (`super * sub` for two-level scales).
    #[inline]
    pub(crate) fn scale(&self, plan: &QuantKernelPlan, g: usize) -> f64 {
        let at = |xs: &[f64], blk: u32| {
            let i = index_by_block(g, blk);
            xs.get(i).copied().unwrap_or(0.0)
        };
        if plan.super_block == 0 {
            at(self.scales, plan.block)
        } else {
            at(self.super_scales, plan.super_block) * at(self.scales, plan.block)
        }
    }

    /// Dequantized code value of global element `g` (before scaling).
    #[inline]
    pub(crate) fn decode(&self, plan: &QuantKernelPlan, g: usize) -> f64 {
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
pub fn quant_gemv_fused_into(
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

/// Maximum binary tree depth for stack-only canonical reduction (`2^64` blocks).
const MAX_TREE_DEPTH: usize = 64;

/// Computes one row of the fused quantized GEMV with zero heap allocation.
pub(crate) fn fused_row(plan: &QuantKernelPlan, op: &QuantOperand<'_>, x: &[f64], r: usize) -> f64 {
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
            reduce_blocks_canonical_stack(plan, op, x, tile, blocks)
        }
    }
}

/// Zero-allocation stack binary carry tree, bit-identical to
/// `fold_plan_exec::reduce_canonical_tree` for `f64` addition.
fn reduce_blocks_canonical_stack(
    plan: &QuantKernelPlan,
    op: &QuantOperand<'_>,
    x: &[f64],
    tile: Tile,
    blocks: usize,
) -> f64 {
    let mut stack = [(0u32, 0.0f64); MAX_TREE_DEPTH];
    let mut len = 0usize;
    for b in 0..blocks {
        let mut height = 0u32;
        let mut cur = block_accumulate(plan, op, x, tile, b, 0.0);
        while len > 0 {
            let Some(&(top_h, left)) = stack.get(len - 1) else {
                break;
            };
            if top_h != height {
                break;
            }
            len -= 1;
            cur += left;
            height = height.saturating_add(1);
        }
        if let Some(slot) = stack.get_mut(len) {
            *slot = (height, cur);
            len += 1;
        }
    }
    let Some(&(_, mut acc)) = len.checked_sub(1).and_then(|i| stack.get(i)) else {
        return 0.0;
    };
    for idx in (0..len.saturating_sub(1)).rev() {
        if let Some(&(_, left)) = stack.get(idx) {
            acc += left;
        }
    }
    acc
}

/// Row tile geometry of the fused kernel.
#[derive(Clone, Copy)]
struct Tile {
    base: usize,
    block: usize,
    lanes: usize,
}

/// Fast-path direct word-level in-register unpack and accumulate for aligned
/// non-LUT quantized blocks (`Q4_0`, `Q8_0`, `I4`, `I8`, `I2`, `Q4K`).
/// Preserves exact left-to-right `acc = acc + (s * d) * x` rounding order.
#[inline]
fn accumulate_words_in_register(
    plan: &QuantKernelPlan,
    words: &[i64],
    x_block: &[f64],
    start: usize,
    s: f64,
    mut acc: f64,
) -> f64 {
    let cpw = plan.codec.codes_per_word.max(1) as usize;
    let bits = plan.codec.code_bits().min(63);
    let mask = plan.codec.mask_i64();
    let zp = plan.codec.zero_point;
    let first_word = start / cpw;
    let word_count = x_block.len() / cpw;
    for w_off in 0..word_count {
        let word = words.get(first_word + w_off).copied().unwrap_or(0);
        let x_base = w_off * cpw;
        for lane in 0..cpw {
            let shift = u32::try_from(lane)
                .unwrap_or(0)
                .saturating_mul(bits)
                .min(63);
            let d = ((word >> shift) & mask).wrapping_sub(zp) as f64;
            let xv = x_block.get(x_base + lane).copied().unwrap_or(0.0);
            acc += s * d * xv;
        }
    }
    acc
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
    let cpw = plan.codec.codes_per_word.max(1) as usize;
    if !plan.codec.lut
        && start.is_multiple_of(cpw)
        && block_len.is_multiple_of(cpw)
        && let (Some(s), Some(x_block)) = (hoisted, x.get(block_col..block_col + block_len))
    {
        return accumulate_words_in_register(plan, op.words, x_block, start, s, init);
    }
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
