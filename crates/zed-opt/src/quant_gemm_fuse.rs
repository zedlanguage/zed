//! Pass 1 — fused dequantize-in-register + blocked GEMV/GEMM lowering
//! (`quant_gemm_fuse`, `docs/TODO.md` §6.1 / §11.4).
//!
//! Recognizes, in any Zed program, a `Theta` dot-product accumulator
//! `acc' = acc + (scale * dequant(code)) * x[i]` whose `code` is unpacked from a
//! packed weight word (`((w[i >> k] >> sh) & mask) - zero_point`, optionally
//! decoded through a value table) and whose scale is block-indexed
//! (`s[i >> b]`, optionally a two-level `d[i >> B] * s[i >> b]` product), and
//! lowers it to a [`QuantKernelPlan`]: a block-tiled micro-kernel that hoists
//! each block scale once, unpacks `lanes` codes per step in registers, and
//! accumulates in the exact source order (bit-identical to the scalar loop) or
//! an opt-in canonical block tree. Rows of GEMV/GEMM nests run independently,
//! so `1-core == N-core`. An optional `@approx` budget attaches a certified
//! `FPTaylor` per-block error bound ([`block_error_bound`]).
//!
//! Analysis is a single `O(V + E)` sweep (each accumulator update inspects a
//! bounded `<= 8`-leaf product tree).

#![forbid(unsafe_code)]

mod bound;
mod fused_ext;
mod kernel;

pub use self::bound::{QuantErrorBound, block_error_bound};
pub use self::fused_ext::{
    f16_gemm_fused_into, f16_gemv_fused_into, f16_gemv_reference, f16_to_f32, f16_to_f64,
    f32_to_f16, quant_gemm_fused_into, quant_gemm_fused_nt_into, quant_gemm_reference,
    quant_gemv_f32_fused_into, quant_gemv_f32_reference,
};
pub use self::kernel::{
    QuantOperand, quant_gemv_fused, quant_gemv_fused_into, quant_gemv_reference,
};

use zed_hash::Digest;
use zed_num::Rat;
use zed_zir::ml_kernel::{
    KernelShape, QUANT_PLAN_TAG, QuantCodec, QuantFormat, QuantKernelPlan, ReductionOrder,
    plans_digest,
};
use zed_zir::{NodeId, PrimOp, RegionId, ValueId, ZirModule, validate_module};

use crate::OptError;
use crate::ml_view::MlView;

/// Configuration for [`plan_quant_kernels`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuantFuseConfig {
    /// Register lanes per unpack step (clamped to divide the block).
    pub lanes: u32,
    /// Reduction order (strict default: exact source order).
    pub order: ReductionOrder,
    /// Optional `@approx` absolute error budget per scale block.
    pub approx_abs_budget: Option<Rat>,
    /// Magnitude bound of scale values used by the error analysis.
    pub scale_bound: Rat,
    /// Magnitude bound of activation values used by the error analysis.
    pub activation_bound: Rat,
}

impl Default for QuantFuseConfig {
    fn default() -> Self {
        Self {
            lanes: 8,
            order: ReductionOrder::SequentialLeftToRight,
            approx_abs_budget: None,
            scale_bound: Rat::one(),
            activation_bound: Rat::one(),
        }
    }
}

/// One recognized and lowered quantized contraction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuantFusion {
    /// Lowered micro-kernel plan.
    pub plan: QuantKernelPlan,
    /// Certified per-block error bound (present when a budget was requested).
    pub bound: Option<QuantErrorBound>,
}

/// Output of [`plan_quant_kernels`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuantFuseReport {
    /// Fused kernels in ascending `(theta, update)` order.
    pub kernels: Vec<QuantFusion>,
    /// Combined digest over every plan digest.
    pub digest: Digest,
}

/// Recognizes and lowers every block-quantized contraction in `module`.
///
/// # Errors
/// Returns [`OptError::InvalidZir`] when `module` fails validation.
pub fn plan_quant_kernels(
    module: &ZirModule,
    config: &QuantFuseConfig,
) -> Result<QuantFuseReport, OptError> {
    validate_module(module)?;
    let view = MlView::new(module);
    let mut kernels = Vec::new();
    for (theta, body) in view.thetas() {
        if view.in_cryptosafe(body) {
            continue;
        }
        for acc in view.accumulators(body) {
            let Some(plan) = recognize(&view, theta, body, acc.acc, acc.next, config) else {
                continue;
            };
            let bound = config
                .approx_abs_budget
                .as_ref()
                .and_then(|budget| block_error_bound(&plan, config, budget));
            kernels.push(QuantFusion { plan, bound });
        }
    }
    let digests: Vec<Digest> = kernels.iter().map(|k| k.plan.digest()).collect();
    Ok(QuantFuseReport {
        digest: plans_digest(QUANT_PLAN_TAG, &digests),
        kernels,
    })
}

/// Decoded operand roles of one accumulator term.
struct Term {
    codec: QuantCodec,
    scale_blocks: Vec<u32>,
}

fn recognize(
    view: &MlView<'_>,
    theta: NodeId,
    body: RegionId,
    acc: ValueId,
    next: ValueId,
    config: &QuantFuseConfig,
) -> Option<QuantKernelPlan> {
    let (a, b) = view.binary(next, PrimOp::Add)?;
    let term = if a == acc {
        b
    } else if b == acc {
        a
    } else {
        return None;
    };
    let update = view.producer(next)?;
    let (p, _x) = split_mul(view, term, |v| is_activation(view, v, body))?;
    let (s, d) = split_mul(view, p, |v| decode_leaf(view, v, body).is_some())?;
    let codec = decode_leaf(view, d, body)?;
    let t = Term {
        codec,
        scale_blocks: scale_blocks(view, s, body)?,
    };
    lower(view, theta, update, &t, config)
}

/// Splits `v = Mul(l, r)` into `(other, matched)` where `matched` satisfies `pred`.
fn split_mul(
    view: &MlView<'_>,
    v: ValueId,
    pred: impl Fn(ValueId) -> bool,
) -> Option<(ValueId, ValueId)> {
    let (l, r) = view.binary(v, PrimOp::Mul)?;
    if pred(r) {
        Some((l, r))
    } else if pred(l) {
        Some((r, l))
    } else {
        None
    }
}

/// Strips one loop-invariant additive offset (`base + e` / `e + base`).
pub(crate) fn strip_offset(view: &MlView<'_>, v: ValueId, body: RegionId) -> ValueId {
    view.binary(v, PrimOp::Add).map_or(v, |(l, r)| {
        if view.invariant(l, body) {
            r
        } else if view.invariant(r, body) {
            l
        } else {
            v
        }
    })
}

fn is_activation(view: &MlView<'_>, v: ValueId, body: RegionId) -> bool {
    view.read(v).is_some_and(|(arr, idx)| {
        view.invariant(arr, body) && view.is_index(strip_offset(view, idx, body), body)
    })
}

/// Block length when `idx` is `i >> k` (`2^k`) over a loop index `i`.
fn block_of(view: &MlView<'_>, idx: ValueId, body: RegionId) -> Option<u32> {
    let (i, k) = view.binary(strip_offset(view, idx, body), PrimOp::Shr)?;
    let k = u32::try_from(view.const_int(k)?).ok().filter(|&k| k < 31)?;
    view.is_index(strip_offset(view, i, body), body)
        .then_some(1u32 << k)
}

/// Scale-operand block lengths: one block read, a two-level product of block
/// reads, or a loop-invariant per-tensor scalar (`[0]`).
fn scale_blocks(view: &MlView<'_>, s: ValueId, body: RegionId) -> Option<Vec<u32>> {
    if view.invariant(s, body) {
        return Some(vec![0]);
    }
    let single = |v: ValueId| {
        let (arr, idx) = view.read(v)?;
        view.invariant(arr, body).then_some(())?;
        block_of(view, idx, body)
    };
    if let Some(b) = single(s) {
        return Some(vec![b]);
    }
    let (l, r) = view.binary(s, PrimOp::Mul)?;
    let mut blocks = vec![single(l)?, single(r)?];
    blocks.sort_unstable();
    Some(blocks)
}

/// Decodes a dequantized leaf: `f64(code)`, `f32(code)`, or `lut[code]`.
fn decode_leaf(view: &MlView<'_>, v: ValueId, body: RegionId) -> Option<QuantCodec> {
    if let Some((PrimOp::CastToF64 | PrimOp::CastToF32, [c])) = view.prim(v) {
        return code_codec(view, *c, body, false);
    }
    let (lut, idx) = view.read(v)?;
    if !view.invariant(lut, body) || view.is_index(strip_offset(view, idx, body), body) {
        return None;
    }
    code_codec(view, idx, body, true)
}

/// Recognizes `((w[i >> k] >> sh) & mask) - zp` (each layer optional).
fn code_codec(view: &MlView<'_>, c: ValueId, body: RegionId, lut: bool) -> Option<QuantCodec> {
    let (c, zero_point) = match view.binary(c, PrimOp::Sub) {
        Some((x, k)) => (x, view.const_int(k)?),
        None => (c, 0),
    };
    let (c, mask) = match view.binary(c, PrimOp::BitAnd) {
        Some((x, k)) => match (view.const_int(k), view.const_int(x)) {
            (Some(m), _) => (x, m),
            (None, Some(m)) => (k, m),
            (None, None) => return None,
        },
        None => (c, 0),
    };
    let mask = u64::try_from(mask)
        .ok()
        .filter(|&m| matches!(m, 0 | 3 | 15 | 255))?;
    let word = view.binary(c, PrimOp::Shr).map_or(c, |(w, _)| w);
    let shifted = word != c;
    let (arr, idx) = view.read(word)?;
    if !view.invariant(arr, body) {
        return None;
    }
    let idx = strip_offset(view, idx, body);
    let codes_per_word = if view.is_index(idx, body) {
        1
    } else {
        block_of(view, idx, body)?
    };
    let consistent = (codes_per_word > 1) == shifted && (mask != 0 || codes_per_word == 1);
    consistent.then_some(QuantCodec {
        codes_per_word,
        mask,
        zero_point,
        lut,
    })
}

fn infer_format(codec: QuantCodec, blocks: &[u32]) -> Option<QuantFormat> {
    let block = blocks.first().copied().unwrap_or(0);
    let bits = codec.code_bits();
    let fmt = match (codec.lut, bits) {
        (true, 8) => QuantFormat::Fp8E4M3,
        (true, 4) if block == 16 => QuantFormat::NvFp4,
        (true, 4) => QuantFormat::MxFp4,
        (false, 2) => QuantFormat::I2,
        (false, 4) if blocks.len() == 2 => QuantFormat::Q4K,
        (false, 4) => QuantFormat::I4,
        (false, 8 | 64) if block > 0 => QuantFormat::Q80,
        (false, 8 | 64) => QuantFormat::I8,
        _ => return None,
    };
    Some(fmt)
}

fn lower(
    view: &MlView<'_>,
    theta: NodeId,
    update: NodeId,
    t: &Term,
    config: &QuantFuseConfig,
) -> Option<QuantKernelPlan> {
    let format = infer_format(t.codec, &t.scale_blocks)?;
    let block = t.scale_blocks.first().copied().unwrap_or(0);
    let super_block = if t.scale_blocks.len() == 2 {
        t.scale_blocks.get(1).copied().unwrap_or(0)
    } else {
        0
    };
    let mut lanes = config.lanes.max(1);
    if block != 0 {
        lanes = gcd(lanes, block);
    }
    let depth = view.theta_depth(theta);
    let shape = match depth {
        0 => KernelShape::Dot,
        1 => KernelShape::Gemv,
        _ => KernelShape::Gemm,
    };
    let plan = QuantKernelPlan {
        theta,
        update,
        format,
        codec: t.codec,
        shape,
        block,
        super_block,
        lanes,
        order: config.order,
        row_parallel: shape != KernelShape::Dot,
    };
    plan.validate().ok().map(|()| plan)
}

const fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_ext;
