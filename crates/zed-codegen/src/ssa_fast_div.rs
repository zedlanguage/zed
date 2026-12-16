//! Constant-divisor Euclidean `FastDiv` (`div`/`mod`), `RemBoundedId`, and verified
//! scalar/boxed `i64` `bv_peephole` SSA lowering (`Wave O1-A` + `Wave O26`).
//!
//! For any positive constant divisor `d > 0` and any signed `i64` dividend `a`:
//! - `0 <= a < d` (domain-proved): `a div d == 0`, `a mod d == a` (`RemBoundedId`).
//! - `d == 1`: `a div 1 == a`, `a mod 1 == 0`.
//! - `d == 2^k` (`1 <= k <= 62`): `a div 2^k == a >>_s k`, `a mod 2^k == a & (2^k - 1)`.
//! - General odd/composite `d >= 3`:
//!   - `mask = a >>_s 63` (`0` for `a >= 0`, `-1` for `a < 0`)
//!   - `u = a ^ mask` (`u ∈ [0, 2^63 - 1]`, never overflows even for `a = i64::MIN`)
//!   - `s = floor(log2(d))` (`1 <= s <= 62`), `m = ceil(2^(64 + s) / d)` (`m <= 2^64 - 1`)
//!   - `q = (umulhi(u, m) >>>_u s) ^ mask` == `a.div_euclid(d)` for ALL `a ∈ [i64::MIN, i64::MAX]`
//!   - `r = a - q * d` == `a.rem_euclid(d)` for ALL `a ∈ [i64::MIN, i64::MAX]`

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, Value, types};
use cranelift_module::Module;
use zed_rt::tag;
use zed_zir::{ConstVal, NodeKind, PrimOp, ValueId, ValueOrigin};

use crate::abi_map::{SsaVal, ValRepr};
use crate::proof_fold::{domain_i128_bounds, domain_singleton_i64};
use crate::proof_opts::ConstScalar;
use crate::ssa_coll::unbox_owned_word;
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_prim_boxed::call_prim_binary_raw;

/// Resolves a compile-time `i64` constant for `vid` in `O(1)` from `NodeKind::Const`,
/// `NodeOptInfo::const_fold`, or a singleton `EdgeFact` domain.
pub(crate) fn resolve_const_i64<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    vid: ValueId,
) -> Option<i64> {
    if let Some(vinfo) = fl.mctx.zir.values.get(vid)
        && let ValueOrigin::NodeOutput { node, .. } = vinfo.origin
    {
        if let Some(ConstScalar::Int(k)) = fl.mctx.opt.node(node).const_fold {
            return Some(k);
        }
        if let Some(nd) = fl.mctx.zir.nodes.get(node)
            && let NodeKind::Const(cid) = nd.kind
            && let Some(ConstVal::Int(n)) = fl.mctx.zir.const_val(cid)
            && let Some(k) = n.to_i64()
        {
            return Some(k);
        }
    }
    fl.mctx
        .zir
        .edge_fact(vid)
        .and_then(|f| f.domain.as_ref().and_then(domain_singleton_i64))
}

/// Resolves inclusive `i128` domain bounds `(lo, hi)` for `vid` from constants or `EdgeFact`.
pub(crate) fn resolve_i64_bounds<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    vid: ValueId,
) -> Option<(i128, i128)> {
    if let Some(k) = resolve_const_i64(fl, vid) {
        return Some((i128::from(k), i128::from(k)));
    }
    fl.mctx
        .zir
        .edge_fact(vid)
        .and_then(|f| f.domain.as_ref().and_then(domain_i128_bounds))
}

/// Returns `true` when `vid` is statically proved non-negative (`>= 0`) via
/// constant value or `EdgeFact` domain lower bound.
pub(crate) fn resolve_nonneg_i64<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, vid: ValueId) -> bool {
    resolve_i64_bounds(fl, vid).is_some_and(|(lo, _)| lo >= 0)
}

/// Emits `RemBoundedId` (`0 <= a < d => a mod d == a` and `a div d == 0`) when
/// `EdgeFact` domain bounds prove `inputs[0] ∈ [0, d - 1]` for constant `d > 0`.
pub(crate) fn try_emit_bounded_const_div_mod<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    a: Value,
    d: i64,
) -> Option<Value> {
    if d <= 0 {
        return None;
    }
    let (lo, hi) = resolve_i64_bounds(fl, *inputs.first()?)?;
    if lo < 0 || hi >= i128::from(d) {
        return None;
    }
    match op {
        PrimOp::Div => Some(fl.builder.ins().iconst(types::I64, 0)),
        PrimOp::Mod => Some(a),
        _ => None,
    }
}

/// Computes exact `(magic, shift)` for branchless Euclidean division by any
/// non-power-of-two positive divisor `d >= 3`.
///
/// Since `u = a ^ (a >>_s 63) <= 2^63 - 1` and `m * d - 2^(64 + s) <= d - 1 < 2^(s + 1)`,
/// `(m * d - 2^(64 + s)) * u < 2^(64 + s)` holds unconditionally for every `a: i64`
/// and every non-power-of-two `d ∈ [3, i64::MAX]`, so `m` always fits in `u64` with
/// zero overflow correction.
#[must_use]
pub(crate) const fn compute_euclid_magic(d: i64) -> Option<(u64, u8)> {
    if d < 3 {
        return None;
    }
    let du = d.cast_unsigned();
    if du.is_power_of_two() {
        return None;
    }
    let shift = (63 - du.leading_zeros()) as u8;
    let num = (1u128 << (64 + shift as u32)) + (du as u128) - 1;
    let magic = (num / (du as u128)) as u64;
    Some((magic, shift))
}

/// Emits strength-reduced wrapping `i64` multiplication `x * c` (called ONLY when
/// `opt.elide_overflow` holds or inside `a - q * d` where `q * d` never overflows).
pub(crate) fn emit_i64_mul_const<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    x: Value,
    c: i64,
) -> Value {
    let emit_pos = |fl: &mut FuncLowerCtx<'_, '_, M>, cu: u64, neg: bool| -> Option<Value> {
        if cu.is_power_of_two() {
            let sh = fl
                .builder
                .ins()
                .ishl_imm_u(x, i64::from(cu.trailing_zeros()));
            return Some(if neg { fl.builder.ins().ineg(sh) } else { sh });
        }
        if (cu - 1).is_power_of_two() {
            let sh = fl
                .builder
                .ins()
                .ishl_imm_u(x, i64::from((cu - 1).trailing_zeros()));
            let sum = fl.builder.ins().iadd(sh, x);
            return Some(if neg { fl.builder.ins().ineg(sum) } else { sum });
        }
        if (cu + 1).is_power_of_two() {
            let sh = fl
                .builder
                .ins()
                .ishl_imm_u(x, i64::from((cu + 1).trailing_zeros()));
            return Some(if neg {
                fl.builder.ins().isub(x, sh)
            } else {
                fl.builder.ins().isub(sh, x)
            });
        }
        None
    };
    match c {
        0 => fl.builder.ins().iconst(types::I64, 0),
        1 => x,
        -1 => fl.builder.ins().ineg(x),
        _ if c > 1 => emit_pos(fl, c.cast_unsigned(), false)
            .unwrap_or_else(|| fl.builder.ins().imul_imm_s(x, c)),
        _ if c != i64::MIN => emit_pos(fl, c.unsigned_abs(), true)
            .unwrap_or_else(|| fl.builder.ins().imul_imm_s(x, c)),
        _ => fl.builder.ins().imul_imm_s(x, c),
    }
}

/// Emits division-free Euclidean `a div d` for compile-time constant `d`
/// (`d > 0`, `d <= -2` including `i64::MIN`, or `d == -1` when `i64::MIN / -1`
/// is already guarded or elided).
pub(crate) fn emit_const_euclid_div<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    a: Value,
    d: i64,
    a_nonneg: bool,
) -> Option<Value> {
    if d == 1 {
        return Some(a);
    }
    if d == -1 {
        return Some(fl.builder.ins().ineg(a));
    }
    if d == i64::MIN {
        return Some(fl.builder.ins().ushr_imm_u(a, 63));
    }
    if d <= -2 {
        let q_pos = emit_const_euclid_div(fl, a, d.wrapping_neg(), a_nonneg)?;
        return Some(fl.builder.ins().ineg(q_pos));
    }
    if d < 2 {
        return None;
    }
    let du = d.cast_unsigned();
    if du.is_power_of_two() {
        let k = i64::from(du.trailing_zeros());
        return Some(fl.builder.ins().sshr_imm_s(a, k));
    }
    let (magic, shift) = compute_euclid_magic(d)?;
    let m_val = fl.builder.ins().iconst(types::I64, magic.cast_signed());
    if a_nonneg {
        let hi = fl.builder.ins().umulhi(a, m_val);
        Some(fl.builder.ins().ushr_imm_u(hi, i64::from(shift)))
    } else {
        let mask = fl.builder.ins().sshr_imm_s(a, 63);
        let u = fl.builder.ins().bxor(a, mask);
        let hi = fl.builder.ins().umulhi(u, m_val);
        let uq = fl.builder.ins().ushr_imm_u(hi, i64::from(shift));
        Some(fl.builder.ins().bxor(uq, mask))
    }
}

/// Emits division-free positive Euclidean `a mod d` for compile-time constant `d > 0`.
pub(crate) fn emit_const_euclid_mod_pos<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    a: Value,
    d: i64,
    a_nonneg: bool,
) -> Option<Value> {
    if d == 1 {
        return Some(fl.builder.ins().iconst(types::I64, 0));
    }
    if d < 2 {
        return None;
    }
    let du = d.cast_unsigned();
    if du.is_power_of_two() {
        return Some(fl.builder.ins().band_imm_s(a, d - 1));
    }
    let q = emit_const_euclid_div(fl, a, d, a_nonneg)?;
    let qd = emit_i64_mul_const(fl, q, d);
    Some(fl.builder.ins().isub(a, qd))
}

/// Lowers overflow-proved unboxed `i64` `Add`/`Sub`/`Mul` with constant-operand peepholes.
pub(crate) fn emit_fast_i64_arith<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    a: Value,
    b: Value,
) -> Option<Value> {
    let ca = inputs.first().and_then(|&v| resolve_const_i64(fl, v));
    let cb = inputs.get(1).and_then(|&v| resolve_const_i64(fl, v));
    match op {
        PrimOp::Add => Some(if cb == Some(0) {
            a
        } else if ca == Some(0) {
            b
        } else {
            fl.builder.ins().iadd(a, b)
        }),
        PrimOp::Sub => Some(if cb == Some(0) {
            a
        } else {
            fl.builder.ins().isub(a, b)
        }),
        PrimOp::Mul => Some(if let Some(c) = cb {
            emit_i64_mul_const(fl, a, c)
        } else if let Some(c) = ca {
            emit_i64_mul_const(fl, b, c)
        } else {
            fl.builder.ins().imul(a, b)
        }),
        _ => None,
    }
}

/// Fast path when `lhs` is unboxed `I64` and `rhs` is a compile-time `i64`
/// constant (even if `rhs` itself was lowered as a boxed `Word`).
pub(crate) fn try_emit_i64_const_rhs<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    a: Value,
    elide_overflow: bool,
) -> Option<SsaVal> {
    let rhs_vid = *inputs.get(1)?;
    let c = resolve_const_i64(fl, rhs_vid)?;
    let a_nonneg = inputs.first().is_some_and(|&v| resolve_nonneg_i64(fl, v));
    match op {
        PrimOp::Div if c > 0 || c <= -2 => try_emit_bounded_const_div_mod(fl, op, inputs, a, c)
            .or_else(|| emit_const_euclid_div(fl, a, c, a_nonneg))
            .map(SsaVal::I64),
        PrimOp::Mod if c > 0 => try_emit_bounded_const_div_mod(fl, op, inputs, a, c)
            .or_else(|| emit_const_euclid_mod_pos(fl, a, c, a_nonneg))
            .map(SsaVal::I64),
        PrimOp::Add | PrimOp::Sub | PrimOp::Mul if elide_overflow => {
            let b = fl.builder.ins().iconst(types::I64, c);
            emit_fast_i64_arith(fl, op, inputs, a, b).map(SsaVal::I64)
        }
        _ => None,
    }
}

/// Fast path when `rhs` is unboxed `I64` and `lhs` is a compile-time `i64`
/// constant (even if `lhs` itself was lowered as a boxed `Word`).
pub(crate) fn try_emit_i64_const_lhs<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    b: Value,
    elide_overflow: bool,
) -> Option<SsaVal> {
    if !elide_overflow || !matches!(op, PrimOp::Add | PrimOp::Sub | PrimOp::Mul) {
        return None;
    }
    let lhs_vid = *inputs.first()?;
    let c = resolve_const_i64(fl, lhs_vid)?;
    let a = fl.builder.ins().iconst(types::I64, c);
    emit_fast_i64_arith(fl, op, inputs, a, b).map(SsaVal::I64)
}

#[derive(Clone, Copy)]
enum WordConstFast {
    Identity,
    Zero,
    ConstDiv(i64),
    ConstMod(i64),
}

fn classify_word_const(op: PrimOp, c: i64, word_is_lhs: bool) -> Option<(WordConstFast, u32)> {
    match (op, c, word_is_lhs) {
        (PrimOp::Add, 0, _) => Some((WordConstFast::Identity, 1)),
        (PrimOp::Sub, 0, true) => Some((WordConstFast::Identity, 2)),
        (PrimOp::Mul, 1, _) => Some((WordConstFast::Identity, 3)),
        (PrimOp::Mul, 0, _) => Some((WordConstFast::Zero, 3)),
        (PrimOp::Div, 1, true) => Some((WordConstFast::Identity, 4)),
        (PrimOp::Mod, 1, true) => Some((WordConstFast::Zero, 5)),
        (PrimOp::Div, d, true) if d >= 2 || d <= -2 => Some((WordConstFast::ConstDiv(d), 4)),
        (PrimOp::Mod, d, true) if d >= 2 => Some((WordConstFast::ConstMod(d), 5)),
        _ => None,
    }
}

/// Overflow-free `tag::INT` fast path for `(Word, const I64)` / `(const I64, Word)`:
/// elides `Add`/`Sub` by `0`, `Mul` by `0`/`1`, `Div`/`Mod` by `1`, and lowers
/// constant-divisor `Word div d` / `Word mod d` via division-free Euclidean magic.
pub(crate) fn try_emit_word_const_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    vals: &[SsaVal],
    out_repr: ValRepr,
    f32_flag: u32,
) -> Option<SsaVal> {
    if f32_flag != 0 {
        return None;
    }
    let (word_is_lhs, wt, wp, other_i64, c) = match vals {
        [SsaVal::Word(wt, wp), SsaVal::I64(b)] => {
            (true, *wt, *wp, *b, resolve_const_i64(fl, *inputs.get(1)?)?)
        }
        [SsaVal::I64(a), SsaVal::Word(wt, wp)] => (
            false,
            *wt,
            *wp,
            *a,
            resolve_const_i64(fl, *inputs.first()?)?,
        ),
        _ => return None,
    };
    let (kind, opcode) = classify_word_const(op, c, word_is_lhs)?;
    let (fast_blk, slow_blk, merge_blk) = (
        fl.builder.create_block(),
        fl.builder.create_block(),
        fl.builder.create_block(),
    );
    fl.builder.set_cold_block(slow_blk);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);

    let is_int = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, wt, tag::INT as i64);
    fl.builder.ins().brif(is_int, fast_blk, &[], slow_blk, &[]);

    fl.builder.switch_to_block(fast_blk);
    fl.builder.seal_block(fast_blk);
    let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    let a_nonneg = word_is_lhs && inputs.first().is_some_and(|&v| resolve_nonneg_i64(fl, v));
    let fast_p = match kind {
        WordConstFast::Identity => wp,
        WordConstFast::Zero => fl.builder.ins().iconst(types::I64, 0),
        WordConstFast::ConstDiv(d) => try_emit_bounded_const_div_mod(fl, op, inputs, wp, d)
            .or_else(|| emit_const_euclid_div(fl, wp, d, a_nonneg))?,
        WordConstFast::ConstMod(d) => try_emit_bounded_const_div_mod(fl, op, inputs, wp, d)
            .or_else(|| emit_const_euclid_mod_pos(fl, wp, d, a_nonneg))?,
    };
    fl.builder.ins().jump(
        merge_blk,
        &[BlockArg::Value(int_tag), BlockArg::Value(fast_p)],
    );

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let it_slow = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    let (at, ap, bt, bp) = if word_is_lhs {
        (wt, wp, it_slow, other_i64)
    } else {
        (it_slow, other_i64, wt, wp)
    };
    let (rt, rp) = call_prim_binary_raw(fl, opcode, at, ap, bt, bp);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    Some(unbox_owned_word(fl, out_repr, ps[0], ps[1]))
}

#[cfg(test)]
#[path = "ssa_fast_div_tests.rs"]
mod tests;
