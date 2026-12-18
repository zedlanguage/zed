//! Constant-divisor Euclidean `FastDiv` (`div`/`mod`), Lemire direct `fastmod`,
//! `RemBoundedId`, and verified scalar/boxed `i64` `bv_peephole` SSA lowering.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, Value, types};
use cranelift_module::Module;
use zed_rt::tag;
use zed_zir::{ConstVal, NodeKind, PrimOp, ValueId, ValueOrigin};

use crate::abi_map::{SsaVal, ValRepr};
use crate::proof_fold::{domain_i128_bounds, domain_singleton_i64};
use crate::proof_opts::ConstScalar;
use crate::ssa_coll::unbox_owned_word;
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_prim_boxed::call_prim_binary_raw;

/// Resolves a compile-time `i64` constant for `vid` in `O(1)`.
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
    let f = fl.mctx.zir.edge_fact(vid)?;
    domain_singleton_i64(f.domain.as_ref()?)
}

/// Resolves inclusive `i128` domain bounds `(lo, hi)` for `vid`.
pub(crate) fn resolve_i64_bounds<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    vid: ValueId,
) -> Option<(i128, i128)> {
    if let Some(k) = resolve_const_i64(fl, vid) {
        return Some((i128::from(k), i128::from(k)));
    }
    let f = fl.mctx.zir.edge_fact(vid)?;
    domain_i128_bounds(f.domain.as_ref()?)
}

/// Returns `true` when `vid` is statically proved non-negative (`>= 0`).
pub(crate) fn resolve_nonneg_i64<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, vid: ValueId) -> bool {
    resolve_i64_bounds(fl, vid).is_some_and(|(lo, _)| lo >= 0)
}

/// Emits `RemBoundedId` (`0 <= a < d => a mod d == a`, `a div d == 0`).
pub(crate) fn try_emit_bounded_const_div_mod<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    a: Value,
    d: i64,
) -> Option<Value> {
    let _ = (d > 0)
        .then(|| resolve_i64_bounds(fl, *inputs.first()?))
        .flatten()
        .filter(|&(lo, hi)| lo >= 0 && hi < i128::from(d))?;
    match op {
        PrimOp::Div => Some(fl.builder.ins().iconst(types::I64, 0)),
        PrimOp::Mod => Some(a),
        _ => None,
    }
}

/// Computes exact `(magic, shift)` for branchless Euclidean division by non-power-of-two `d >= 3`.
#[must_use]
pub(crate) const fn compute_euclid_magic(d: i64) -> Option<(u64, u8)> {
    if d < 3 || d.cast_unsigned().is_power_of_two() {
        return None;
    }
    let du = d.cast_unsigned();
    let shift = (63 - du.leading_zeros()) as u8;
    let num = (1u128 << (64 + shift as u32)) + (du as u128) - 1;
    Some(((num / (du as u128)) as u64, shift))
}

/// Computes Lemire's 2-instruction direct remainder multiplier `c = ceil(2^64 / d)`
/// when `0 <= a <= a_hi` and non-power-of-two `d >= 3` satisfy exact bounds.
#[must_use]
pub(crate) const fn compute_lemire_fastmod(d: i64, a_hi: i128) -> Option<u64> {
    if d < 3 || a_hi < 0 || d.cast_unsigned().is_power_of_two() {
        return None;
    }
    let (du128, two64, ahi) = (d.cast_unsigned() as u128, 1u128 << 64, a_hi as u128);
    let c = two64.div_ceil(du128);
    let e = c * du128 - two64;
    match (
        ahi.checked_mul(e),
        ((ahi / du128).saturating_add(1)).checked_mul(e),
    ) {
        (Some(p1), Some(p2)) if p1 < two64 && p2 < c => Some(c as u64),
        _ => None,
    }
}

/// Emits strength-reduced wrapping `i64` multiplication `x * c`.
pub(crate) fn emit_i64_mul_const<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    x: Value,
    c: i64,
) -> Value {
    let shift_opt = |fl: &mut FuncLowerCtx<'_, '_, M>, cu: u64, neg: bool| -> Option<Value> {
        let mut sh = |n: u64| {
            fl.builder
                .ins()
                .ishl_imm_u(x, i64::from(n.trailing_zeros()))
        };
        let v = if cu.is_power_of_two() {
            sh(cu)
        } else if (cu - 1).is_power_of_two() {
            let s = sh(cu - 1);
            fl.builder.ins().iadd(s, x)
        } else if (cu + 1).is_power_of_two() {
            let s = sh(cu + 1);
            let b = fl.builder.ins();
            return Some(if neg { b.isub(x, s) } else { b.isub(s, x) });
        } else {
            return None;
        };
        Some(if neg { fl.builder.ins().ineg(v) } else { v })
    };
    match c {
        0 => fl.builder.ins().iconst(types::I64, 0),
        1 => x,
        -1 => fl.builder.ins().ineg(x),
        _ if c > 1 => shift_opt(fl, c.cast_unsigned(), false)
            .unwrap_or_else(|| fl.builder.ins().imul_imm_s(x, c)),
        _ if c != i64::MIN => shift_opt(fl, c.unsigned_abs(), true)
            .unwrap_or_else(|| fl.builder.ins().imul_imm_s(x, c)),
        _ => fl.builder.ins().imul_imm_s(x, c),
    }
}

/// Emits division-free Euclidean `a div d` for compile-time constant `d`.
pub(crate) fn emit_const_euclid_div<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    a: Value,
    d: i64,
    a_nonneg: bool,
) -> Option<Value> {
    match d {
        1 => return Some(a),
        -1 => return Some(fl.builder.ins().ineg(a)),
        i64::MIN => return Some(fl.builder.ins().ushr_imm_u(a, 63)),
        _ if d <= -2 => {
            let q_pos = emit_const_euclid_div(fl, a, d.wrapping_neg(), a_nonneg)?;
            return Some(fl.builder.ins().ineg(q_pos));
        }
        _ if d < 2 => return None,
        _ => {}
    }
    let du = d.cast_unsigned();
    if du.is_power_of_two() {
        let k = i64::from(du.trailing_zeros());
        let b = fl.builder.ins();
        return Some(if a_nonneg {
            b.ushr_imm_u(a, k)
        } else {
            b.sshr_imm_s(a, k)
        });
    }
    let (magic, shift) = compute_euclid_magic(d)?;
    let m_val = fl.builder.ins().iconst(types::I64, magic.cast_signed());
    let (u, mask) = if a_nonneg {
        (a, None)
    } else {
        let m = fl.builder.ins().sshr_imm_s(a, 63);
        (fl.builder.ins().bxor(a, m), Some(m))
    };
    let hi = fl.builder.ins().umulhi(u, m_val);
    let q = fl.builder.ins().ushr_imm_u(hi, i64::from(shift));
    Some(mask.map_or(q, |m| fl.builder.ins().bxor(q, m)))
}

/// Emits division-free positive Euclidean `a mod d` for compile-time constant `d > 0`,
/// using Lemire's 2-instruction `umulhi(a * c, d)` whenever domain bounds allow.
pub(crate) fn emit_const_euclid_mod_pos<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    a: Value,
    d: i64,
    a_nonneg: bool,
) -> Option<Value> {
    if d == 1 {
        return Some(fl.builder.ins().iconst(types::I64, 0));
    } else if d < 2 {
        return None;
    }
    if d.cast_unsigned().is_power_of_two() {
        return Some(fl.builder.ins().band_imm_s(a, d - 1));
    }
    let lemire_hi = if a_nonneg {
        inputs
            .first()
            .and_then(|&v| resolve_i64_bounds(fl, v))
            .map_or(i64::MAX as i128, |(_, hi)| hi.min(i64::MAX as i128))
    } else {
        -1
    };
    if a_nonneg && let Some(c) = compute_lemire_fastmod(d, lemire_hi) {
        let c_val = fl.builder.ins().iconst(types::I64, c.cast_signed());
        let d_val = fl.builder.ins().iconst(types::I64, d);
        let lowbits = fl.builder.ins().imul(a, c_val);
        return Some(fl.builder.ins().umulhi(lowbits, d_val));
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
    Some(match op {
        PrimOp::Add if cb == Some(0) => a,
        PrimOp::Add if ca == Some(0) => b,
        PrimOp::Add => fl.builder.ins().iadd(a, b),
        PrimOp::Sub if cb == Some(0) => a,
        PrimOp::Sub if ca == Some(0) => fl.builder.ins().ineg(b),
        PrimOp::Sub => fl.builder.ins().isub(a, b),
        PrimOp::Mul => match (cb, ca) {
            (Some(c), _) => emit_i64_mul_const(fl, a, c),
            (_, Some(c)) => emit_i64_mul_const(fl, b, c),
            _ => fl.builder.ins().imul(a, b),
        },
        _ => return None,
    })
}

fn emit_const_arith_side<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    x: Value,
    c: i64,
    c_is_rhs: bool,
) -> Option<SsaVal> {
    Some(SsaVal::I64(match op {
        PrimOp::Add if c == 0 => x,
        PrimOp::Add => fl.builder.ins().iadd_imm_s(x, c),
        PrimOp::Sub if c == 0 => {
            if c_is_rhs {
                x
            } else {
                fl.builder.ins().ineg(x)
            }
        }
        PrimOp::Sub => {
            let cv = fl.builder.ins().iconst(types::I64, c);
            if c_is_rhs {
                fl.builder.ins().isub(x, cv)
            } else {
                fl.builder.ins().isub(cv, x)
            }
        }
        PrimOp::Mul => emit_i64_mul_const(fl, x, c),
        _ => return None,
    }))
}

/// Fast path when `lhs` is unboxed `I64` and `rhs` is a compile-time `i64` constant.
pub(crate) fn try_emit_i64_const_rhs<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    a: Value,
    elide_overflow: bool,
) -> Option<SsaVal> {
    let c = resolve_const_i64(fl, *inputs.get(1)?)?;
    let a_nonneg = inputs.first().is_some_and(|&v| resolve_nonneg_i64(fl, v));
    match op {
        PrimOp::Div if c == -1 && elide_overflow => Some(SsaVal::I64(fl.builder.ins().ineg(a))),
        PrimOp::Div if c > 0 || c <= -2 => try_emit_bounded_const_div_mod(fl, op, inputs, a, c)
            .or_else(|| emit_const_euclid_div(fl, a, c, a_nonneg))
            .map(SsaVal::I64),
        PrimOp::Mod if c > 0 => try_emit_bounded_const_div_mod(fl, op, inputs, a, c)
            .or_else(|| emit_const_euclid_mod_pos(fl, inputs, a, c, a_nonneg))
            .map(SsaVal::I64),
        _ if elide_overflow => emit_const_arith_side(fl, op, a, c, true),
        _ => None,
    }
}

/// Fast path when `rhs` is unboxed `I64` and `lhs` is a compile-time `i64` constant.
pub(crate) fn try_emit_i64_const_lhs<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    b: Value,
    elide_overflow: bool,
) -> Option<SsaVal> {
    let c = elide_overflow.then(|| resolve_const_i64(fl, *inputs.first()?))??;
    emit_const_arith_side(fl, op, b, c, false)
}

#[derive(Clone, Copy)]
enum WordConstFast {
    Identity,
    Const(i64),
    NegChecked,
    ConstDiv(i64),
    ConstMod(i64),
}

fn classify_word_const(op: PrimOp, c: i64, word_is_lhs: bool) -> Option<(WordConstFast, u32)> {
    use PrimOp as P;
    use WordConstFast as W;
    Some(match (op, c, word_is_lhs) {
        (P::Add, 0, _) => (W::Identity, 1),
        (P::Sub, 0, true) => (W::Identity, 2),
        (P::Mul, 1, _) => (W::Identity, 3),
        (P::Mul, 0, _) => (W::Const(0), 3),
        (P::Mul, -1, _) => (W::NegChecked, 3),
        (P::Div, 1, true) => (W::Identity, 4),
        (P::Div, -1, true) => (W::NegChecked, 4),
        (P::Mod, 1, true) => (W::Const(0), 5),
        (P::Div, d, true) if d >= 2 || d <= -2 => (W::ConstDiv(d), 4),
        (P::Mod, d, true) if d >= 2 => (W::ConstMod(d), 5),
        (P::BitAnd, 0, _) => (W::Const(0), 19),
        (P::BitAnd, -1, _) => (W::Identity, 19),
        (P::BitOr, 0, _) => (W::Identity, 20),
        (P::BitOr, -1, _) => (W::Const(-1), 20),
        (P::BitXor, 0, _) => (W::Identity, 21),
        _ => return None,
    })
}

fn match_word_const_operands<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    vals: &[SsaVal],
) -> Option<(bool, Value, Value, Option<Value>, Value, i64)> {
    let c0 = || inputs.first().and_then(|&v| resolve_const_i64(fl, v));
    let c1 = || inputs.get(1).and_then(|&v| resolve_const_i64(fl, v));
    match vals {
        [SsaVal::Word(wt, wp), SsaVal::I64(b)] => Some((true, *wt, *wp, None, *b, c1()?)),
        [SsaVal::I64(a), SsaVal::Word(wt, wp)] => Some((false, *wt, *wp, None, *a, c0()?)),
        [SsaVal::Word(ta, pa), SsaVal::Word(tb, pb)] => c1()
            .map(|c| (true, *ta, *pa, Some(*tb), *pb, c))
            .or_else(|| c0().map(|c| (false, *tb, *pb, Some(*ta), *pa, c))),
        _ => None,
    }
}

fn jump_merge<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    blk: Block,
    i64_out: bool,
    t: Option<Value>,
    p: Value,
) {
    if i64_out {
        let v = t.map_or(p, |tv| {
            match unbox_owned_word(fl, ValRepr::UnboxedI64, tv, p) {
                SsaVal::I64(iv) => iv,
                _ => p,
            }
        });
        fl.builder.ins().jump(blk, &[BlockArg::Value(v)]);
        return;
    }
    let tv = t.unwrap_or_else(|| fl.builder.ins().iconst(types::I64, tag::INT as i64));
    fl.builder
        .ins()
        .jump(blk, &[BlockArg::Value(tv), BlockArg::Value(p)]);
}

/// Overflow-free `tag::INT` fast path for `(Word, const)`, `(const, Word)`, and
/// `(Word, Word)` with a constant operand, with cold `BigInt` fallback.
pub(crate) fn try_emit_word_const_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    vals: &[SsaVal],
    out_repr: ValRepr,
    f32_flag: u32,
) -> Option<SsaVal> {
    if f32_flag != 0 || crate::ssa_prim_domain::is_cryptosafe_func(fl) {
        return None;
    }
    let (word_is_lhs, wt, wp, other_t, other_p, c) = match_word_const_operands(fl, inputs, vals)?;
    let (kind, opcode) = classify_word_const(op, c, word_is_lhs)?;
    let [fast_blk, slow_blk, merge_blk] = [0; 3].map(|_| fl.builder.create_block());
    fl.builder.set_cold_block(slow_blk);
    let want_i64 = out_repr == ValRepr::UnboxedI64;
    fl.builder.append_block_param(merge_blk, types::I64);
    if !want_i64 {
        fl.builder.append_block_param(merge_blk, types::I64);
    }
    let is_int = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, wt, tag::INT as i64);
    let guard = if matches!(kind, WordConstFast::NegChecked) {
        let not_min = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, wp, i64::MIN);
        fl.builder.ins().band(is_int, not_min)
    } else {
        is_int
    };
    fl.builder.ins().brif(guard, fast_blk, &[], slow_blk, &[]);

    fl.builder.switch_to_block(fast_blk);
    fl.builder.seal_block(fast_blk);
    let a_nonneg = word_is_lhs && inputs.first().is_some_and(|&v| resolve_nonneg_i64(fl, v));
    let fast_p = match kind {
        WordConstFast::Identity => wp,
        WordConstFast::Const(k) => fl.builder.ins().iconst(types::I64, k),
        WordConstFast::NegChecked => fl.builder.ins().ineg(wp),
        WordConstFast::ConstDiv(d) => try_emit_bounded_const_div_mod(fl, op, inputs, wp, d)
            .or_else(|| emit_const_euclid_div(fl, wp, d, a_nonneg))?,
        WordConstFast::ConstMod(d) => try_emit_bounded_const_div_mod(fl, op, inputs, wp, d)
            .or_else(|| emit_const_euclid_mod_pos(fl, inputs, wp, d, a_nonneg))?,
    };
    jump_merge(fl, merge_blk, want_i64, None, fast_p);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let ot = other_t.unwrap_or_else(|| fl.builder.ins().iconst(types::I64, tag::INT as i64));
    let (at, ap, bt, bp) = if word_is_lhs {
        (wt, wp, ot, other_p)
    } else {
        (ot, other_p, wt, wp)
    };
    let (rt, rp) = call_prim_binary_raw(fl, opcode, at, ap, bt, bp);
    jump_merge(fl, merge_blk, want_i64, Some(rt), rp);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    Some(if want_i64 {
        SsaVal::I64(ps[0])
    } else {
        unbox_owned_word(fl, out_repr, ps[0], ps[1])
    })
}

/// Returns `true` when `a <op> b` on inclusive `i128` bounds cannot overflow `i64`.
#[must_use]
pub(crate) fn arith_bounds_fit_i64(op: PrimOp, a: (i128, i128), b: (i128, i128)) -> bool {
    let in_i64 = |v: i128| (i128::from(i64::MIN)..=i128::from(i64::MAX)).contains(&v);
    match op {
        PrimOp::Add => in_i64(a.0 + b.0) && in_i64(a.1 + b.1),
        PrimOp::Sub => in_i64(a.0 - b.1) && in_i64(a.1 - b.0),
        PrimOp::Mul => [
            a.0.checked_mul(b.0),
            a.0.checked_mul(b.1),
            a.1.checked_mul(b.0),
            a.1.checked_mul(b.1),
        ]
        .into_iter()
        .all(|p| p.is_some_and(in_i64)),
        _ => false,
    }
}

#[cfg(test)]
#[path = "ssa_fast_div_tests.rs"]
mod tests;
