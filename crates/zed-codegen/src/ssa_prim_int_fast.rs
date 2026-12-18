//! `IntDomain`-proven overflow-free `Int64` codegen fast paths (`§6.1`).
//!
//! Proves from `EdgeFact` domains (`IntInterval`, `finite_set`, `congruence`)
//! and bounded structural producers (`BitAnd` masks, `BitOr`/`BitXor`, positive
//! `Mod`, `Shr`, `Abs`, `Neg`, and shallow `Add`/`Sub`/`Mul`/`Shl`) when the
//! exact arbitrary-precision result of `Add`, `Sub`, `Mul`, `Neg`, `Abs`,
//! `Shl`, or `Shr` fits strictly inside signed `i64` (`[i64::MIN, i64::MAX]`).
//! When proved, codegen emits direct branchless Cranelift instructions with
//! zero overflow checks and zero `BigInt` cold-stub promotion; otherwise it
//! falls back to checked/arbitrary-precision lowering.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, Value};
use cranelift_module::Module;
use zed_zir::{NodeKind, PrimOp, ValueId, ValueOrigin};

use crate::abi_map::SsaVal;
use crate::proof_fold::domain_i128_bounds;
use crate::proof_opts::NodeOptInfo;
use crate::ssa_fast_div::resolve_const_i64;
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_prim_domain::is_cryptosafe_func;

const I64_MIN_128: i128 = i64::MIN as i128;
const I64_MAX_128: i128 = i64::MAX as i128;
const MAX_DOMAIN_DEPTH: u8 = 4;

/// Returns `true` when `[lo, hi]` lies strictly inside signed `i64`.
#[must_use]
pub(crate) const fn bounds_fit_i64(lo: i128, hi: i128) -> bool {
    lo <= hi && lo >= I64_MIN_128 && hi <= I64_MAX_128
}

/// Computes exact `i128` interval bounds for `Add`, `Sub`, or `Mul`.
#[must_use]
pub(crate) fn arith_interval(op: PrimOp, a: (i128, i128), b: (i128, i128)) -> Option<(i128, i128)> {
    match op {
        PrimOp::Add => a.0.checked_add(b.0).zip(a.1.checked_add(b.1)),
        PrimOp::Sub => a.0.checked_sub(b.1).zip(a.1.checked_sub(b.0)),
        PrimOp::Mul => {
            let mut lo = i128::MAX;
            let mut hi = i128::MIN;
            for (x, y) in [(a.0, b.0), (a.0, b.1), (a.1, b.0), (a.1, b.1)] {
                let p = x.checked_mul(y)?;
                lo = lo.min(p);
                hi = hi.max(p);
            }
            Some((lo, hi))
        }
        _ => None,
    }
}

/// Returns `true` when `a <op> b` cannot overflow signed `i64` for `Add`/`Sub`/`Mul`.
#[must_use]
pub(crate) fn binop_bounds_fit_i64(op: PrimOp, a: (i128, i128), b: (i128, i128)) -> bool {
    arith_interval(op, a, b).is_some_and(|(lo, hi)| bounds_fit_i64(lo, hi))
}

/// Returns `true` when `-a` fits in signed `i64` (i.e. `a != i64::MIN`).
#[must_use]
pub(crate) fn neg_bounds_fit_i64(a: (i128, i128)) -> bool {
    a.1.checked_neg()
        .zip(a.0.checked_neg())
        .is_some_and(|(lo, hi)| bounds_fit_i64(lo, hi))
}

/// Returns `true` when `abs(a)` fits in signed `i64` (i.e. `a > i64::MIN`).
#[must_use]
pub(crate) const fn abs_bounds_fit_i64(a: (i128, i128)) -> bool {
    a.0 <= a.1 && a.0 > I64_MIN_128 && a.1 <= I64_MAX_128
}

/// Returns `true` when shift count `[k_lo, k_hi]` lies in `0..=63`.
#[must_use]
pub(crate) const fn shift_count_in_range(k: (i128, i128)) -> bool {
    k.0 <= k.1 && k.0 >= 0 && k.1 <= 63
}

/// Computes exact `i128` bounds for `a << k` when `0 <= k_lo <= k_hi <= 63`.
#[must_use]
pub(crate) fn shl_interval(a: (i128, i128), k: (i128, i128)) -> Option<(i128, i128)> {
    if !shift_count_in_range(k) {
        return None;
    }
    let s_lo = 1i128 << (k.0 as u32);
    let s_hi = 1i128 << (k.1 as u32);
    let mut lo = i128::MAX;
    let mut hi = i128::MIN;
    for (x, s) in [(a.0, s_lo), (a.0, s_hi), (a.1, s_lo), (a.1, s_hi)] {
        let p = x.checked_mul(s)?;
        lo = lo.min(p);
        hi = hi.max(p);
    }
    Some((lo, hi))
}

/// Returns `true` when `a << k` fits strictly in signed `i64` for all `a`, `k`.
#[must_use]
pub(crate) fn shl_bounds_fit_i64(a: (i128, i128), k: (i128, i128)) -> bool {
    shl_interval(a, k).is_some_and(|(lo, hi)| bounds_fit_i64(lo, hi))
}

/// Computes exact `i128` bounds for arithmetic `a >> k` when `0 <= k_lo <= k_hi <= 63`.
#[must_use]
pub(crate) fn shr_interval(a: (i128, i128), k: (i128, i128)) -> Option<(i128, i128)> {
    if !shift_count_in_range(k) {
        return None;
    }
    let (kl, kh) = (k.0 as u32, k.1 as u32);
    let lo = if a.0 >= 0 { a.0 >> kh } else { a.0 >> kl };
    let hi = if a.1 >= 0 { a.1 >> kl } else { a.1 >> kh };
    Some((lo, hi))
}

/// Computes sound `i128` bounds for `a & b` when at least one side is non-negative.
#[must_use]
pub(crate) fn bitand_bounds(
    a: Option<(i128, i128)>,
    b: Option<(i128, i128)>,
) -> Option<(i128, i128)> {
    let a_hi = a.and_then(|(lo, hi)| (lo >= 0 && lo <= hi).then_some(hi));
    let b_hi = b.and_then(|(lo, hi)| (lo >= 0 && lo <= hi).then_some(hi));
    match (a_hi, b_hi) {
        (Some(ah), Some(bh)) => Some((0, ah.min(bh))),
        (Some(h), None) | (None, Some(h)) => Some((0, h)),
        (None, None) => None,
    }
}

/// Computes sound `i128` bounds for `a | b` or `a ^ b` on non-negative `i64` ranges.
#[must_use]
pub(crate) fn bitor_xor_bounds(a: (i128, i128), b: (i128, i128)) -> Option<(i128, i128)> {
    if a.0 < 0 || b.0 < 0 || a.1 > I64_MAX_128 || b.1 > I64_MAX_128 || a.0 > a.1 || b.0 > b.1 {
        return None;
    }
    let combined = (a.1 as u64) | (b.1 as u64);
    let mask = if combined == 0 {
        0
    } else {
        u64::MAX >> combined.leading_zeros()
    };
    Some((0, i128::from(mask)))
}

fn intersect_bounds(a: Option<(i128, i128)>, b: Option<(i128, i128)>) -> Option<(i128, i128)> {
    match (a, b) {
        (Some((al, ah)), Some((bl, bh))) => {
            let lo = al.max(bl);
            let hi = ah.min(bh);
            if lo <= hi {
                Some((lo, hi))
            } else {
                Some((al, ah))
            }
        }
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    }
}

fn prim_structural_bounds<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    ins: &[ValueId],
    depth: u8,
) -> Option<(i128, i128)> {
    let next = depth.checked_sub(1)?;
    match (op, ins) {
        (PrimOp::Neg, &[src]) => {
            let (slo, shi) = resolve_proven_i128_bounds(fl, src, next)?;
            shi.checked_neg().zip(slo.checked_neg())
        }
        (PrimOp::Abs, &[src]) => {
            let (slo, shi) = resolve_proven_i128_bounds(fl, src, next)?;
            let lo = if slo >= 0 {
                slo
            } else if shi <= 0 {
                shi.checked_neg()?
            } else {
                0
            };
            let hi = slo.checked_abs()?.max(shi.checked_abs()?);
            Some((lo, hi))
        }
        (PrimOp::BitAnd, &[lhs, rhs]) => {
            let a = resolve_proven_i128_bounds(fl, lhs, next);
            let b = resolve_proven_i128_bounds(fl, rhs, next);
            bitand_bounds(a, b)
        }
        (PrimOp::BitOr | PrimOp::BitXor, &[lhs, rhs]) => {
            let a = resolve_proven_i128_bounds(fl, lhs, next)?;
            let b = resolve_proven_i128_bounds(fl, rhs, next)?;
            bitor_xor_bounds(a, b)
        }
        (PrimOp::Mod, &[_, rhs]) => {
            let (blo, bhi) = resolve_proven_i128_bounds(fl, rhs, next)?;
            (blo >= 1 && bhi >= blo).then_some((0, bhi - 1))
        }
        (PrimOp::Add | PrimOp::Sub | PrimOp::Mul, &[lhs, rhs]) => {
            let a = resolve_proven_i128_bounds(fl, lhs, next)?;
            let b = resolve_proven_i128_bounds(fl, rhs, next)?;
            arith_interval(op, a, b)
        }
        (PrimOp::Shl, &[lhs, rhs]) => {
            let a = resolve_proven_i128_bounds(fl, lhs, next)?;
            let k = resolve_proven_i128_bounds(fl, rhs, next)?;
            shl_interval(a, k)
        }
        (PrimOp::Shr, &[lhs, rhs]) => {
            let a = resolve_proven_i128_bounds(fl, lhs, next)?;
            let k = resolve_proven_i128_bounds(fl, rhs, next)?;
            shr_interval(a, k)
        }
        _ => None,
    }
}

/// Resolves sound inclusive `i128` bounds `(lo, hi)` for `vid` from constants,
/// `EdgeFact::domain`, and bounded structural producers.
pub(crate) fn resolve_proven_i128_bounds<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    vid: ValueId,
    depth: u8,
) -> Option<(i128, i128)> {
    if let Some(c) = resolve_const_i64(fl, vid) {
        return Some((i128::from(c), i128::from(c)));
    }
    let edge_b = fl
        .mctx
        .zir
        .edge_fact(vid)
        .and_then(|f| f.domain.as_ref())
        .and_then(domain_i128_bounds);
    if let Some(ValueOrigin::NodeOutput { node, .. }) =
        fl.mctx.zir.values.get(vid).map(|v| v.origin)
        && let Some(nd) = fl.mctx.zir.nodes.get(node)
        && let NodeKind::Prim(op) = nd.kind
        && let Some(ins) = fl.mctx.zir.node_inputs(node)
    {
        let struct_b = prim_structural_bounds(fl, op, ins, depth);
        if op == PrimOp::Neg {
            // Recompute Neg strictly from its operand so forged EdgeFacts cannot flip signs.
            return struct_b;
        }
        return intersect_bounds(edge_b, struct_b);
    }
    edge_b
}

/// Returns `true` when `IntDomain` / structural bounds prove `Add`/`Sub`/`Mul`
/// fits strictly inside signed `i64` with zero overflow.
pub(crate) fn domain_proves_binop_no_overflow<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
) -> bool {
    if !fl.mctx.opt.enabled || !matches!(op, PrimOp::Add | PrimOp::Sub | PrimOp::Mul) {
        return false;
    }
    let &[lhs, rhs] = inputs else {
        return false;
    };
    let Some(a) = resolve_proven_i128_bounds(fl, lhs, MAX_DOMAIN_DEPTH) else {
        return false;
    };
    let Some(b) = resolve_proven_i128_bounds(fl, rhs, MAX_DOMAIN_DEPTH) else {
        return false;
    };
    binop_bounds_fit_i64(op, a, b)
}

/// Lowers `PrimOp::Neg` and `PrimOp::Abs` on unboxed `i64` to single-instruction
/// Cranelift SSA when `elide_overflow` or `IntDomain` / structural bounds prove
/// the result fits in signed `i64`.
pub(crate) fn try_emit_domain_i64_unary<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    a: Value,
    elide_overflow: bool,
) -> Option<SsaVal> {
    if !fl.mctx.opt.enabled {
        return None;
    }
    let &[vid] = inputs else {
        return None;
    };
    let bounds = resolve_proven_i128_bounds(fl, vid, MAX_DOMAIN_DEPTH);
    match op {
        PrimOp::Neg => {
            let safe = elide_overflow || bounds.is_some_and(neg_bounds_fit_i64);
            safe.then(|| SsaVal::I64(fl.builder.ins().ineg(a)))
        }
        PrimOp::Abs => {
            if bounds.is_some_and(|(lo, _)| lo >= 0) {
                return Some(SsaVal::I64(a));
            }
            if bounds.is_some_and(|(lo, hi)| hi <= 0 && (elide_overflow || lo > I64_MIN_128)) {
                return Some(SsaVal::I64(fl.builder.ins().ineg(a)));
            }
            let safe = elide_overflow || bounds.is_some_and(abs_bounds_fit_i64);
            safe.then(|| SsaVal::I64(fl.builder.ins().iabs(a)))
        }
        _ => None,
    }
}

/// Lowers `PrimOp::Shl` and `PrimOp::Shr` on unboxed `i64` to direct single-instruction
/// Cranelift `ishl`/`sshr` (or immediate variants) when `IntDomain` / structural
/// bounds prove `0 <= k <= 63` and (for `Shl`) no signed 64-bit overflow.
pub(crate) fn try_emit_domain_i64_shift<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    (a, b): (Value, Value),
    opt: NodeOptInfo,
) -> Option<SsaVal> {
    if !fl.mctx.opt.enabled || !matches!(op, PrimOp::Shl | PrimOp::Shr) {
        return None;
    }
    let &[a_vid, b_vid] = inputs else {
        return None;
    };
    let const_k = resolve_const_i64(fl, b_vid);
    if is_cryptosafe_func(fl) && const_k.is_none() {
        return None;
    }
    let k_bounds = resolve_proven_i128_bounds(fl, b_vid, MAX_DOMAIN_DEPTH)?;
    if !shift_count_in_range(k_bounds) {
        return None;
    }
    if op == PrimOp::Shr {
        let res = match const_k {
            Some(0) => a,
            Some(k) => fl.builder.ins().sshr_imm_s(a, k),
            None => fl.builder.ins().sshr(a, b),
        };
        return Some(SsaVal::I64(res));
    }
    let safe = opt.elide_overflow
        || resolve_proven_i128_bounds(fl, a_vid, MAX_DOMAIN_DEPTH)
            .is_some_and(|ab| shl_bounds_fit_i64(ab, k_bounds));
    if !safe {
        return None;
    }
    let res = match const_k {
        Some(0) => a,
        Some(k) => fl.builder.ins().ishl_imm_u(a, k),
        None => fl.builder.ins().ishl(a, b),
    };
    Some(SsaVal::I64(res))
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
    use zed_span::Span;
    use zed_zir::{
        ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, ZirType,
        plan_module_rc,
    };

    use super::*;
    use crate::{JitConfig, JitModule};

    #[test]
    fn pure_bounds_helpers_cover_safe_and_overflow_boundaries() {
        assert!(bounds_fit_i64(I64_MIN_128, I64_MAX_128));
        assert!(!bounds_fit_i64(I64_MAX_128 + 1, I64_MAX_128 + 1));
        assert!(!bounds_fit_i64(10, 5));

        let (min, max) = (I64_MIN_128, I64_MAX_128);
        assert!(binop_bounds_fit_i64(PrimOp::Add, (0, 255), (0, 255)));
        assert!(!binop_bounds_fit_i64(PrimOp::Add, (max, max), (1, 1)));
        assert!(binop_bounds_fit_i64(PrimOp::Sub, (0, 255), (0, 255)));
        assert!(!binop_bounds_fit_i64(PrimOp::Sub, (min, min), (1, 1)));
        assert!(binop_bounds_fit_i64(
            PrimOp::Mul,
            (-1000, 1000),
            (-1000, 1000)
        ));
        assert!(!binop_bounds_fit_i64(PrimOp::Mul, (min, min), (-1, -1)));
        assert!(!binop_bounds_fit_i64(PrimOp::Div, (0, 10), (1, 10)));

        assert!(neg_bounds_fit_i64((I64_MIN_128 + 1, I64_MAX_128)));
        assert!(!neg_bounds_fit_i64((I64_MIN_128, 0)));
        assert!(abs_bounds_fit_i64((I64_MIN_128 + 1, I64_MAX_128)));
        assert!(!abs_bounds_fit_i64((I64_MIN_128, 10)));

        assert!(shift_count_in_range((0, 63)));
        assert!(!shift_count_in_range((-1, 10)));
        assert!(!shift_count_in_range((0, 64)));

        assert!(shl_bounds_fit_i64((0, 127), (0, 56)));
        assert!(shl_bounds_fit_i64((-1, 0), (0, 63)));
        assert!(!shl_bounds_fit_i64((1, 1), (63, 63)));
        assert!(!shl_bounds_fit_i64((0, 255), (0, 63)));
        assert_eq!(shl_interval((0, 10), (-1, 2)), None);

        assert_eq!(shr_interval((0, 255), (0, 4)), Some((0, 255)));
        assert_eq!(shr_interval((-16, -4), (1, 2)), Some((-8, -1)));
        assert_eq!(shr_interval((-16, 16), (1, 2)), Some((-8, 8)));
        assert_eq!(shr_interval((0, 10), (0, 64)), None);

        assert_eq!(
            bitand_bounds(Some((-100, 100)), Some((0, 255))),
            Some((0, 255))
        );
        assert_eq!(
            bitand_bounds(Some((0, 127)), Some((0, 255))),
            Some((0, 127))
        );
        assert_eq!(bitand_bounds(Some((-10, -1)), Some((-5, -1))), None);

        assert_eq!(bitor_xor_bounds((0, 127), (0, 255)), Some((0, 255)));
        assert_eq!(bitor_xor_bounds((0, 0), (0, 0)), Some((0, 0)));
        assert_eq!(bitor_xor_bounds((-1, 10), (0, 10)), None);

        assert_eq!(
            intersect_bounds(Some((0, 100)), Some((10, 50))),
            Some((10, 50))
        );
        assert_eq!(
            intersect_bounds(Some((0, 10)), Some((20, 30))),
            Some((0, 10))
        );
        assert_eq!(intersect_bounds(None, None), None);
    }

    #[test]
    fn masked_varint_and_boundary_ops_codegen_end_to_end() -> Result<(), Box<dyn std::error::Error>>
    {
        let mut it = Interner::new();
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();
        let mut i64_fact = EdgeFact::typed(ZirType::Int);
        i64_fact.domain = Some(DomainSummary {
            interval: Some(IntInterval::closed(
                Int::from(i64::MIN),
                Int::from(i64::MAX),
            )),
            ..Default::default()
        });
        let any_i = EdgeFact::typed(ZirType::Int);
        let (fid, r, ps) = b.begin_function(
            it.intern("masked_ops"),
            &[ParamSpec::new(i64_fact.clone()), ParamSpec::new(i64_fact)],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (_, m7f) = b.emit_const(r, ConstVal::Int(Int::from(0x7fi64)), any_i.clone(), sp)?;
        let (_, m1f) = b.emit_const(r, ConstVal::Int(Int::from(0x1fi64)), any_i.clone(), sp)?;
        let (_, c7) = b.emit_const(r, ConstVal::Int(Int::from(7i64)), any_i.clone(), sp)?;
        let (_, c0) = b.emit_const(r, ConstVal::Int(Int::from(0i64)), any_i.clone(), sp)?;
        let (_, bx) = b.emit_prim(r, PrimOp::BitAnd, &[ps[0], m7f], any_i.clone(), sp)?;
        let (_, by) = b.emit_prim(r, PrimOp::BitAnd, &[ps[1], m7f], any_i.clone(), sp)?;
        let (_, sh) = b.emit_prim(r, PrimOp::BitAnd, &[ps[1], m1f], any_i.clone(), sp)?;
        let (_, sum) = b.emit_prim(r, PrimOp::Add, &[bx, by], any_i.clone(), sp)?;
        let (_, diff) = b.emit_prim(r, PrimOp::Sub, &[bx, by], any_i.clone(), sp)?;
        let (_, prod) = b.emit_prim(r, PrimOp::Mul, &[bx, by], any_i.clone(), sp)?;
        let (_, neg_bx) = b.emit_prim(r, PrimOp::Neg, &[bx], any_i.clone(), sp)?;
        let (_, abs_neg) = b.emit_prim(r, PrimOp::Abs, &[neg_bx], any_i.clone(), sp)?;
        let (_, abs_diff) = b.emit_prim(r, PrimOp::Abs, &[diff], any_i.clone(), sp)?;
        let (_, shl_v) = b.emit_prim(r, PrimOp::Shl, &[bx, sh], any_i.clone(), sp)?;
        let (_, shl_0) = b.emit_prim(r, PrimOp::Shl, &[bx, c0], any_i.clone(), sp)?;
        let (_, shr_v) = b.emit_prim(r, PrimOp::Shr, &[ps[0], sh], any_i.clone(), sp)?;
        let (_, shr_0) = b.emit_prim(r, PrimOp::Shr, &[bx, c0], any_i.clone(), sp)?;
        let (_, m_mod) = b.emit_prim(r, PrimOp::Mod, &[ps[0], c7], any_i.clone(), sp)?;
        let (_, or_v) = b.emit_prim(r, PrimOp::BitOr, &[bx, by], any_i.clone(), sp)?;
        let mut acc = sum;
        for v in [
            prod, abs_neg, abs_diff, shl_v, shl_0, shr_v, shr_0, m_mod, or_v,
        ] {
            let (_, next) = b.emit_prim(r, PrimOp::Add, &[acc, v], any_i.clone(), sp)?;
            acc = next;
        }
        b.set_region_results(r, &[acc])?;
        let m = b.finish();
        let rc = plan_module_rc(&m)?;
        let jit = JitModule::compile(&m, &rc, JitConfig::default())?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let sym = it.intern("masked_ops");
        let out = jit.call_by_name_owned(
            sym,
            &mut ctx,
            &[&OwnedWord::int(0x123), &OwnedWord::int(0x405)],
        )?;
        assert_eq!(out.as_int(), Some(1522));
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0);
        Ok(())
    }
}
