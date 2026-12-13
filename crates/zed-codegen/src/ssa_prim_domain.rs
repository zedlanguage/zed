//! `DomainSummary`-guided unboxed `i64` SSA lowering (`Z3OptPass2`).
//!
//! Exploits Zed's static `IntInterval` and `Congruence` edge proofs to emit
//! branchless, zero-C-ABI Cranelift SSA for `abs`, bounded `shl`/`shr`, and
//! bounded / non-negative / congruence-exact Euclidean `div`/`mod`. Every rule
//! is backed by a machine-checked Lean 4 theorem in `verify/lean/ZedVerify.lean`
//! (`ZedVerify.Z3OptPass2`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_module::Module;
use zed_num::Int;
use zed_zir::{Congruence, NodeKind, PrimOp, ValueId, ValueOrigin};

use crate::abi_map::SsaVal;
use crate::proof_opts::NodeOptInfo;
use crate::ssa_fast_div::resolve_const_i64 as const_i64_value;
use crate::ssa_lower::FuncLowerCtx;

/// Returns proved inclusive `(lo, hi)` `i64` bounds of `vid`, recomputing
/// `PrimOp::Neg` from its operand so forged intermediate `EdgeFact`s cannot
/// invert sign proofs.
fn domain_bounds_i64<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    vid: ValueId,
    depth: u8,
) -> (Option<i64>, Option<i64>) {
    if let Some(c) = const_i64_value(fl, vid) {
        return (Some(c), Some(c));
    }
    if depth > 0
        && let Some(ValueOrigin::NodeOutput { node, .. }) =
            fl.mctx.zir.values.get(vid).map(|v| v.origin)
        && let Some(node_ref) = fl.mctx.zir.nodes.get(node)
        && node_ref.kind == NodeKind::Prim(PrimOp::Neg)
        && let Some(&[src]) = fl.mctx.zir.node_inputs(node)
    {
        let (slo, shi) = domain_bounds_i64(fl, src, depth - 1);
        return (
            shi.and_then(i64::checked_neg),
            slo.and_then(i64::checked_neg),
        );
    }
    let iv = fl
        .mctx
        .zir
        .edge_fact(vid)
        .and_then(|f| f.domain.as_ref())
        .and_then(|d| d.interval.as_ref());
    (
        iv.and_then(|i| i.lo.as_ref().and_then(Int::to_i64)),
        iv.and_then(|i| i.hi.as_ref().and_then(Int::to_i64)),
    )
}

/// Returns `true` when `cg` proves `x ≡ 0 (mod d)` for positive `d > 0`.
pub(crate) fn congruence_divisible_by(cg: &Congruence, d: i64) -> bool {
    if d <= 0 {
        return false;
    }
    let dv = Int::from(d);
    let rem_r = cg.rem.rem_positive(&dv).is_ok_and(|r| r.is_zero());
    if !rem_r {
        return false;
    }
    cg.modulus.is_zero() || cg.modulus.rem_positive(&dv).is_ok_and(|r| r.is_zero())
}

/// Returns `true` when `a * 2^k` fits in signed `i64` for all `a in [a_lo, a_hi]`
/// and `0 <= k <= k_hi <= 63`.
pub(crate) fn shl_fits_i64(a_lo: i64, a_hi: i64, k_hi: u32) -> bool {
    if k_hi > 63 {
        return false;
    }
    let scale = 1i128 << k_hi;
    let lo = i128::from(a_lo) * scale;
    let hi = i128::from(a_hi) * scale;
    let min = i128::from(i64::MIN);
    let max = i128::from(i64::MAX);
    lo >= min && lo <= max && hi >= min && hi <= max
}

/// Lowers `PrimOp::Abs` on unboxed `i64` using proved sign bounds:
/// - `a >= 0` -> `a` (zero instructions, `peep_abs_nonneg`),
/// - `a <= 0` and `a != i64::MIN` -> `-a` (`ineg`, `peep_abs_nonpos`),
/// - otherwise `iabs(a)` when `elide_overflow` is proved, or `None` (boxed fallback).
pub(crate) fn try_emit_domain_abs<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    a: Value,
    elide_overflow: bool,
) -> Option<SsaVal> {
    let vid = *inputs.first()?;
    let (lo, hi) = domain_bounds_i64(fl, vid, 4);
    if lo.is_some_and(|l| l >= 0) {
        return Some(SsaVal::I64(a));
    }
    if hi.is_some_and(|h| h <= 0) && (elide_overflow || lo.is_some_and(|l| l > i64::MIN)) {
        return Some(SsaVal::I64(fl.builder.ins().ineg(a)));
    }
    elide_overflow.then(|| SsaVal::I64(fl.builder.ins().iabs(a)))
}

/// Lowers `PrimOp::Shl` / `PrimOp::Shr` on unboxed `i64` when `b in [0, 63]` is
/// statically proved (`peep_shr_bounded_exact` / `peep_shl_bounded_exact`).
///
/// Rejects unproved or out-of-range shift counts (`b < 0` or `b >= 64`) to avoid
/// x86/ARM hardware shift-count masking (`b & 63`) semantics mismatch.
pub(crate) fn try_emit_domain_shift<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    (a, b): (Value, Value),
    opt: NodeOptInfo,
) -> Option<SsaVal> {
    let (a_vid, b_vid) = (*inputs.first()?, *inputs.get(1)?);
    let (b_lo, b_hi) = domain_bounds_i64(fl, b_vid, 4);
    let (b_lo, b_hi) = (b_lo?, b_hi?);
    if !(0..=63).contains(&b_lo) || !(0..=63).contains(&b_hi) {
        return None;
    }
    if op == PrimOp::Shr {
        return Some(SsaVal::I64(fl.builder.ins().sshr(a, b)));
    }
    let (a_lo, a_hi) = domain_bounds_i64(fl, a_vid, 4);
    let safe = opt.elide_overflow
        || a_lo
            .zip(a_hi)
            .is_some_and(|(alo, ahi)| shl_fits_i64(alo, ahi, b_hi as u32));
    safe.then(|| SsaVal::I64(fl.builder.ins().ishl(a, b)))
}

/// Lowers `PrimOp::Div` / `PrimOp::Mod` on unboxed `i64` using `DomainSummary`:
/// - `0 <= a < b`: `div -> 0`, `mod -> a` (`peep_div_bounded_zero`/`peep_mod_bounded_id`),
/// - `a >= 0 && b > 0`: plain `sdiv`/`srem` (`peep_sdiv_nonneg_euclid`/`peep_srem_nonneg_euclid`),
/// - `b == d > 0 && a ≡ 0 (mod d)`: `div -> sdiv`, `mod -> 0` (`peep_sdiv_exact_congruence`).
pub(crate) fn try_emit_domain_div_mod<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    a: Value,
    b: Value,
    bounded_only: bool,
) -> Option<SsaVal> {
    let (a_vid, b_vid) = (*inputs.first()?, *inputs.get(1)?);
    let (a_lo, a_hi) = domain_bounds_i64(fl, a_vid, 4);
    let (b_lo, _) = domain_bounds_i64(fl, b_vid, 4);
    let is_div = op == PrimOp::Div;

    if a_lo.is_some_and(|al| al >= 0) && a_hi.zip(b_lo).is_some_and(|(ah, bl)| ah < bl) {
        return Some(SsaVal::I64(if is_div {
            fl.builder.ins().iconst(types::I64, 0)
        } else {
            a
        }));
    }
    if bounded_only {
        return None;
    }
    if a_lo.is_some_and(|al| al >= 0) && b_lo.is_some_and(|bl| bl > 0) {
        return Some(SsaVal::I64(if is_div {
            fl.builder.ins().sdiv(a, b)
        } else {
            fl.builder.ins().srem(a, b)
        }));
    }
    if let Some(d) = const_i64_value(fl, b_vid)
        && let Some(cg) = fl
            .mctx
            .zir
            .edge_fact(a_vid)
            .and_then(|f| f.domain.as_ref())
            .and_then(|dom| dom.congruence.as_ref())
        && congruence_divisible_by(cg, d)
    {
        return Some(SsaVal::I64(if is_div {
            fl.builder.ins().sdiv(a, b)
        } else {
            fl.builder.ins().iconst(types::I64, 0)
        }));
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn congruence_divisible_by_checks_positive_divisors_and_rejects_invalid() {
        let m6 = Congruence::new(Int::zero(), Int::from(6i64)).unwrap();
        let r3 = Congruence::new(Int::from(3i64), Int::from(6i64)).unwrap();
        let s12 = Congruence::new(Int::from(12i64), Int::zero()).unwrap();
        assert!(congruence_divisible_by(&m6, 3));
        assert!(congruence_divisible_by(&m6, 6));
        assert!(!congruence_divisible_by(&m6, 4));
        assert!(congruence_divisible_by(&r3, 3));
        assert!(!congruence_divisible_by(&r3, 6));
        assert!(congruence_divisible_by(&s12, 4));
        assert!(!congruence_divisible_by(&s12, 5));
        assert!(!congruence_divisible_by(&m6, 0));
        assert!(!congruence_divisible_by(&m6, -3));
    }

    #[test]
    fn shl_fits_i64_checks_bounds_and_rejects_overflow() {
        assert!(shl_fits_i64(0, 100, 10));
        assert!(shl_fits_i64(-1, 0, 63));
        assert!(!shl_fits_i64(0, 1, 63));
        assert!(!shl_fits_i64(0, 1, 64));
        assert!(!shl_fits_i64(-2, 0, 63));
    }

    #[test]
    fn domain_abs_recomputes_negated_bounds_and_handles_iabs_fallback()
    -> Result<(), Box<dyn std::error::Error>> {
        use zed_intern::Interner;
        use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
        use zed_span::Span;
        use zed_zir::{
            ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, ZirType,
            plan_module_rc,
        };

        use crate::{JitConfig, JitModule};

        let mut it = Interner::new();
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();
        let mut pos_fact = EdgeFact::typed(ZirType::Int);
        pos_fact.domain = Some(DomainSummary {
            interval: Some(IntInterval::closed(Int::from(1i64), Int::from(10i64))),
            ..Default::default()
        });
        let mut neg_pos_fact = EdgeFact::typed(ZirType::Int);
        neg_pos_fact.domain = Some(DomainSummary {
            interval: Some(IntInterval::closed(Int::from(-100i64), Int::from(100i64))),
            ..Default::default()
        });
        let mut sh_ok = EdgeFact::typed(ZirType::Int);
        sh_ok.domain = Some(DomainSummary {
            interval: Some(IntInterval::closed(Int::from(0i64), Int::from(3i64))),
            ..Default::default()
        });
        let mut sh_oob = EdgeFact::typed(ZirType::Int);
        sh_oob.domain = Some(DomainSummary {
            interval: Some(IntInterval::closed(Int::from(-1i64), Int::from(64i64))),
            ..Default::default()
        });
        let mut cg_fact = EdgeFact::typed(ZirType::Int);
        cg_fact.domain = Some(DomainSummary {
            congruence: Congruence::new(Int::zero(), Int::from(6i64)),
            ..Default::default()
        });
        let any_i = EdgeFact::typed(ZirType::Int);
        let (fid, r, ps) = b.begin_function(
            it.intern("neg_abs"),
            &[
                ParamSpec::new(pos_fact.clone()),
                ParamSpec::new(neg_pos_fact),
                ParamSpec::new(any_i.clone()),
                ParamSpec::new(sh_ok),
                ParamSpec::new(sh_oob),
                ParamSpec::new(cg_fact),
            ],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (_, abs_pos) = b.emit_prim(r, PrimOp::Abs, &[ps[0]], any_i.clone(), sp)?;
        let (_, neg_x) = b.emit_prim(r, PrimOp::Neg, &[ps[0]], any_i.clone(), sp)?;
        let (_, abs_neg) = b.emit_prim(r, PrimOp::Abs, &[neg_x], any_i.clone(), sp)?;
        let (_, abs_bounded) = b.emit_prim(r, PrimOp::Abs, &[ps[1]], any_i.clone(), sp)?;
        let (_, abs_any) = b.emit_prim(r, PrimOp::Abs, &[ps[2]], any_i.clone(), sp)?;
        let (_, shl_ok) = b.emit_prim(r, PrimOp::Shl, &[ps[0], ps[3]], any_i.clone(), sp)?;
        let (_, shl_any) = b.emit_prim(r, PrimOp::Shl, &[ps[2], ps[3]], any_i.clone(), sp)?;
        let (_, shl_oob) = b.emit_prim(r, PrimOp::Shl, &[ps[0], ps[4]], any_i.clone(), sp)?;
        let (_, shr_ok) = b.emit_prim(r, PrimOp::Shr, &[ps[0], ps[3]], any_i.clone(), sp)?;
        let (_, c20) = b.emit_const(r, ConstVal::Int(Int::from(20i64)), any_i.clone(), sp)?;
        let (_, c3) = b.emit_const(r, ConstVal::Int(Int::from(3i64)), any_i.clone(), sp)?;
        let (_, c4) = b.emit_const(r, ConstVal::Int(Int::from(4i64)), any_i.clone(), sp)?;
        let (_, d_bnd) = b.emit_prim(r, PrimOp::Div, &[ps[0], c20], any_i.clone(), sp)?;
        let (_, m_bnd) = b.emit_prim(r, PrimOp::Mod, &[ps[0], c20], any_i.clone(), sp)?;
        let (_, d_nn) = b.emit_prim(r, PrimOp::Div, &[ps[0], c3], any_i.clone(), sp)?;
        let (_, m_nn) = b.emit_prim(r, PrimOp::Mod, &[ps[0], c3], any_i.clone(), sp)?;
        let (_, d_cg) = b.emit_prim(r, PrimOp::Div, &[ps[5], c3], any_i.clone(), sp)?;
        let (_, m_cg) = b.emit_prim(r, PrimOp::Mod, &[ps[5], c3], any_i.clone(), sp)?;
        let (_, d_ncg) = b.emit_prim(r, PrimOp::Div, &[ps[5], c4], any_i.clone(), sp)?;
        let mut acc = abs_pos;
        for v in [
            abs_neg,
            abs_bounded,
            abs_any,
            shl_ok,
            shl_any,
            shl_oob,
            shr_ok,
            d_bnd,
            m_bnd,
            d_nn,
            m_nn,
            d_cg,
            m_cg,
            d_ncg,
        ] {
            let (_, next) = b.emit_prim(r, PrimOp::Add, &[acc, v], any_i.clone(), sp)?;
            acc = next;
        }
        b.set_region_results(r, &[acc])?;
        let m = b.finish();
        let rc = plan_module_rc(&m)?;
        let jit = JitModule::compile(&m, &rc, JitConfig::default())?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_by_name_owned(
            it.intern("neg_abs"),
            &mut ctx,
            &[
                &OwnedWord::int(4),
                &OwnedWord::int(-5),
                &OwnedWord::int(-7),
                &OwnedWord::int(1),
                &OwnedWord::int(1),
                &OwnedWord::int(-12),
            ],
        )?;
        // 4 + 4 + 5 + 7 + 8 + (-14) + 8 + 2 + 0 + 4 + 1 + 1 + (-4) + 0 + (-3) = 23
        assert_eq!(out.as_int(), Some(23));
        let _ = ctx.heap.release(out);
        assert_eq!(ctx.heap.live_objects(), 0);
        Ok(())
    }
}
