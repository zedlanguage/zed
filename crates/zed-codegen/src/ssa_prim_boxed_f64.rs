//! Boxed/`f64` binary ops, demand-driven NaN canonicalization, and unboxed `bool` ops.

#![forbid(unsafe_code)]

use crate::abi_map::{SsaVal, ValRepr};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_prim_f64;
use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{InstBuilder, Value};
use cranelift_module::Module;
use zed_zir::{
    ApplyTarget, ConstVal, IntrinsicId, NodeKind, PrimOp, Region, RegionId, ValueId, ValueOrigin,
    ZirModule,
};

/// Inline `tag::F64` fast path for boxed/mixed `f64` binary operations.
pub(crate) fn try_emit_boxed_f64_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    lhs: SsaVal,
    rhs: SsaVal,
    out_repr: ValRepr,
) -> Option<SsaVal> {
    ssa_prim_f64::try_emit_boxed_f64_fast(fl, op, inputs, lhs, rhs, out_repr)
}

/// Dispatches `[Word, Word]` and mixed `[Word, F64]`/`[F64, Word]` binary ops.
pub(crate) fn try_emit_word_or_f64_binop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    vals: &[SsaVal],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    match vals {
        [SsaVal::Word(ta, pa), SsaVal::Word(tb, pb)] => {
            crate::ssa_prim_euclid::try_emit_small_word_eq(fl, op, *ta, *pa, *tb, *pb)
                .or_else(|| try_emit_boxed_f64_fast(fl, op, inputs, vals[0], vals[1], out_repr))
                .or_else(|| {
                    crate::ssa_prim_boxed::try_emit_boxed_int_fast(
                        fl, op, inputs, vals[0], vals[1], out_repr,
                    )
                })
        }
        [SsaVal::Word(_, _), SsaVal::F64(_)] | [SsaVal::F64(_), SsaVal::Word(_, _)] => {
            try_emit_boxed_f64_fast(fl, op, inputs, vals[0], vals[1], out_repr)
        }
        _ => None,
    }
}

/// Emits unboxed `bool` logical and comparison binary operations.
pub(crate) fn try_fast_bool_binop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    a: Value,
    b: Value,
) -> Option<SsaVal> {
    if let Some(v) = crate::ssa_range_opt::try_emit_range_check_fusion(fl, op, inputs) {
        return Some(v);
    }
    let bdr = &mut fl.builder;
    let cc = match op {
        PrimOp::And => return Some(SsaVal::Bool(bdr.ins().band(a, b))),
        PrimOp::Or => return Some(SsaVal::Bool(bdr.ins().bor(a, b))),
        PrimOp::Xor => return Some(SsaVal::Bool(bdr.ins().bxor(a, b))),
        PrimOp::Eq => IntCC::Equal,
        PrimOp::Ne => IntCC::NotEqual,
        PrimOp::Lt => IntCC::UnsignedLessThan,
        PrimOp::Le => IntCC::UnsignedLessThanOrEqual,
        PrimOp::Gt => IntCC::UnsignedGreaterThan,
        PrimOp::Ge => IntCC::UnsignedGreaterThanOrEqual,
        _ => return None,
    };
    Some(SsaVal::Bool(bdr.ins().icmp(cc, a, b)))
}

/// Returns `true` when `Prim(op, inputs)` may reach a NaN-payload-observing boundary.
pub(crate) fn f64_prim_needs_canonical_nan(
    zir: &ZirModule,
    op: PrimOp,
    inputs: &[ValueId],
) -> bool {
    let Some(rid) = inputs
        .first()
        .and_then(|&v| zir.values.get(v))
        .map(|d| d.region)
    else {
        return true;
    };
    let Some(region) = zir.regions.get(rid) else {
        return true;
    };
    let mut matched = false;
    for &nid in &region.nodes {
        let Some(node) = zir.nodes.get(nid) else {
            continue;
        };
        if node.kind != NodeKind::Prim(op) || zir.node_inputs(nid) != Some(inputs) {
            continue;
        }
        matched = true;
        let Some(&out_vid) = zir.node_outputs(nid).and_then(|o| o.first()) else {
            return true;
        };
        if f64_val_needs_canonical_nan(zir, region, out_vid, 0) {
            return true;
        }
    }
    !matched
}

fn is_nan_payload_invariant_prim(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::Add
            | PrimOp::Sub
            | PrimOp::Mul
            | PrimOp::Div
            | PrimOp::Neg
            | PrimOp::Abs
            | PrimOp::Eq
            | PrimOp::Ne
            | PrimOp::Lt
            | PrimOp::Le
            | PrimOp::Gt
            | PrimOp::Ge
    )
}

fn is_nan_payload_invariant_intrinsic(id: IntrinsicId) -> bool {
    matches!(
        id,
        IntrinsicId::MathSqrt
            | IntrinsicId::MathFma
            | IntrinsicId::MathAbs
            | IntrinsicId::MathFloor
            | IntrinsicId::MathCeil
            | IntrinsicId::MathTrunc
            | IntrinsicId::MathRoundEven
            | IntrinsicId::MathMinIeee
            | IntrinsicId::MathMaxIeee
    )
}

fn f64_val_needs_canonical_nan(zir: &ZirModule, region: &Region, vid: ValueId, depth: u8) -> bool {
    if depth >= 4 || region.results.contains(&vid) {
        return true;
    }
    for &nid in &region.nodes {
        let Some(n_in) = zir.node_inputs(nid) else {
            continue;
        };
        if !n_in.contains(&vid) {
            continue;
        }
        let Some(node) = zir.nodes.get(nid) else {
            return true;
        };
        match node.kind {
            NodeKind::Prim(cop) if is_nan_payload_invariant_prim(cop) => {}
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            } if zir
                .intrinsic_of(fid)
                .is_some_and(is_nan_payload_invariant_intrinsic) => {}
            NodeKind::Gamma { branches } => {
                let Some(brs) = zir.gamma_branches(branches) else {
                    return true;
                };
                for (pos, &in_v) in n_in.iter().enumerate() {
                    if in_v != vid {
                        continue;
                    }
                    if pos == 0 {
                        return true;
                    }
                    for &br_id in brs {
                        let Some(br) = zir.regions.get(br_id) else {
                            return true;
                        };
                        let Some(&p_vid) = br.params.get(pos - 1) else {
                            return true;
                        };
                        if f64_val_needs_canonical_nan(zir, br, p_vid, depth + 1) {
                            return true;
                        }
                    }
                }
            }
            NodeKind::Theta { body } => {
                let Some(br) = zir.regions.get(body) else {
                    return true;
                };
                for (pos, &in_v) in n_in.iter().enumerate() {
                    if in_v != vid {
                        continue;
                    }
                    let Some(&p_vid) = br.params.get(pos) else {
                        return true;
                    };
                    if f64_val_needs_canonical_nan(zir, br, p_vid, depth + 1) {
                        return true;
                    }
                }
            }
            _ => return true,
        }
    }
    false
}

#[derive(Clone, Copy)]
enum FloatBranchVal {
    Val(ValueId),
    ConstBits(bool, u64),
}

fn float_const_bits(zir: &ZirModule, vid: ValueId) -> Option<(bool, u64)> {
    let ValueOrigin::NodeOutput { node, .. } = zir.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = zir.nodes.get(node)?.kind else {
        return None;
    };
    match zir.consts.get(cid)? {
        ConstVal::F64(c) => Some((true, c.get().to_bits())),
        ConstVal::F32(c) => Some((false, u64::from(c.get().to_bits()))),
        _ => None,
    }
}

fn pure_float_branch_val(zir: &ZirModule, br: RegionId, fwd: &[ValueId]) -> Option<FloatBranchVal> {
    let reg = zir.regions.get(br)?;
    if reg.results.len() != 1 {
        return None;
    }
    let rv = reg.results[0];
    if reg.nodes.is_empty() {
        if let Some(ValueOrigin::RegionParam { region, index }) =
            zir.values.get(rv).map(|v| v.origin)
            && region == br
        {
            return fwd.get(index as usize).copied().map(FloatBranchVal::Val);
        }
        return zir
            .values
            .get(rv)
            .is_some_and(|v| v.region != br)
            .then_some(FloatBranchVal::Val(rv));
    }
    if reg.nodes.len() != 1 {
        return None;
    }
    let nid = reg.nodes[0];
    if !matches!(
        zir.values.get(rv).map(|v| v.origin),
        Some(ValueOrigin::NodeOutput { node, .. }) if node == nid
    ) {
        return None;
    }
    let (is_f64, bits) = float_const_bits(zir, rv)?;
    Some(FloatBranchVal::ConstBits(is_f64, bits))
}

fn float_branch_matches(zir: &ZirModule, br: FloatBranchVal, op_vid: ValueId) -> bool {
    match br {
        FloatBranchVal::Val(v) => {
            v == op_vid
                || matches!(
                    (float_const_bits(zir, v), float_const_bits(zir, op_vid)),
                    (Some(a), Some(b)) if a == b
                )
        }
        FloatBranchVal::ConstBits(is_f64, bits) => {
            float_const_bits(zir, op_vid) == Some((is_f64, bits))
        }
    }
}

/// Lowers strict-IEEE 2-branch `UnboxedF64`/`UnboxedF32` `min`/`max` `Gamma`s
/// (`if a < b then a else b`, `if a > b then a else b`, and swapped/constant forms)
/// to canonical `fcmp(FloatCC::LessThan)` + `select` (single hardware `minsd`/`maxsd`).
pub(crate) fn try_emit_float_minmax_gamma<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sel_vid: ValueId,
    br_false: RegionId,
    br_true: RegionId,
    fwd_vids: &[ValueId],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let is_f64 = match out_repr {
        ValRepr::UnboxedF64 => true,
        ValRepr::UnboxedF32 => false,
        _ => return None,
    };
    let zir = fl.mctx.zir;
    let false_b = pure_float_branch_val(zir, br_false, fwd_vids)?;
    let true_b = pure_float_branch_val(zir, br_true, fwd_vids)?;
    let ValueOrigin::NodeOutput { node, .. } = zir.values.get(sel_vid)?.origin else {
        return None;
    };
    let (Some(NodeKind::Prim(op @ (PrimOp::Lt | PrimOp::Gt))), [lhs, rhs]) = (
        zir.nodes.get(node).map(|n| n.kind),
        zir.node_inputs(node).unwrap_or(&[]),
    ) else {
        return None;
    };
    let (lv, rv) = match (fl.val(*lhs), fl.val(*rhs)) {
        (SsaVal::F64(a), SsaVal::F64(b)) if is_f64 => (a, b),
        (SsaVal::F32(a), SsaVal::F32(b)) if !is_f64 => (a, b),
        _ => return None,
    };
    let (tv, fv, is_min) = if float_branch_matches(zir, true_b, *lhs)
        && float_branch_matches(zir, false_b, *rhs)
    {
        (lv, rv, op == PrimOp::Lt)
    } else if float_branch_matches(zir, true_b, *rhs) && float_branch_matches(zir, false_b, *lhs) {
        (rv, lv, op == PrimOp::Gt)
    } else {
        return None;
    };
    let (cmp_l, cmp_r) = if is_min { (tv, fv) } else { (fv, tv) };
    let cond = fl.builder.ins().fcmp(FloatCC::LessThan, cmp_l, cmp_r);
    let chosen = fl.builder.ins().select(cond, tv, fv);
    Some(if is_f64 {
        SsaVal::F64(chosen)
    } else {
        SsaVal::F32(chosen)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{AtomTable, JitConfig, JitModule, OptLevel};
    use zed_intern::Interner;
    use zed_num::{CanonF32, CanonF64};
    use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
    use zed_span::Span;
    use zed_zir::{
        ApplyTarget, EdgeFact, ModuleBuilder, ParamSpec, RegionKind, ZirType, plan_module_rc,
    };

    fn mk_mm(
        b: &mut ModuleBuilder,
        r: RegionId,
        op: PrimOp,
        (a, bv): (ValueId, ValueId),
        ef: &EdgeFact,
        swap: bool,
        sp: Span,
    ) -> ValueId {
        let c = b
            .emit_prim(r, op, &[a, bv], EdgeFact::typed(ZirType::Bool), sp)
            .expect("c")
            .1;
        let ps = [ParamSpec::new(ef.clone()), ParamSpec::new(ef.clone())];
        let (f_r, fp) = b.create_region(RegionKind::GammaBranch, &ps).expect("f");
        b.set_region_results(f_r, &[fp[usize::from(!swap)]])
            .expect("rf");
        let (t_r, tp) = b.create_region(RegionKind::GammaBranch, &ps).expect("t");
        b.set_region_results(t_r, &[tp[usize::from(swap)]])
            .expect("rt");
        b.emit_gamma(r, c, &[a, bv], &[f_r, t_r], std::slice::from_ref(ef), sp)
            .expect("g")
            .1[0]
    }

    #[test]
    fn float_minmax_gamma_and_nan_canon_cover_f64_f32_gamma_theta() {
        let (mut it, mut b, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
        let f64f = EdgeFact::typed(ZirType::F64);
        let f32f = EdgeFact::typed(ZirType::F32);
        let bf = EdgeFact::typed(ZirType::Bool);
        let kf = |mb: &mut ModuleBuilder, r, v, f: &EdgeFact| {
            mb.emit_const(r, v, f.clone(), sp).expect("k").1
        };
        let (sq_id, sr, sps) = b
            .begin_function(it.intern("ms"), &[ParamSpec::new(f64f.clone())], false, sp)
            .expect("sr");
        b.set_region_results(sr, &[sps[0]]).expect("sr");
        b.record_intrinsic(sq_id, IntrinsicId::MathSqrt);

        let mut bu = ModuleBuilder::new();
        let (_, ru, _) = bu.begin_function(it.intern("u"), &[], true, sp).expect("u");
        let z0 = kf(&mut bu, ru, ConstVal::F64(CanonF64::new(0.0)), &f64f);
        let z1 = kf(&mut bu, ru, ConstVal::F64(CanonF64::new(0.0)), &f64f);
        let nz = kf(&mut bu, ru, ConstVal::F64(CanonF64::new(-0.0)), &f64f);
        let f3 = kf(&mut bu, ru, ConstVal::F32(CanonF32::new(1.0)), &f32f);
        let (bc64, _) = bu
            .create_region(RegionKind::GammaBranch, &[])
            .expect("bc64");
        let c64 = kf(&mut bu, bc64, ConstVal::F64(CanonF64::new(0.0)), &f64f);
        bu.set_region_results(bc64, &[c64]).expect("r64");
        let (bc32, _) = bu
            .create_region(RegionKind::GammaBranch, &[])
            .expect("bc32");
        let c32 = kf(&mut bu, bc32, ConstVal::F32(CanonF32::new(1.0)), &f32f);
        bu.set_region_results(bc32, &[c32]).expect("r32");
        let mu = bu.finish();

        let p64s = [ParamSpec::new(f64f.clone()), ParamSpec::new(f64f.clone())];
        let (_, r, p) = b
            .begin_function(it.intern("fmin64"), &p64s, true, sp)
            .expect("f");
        let g64 = mk_mm(&mut b, r, PrimOp::Lt, (p[0], p[1]), &f64f, false, sp);
        let s64 = b
            .emit_prim(r, PrimOp::Add, &[g64, p[1]], f64f.clone(), sp)
            .expect("s64")
            .1;
        let sq = b.emit_apply(
            r,
            ApplyTarget::Direct(sq_id),
            &[s64],
            std::slice::from_ref(&f64f),
            sp,
        );
        let _ = sq.expect("sq");
        let gc = kf(&mut b, r, ConstVal::Bool(true), &bf);
        let (ga, gap) = b.create_region(RegionKind::GammaBranch, &p64s).expect("ga");
        let gs = b
            .emit_prim(ga, PrimOp::Add, &[gap[1], gap[0]], f64f.clone(), sp)
            .expect("gs")
            .1;
        b.set_region_results(ga, &[gs]).expect("rga");
        let (gb, gbp) = b.create_region(RegionKind::GammaBranch, &p64s).expect("gb");
        b.set_region_results(gb, &[gbp[1]]).expect("rgb");
        let gg = b.emit_gamma(
            r,
            gc,
            &[p[0], s64],
            &[ga, gb],
            std::slice::from_ref(&f64f),
            sp,
        );
        let _ = gg.expect("gg");
        let (tb, tps) = b.create_region(RegionKind::ThetaBody, &p64s).expect("tb");
        let tfls = kf(&mut b, tb, ConstVal::Bool(false), &bf);
        let ta = b
            .emit_prim(tb, PrimOp::Add, &[tps[0], tps[0]], f64f.clone(), sp)
            .expect("ta")
            .1;
        b.set_region_results(tb, &[tfls, ta, tps[1]]).expect("tr");
        let th = b
            .emit_theta(r, tb, &[s64, p[0]], &[f64f.clone(), f64f], sp)
            .expect("th")
            .1[0];
        b.set_region_results(r, &[th]).expect("res64");
        let p32s = [ParamSpec::new(f32f.clone()), ParamSpec::new(f32f.clone())];
        let (_, r32, p32) = b
            .begin_function(it.intern("fmax32"), &p32s, true, sp)
            .expect("f32");
        let g32 = mk_mm(&mut b, r32, PrimOp::Gt, (p32[0], p32[1]), &f32f, true, sp);
        b.set_region_results(r32, &[g32]).expect("res32");

        let m = b.finish();
        let b64 = pure_float_branch_val(&mu, bc64, &[]).expect("b64");
        let b32 = pure_float_branch_val(&mu, bc32, &[]).expect("b32");
        assert!(float_branch_matches(&mu, b64, z0) && !float_branch_matches(&mu, b64, nz));
        assert!(
            float_branch_matches(&mu, FloatBranchVal::Val(z0), z1)
                && float_branch_matches(&mu, b32, f3)
        );
        assert!(f64_prim_needs_canonical_nan(&m, PrimOp::Add, &[g64, p[1]]));
        assert!(f64_prim_needs_canonical_nan(&m, PrimOp::Add, &[]));
        let mr = m.regions.get(r).expect("r");
        assert!(float_const_bits(&m, gc).is_none() && pure_float_branch_val(&m, tb, &[]).is_none());
        assert!(
            pure_float_branch_val(&m, r, &[]).is_none()
                && f64_val_needs_canonical_nan(&m, mr, gc, 0)
        );
        assert!(
            f64_val_needs_canonical_nan(&m, mr, p[0], 0)
                && f64_val_needs_canonical_nan(&m, mr, s64, 5)
        );
        let rc = plan_module_rc(&m).expect("rc");
        let cfg = JitConfig {
            atoms: AtomTable::default(),
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        };
        let jit = JitModule::compile(&m, &rc, cfg).expect("jit");
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let (a, bv) = (OwnedWord::f64(1.5), OwnedWord::f64(2.5));
        let out = jit
            .call_by_name_owned(it.intern("fmin64"), &mut ctx, &[&a, &bv])
            .expect("call");
        assert_eq!(out.as_f64(), Some(8.0));
        ctx.heap.release(out).expect("rel");
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}
