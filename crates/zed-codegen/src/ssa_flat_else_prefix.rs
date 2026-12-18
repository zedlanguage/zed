//! Guarded `FusedElse` prefix evaluation (`Shr`/`Shl`, checked `Add`/`Sub`/`Mul`/`Neg`,
//! `BitNot`, and zero-RC borrowed `RecordGet`/`TupleGet` field chains) (`0` `unsafe`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_rt::tag;
use zed_zir::{ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::proof_opts::{ConstScalar, ModuleOptPlan};
use crate::ssa_ctrl::bind_region_params;
use crate::ssa_flat_mut_licm::FusedElse;
use crate::ssa_flat_vec::guard_step;
use crate::ssa_lower::{FuncLowerCtx, lower_region};
use crate::ssa_prim::emit_prim;
use ssa_flat_else_field::{
    emit_guarded_const_scalar, emit_guarded_prefix_const, preserve_unboxed_scalar,
    tuple_get_offset_ok,
};

#[path = "ssa_flat_else_field.rs"]
pub(crate) mod ssa_flat_else_field;

pub(crate) const SHIFT_BITS_LIMIT: i64 = 64;

/// Resolves a statically known `0..64` constant shift count for `vid`, if any.
#[must_use]
pub(crate) fn const_shift_0_63(zir: &ZirModule, opt: &ModuleOptPlan, vid: ValueId) -> Option<i64> {
    let ValueOrigin::NodeOutput { node, .. } = zir.values.get(vid)?.origin else {
        return None;
    };
    if let Some(ConstScalar::Int(k)) = opt.node(node).const_fold {
        return (0..SHIFT_BITS_LIMIT).contains(&k).then_some(k);
    }
    if let Some(NodeKind::Const(cid)) = zir.nodes.get(node).map(|n| n.kind)
        && let Some(ConstVal::Int(k)) = zir.const_val(cid)
    {
        return k.to_i64().filter(|n| (0..SHIFT_BITS_LIMIT).contains(n));
    }
    None
}

pub(super) fn unbox_int_guarded(
    b: &mut FunctionBuilder<'_>,
    sv: SsaVal,
    slow_blk: Block,
) -> Option<Value> {
    match sv {
        SsaVal::I64(v) => Some(v),
        SsaVal::Word(t, p) => {
            let ok = b.ins().icmp_imm_s(IntCC::Equal, t, tag::INT as i64);
            guard_step(b, ok, slow_blk);
            Some(p)
        }
        _ => None,
    }
}

fn guard_no_ovf(b: &mut FunctionBuilder<'_>, of: Value, slow_blk: Block) {
    let next = b.create_block();
    b.ins().brif(of, slow_blk, &[], next, &[]);
    b.switch_to_block(next);
    b.seal_block(next);
}

fn try_emit_guarded_unary_int<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    va: ValueId,
    elide: bool,
    slow_blk: Block,
) -> Option<SsaVal> {
    let sva = fl.val(va);
    let b = &mut fl.builder;
    let a = unbox_int_guarded(b, sva, slow_blk)?;
    let res = match op {
        PrimOp::BitNot => b.ins().bnot(a),
        PrimOp::Neg if elide => b.ins().ineg(a),
        PrimOp::Neg => {
            let z = b.ins().iconst(types::I64, 0);
            let (r, of) = b.ins().ssub_overflow(z, a);
            guard_no_ovf(b, of, slow_blk);
            r
        }
        _ => return None,
    };
    Some(SsaVal::I64(res))
}

fn try_emit_guarded_int_op<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    op: PrimOp,
    ins: &[ValueId],
    slow_blk: Block,
) -> Option<SsaVal> {
    let elide = fl.mctx.opt.node(nid).elide_overflow;
    if matches!(op, PrimOp::BitNot | PrimOp::Neg) {
        return try_emit_guarded_unary_int(fl, op, *ins.first()?, elide, slow_blk);
    }
    let (&va, &vb) = (ins.first()?, ins.get(1)?);
    let (sva, svb) = (fl.val(va), fl.val(vb));
    let ck = const_shift_0_63(fl.mctx.zir, fl.mctx.opt, vb);
    let b = &mut fl.builder;
    let (a, bv) = (
        unbox_int_guarded(b, sva, slow_blk)?,
        unbox_int_guarded(b, svb, slow_blk)?,
    );
    let res = match op {
        PrimOp::Add if elide => b.ins().iadd(a, bv),
        PrimOp::Sub if elide => b.ins().isub(a, bv),
        PrimOp::Mul if elide => b.ins().imul(a, bv),
        PrimOp::Add => {
            let (r, of) = b.ins().sadd_overflow(a, bv);
            guard_no_ovf(b, of, slow_blk);
            r
        }
        PrimOp::Sub => {
            let (r, of) = b.ins().ssub_overflow(a, bv);
            guard_no_ovf(b, of, slow_blk);
            r
        }
        PrimOp::Mul => {
            let (r, of) = b.ins().smul_overflow(a, bv);
            guard_no_ovf(b, of, slow_blk);
            r
        }
        PrimOp::Shr => {
            if let Some(k) = ck {
                b.ins().sshr_imm_s(a, k)
            } else {
                let ok = b
                    .ins()
                    .icmp_imm_u(IntCC::UnsignedLessThan, bv, SHIFT_BITS_LIMIT);
                guard_step(b, ok, slow_blk);
                b.ins().sshr(a, bv)
            }
        }
        PrimOp::Shl => {
            let r = if let Some(k) = ck {
                b.ins().ishl_imm_s(a, k)
            } else {
                let ok = b
                    .ins()
                    .icmp_imm_u(IntCC::UnsignedLessThan, bv, SHIFT_BITS_LIMIT);
                guard_step(b, ok, slow_blk);
                b.ins().ishl(a, bv)
            };
            if !elide {
                let back = if let Some(k) = ck {
                    b.ins().sshr_imm_s(r, k)
                } else {
                    b.ins().sshr(r, bv)
                };
                let exact = b.ins().icmp(IntCC::Equal, back, a);
                guard_step(b, exact, slow_blk);
            }
            r
        }
        PrimOp::BitAnd => b.ins().band(a, bv),
        PrimOp::BitOr => b.ins().bor(a, bv),
        PrimOp::BitXor => b.ins().bxor(a, bv),
        _ => return None,
    };
    Some(SsaVal::I64(res))
}

fn eval_fused_prefix_node<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    (nid, kind, ovid, repr): (NodeId, NodeKind, ValueId, ValRepr),
    params: &[ValueId],
    slow_blk: Option<Block>,
) -> Result<SsaVal, CodegenError> {
    let guarded = slow_blk.is_some();
    let nopt = fl.mctx.opt.node(nid);
    match kind {
        NodeKind::LoadParam { index } => {
            let raw = params
                .get(index as usize)
                .map_or(SsaVal::Unit, |&p| fl.val(p));
            Ok(preserve_unboxed_scalar(&mut fl.builder, raw, repr, guarded))
        }
        NodeKind::Const(cid) => emit_guarded_prefix_const(fl, cid, ovid, repr, guarded),
        NodeKind::Prim(PrimOp::RecordGet(sym)) if guarded => {
            let rec_sv = fl
                .mctx
                .zir
                .node_inputs(nid)
                .and_then(|ins| ins.first())
                .map_or(SsaVal::Unit, |&v| fl.val(v));
            Ok(slow_blk.map_or(SsaVal::Unit, |sb| {
                ssa_flat_else_field::emit_guarded_record_get(
                    &mut fl.builder,
                    rec_sv,
                    sym.0,
                    repr,
                    sb,
                )
            }))
        }
        NodeKind::Prim(PrimOp::TupleGet(idx)) if guarded => {
            let ins = fl.mctx.zir.node_inputs(nid).unwrap_or(&[]).to_vec();
            let tup_sv = ins.first().map_or(SsaVal::Unit, |&v| fl.val(v));
            if let Some(sb) = slow_blk
                && let Some(v) = ssa_flat_else_field::emit_guarded_tuple_get(
                    &mut fl.builder,
                    tup_sv,
                    idx,
                    repr,
                    sb,
                )
            {
                Ok(v)
            } else {
                emit_prim(fl, nid, PrimOp::TupleGet(idx), &ins, repr, nopt)
            }
        }
        NodeKind::Prim(op) => {
            let ins = fl.mctx.zir.node_inputs(nid).unwrap_or(&[]).to_vec();
            let is_flt = matches!(repr, ValRepr::UnboxedF64 | ValRepr::UnboxedF32);
            if !is_flt
                && let Some(sb) = slow_blk
                && let Some(v) = try_emit_guarded_int_op(fl, nid, op, &ins, sb)
            {
                Ok(v)
            } else {
                emit_prim(fl, nid, op, &ins, repr, nopt)
            }
        }
        _ => Ok(SsaVal::Unit),
    }
}

/// Evaluates a `FusedElse` prefix (with optional `slow_blk` for guarded ops and field loads).
pub(crate) fn eval_fused_prefix<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    fwd_vals: &[SsaVal],
    nodes: &[NodeId],
    slow_blk: Option<Block>,
) -> Result<(), CodegenError> {
    let guarded = slow_blk.is_some();
    let params = fl
        .mctx
        .zir
        .regions
        .get(rid)
        .map_or_else(Vec::new, |r| r.params.clone());
    for (&pvid, &val) in params.iter().zip(fwd_vals) {
        let conv = preserve_unboxed_scalar(&mut fl.builder, val, fl.mctx.opt.repr(pvid), guarded);
        fl.set_val(pvid, conv);
    }
    for &nid in nodes {
        let nopt = fl.mctx.opt.node(nid);
        let (Some(kind), Some(&ovid)) = (
            (!nopt.is_dead)
                .then(|| fl.mctx.zir.nodes.get(nid).map(|n| n.kind))
                .flatten(),
            fl.mctx.zir.node_outputs(nid).and_then(|o| o.first()),
        ) else {
            continue;
        };
        let repr = fl.mctx.opt.repr(ovid);
        let val = if let Some(alias) = nopt.cse_alias {
            let v = fl.val(alias);
            preserve_unboxed_scalar(&mut fl.builder, v, repr, guarded)
        } else if let Some(cs) = nopt.const_fold {
            emit_guarded_const_scalar(fl, cs, repr, guarded)
        } else {
            eval_fused_prefix_node(fl, (nid, kind, ovid, repr), &params, slow_blk)?
        };
        fl.set_val(ovid, val);
    }
    Ok(())
}

/// Joins the cold `prefix_slow_blk` (full un-fused `lower_region` fallback) with the tail op.
pub(crate) fn finish_guarded_prefix_slow<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    fwd_vals: &[SsaVal],
    p_slow: Block,
    (merge_blk, bt, bp): (Block, Value, Value),
) -> Result<FusedElse, CodegenError> {
    let j = fl.builder.create_block();
    fl.builder.set_cold_block(j);
    fl.builder.append_block_param(j, types::I64);
    fl.builder.append_block_param(j, types::I64);
    fl.builder.ins().jump(j, &[bt.into(), bp.into()]);
    fl.builder.switch_to_block(p_slow);
    fl.builder.seal_block(p_slow);
    bind_region_params(fl, body, fwd_vals);
    let res = lower_region(fl, body)?;
    let (st, sp) = box_to_word(
        &mut fl.builder,
        res.first().copied().unwrap_or(SsaVal::Unit),
    );
    let b = &mut fl.builder;
    b.ins().jump(j, &[st.into(), sp.into()]);
    b.switch_to_block(j);
    b.seal_block(j);
    let ps = b.block_params(j);
    Ok(FusedElse::Guarded(merge_blk, ps[0], ps[1]))
}

pub(crate) fn prefix_needs_guard(zir: &ZirModule, opt: &ModuleOptPlan, prefix: &[NodeId]) -> bool {
    for &nid in prefix {
        let nopt = opt.node(nid);
        if nopt.is_dead || nopt.cse_alias.is_some() || nopt.const_fold.is_some() {
            continue;
        }
        let Some(NodeKind::Prim(op)) = zir.nodes.get(nid).map(|n| n.kind) else {
            continue;
        };
        if matches!(op, PrimOp::RecordGet(_) | PrimOp::TupleGet(_)) {
            return true;
        }
        let (outs, ins) = (
            zir.node_outputs(nid).unwrap_or(&[]),
            zir.node_inputs(nid).unwrap_or(&[]),
        );
        if outs
            .iter()
            .chain(ins)
            .any(|&v| opt.repr(v) == ValRepr::BoxedWord)
        {
            return true;
        }
        let is_flt = outs
            .first()
            .is_some_and(|&v| matches!(opt.repr(v), ValRepr::UnboxedF64 | ValRepr::UnboxedF32));
        let const_sh = ins
            .get(1)
            .and_then(|&v| const_shift_0_63(zir, opt, v))
            .is_some();
        match op {
            PrimOp::Add | PrimOp::Sub | PrimOp::Mul | PrimOp::Neg
                if !nopt.elide_overflow && !is_flt =>
            {
                return true;
            }
            PrimOp::Shr if !const_sh => return true,
            PrimOp::Shl if !const_sh || !nopt.elide_overflow => return true,
            _ => {}
        }
    }
    false
}

/// Returns `true` when `ops` is empty or contains only `RcOp::Drop` of values
/// that require zero RC cleanup on the guarded `FusedElse` fast path.
pub(crate) fn rc_ops_only_nonheap_drops(ops: &[zed_zir::RcOp], nonheap: &[ValueId]) -> bool {
    ops.iter()
        .all(|op| matches!(op, zed_zir::RcOp::Drop(v) if nonheap.contains(v)))
}

/// Returns `true` if `nid` produces only unboxed non-heap scalars or zero-RC borrowed
/// field projections on the guarded `FusedElse` fast path.
pub(crate) fn prefix_node_is_nonheap_on_fast_path(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    nid: NodeId,
) -> bool {
    let nopt = opt.node(nid);
    if nopt.is_dead || nopt.cse_alias.is_some() || nopt.const_fold.is_some() {
        return true;
    }
    let outs = zir.node_outputs(nid).unwrap_or(&[]);
    let all_unboxed = outs.iter().all(|&v| {
        matches!(
            opt.repr(v),
            ValRepr::UnboxedI64 | ValRepr::UnboxedF64 | ValRepr::UnboxedF32 | ValRepr::UnboxedBool
        )
    });
    if all_unboxed {
        return true;
    }
    match zir.nodes.get(nid).map(|n| n.kind) {
        Some(NodeKind::Const(cid)) => {
            matches!(
                zir.const_val(cid),
                Some(ConstVal::Int(k)) if k.to_i64().is_some()
            ) || matches!(
                zir.const_val(cid),
                Some(ConstVal::F64(_) | ConstVal::Bool(_) | ConstVal::Unit | ConstVal::Atom(_))
            )
        }
        Some(NodeKind::Prim(PrimOp::TupleGet(idx))) => tuple_get_offset_ok(idx),
        Some(NodeKind::Prim(
            PrimOp::Add
            | PrimOp::Sub
            | PrimOp::Mul
            | PrimOp::Neg
            | PrimOp::Shr
            | PrimOp::Shl
            | PrimOp::BitAnd
            | PrimOp::BitOr
            | PrimOp::BitXor
            | PrimOp::BitNot
            | PrimOp::RecordGet(_),
        )) => true,
        _ => false,
    }
}

pub(super) fn is_prefix_node(
    ctx: super::AnalysisCtx<'_>,
    nid: NodeId,
    allow_guarded: bool,
    allow_field_reads: bool,
    nonheap: &[ValueId],
) -> bool {
    let Some(node) = ctx.zir.nodes.get(nid) else {
        return false;
    };
    let has_rc = ctx.rc.node(nid).is_some_and(|o| {
        !o.pre.is_empty()
            || (!allow_guarded && !o.post.is_empty())
            || (allow_guarded && !rc_ops_only_nonheap_drops(&o.post, nonheap))
    });
    if has_rc || ctx.share.has_node_promotions(nid) {
        return false;
    }
    let opt = ctx.opt.node(nid);
    if opt.is_dead || opt.cse_alias.is_some() {
        return true;
    }
    let outs = ctx.zir.node_outputs(nid).unwrap_or(&[]);
    let ok_repr = |v| match ctx.opt.repr(v) {
        ValRepr::BoxedWord => allow_guarded,
        ValRepr::UnboxedI64 | ValRepr::UnboxedF64 | ValRepr::UnboxedF32 | ValRepr::UnboxedBool => {
            true
        }
        _ => !allow_guarded,
    };
    match node.kind {
        NodeKind::LoadParam { .. } => true,
        NodeKind::Const(_) => {
            outs.iter().all(|&v| ok_repr(v))
                && (!allow_guarded || prefix_node_is_nonheap_on_fast_path(ctx.zir, ctx.opt, nid))
        }
        NodeKind::Prim(op) => {
            if opt.const_fold.is_some() {
                return outs.iter().all(|&v| ok_repr(v));
            }
            let ins = ctx.zir.node_inputs(nid).unwrap_or(&[]);
            if matches!(op, PrimOp::RecordGet(_))
                || matches!(op, PrimOp::TupleGet(idx) if tuple_get_offset_ok(idx))
            {
                return allow_field_reads && ins.len() == 1 && outs.len() == 1 && ok_repr(outs[0]);
            }
            if !outs.iter().chain(ins).all(|&v| ok_repr(v)) {
                return false;
            }
            let unboxed = outs
                .iter()
                .chain(ins)
                .all(|&v| ctx.opt.repr(v) != ValRepr::BoxedWord);
            use PrimOp as P;
            match op {
                P::Add | P::Sub | P::Mul | P::Neg | P::Shr | P::Shl if allow_guarded => true,
                P::BitAnd | P::BitOr | P::BitXor | P::BitNot => true,
                P::Add | P::Sub | P::Mul | P::Neg | P::Abs => {
                    unboxed
                        && (opt.elide_overflow
                            || outs.first().is_some_and(|&v| {
                                matches!(ctx.opt.repr(v), ValRepr::UnboxedF64 | ValRepr::UnboxedF32)
                            }))
                }
                P::And
                | P::Or
                | P::Not
                | P::Xor
                | P::Eq
                | P::Ne
                | P::Lt
                | P::Le
                | P::Gt
                | P::Ge => unboxed,
                _ => false,
            }
        }
        _ => false,
    }
}
