//! Fused `ElseHandle(ArrayGet/Set/StrByteAt)` fast-path and branchless `select` lowering.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, MachMemFlags, Value};
use cranelift_module::Module;
use zed_zir::{ModuleRcPlan, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_bytes_fast::emit_fused_bytes_get;
use crate::ssa_coll::emit_array_get_slow;
use crate::ssa_flat_header_licm::{flat_len_val, flat_tag_val};
use crate::ssa_flat_mut_licm::{FusedElse, try_unswitched_get, try_unswitched_set};
use crate::ssa_flat_vec::{
    FLAT_LEN_OFF, FlatElemSsa, call_array_set_slow_word, emit_flat_elem_store, emit_flat_get_load,
    emit_flat_get_tag_ok, guard_heap_pre, guard_step, jump_ssa,
};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_lower_ext::ssa_ump_elide::guard_uniq_and_tag_ump;
use crate::ssa_prim::{emit_const, emit_const_scalar, emit_prim};
use crate::ssa_restitute::compute_call_restitute_mask;
use crate::ssa_share::ShareLowerIndex;
use crate::ssa_str_fast::ssa_str_licm::emit_fused_str_byte_at;
use crate::tail_lower::append_merge_params;

#[derive(Clone, Copy)]
enum FusedKind {
    Get,
    Set,
    BytesGet,
    StrByteAt,
}

#[derive(Clone, Copy)]
struct AnalysisCtx<'a> {
    zir: &'a ZirModule,
    rc: &'a ModuleRcPlan,
    opt: &'a ModuleOptPlan,
    share: &'a ShareLowerIndex,
}

fn is_pure_unboxed_prefix_node(ctx: AnalysisCtx<'_>, nid: NodeId) -> bool {
    let Some(node) = ctx.zir.nodes.get(nid) else {
        return false;
    };
    if ctx
        .rc
        .node(nid)
        .is_some_and(|o| !o.pre.is_empty() || !o.post.is_empty())
        || ctx.share.has_node_promotions(nid)
    {
        return false;
    }
    let opt = ctx.opt.node(nid);
    if opt.is_dead || opt.cse_alias.is_some() {
        return true;
    }
    let outs = ctx.zir.node_outputs(nid).unwrap_or(&[]);
    let all_unboxed = outs.iter().all(|&v| ctx.opt.repr(v) != ValRepr::BoxedWord);
    match node.kind {
        NodeKind::LoadParam { .. } => true,
        NodeKind::Const(_) => all_unboxed,
        NodeKind::Prim(op) if all_unboxed => {
            if opt.const_fold.is_some() {
                return true;
            }
            let inputs_unboxed = ctx
                .zir
                .node_inputs(nid)
                .unwrap_or(&[])
                .iter()
                .all(|&v| ctx.opt.repr(v) != ValRepr::BoxedWord);
            if !inputs_unboxed {
                return false;
            }
            use PrimOp as P;
            match op {
                P::Add | P::Sub | P::Mul | P::Neg | P::Abs => {
                    opt.elide_overflow
                        || outs.first().is_some_and(|&v| {
                            matches!(ctx.opt.repr(v), ValRepr::UnboxedF64 | ValRepr::UnboxedF32)
                        })
                }
                P::BitAnd | P::BitOr | P::BitXor | P::BitNot | P::And | P::Or | P::Not | P::Xor => {
                    true
                }
                P::Eq | P::Ne | P::Lt | P::Le | P::Gt | P::Ge => true,
                _ => false,
            }
        }
        _ => false,
    }
}

fn eval_pure_prefix_nodes<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    fwd_vals: &[SsaVal],
    nodes: &[NodeId],
) -> Result<(), CodegenError> {
    let reg_params = fl
        .mctx
        .zir
        .regions
        .get(rid)
        .map_or_else(Vec::new, |r| r.params.clone());
    for (&pvid, &val) in reg_params.iter().zip(fwd_vals.iter()) {
        let repr = fl.mctx.opt.repr(pvid);
        let conv = convert_repr(&mut fl.builder, val, repr);
        fl.set_val(pvid, conv);
    }
    for &nid in nodes {
        let opt = fl.mctx.opt.node(nid);
        if opt.is_dead {
            continue;
        }
        if let (Some(kind), Some(&ovid)) = (
            fl.mctx.zir.nodes.get(nid).map(|n| n.kind),
            fl.mctx.zir.node_outputs(nid).and_then(|o| o.first()),
        ) {
            let repr = fl.mctx.opt.repr(ovid);
            let val = if let Some(alias) = opt.cse_alias {
                let src = fl.val(alias);
                convert_repr(&mut fl.builder, src, repr)
            } else if let Some(cs) = opt.const_fold {
                emit_const_scalar(fl, cs, repr)
            } else {
                match kind {
                    NodeKind::LoadParam { index } => {
                        let raw = reg_params
                            .get(index as usize)
                            .map_or(SsaVal::Unit, |&p| fl.val(p));
                        convert_repr(&mut fl.builder, raw, repr)
                    }
                    NodeKind::Const(cid) => emit_const(fl, cid, Some(ovid), repr)?,
                    NodeKind::Prim(op) => {
                        let ins = fl.mctx.zir.node_inputs(nid).unwrap_or(&[]).to_vec();
                        emit_prim(fl, nid, op, &ins, repr, opt)?
                    }
                    _ => SsaVal::Unit,
                }
            };
            fl.set_val(ovid, val);
        }
    }
    Ok(())
}

fn find_flat_body_tail_node(
    ctx: AnalysisCtx<'_>,
    body: RegionId,
    outputs: &[ValueId],
) -> Option<(Vec<NodeId>, NodeId, FusedKind)> {
    let (Some(reg), Some(rplan)) = (ctx.zir.regions.get(body), ctx.rc.region(body)) else {
        return None;
    };
    if outputs.len() != 1
        || reg.results.len() != 1
        || !ctx.rc.region_refills(body).is_empty()
        || !rplan.entry_ops.is_empty()
        || !rplan.exit_ops.is_empty()
        || ctx.share.has_region_exit_promotions(body)
    {
        return None;
    }
    let (&last_nid, prefix) = rplan.node_order.split_last()?;
    let kind = match ctx.zir.nodes.get(last_nid).map(|n| n.kind) {
        Some(NodeKind::Prim(PrimOp::ArrayGet)) => FusedKind::Get,
        Some(NodeKind::Prim(PrimOp::ArraySet)) => FusedKind::Set,
        Some(NodeKind::Prim(PrimOp::BytesGet)) => FusedKind::BytesGet,
        Some(NodeKind::Prim(PrimOp::StrByteAt)) => FusedKind::StrByteAt,
        _ => return None,
    };
    let nins = ctx.zir.node_inputs(last_nid).unwrap_or(&[]);
    let idx_ok = nins
        .get(1)
        .is_some_and(|&v| matches!(ctx.opt.repr(v), ValRepr::UnboxedI64 | ValRepr::BoxedWord));
    let val_ok = !matches!(kind, FusedKind::Set)
        || nins.get(2).is_some_and(|&v| {
            matches!(
                ctx.opt.repr(v),
                ValRepr::UnboxedI64 | ValRepr::UnboxedF64 | ValRepr::BoxedWord
            )
        });
    let opt = ctx.opt.node(last_nid);
    let nouts = ctx.zir.node_outputs(last_nid).unwrap_or(&[]);
    let bad = !idx_ok
        || !val_ok
        || ctx
            .rc
            .node(last_nid)
            .is_some_and(|o| !o.pre.is_empty() || !o.post.is_empty())
        || ctx.share.has_node_promotions(last_nid)
        || opt.is_dead
        || opt.cse_alias.is_some()
        || opt.const_fold.is_some()
        || nouts.len() != 1
        || nouts[0] != reg.results[0];
    if bad
        || !prefix
            .iter()
            .all(|&pn| is_pure_unboxed_prefix_node(ctx, pn))
    {
        return None;
    }
    Some((prefix.to_vec(), last_nid, kind))
}

/// Attempts to fuse an `ElseHandle` whose body ends in `ArrayGet` or `ArraySet`
/// (with optional pure scalar prefix ops like `j - 1`) so the inline `FlatI64`/`FlatF64`
/// fast path jumps directly to `merge_blk` with zero atom-dispatch checks.
pub(crate) fn try_emit_fused_else_flat_op<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    fwd_vals: &[SsaVal],
    outputs: &[ValueId],
    out_reprs: &[ValRepr],
) -> Result<Option<FusedElse>, CodegenError> {
    if !crate::ssa_flat_mut::in_hot_loop_or_small_module(fl) {
        return Ok(None);
    }
    let actx = AnalysisCtx {
        zir: fl.mctx.zir,
        rc: fl.mctx.rc,
        opt: fl.mctx.opt,
        share: &fl.mctx.share,
    };
    let (Some((prefix, nid, kind)), Some(&out_repr)) = (
        find_flat_body_tail_node(actx, body, outputs),
        out_reprs.first(),
    ) else {
        return Ok(None);
    };
    if matches!(kind, FusedKind::Get | FusedKind::BytesGet)
        && !matches!(
            out_repr,
            ValRepr::UnboxedI64 | ValRepr::UnboxedF64 | ValRepr::BoxedWord
        )
    {
        return Ok(None);
    }
    if matches!(kind, FusedKind::StrByteAt)
        && !matches!(out_repr, ValRepr::UnboxedI64 | ValRepr::BoxedWord)
    {
        return Ok(None);
    }
    eval_pure_prefix_nodes(fl, body, fwd_vals, &prefix)?;
    let inputs = fl.mctx.zir.node_inputs(nid).unwrap_or(&[]).to_vec();
    let elide_bounds = fl.mctx.opt.node(nid).elide_bounds;
    Ok(Some(match kind {
        FusedKind::Get => emit_fused_get(fl, &inputs, out_repr, out_reprs, elide_bounds),
        FusedKind::Set => emit_fused_set(fl, nid, &inputs, out_repr, out_reprs, elide_bounds),
        FusedKind::BytesGet => {
            let r = emit_fused_bytes_get(fl, &inputs, out_repr, out_reprs, elide_bounds);
            FusedElse::guarded(r)
        }
        FusedKind::StrByteAt => {
            FusedElse::guarded(emit_fused_str_byte_at(fl, &inputs, out_repr, out_reprs))
        }
    }))
}

fn emit_fused_get<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
    out_reprs: &[ValRepr],
    elide_bounds: bool,
) -> FusedElse {
    let coll_v = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let idx_v = inputs.get(1).map_or(SsaVal::Unit, |&v| fl.val(v));
    let (idx_ok, idx_reg, elide) = extract_fused_index(&mut fl.builder, idx_v, elide_bounds);
    if let Some(v) = try_unswitched_get(fl, inputs, idx_ok, idx_reg, out_repr, elide) {
        return FusedElse::Direct(v);
    }
    let (ct, cp) = box_to_word(&mut fl.builder, coll_v);
    let merge_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, merge_blk, out_reprs);
    let slow_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);

    let hoisted_arr = inputs
        .first()
        .and_then(|&v| fl.mctx.ext.active_frame_slots.flat_licm.lookup(v, out_repr));
    let fast_val = if let Some(h) = hoisted_arr {
        crate::ssa_flat_licm::emit_hoisted_flat_get(fl, h, idx_ok, idx_reg, out_repr, slow_blk)
    } else if let Some(mh) = inputs
        .first()
        .and_then(|&v| fl.mctx.ext.hoisted_mut_flat_vecs.get(v))
    {
        let tbl = &fl.mctx.ext.hoisted_mut_flat_vecs;
        let el = elide || tbl.proves_idx(inputs.get(1).copied(), mh);
        crate::ssa_flat_mut_licm::guard_mut_flat_get(
            fl, cp, mh, idx_ok, idx_reg, out_repr, el, slow_blk,
        );
        emit_flat_get_load(&mut fl.builder, cp, idx_reg, mh.obj_tag, out_repr)
    } else {
        let hoisted = fl.mctx.ext.hoisted_flat_vecs.get(cp);
        if hoisted.is_none() {
            guard_heap_pre(&mut fl.builder, ct, idx_ok, slow_blk);
        } else if let Some(ok) = idx_ok {
            guard_step(&mut fl.builder, ok, slow_blk);
        }
        let obj_tag = flat_tag_val(fl, cp, hoisted);
        let tag_ok = emit_flat_get_tag_ok(&mut fl.builder, obj_tag, out_repr);
        guard_step(&mut fl.builder, tag_ok, slow_blk);
        if !elide {
            let len = flat_len_val(fl, cp, hoisted);
            let in_b = fl.builder.ins().icmp(IntCC::UnsignedLessThan, idx_reg, len);
            guard_step(&mut fl.builder, in_b, slow_blk);
        }
        emit_flat_get_load(&mut fl.builder, cp, idx_reg, obj_tag, out_repr)
    };
    jump_ssa(&mut fl.builder, merge_blk, fast_val);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let slow_w = emit_array_get_slow(fl, ct, cp, idx_v, ValRepr::BoxedWord, elide);
    let (bt, bp) = box_to_word(&mut fl.builder, slow_w);
    FusedElse::Guarded(merge_blk, bt, bp)
}

fn emit_fused_set<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    inputs: &[ValueId],
    out_repr: ValRepr,
    out_reprs: &[ValRepr],
    elide_bounds: bool,
) -> FusedElse {
    let inp = |i| inputs.get(i).map_or(SsaVal::Unit, |&v| fl.val(v));
    let (arr_v, idx_v, val_v) = (inp(0), inp(1), inp(2));
    let (idx_ok, idx_reg, elide) = extract_fused_index(&mut fl.builder, idx_v, elide_bounds);
    let elem = extract_fused_elem(&mut fl.builder, val_v);
    let (at, ap) = box_to_word(&mut fl.builder, arr_v);
    if let Some(v) = try_unswitched_set(fl, inputs, at, idx_ok, idx_reg, elem, out_repr, elide) {
        return FusedElse::Direct(v);
    }
    let mask = compute_call_restitute_mask(fl, nid);
    let merge_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, merge_blk, out_reprs);
    let slow_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);

    let is_flat = matches!(elem, FlatElemSsa::I64(_) | FlatElemSsa::F64(_));
    let mut_h = is_flat
        .then(|| {
            inputs
                .first()
                .and_then(|&v| fl.mctx.ext.hoisted_mut_flat_vecs.get(v))
        })
        .flatten();
    if let Some(mh) = mut_h {
        let el = elide
            || fl
                .mctx
                .ext
                .hoisted_mut_flat_vecs
                .proves_idx(inputs.get(1).copied(), mh);
        crate::ssa_flat_mut_licm::guard_mut_flat_set(
            fl, ap, mh, idx_ok, idx_reg, elem, el, slow_blk,
        );
    } else {
        guard_heap_pre(&mut fl.builder, at, idx_ok, slow_blk);
        let c0 = inputs.first().copied();
        guard_uniq_and_tag_ump(fl, Some(nid), c0, at, ap, elem, slow_blk);
        if !elide {
            let len = fl
                .builder
                .ins()
                .uload32(MachMemFlags::trusted(), ap, FLAT_LEN_OFF);
            let in_b = fl.builder.ins().icmp(IntCC::UnsignedLessThan, idx_reg, len);
            guard_step(&mut fl.builder, in_b, slow_blk);
        }
    }
    let off = fl.builder.ins().ishl_imm_s(idx_reg, 3);
    let ptr = fl.builder.ins().iadd(ap, off);
    emit_flat_elem_store(&mut fl.builder, ptr, elem);
    let fast_out = convert_repr(&mut fl.builder, SsaVal::Word(at, ap), out_repr);
    jump_ssa(&mut fl.builder, merge_blk, fast_out);
    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (bt, bp) = call_array_set_slow_word(fl, mask, at, ap, idx_v, val_v);
    FusedElse::Guarded(merge_blk, bt, bp)
}

fn trivial_select_branch_result(ctx: AnalysisCtx<'_>, rid: RegionId) -> Option<ValueId> {
    let (Some(reg), Some(rplan)) = (ctx.zir.regions.get(rid), ctx.rc.region(rid)) else {
        return None;
    };
    if reg.results.len() != 1
        || !rplan.entry_ops.is_empty()
        || !rplan.exit_ops.is_empty()
        || !ctx.rc.region_refills(rid).is_empty()
        || ctx.share.has_region_exit_promotions(rid)
    {
        return None;
    }
    let mut non_load = 0usize;
    for &nid in &rplan.node_order {
        if !is_pure_unboxed_prefix_node(ctx, nid) {
            return None;
        }
        non_load += usize::from(!matches!(
            ctx.zir.nodes.get(nid).map(|n| n.kind),
            Some(NodeKind::LoadParam { .. })
        ));
        if non_load > 3 {
            return None;
        }
    }
    reg.results.first().copied()
}

fn eval_trivial_branch<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    res_vid: ValueId,
    fwd_vals: &[SsaVal],
    out_repr: ValRepr,
) -> Result<Value, CodegenError> {
    let nodes = fl
        .mctx
        .rc
        .region(rid)
        .map_or_else(Vec::new, |rp| rp.node_order.clone());
    eval_pure_prefix_nodes(fl, rid, fwd_vals, &nodes)?;
    let (raw_v, mut vals) = (fl.val(res_vid), Vec::with_capacity(1));
    convert_repr(&mut fl.builder, raw_v, out_repr).push_values(&mut vals);
    Ok(vals[0])
}

/// Lowers a pure scalar `Gamma` into a branchless Cranelift `select` (`cmov`).
pub(crate) fn try_emit_select_gamma<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sel_vid: ValueId,
    br_ids: &[RegionId],
    fwd_vids: &[ValueId],
    fwd_vals: &[SsaVal],
    out_reprs: &[ValRepr],
) -> Result<Option<SsaVal>, CodegenError> {
    if let Some(v) =
        crate::ssa_range_opt::try_emit_gamma_range_check(fl, sel_vid, br_ids, fwd_vids, out_reprs)
    {
        return Ok(Some(v));
    }
    let ([br_false, br_true], &[out_repr], SsaVal::Bool(cond)) =
        (br_ids, out_reprs, fl.val(sel_vid))
    else {
        return Ok(None);
    };
    if out_repr == ValRepr::BoxedWord {
        return ssa_select_boxed::try_emit_boxed_int_select(
            fl, cond, *br_false, *br_true, fwd_vals,
        );
    }
    if out_repr == ValRepr::UnboxedUnit {
        return Ok(None);
    }
    let (m, bf, bt) = (&fl.mctx, *br_false, *br_true);
    let actx = AnalysisCtx {
        zir: m.zir,
        rc: m.rc,
        opt: m.opt,
        share: &m.share,
    };
    let (Some(res_f), Some(res_t)) = (
        trivial_select_branch_result(actx, bf),
        trivial_select_branch_result(actx, bt),
    ) else {
        return crate::ssa_range_opt::try_emit_nested_select_gamma(
            fl, cond, bf, bt, fwd_vals, out_repr,
        );
    };
    let rf = eval_trivial_branch(fl, bf, res_f, fwd_vals, out_repr)?;
    let rt = eval_trivial_branch(fl, bt, res_t, fwd_vals, out_repr)?;
    let chosen = crate::ssa_range_opt::emit_bool_or_select(fl, cond, bf, bt, rt, rf, out_repr);
    Ok(Some(match out_repr {
        ValRepr::UnboxedBool => SsaVal::Bool(chosen),
        ValRepr::UnboxedI64 => SsaVal::I64(chosen),
        ValRepr::UnboxedF32 => SsaVal::F32(chosen),
        ValRepr::UnboxedF64 => SsaVal::F64(chosen),
        ValRepr::NichedPtr(sentinel) => SsaVal::NichedPtr(chosen, sentinel),
        _ => SsaVal::Atom(chosen),
    }))
}

pub(crate) use crate::ssa_flat_push::is_guaranteed_heap_array;
use crate::ssa_flat_push::{extract_fused_elem, extract_fused_index};

#[path = "ssa_select_boxed.rs"]
mod ssa_select_boxed;

#[cfg(test)]
#[path = "ssa_flat_else_tests.rs"]
mod tests;
