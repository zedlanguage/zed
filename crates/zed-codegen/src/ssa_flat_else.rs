//! Fused `ElseHandle(ArrayGet/Set/StrByteAt)` fast-path and branchless `select` lowering.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Value};
use cranelift_module::Module;
use zed_zir::{ModuleRcPlan, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_bytes_fast::emit_fused_bytes_get;
use crate::ssa_coll::emit_array_get_slow;
use crate::ssa_flat_header_licm::{flat_len_val, flat_tag_val};
use crate::ssa_flat_mut_licm::{FusedElse, try_unswitched_get, try_unswitched_set};
#[path = "ssa_flat_else_prefix.rs"]
mod ssa_flat_else_prefix;

use crate::ssa_flat_vec::ssa_flat_chain;
use crate::ssa_flat_vec::{
    call_array_set_slow_word, emit_flat_elem_store, emit_flat_get_load, emit_flat_get_tag_ok,
    guard_heap_pre, guard_step, jump_ssa,
};
use crate::ssa_lower::FuncLowerCtx;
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

fn is_prefix_node(
    ctx: AnalysisCtx<'_>,
    nid: NodeId,
    allow_guarded: bool,
    nonheap: &[ValueId],
) -> bool {
    let Some(node) = ctx.zir.nodes.get(nid) else {
        return false;
    };
    let has_rc = ctx.rc.node(nid).is_some_and(|o| {
        !o.pre.is_empty()
            || (!allow_guarded && !o.post.is_empty())
            || (allow_guarded && !ssa_flat_else_prefix::rc_ops_only_nonheap_drops(&o.post, nonheap))
    });
    if has_rc || ctx.share.has_node_promotions(nid) {
        return false;
    }
    let opt = ctx.opt.node(nid);
    if opt.is_dead || opt.cse_alias.is_some() {
        return true;
    }
    let outs = ctx.zir.node_outputs(nid).unwrap_or(&[]);
    let ok_repr = |v| {
        use ValRepr as R;
        match ctx.opt.repr(v) {
            R::BoxedWord => allow_guarded,
            R::UnboxedI64 | R::UnboxedF64 | R::UnboxedF32 | R::UnboxedBool => true,
            _ => !allow_guarded,
        }
    };
    match node.kind {
        NodeKind::LoadParam { .. } => true,
        NodeKind::Const(_) => outs.iter().all(|&v| ok_repr(v)),
        NodeKind::Prim(op) => {
            if opt.const_fold.is_some() {
                return outs.iter().all(|&v| ok_repr(v));
            }
            let ins = ctx.zir.node_inputs(nid).unwrap_or(&[]);
            if !outs.iter().chain(ins).all(|&v| ok_repr(v)) {
                return false;
            }
            let unboxed = outs
                .iter()
                .chain(ins)
                .all(|&v| ctx.opt.repr(v) != ValRepr::BoxedWord);
            use PrimOp as P;
            match op {
                P::Add | P::Sub if allow_guarded => true,
                P::Shr | P::Shl if allow_guarded => true,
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

#[cfg(test)]
fn is_pure_unboxed_prefix_node(ctx: AnalysisCtx<'_>, nid: NodeId) -> bool {
    is_prefix_node(ctx, nid, false, &[])
}

fn eval_pure_prefix_nodes<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    fwd_vals: &[SsaVal],
    nodes: &[NodeId],
) -> Result<(), CodegenError> {
    ssa_flat_else_prefix::eval_fused_prefix(fl, rid, fwd_vals, nodes, None)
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
    let mut nonheap = Vec::new();
    for &pn in prefix {
        if !is_prefix_node(ctx, pn, true, &nonheap) {
            return None;
        }
        if ssa_flat_else_prefix::prefix_node_is_nonheap_on_fast_path(ctx.zir, ctx.opt, pn)
            && let Some(pouts) = ctx.zir.node_outputs(pn)
        {
            nonheap.extend_from_slice(pouts);
        }
    }
    let tail_rc_bad = ctx.rc.node(last_nid).is_some_and(|o| {
        !o.pre.is_empty() || !ssa_flat_else_prefix::rc_ops_only_nonheap_drops(&o.post, &nonheap)
    });
    let bad = !idx_ok
        || !val_ok
        || tail_rc_bad
        || ctx.share.has_node_promotions(last_nid)
        || opt.is_dead
        || opt.cse_alias.is_some()
        || opt.const_fold.is_some()
        || nouts.len() != 1
        || nouts[0] != reg.results[0];
    if bad {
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
    let out_vid = outputs.first().copied();
    let needs_guard = ssa_flat_else_prefix::prefix_needs_guard(fl.mctx.zir, fl.mctx.opt, &prefix);
    let p_slow = needs_guard.then(|| {
        if matches!(kind, FusedKind::Set) {
            ssa_flat_chain::pre_chain_fused_set_input(fl, body, fwd_vals, nid, out_vid);
        }
        let sb = fl.builder.create_block();
        fl.builder.set_cold_block(sb);
        sb
    });
    ssa_flat_else_prefix::eval_fused_prefix(fl, body, fwd_vals, &prefix, p_slow)?;
    let inputs = fl.mctx.zir.node_inputs(nid).unwrap_or(&[]).to_vec();
    let elide_bounds = fl.mctx.opt.node(nid).elide_bounds;
    let fused = match kind {
        FusedKind::Get => emit_fused_get(
            fl,
            &inputs,
            out_repr,
            out_reprs,
            elide_bounds,
            p_slow.is_none(),
        ),
        FusedKind::Set => {
            let cfg = (out_vid, p_slow.is_none(), out_repr, elide_bounds);
            emit_fused_set(fl, nid, &inputs, cfg, out_reprs)
        }
        FusedKind::BytesGet => {
            let r = emit_fused_bytes_get(fl, &inputs, out_repr, out_reprs, elide_bounds);
            FusedElse::guarded(r)
        }
        FusedKind::StrByteAt => {
            FusedElse::guarded(emit_fused_str_byte_at(fl, &inputs, out_repr, out_reprs))
        }
    };
    match (p_slow, fused) {
        (Some(sb), FusedElse::Guarded(mb, bt, bp)) => Ok(Some(
            ssa_flat_else_prefix::finish_guarded_prefix_slow(fl, body, fwd_vals, sb, (mb, bt, bp))?,
        )),
        (_, f) => Ok(Some(f)),
    }
}

fn emit_fused_get<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
    out_reprs: &[ValRepr],
    elide_bounds: bool,
    allow_unswitch: bool,
) -> FusedElse {
    let coll_v = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let idx_v = inputs.get(1).map_or(SsaVal::Unit, |&v| fl.val(v));
    let (idx_ok, idx_reg, elide) = extract_fused_index(&mut fl.builder, idx_v, elide_bounds);
    if allow_unswitch
        && let Some(v) = try_unswitched_get(fl, inputs, idx_ok, idx_reg, out_repr, elide)
    {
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
    (out_vid, allow_new_chain, out_repr, elide_bounds): (Option<ValueId>, bool, ValRepr, bool),
    out_reprs: &[ValRepr],
) -> FusedElse {
    let inp = |i| inputs.get(i).map_or(SsaVal::Unit, |&v| fl.val(v));
    let (arr_v, idx_v, val_v) = (inp(0), inp(1), inp(2));
    let (idx_ok, idx_reg, elide) = extract_fused_index(&mut fl.builder, idx_v, elide_bounds);
    let elem = extract_fused_elem(&mut fl.builder, val_v);
    let (at, ap) = box_to_word(&mut fl.builder, arr_v);
    if allow_new_chain
        && let Some(v) = try_unswitched_set(fl, inputs, at, idx_ok, idx_reg, elem, out_repr, elide)
    {
        return FusedElse::Direct(v);
    }
    let mask = compute_call_restitute_mask(fl, nid);
    let merge_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, merge_blk, out_reprs);
    let slow_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);

    let base_p = ssa_flat_chain::guard_and_chain_set(
        fl,
        nid,
        inputs,
        out_vid,
        true,
        allow_new_chain,
        (at, ap),
        (idx_ok, idx_reg, elide),
        elem,
        slow_blk,
    );
    let off = fl.builder.ins().ishl_imm_s(idx_reg, 3);
    let ptr = fl.builder.ins().iadd(base_p, off);
    emit_flat_elem_store(&mut fl.builder, ptr, elem);
    let fast_out = convert_repr(&mut fl.builder, SsaVal::Word(at, base_p), out_repr);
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
        if !is_prefix_node(ctx, nid, false, &[]) {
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
