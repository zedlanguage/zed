//! Runtime-shim calls, residual-shell refills, unhandled `ElseHandle` cleanup,
//! and partial-tag extra callee cleanup drops for §2.4.1 & §2.4.2 lowering.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_intern::SymId;
use zed_rt::{ObjTag, abi::PAR_BOOL_CANCELLED_ATOM, tag};
use zed_zir::{NodeId, NodeKind, RcOp, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::abi_map::{SsaVal, ValRepr, box_to_word, unbox_from_word};
use crate::ssa_flat_vec::FLAT_TAG_OFF;
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_restitute::{
    compute_call_restitute_mask, emit_guarded_unhandled_drop, emit_unconditional_dec_rc,
};

/// Emits §2.4.2 + §2.4.1 residual-shell refills scheduled at `rid`'s entry.
pub(crate) fn emit_region_refills<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, rid: RegionId) {
    let refills = fl.mctx.rc.region_refills(rid).to_vec();
    for rf in refills {
        let agg_val = fl.val(rf.agg);
        let field_val = fl.val(rf.value);
        let (at, ap) = box_to_word(&mut fl.builder, agg_val);
        let (vt, vp) = box_to_word(&mut fl.builder, field_val);
        if let Some(sym) = rf.field_name {
            let fid = fl.builder.ins().iconst(types::I32, i64::from(sym.0));
            let callee = fl
                .mctx
                .clif
                .declare_func_in_func(fl.mctx.rt.record_refill, fl.builder.func);
            fl.builder
                .ins()
                .call(callee, &[fl.ctx_val, at, ap, fid, vt, vp]);
        } else {
            let idx = fl
                .builder
                .ins()
                .iconst(types::I64, i64::from(rf.field_index));
            let callee = fl
                .mctx
                .clif
                .declare_func_in_func(fl.mctx.rt.tuple_refill, fl.builder.func);
            fl.builder
                .ins()
                .call(callee, &[fl.ctx_val, at, ap, idx, vt, vp]);
        }
    }
}

/// Drops any restituted caller argument whose failure tag was NOT handled by an
/// explicit `ElseHandle` arm (when `default_arm` is `None`), guarded by the
/// tag-specific `guarded_unhandled_drops` table inside `zed_fn_*_rest` companions.
pub(crate) fn emit_else_unhandled_drops<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    parent_rid: RegionId,
    body: RegionId,
    atom_id_val: Value,
) {
    let call_nid = fl
        .mctx
        .zir
        .regions
        .get(body)
        .filter(|r| r.results.len() == 1)
        .and_then(|r| fl.mctx.zir.values.get(r.results[0]))
        .filter(|d| d.region == body)
        .and_then(|d| match d.origin {
            ValueOrigin::NodeOutput { node, index: 0 } => Some(node),
            _ => None,
        });
    let Some(unhandled) = call_nid
        .and_then(|cn| fl.mctx.rc.restituted_call(cn))
        .map(|s| s.unhandled_drops.clone())
        .filter(|u| !u.is_empty())
    else {
        return;
    };
    for (vid, tag) in unhandled {
        let tid = fl.builder.ins().iconst(types::I64, i64::from(tag.0));
        let hit = fl.builder.ins().icmp(IntCC::Equal, atom_id_val, tid);
        let drop_blk = fl.builder.create_block();
        let cont_blk = fl.builder.create_block();
        fl.builder.ins().brif(hit, drop_blk, &[], cont_blk, &[]);
        fl.builder.switch_to_block(drop_blk);
        fl.builder.seal_block(drop_blk);
        emit_guarded_unhandled_drop(fl, parent_rid, vid, tag);
        fl.builder.ins().jump(cont_blk, &[]);
        fl.builder.switch_to_block(cont_blk);
        fl.builder.seal_block(cont_blk);
    }
}

/// Emits post-call guarded cleanup drops inside `zed_fn_*_rest` when a direct
/// callee leaves an argument untouched on an extra failure atom NOT included in
/// the caller's own untouched-tag set (`O(log M + k)` lookup).
pub(crate) fn emit_extra_callee_tag_drops<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    inputs: &[ValueId],
    out: &[SsaVal],
) {
    let Some(mask_val) = fl.restitute_mask else {
        return;
    };
    let Some(&ret_val) = out.first() else {
        return;
    };
    let extras: Vec<(u32, SymId, u32)> = fl
        .mctx
        .rc
        .callee_restitute()
        .extra_callee_tag_drops
        .range((nid, 0, SymId(0))..=(nid, u32::MAX, SymId(u32::MAX)))
        .filter(|&(_, &p_idx)| p_idx < 64)
        .map(|(&(_, slot, tag), &p_idx)| (slot, tag, p_idx))
        .collect();
    if extras.is_empty() {
        return;
    }

    let (rt, rp) = box_to_word(&mut fl.builder, ret_val);
    let check_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.user_atom_id, fl.builder.func);
    let id_call = fl.builder.ins().call(check_fn, &[fl.ctx_val, rt, rp]);
    let atom_id_val = fl.builder.inst_results(id_call)[0];
    let neg1 = fl.builder.ins().iconst(types::I64, -1);
    let is_atom = fl.builder.ins().icmp(IntCC::NotEqual, atom_id_val, neg1);
    let check_blk = fl.builder.create_block();
    let done_blk = fl.builder.create_block();
    fl.builder
        .ins()
        .brif(is_atom, check_blk, &[], done_blk, &[]);
    fl.builder.switch_to_block(check_blk);
    fl.builder.seal_block(check_blk);

    let zero = fl.builder.ins().iconst(types::I64, 0);
    for (slot, extra_tag, p_idx) in extras {
        let Some(&vid) = inputs.get(slot as usize) else {
            continue;
        };
        let tid = fl.builder.ins().iconst(types::I64, i64::from(extra_tag.0));
        let tag_eq = fl.builder.ins().icmp(IntCC::Equal, atom_id_val, tid);
        let bit = fl.builder.ins().iconst(types::I64, 1i64 << p_idx);
        let masked = fl.builder.ins().band(mask_val, bit);
        let bit_set = fl.builder.ins().icmp(IntCC::NotEqual, masked, zero);
        let should_drop = fl.builder.ins().band(tag_eq, bit_set);
        let drop_blk = fl.builder.create_block();
        let next_blk = fl.builder.create_block();
        fl.builder
            .ins()
            .brif(should_drop, drop_blk, &[], next_blk, &[]);
        fl.builder.switch_to_block(drop_blk);
        fl.builder.seal_block(drop_blk);
        emit_unconditional_dec_rc(fl, vid);
        fl.builder.ins().jump(next_blk, &[]);
        fl.builder.switch_to_block(next_blk);
        fl.builder.seal_block(next_blk);
    }
    fl.builder.ins().jump(done_blk, &[]);
    fl.builder.switch_to_block(done_blk);
    fl.builder.seal_block(done_blk);
}

/// Returns `true` when projection node `nid` executes an [`RcOp::DismantleTake`].
#[must_use]
pub(crate) fn has_dismantle_take<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, nid: NodeId) -> bool {
    fl.mctx.rc.node(nid).is_some_and(|n| {
        n.pre
            .iter()
            .any(|op| matches!(op, RcOp::DismantleTake { .. }))
    })
}

/// Emits `zed_jit_pvec_pop_restitute` when `nid` carries a restitution plan.
pub(crate) fn try_emit_pvec_pop_restitute<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let mask = compute_call_restitute_mask(fl, nid)?;
    let (at, ap) = box_rest_arg(fl, inputs, 0);
    let atoms_ptr = fl.atoms_ptr_val();
    let sym = fl.mctx.rt.pvec_pop_restitute;
    Some(call_rest_unbox(
        fl,
        sym,
        &[fl.ctx_val, atoms_ptr, mask, at, ap],
        out_repr,
    ))
}

pub(crate) use crate::ssa_flat_vec::{emit_array_push_fast, emit_array_set_fast};

fn emit_user_atom_id_branch<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    bt: Value,
    bp: Value,
    ok_blk: Block,
    dispatch_blk: Block,
) {
    let check_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.user_atom_id, fl.builder.func);
    let id_call = fl.builder.ins().call(check_fn, &[fl.ctx_val, bt, bp]);
    let atom_id = fl.builder.inst_results(id_call)[0];
    let is_user = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, atom_id, -1);
    fl.builder.ins().brif(
        is_user,
        dispatch_blk,
        &[BlockArg::Value(atom_id)],
        ok_blk,
        &[],
    );
}

/// Inline non-atom fast check for `ElseHandle`, bypassing `zed_jit_user_atom_id`
/// for scalars, non-`AtomPayload` heap objects (`FlatI64`/`FlatF64`/`PVec`/etc.),
/// and bare user atoms in hot loops and small modules while using a compact
/// 1-block `zed_jit_user_atom_id` check on cold/non-loop paths.
pub(crate) fn emit_else_fast_atom_check<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    bt: Value,
    bp: Value,
    ok_blk: Block,
    dispatch_blk: Block,
    all_cold: bool,
) {
    if all_cold || !crate::ssa_flat_mut::in_direct_loop_or_small_module(fl) {
        if all_cold {
            fl.builder.set_cold_block(ok_blk);
        }
        emit_user_atom_id_branch(fl, bt, bp, ok_blk, dispatch_blk);
        return;
    }
    let non_scalar = fl.builder.create_block();
    let heap_blk = fl.builder.create_block();
    let heap_tag_blk = fl.builder.create_block();
    let payload_blk = fl.builder.create_block();
    let atom_blk = fl.builder.create_block();
    fl.builder.set_cold_block(payload_blk);
    fl.builder.set_cold_block(atom_blk);

    let is_scalar = fl
        .builder
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThan, bt, tag::HEAP_PTR as i64);
    fl.builder
        .ins()
        .brif(is_scalar, ok_blk, &[], non_scalar, &[]);

    fl.builder.switch_to_block(non_scalar);
    fl.builder.seal_block(non_scalar);
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, bt, tag::HEAP_PTR as i64);
    fl.builder.ins().brif(is_heap, heap_blk, &[], atom_blk, &[]);

    fl.builder.switch_to_block(heap_blk);
    fl.builder.seal_block(heap_blk);
    let non_null = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, bp, 0);
    fl.builder
        .ins()
        .brif(non_null, heap_tag_blk, &[], ok_blk, &[]);

    fl.builder.switch_to_block(heap_tag_blk);
    fl.builder.seal_block(heap_tag_blk);
    let obj_tag = fl
        .builder
        .ins()
        .uload8(types::I64, MachMemFlags::trusted(), bp, FLAT_TAG_OFF);
    let is_pay = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, obj_tag, ObjTag::AtomPayload as i64);
    fl.builder.ins().brif(is_pay, payload_blk, &[], ok_blk, &[]);

    fl.builder.switch_to_block(payload_blk);
    fl.builder.seal_block(payload_blk);
    emit_user_atom_id_branch(fl, bt, bp, ok_blk, dispatch_blk);

    emit_else_bare_atom_blk(&mut fl.builder, atom_blk, bt, bp, ok_blk, dispatch_blk);
}

fn emit_else_bare_atom_blk(
    b: &mut cranelift_frontend::FunctionBuilder<'_>,
    atom_blk: Block,
    bt: Value,
    bp: Value,
    ok_blk: Block,
    dispatch_blk: Block,
) {
    b.switch_to_block(atom_blk);
    b.seal_block(atom_blk);
    let is_atom = b.ins().icmp_imm_s(IntCC::Equal, bt, tag::ATOM as i64);
    let in_u32 = b
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, bp, i64::from(u32::MAX));
    let not_cancel = b
        .ins()
        .icmp_imm_u(IntCC::NotEqual, bp, i64::from(PAR_BOOL_CANCELLED_ATOM));
    let valid = b.ins().band(in_u32, not_cancel);
    let bare_ok = b.ins().band(is_atom, valid);
    b.ins()
        .brif(bare_ok, dispatch_blk, &[BlockArg::Value(bp)], ok_blk, &[]);
}

/// Computes the sorted parameter indices that genuinely vary across self-tail
/// calls in `body_rid` (excluding loop-invariant parameters passed unchanged on
/// every self-tail back-edge so Cranelift keeps them in entry values/registers).
pub(crate) fn compute_self_tail_carried_params(
    zir: &ZirModule,
    body_rid: RegionId,
    param_vids: &[ValueId],
    self_tail_applies: &[NodeId],
) -> Vec<usize> {
    if self_tail_applies.is_empty() || param_vids.is_empty() {
        return (0..param_vids.len()).collect();
    }
    let mut parent_map: zed_hash::FastHashMap<RegionId, (NodeId, usize)> = Default::default();
    let mut work = vec![body_rid];
    while let Some(rid) = work.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = zir.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Gamma { branches } => {
                    for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                        parent_map.insert(br, (nid, 1));
                        work.push(br);
                    }
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    parent_map.insert(body, (nid, 0));
                    work.push(body);
                    for arm in zir.else_arms(arms).unwrap_or(&[]) {
                        parent_map.insert(arm.handler, (nid, usize::MAX));
                        work.push(arm.handler);
                    }
                    if let Some(def) = default_arm {
                        parent_map.insert(def, (nid, usize::MAX));
                        work.push(def);
                    }
                }
                _ => {}
            }
        }
    }
    (0..param_vids.len())
        .filter(|&i| {
            !self_tail_applies.iter().all(|&nid| {
                zir.node_inputs(nid)
                    .and_then(|ins| ins.get(i))
                    .is_some_and(|&arg| {
                        resolves_to_param(zir, body_rid, &parent_map, arg, param_vids[i])
                    })
            })
        })
        .collect()
}

fn resolves_to_param(
    zir: &ZirModule,
    body_rid: RegionId,
    parent_map: &zed_hash::FastHashMap<RegionId, (NodeId, usize)>,
    mut cur: ValueId,
    want: ValueId,
) -> bool {
    for _ in 0..64 {
        if cur == want {
            return true;
        }
        let Some(vdef) = zir.values.get(cur) else {
            return false;
        };
        match vdef.origin {
            ValueOrigin::NodeOutput { node, index: 0 } => {
                let Some(n) = zir.nodes.get(node) else {
                    return false;
                };
                let NodeKind::LoadParam { index } = n.kind else {
                    return false;
                };
                let Some(&p) = zir
                    .regions
                    .get(n.region)
                    .and_then(|r| r.params.get(index as usize))
                else {
                    return false;
                };
                cur = p;
            }
            ValueOrigin::RegionParam { region, index } if region != body_rid => {
                let Some(&(pnid, off)) = parent_map.get(&region) else {
                    return false;
                };
                let Some(ins) = zir.node_inputs(pnid) else {
                    return false;
                };
                let slot = if off == usize::MAX {
                    let Some(s) = (index as usize).checked_sub(1) else {
                        return false;
                    };
                    s
                } else {
                    (index as usize) + off
                };
                let Some(&next) = ins.get(slot) else {
                    return false;
                };
                cur = next;
            }
            _ => return false,
        }
    }
    false
}

fn box_rest_arg<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    idx: usize,
) -> (Value, Value) {
    let v = inputs.get(idx).map_or(SsaVal::Unit, |&vid| fl.val(vid));
    box_to_word(&mut fl.builder, v)
}

fn call_rest_unbox<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    args: &[Value],
    out_repr: ValRepr,
) -> SsaVal {
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    let call = fl.builder.ins().call(callee, args);
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    unbox_from_word(&mut fl.builder, out_repr, rt, rp)
}

/// Releases secondary owned results (`body_res[1..]`, such as VJP pullback closures)
/// produced by an `ElseHandle` body when a handler arm intercepts `body_res[0]` and
/// replaces all merged outputs with the handler's own results.
pub(crate) fn release_discarded_else_body_results<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    handler: RegionId,
    body_res: &[SsaVal],
) {
    if body_res.len() <= 1 {
        return;
    }
    let body_res_vids: Vec<ValueId> = fl
        .mctx
        .zir
        .regions
        .get(body)
        .map_or_else(Vec::new, |r| r.results.clone());
    let par = fl.mctx.share.is_region_parallel(handler);
    for (idx, &val) in body_res.iter().enumerate().skip(1) {
        if let SsaVal::Word(wt, wp) = val
            && body_res_vids
                .get(idx)
                .is_none_or(|&v| fl.mctx.zir.edge_fact(v).is_none_or(|f| f.needs_rc()))
        {
            let atomic = par
                || body_res_vids
                    .get(idx)
                    .is_some_and(|&v| fl.mctx.share.is_atomic(fl.mctx.zir, v));
            let sym = fl.mctx.share.rc_dec_for_flag(&fl.mctx.rt, atomic);
            let dec = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
            fl.builder.ins().call(dec, &[fl.ctx_val, wt, wp]);
        }
    }
}

#[cfg(test)]
#[path = "ssa_restitute_ops_direct_tests.rs"]
mod direct_tests;
