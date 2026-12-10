//! Re-entrant `@fuel(n)` public trampolines and post-external/indirect-call
//! exhaustion checks backed by [`zed_rt::FuelScopeStack`] (`R4-R6-U2`, `0` `unsafe`).

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    InstBuilder, MachMemFlags, Signature, StackSlotData, StackSlotKind, Value, types,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_intern::SymId;
use zed_rt::tag;
use zed_zir::{FuncId, NodeId, OwnershipMode, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::ssa_entry::FuncMeta;
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx};
use crate::ssa_restitute::atom_untouched_mask;
use crate::tail_call::value_needs_rc;
use crate::tail_lower::tail_return_call::emit_tail_borrow_mask_prologue_drops;

use super::{
    FUEL_TRIPPED_OFFSET, cleanup, emit_dec_ssa_val, emit_fuel_step_branch, mark_fuel_tripped,
};

/// Defines a re-entrant `@fuel(n)` public trampoline (`zed_fn_{fid}` or
/// `zed_fn_{fid}_rest`) backed by [`zed_rt::FuelScopeStack`].
///
/// Matches `zed-kernel::eval_fuel` bit-for-bit:
/// - **Fresh SCC entry** (`active_ptr == slot_ptr`): installs `[limit, 0]` on
///   the trampoline's stack frame, invokes `worker_id(..., active_ptr)`, pops
///   the active scope via `zed_rt_fuel_exit`, and returns.
/// - **Re-entry** (`active_ptr != slot_ptr`, via closure, callback, or external
///   helper): charges one step on the outermost frame's active counter without
///   pushing or popping; if exhausted, marks `tripped = 1`, releases owned RC
///   parameters (respecting §2.4.1 `rest_mask` when `is_rest`), and returns
///   `#fuelExhausted` immediately.
#[expect(
    clippy::too_many_arguments,
    reason = "trampoline definition threads module context, metadata, target, signature, worker, limit, restitution mode, and builder context"
)]
pub(crate) fn define_fuel_trampoline_sig<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    target_id: ClifFuncId,
    sig: Signature,
    worker_id: ClifFuncId,
    limit: u64,
    is_rest: bool,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    let target_cfg = mctx.clif.target_config();
    let scc_id = mctx.ext.fuel_scc.scc_id_of(meta.zir_id);
    let mut ctx = mctx.clif.make_context();
    ctx.func.signature = sig;
    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, fb_ctx);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);

        let raw_params = builder.block_params(entry).to_vec();
        let ctx_val = raw_params[0];
        let slot =
            builder.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, 16, 3));
        let init_rem = builder.ins().iconst(types::I64, limit as i64);
        let init_tripped = builder.ins().iconst(types::I64, 0);
        builder.ins().stack_store(types::I64, init_rem, slot, 0);
        builder
            .ins()
            .stack_store(types::I64, init_tripped, slot, FUEL_TRIPPED_OFFSET);
        let slot_ptr = builder.ins().stack_addr(types::I64, slot, 0);

        let scc_val = builder.ins().iconst(types::I32, i64::from(scc_id));
        let enter_ref = mctx
            .clif
            .declare_func_in_func(mctx.rt.fuel_enter, builder.func);
        let enter_call = builder.ins().call(enter_ref, &[ctx_val, scc_val, slot_ptr]);
        let active_ptr = builder.inst_results(enter_call)[0];
        let is_fresh = builder.ins().icmp(IntCC::Equal, active_ptr, slot_ptr);

        let fresh_blk = builder.create_block();
        let reenter_blk = builder.create_block();
        builder
            .ins()
            .brif(is_fresh, fresh_blk, &[], reenter_blk, &[]);

        emit_trampoline_fresh_path(
            mctx,
            &mut builder,
            fresh_blk,
            worker_id,
            ctx_val,
            scc_val,
            &raw_params,
            active_ptr,
        );
        emit_trampoline_reenter_path(
            mctx,
            &mut builder,
            reenter_blk,
            meta,
            worker_id,
            is_rest,
            &raw_params,
            active_ptr,
        )?;
        builder.finalize(target_cfg);
    }
    mctx.clif.define_function(target_id, &mut ctx)?;
    mctx.clif.clear_context(&mut ctx);
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "fresh entry helper emits worker call followed by active scope pop"
)]
fn emit_trampoline_fresh_path<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    fresh_blk: cranelift_codegen::ir::Block,
    worker_id: ClifFuncId,
    ctx_val: Value,
    scc_val: Value,
    raw_params: &[Value],
    active_ptr: Value,
) {
    builder.switch_to_block(fresh_blk);
    builder.seal_block(fresh_blk);
    let mut args = raw_params.to_vec();
    args.push(active_ptr);
    let wref = mctx.clif.declare_func_in_func(worker_id, builder.func);
    let call = builder.ins().call(wref, &args);
    let rets = builder.inst_results(call).to_vec();
    let exit_ref = mctx
        .clif
        .declare_func_in_func(mctx.rt.fuel_exit, builder.func);
    builder.ins().call(exit_ref, &[ctx_val, scc_val]);
    builder.ins().return_(&rets);
}

#[expect(
    clippy::too_many_arguments,
    reason = "re-entry path charges active counter, forwards on success, and releases owned params on exhaustion"
)]
fn emit_trampoline_reenter_path<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    reenter_blk: cranelift_codegen::ir::Block,
    meta: FuncMeta,
    worker_id: ClifFuncId,
    is_rest: bool,
    raw_params: &[Value],
    active_ptr: Value,
) -> Result<(), CodegenError> {
    builder.switch_to_block(reenter_blk);
    builder.seal_block(reenter_blk);
    let (_, exh_blk) = emit_fuel_step_branch(builder, active_ptr);
    let mut args = raw_params.to_vec();
    args.push(active_ptr);
    let wref = mctx.clif.declare_func_in_func(worker_id, builder.func);
    let call = builder.ins().call(wref, &args);
    let rets = builder.inst_results(call).to_vec();
    builder.ins().return_(&rets);

    builder.switch_to_block(exh_blk);
    builder.seal_block(exh_blk);
    mark_fuel_tripped(builder, active_ptr);
    emit_trampoline_owned_param_drops(mctx, builder, meta, is_rest, raw_params)?;
    let atom_t = builder.ins().iconst(types::I64, tag::ATOM as i64);
    let atom_p = builder
        .ins()
        .iconst(types::I64, i64::from(mctx.atoms.fuel_exhausted));
    let atom_val = SsaVal::Word(atom_t, atom_p);
    let res_reprs: Vec<ValRepr> = mctx
        .zir
        .regions
        .get(meta.body)
        .map_or(&[][..], |r| &r.results)
        .iter()
        .map(|&r| mctx.opt.repr(r))
        .collect();
    let mut ret_raw = Vec::new();
    for repr in res_reprs {
        convert_repr(builder, atom_val, repr).push_values(&mut ret_raw);
    }
    builder.ins().return_(&ret_raw);
    Ok(())
}

fn emit_trampoline_owned_param_drops<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    meta: FuncMeta,
    is_rest: bool,
    raw_params: &[Value],
) -> Result<(), CodegenError> {
    let ctx_val = raw_params[0];
    let param_vids: Vec<ValueId> = mctx
        .zir
        .regions
        .get(meta.body)
        .map_or(&[][..], |r| &r.params)
        .to_vec();
    let param_modes = mctx.rc.func_params(meta.zir_id).to_vec();
    let mut pos = 1usize;
    let mut vals = Vec::with_capacity(param_vids.len());
    for &pvid in &param_vids {
        vals.push(SsaVal::from_slice(
            mctx.opt.repr(pvid),
            raw_params,
            &mut pos,
        )?);
    }
    let rest_mask = is_rest.then(|| raw_params.get(pos).copied()).flatten();
    let untouched = if rest_mask.is_some() {
        atom_untouched_mask(
            mctx.rc,
            meta.zir_id,
            param_vids.len(),
            SymId(mctx.atoms.fuel_exhausted),
        )
    } else {
        0u64
    };
    for (idx, ((&pvid, &mode), &val)) in param_vids
        .iter()
        .zip(param_modes.iter())
        .zip(vals.iter())
        .enumerate()
    {
        if mode == OwnershipMode::Owned && value_needs_rc(mctx.zir, pvid) {
            let guarded = rest_mask
                .filter(|_| idx < 64 && (untouched & (1u64 << idx)) != 0)
                .map(|m| (m, idx));
            emit_trampoline_dec_param(mctx, builder, ctx_val, pvid, val, guarded);
        }
    }
    if !is_rest
        && mctx.ext.tail_borrow.has_mask(meta.zir_id)
        && let Some(&mask_val) = raw_params.get(pos)
    {
        emit_tail_borrow_mask_prologue_drops(
            mctx,
            builder,
            ctx_val,
            meta.zir_id,
            mask_val,
            |i, _| vals.get(i).copied(),
        );
    }
    Ok(())
}

fn emit_trampoline_dec_param<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    pvid: ValueId,
    val: SsaVal,
    guarded: Option<(Value, usize)>,
) {
    let dec_sym = mctx.share.rc_dec_sym(mctx.zir, &mctx.rt, pvid);
    let (wt, wp) = box_to_word(builder, val);
    let dec_ref = mctx.clif.declare_func_in_func(dec_sym, builder.func);
    if let Some((mask_val, idx)) = guarded {
        let bit = builder.ins().iconst(types::I64, 1i64 << idx);
        let masked = builder.ins().band(mask_val, bit);
        let is_clear = builder.ins().icmp_imm_s(IntCC::Equal, masked, 0);
        let drop_blk = builder.create_block();
        let next_blk = builder.create_block();
        builder.ins().brif(is_clear, drop_blk, &[], next_blk, &[]);
        builder.switch_to_block(drop_blk);
        builder.seal_block(drop_blk);
        builder.ins().call(dec_ref, &[ctx_val, wt, wp]);
        builder.ins().jump(next_blk, &[]);
        builder.switch_to_block(next_blk);
        builder.seal_block(next_blk);
    } else {
        builder.ins().call(dec_ref, &[ctx_val, wt, wp]);
    }
}

/// Unpacks raw results of a non-intra-SCC direct call and runs
/// [`emit_post_non_scc_fuel_check`] so mid-call fuel exhaustion exits immediately.
pub(crate) fn emit_post_external_direct_fuel_check<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    apply_nid: NodeId,
    ext_rest_callee: Option<FuncId>,
    ret_reprs: &[ValRepr],
    raw_res: &[Value],
) -> Result<(), CodegenError> {
    let outputs = fl.mctx.zir.node_outputs(apply_nid).unwrap_or(&[]).to_vec();
    let mut pos = 0;
    let mut out_vals = Vec::with_capacity(outputs.len());
    for idx in 0..outputs.len() {
        let rr = ret_reprs.get(idx).copied().unwrap_or(ValRepr::BoxedWord);
        out_vals.push(SsaVal::from_slice(rr, raw_res, &mut pos)?);
    }
    emit_post_non_scc_fuel_check(fl, apply_nid, ext_rest_callee, &outputs, &out_vals);
    Ok(())
}

fn collect_ext_rest_tags<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    apply_nid: NodeId,
    ext_rest_callee: Option<FuncId>,
) -> Option<(FuncId, Vec<SymId>)> {
    let cfid = ext_rest_callee?;
    let summary = fl.mctx.rc.outcomes().func_summary(cfid)?;
    let argc = fl
        .mctx
        .zir
        .funcs
        .get(cfid)
        .and_then(|f| fl.mctx.zir.regions.get(f.body))
        .map_or(0, |r| r.params.len())
        .min(64);
    let mut active_slots = fl
        .mctx
        .rc
        .restituted_call(apply_nid)
        .map_or(0u64, |s| s.slot_mask);
    if fl.restitute_mask.is_some() {
        for (&(_, slot), &parent_p) in fl
            .mctx
            .rc
            .callee_restitute()
            .propagated_calls
            .range((apply_nid, 0)..=(apply_nid, u32::MAX))
        {
            if slot < 64 && parent_p < 64 {
                active_slots |= 1u64 << slot;
            }
        }
    }
    let tags: Vec<SymId> = summary
        .untouched_by_tag
        .iter()
        .filter_map(|(&tag, bits)| {
            let mut unt = 0u64;
            for p in 0..argc {
                if bits.contains(p) {
                    unt |= 1u64 << p;
                }
            }
            ((active_slots & unt) != 0).then_some(tag)
        })
        .collect();
    (!tags.is_empty()).then_some((cfid, tags))
}

/// Checks whether the enclosing fueled SCC's counter tripped during a non-intra-SCC
/// call (`ApplyTarget::Indirect` or external `ApplyTarget::Direct`).
///
/// When tripped, extracts any restituted failure-atom tag while the return value is
/// live, releases all RC-bearing return value(s) (including payload-bearing failure
/// atoms), drops live owned locals and any restituted/propagated call arguments via
/// `FuelRcLedger`, and immediately returns `#fuelExhausted` (bypassing any inner
/// `else` handler in the current SCC frame).
pub(crate) fn emit_post_non_scc_fuel_check<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    apply_nid: NodeId,
    ext_rest_callee: Option<FuncId>,
    outputs: &[ValueId],
    out_vals: &[SsaVal],
) {
    let Some(af) = fl.mctx.ext.active_fuel else {
        return;
    };
    let tripped = fl.builder.ins().load(
        types::I64,
        MachMemFlags::trusted(),
        af.fuel_ptr,
        FUEL_TRIPPED_OFFSET,
    );
    let is_tripped = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, tripped, 0);
    let trip_blk = fl.builder.create_block();
    let cont_blk = fl.builder.create_block();
    fl.builder
        .ins()
        .brif(is_tripped, trip_blk, &[], cont_blk, &[]);

    fl.builder.switch_to_block(trip_blk);
    fl.builder.seal_block(trip_blk);
    let rest_dispatch = collect_ext_rest_tags(fl, apply_nid, ext_rest_callee);
    let atom_id = if rest_dispatch.is_some()
        && let Some(&first_out) = out_vals.first()
    {
        let (rt, rp) = box_to_word(&mut fl.builder, first_out);
        let id_fn = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.user_atom_id, fl.builder.func);
        let id_call = fl.builder.ins().call(id_fn, &[fl.ctx_val, rt, rp]);
        Some(fl.builder.inst_results(id_call)[0])
    } else {
        None
    };
    for (&ovid, &oval) in outputs.iter().zip(out_vals.iter()) {
        if value_needs_rc(fl.mctx.zir, ovid) {
            emit_dec_ssa_val(fl, ovid, oval);
        }
    }
    if let (Some((cfid, tags)), Some(atom_id)) = (rest_dispatch, atom_id) {
        for tag in tags {
            let is_tag = fl
                .builder
                .ins()
                .icmp_imm_s(IntCC::Equal, atom_id, i64::from(tag.0));
            let match_blk = fl.builder.create_block();
            let next_blk = fl.builder.create_block();
            fl.builder.ins().brif(is_tag, match_blk, &[], next_blk, &[]);
            fl.builder.switch_to_block(match_blk);
            fl.builder.seal_block(match_blk);
            cleanup::emit_apply_early_exit_for_atom(fl, apply_nid, cfid, tag);
            fl.builder.switch_to_block(next_blk);
            fl.builder.seal_block(next_blk);
        }
    }
    cleanup::emit_apply_early_exit(fl, apply_nid, true, None);

    fl.builder.switch_to_block(cont_blk);
    fl.builder.seal_block(cont_blk);
}
