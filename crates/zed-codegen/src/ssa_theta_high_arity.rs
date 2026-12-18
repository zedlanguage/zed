//! High-arity (`9..=32`) scalar `Theta` loop unboxing and carried-slot elision
//! (`#![forbid(unsafe_code)]`).
//!
//! When a `NodeKind::Theta` loop carries `9..=32` scalar state variables (such
//! as flat binary protocol decoders or multi-variable physics integrators):
//! - Loop-invariant carried parameters (`next == param` or `Gamma`-invariant)
//!   and exit-only accumulators are elided from the Cranelift `header_blk`
//!   parameters, eliminating redundant phi moves and stack-frame spill pressure.
//! - Scalar `BoxedWord` loop parameters whose initial and back-edge values are
//!   proven unboxed scalars (`UnboxedI64` / `UnboxedF64` / `UnboxedBool`) with
//!   no atom taint are promoted to unboxed scalar `header_blk` parameters so the
//!   loop body stays in native `i64`/`f64` registers with zero `zed_jit_int_*`
//!   or `zed_jit_f64_*` indirect calls.
//! - Guaranteed heap-array pointers carried alongside scalar state are passed as
//!   single-register `UnboxedI64` pointers across the loop header.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, types};
use cranelift_module::Module;
use zed_ds::Id;
use zed_rt::tag;
use zed_zir::{RegionId, ValueId};

use crate::CodegenError;
use crate::abi_map::{
    SsaVal, ValRepr, append_merge_params, box_to_word, convert_repr, jump_with_results,
    unpack_block_results,
};
use crate::ssa_flat_header_licm::{hoist_theta_flat_headers, is_gamma_invariant_carried};
use crate::ssa_flat_push::is_guaranteed_heap_array;
use crate::ssa_loop_prealloc::prealloc_theta_builders;
use crate::ssa_lower::{FuncLowerCtx, lower_region};
use crate::ssa_theta_dispatch::{collect_used_node_inputs, is_exit_only_slot};

/// Minimum `Theta` parameter arity handled by the high-arity scalar fast path.
pub const HIGH_ARITY_MIN_PARAMS: usize = 9;

/// Maximum `Theta` carried scalar parameter arity supported without spilling.
pub const MAX_HIGH_ARITY_THETA_PARAMS: usize = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum HighAritySlot {
    Invariant,
    ExitOnly,
    ActiveScalar(ValRepr),
    ActiveHeapPtr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct HighArityThetaPlan {
    pub(crate) slots: Vec<HighAritySlot>,
    pub(crate) active_indices: Vec<usize>,
    pub(crate) active_reprs: Vec<ValRepr>,
}

const fn is_unboxed_scalar_repr(r: ValRepr) -> bool {
    matches!(
        r,
        ValRepr::UnboxedI64
            | ValRepr::UnboxedF64
            | ValRepr::UnboxedF32
            | ValRepr::UnboxedBool
            | ValRepr::UnboxedAtom
            | ValRepr::UnboxedUnit
    )
}

fn infer_promoted_scalar_repr<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    init_vid: ValueId,
    param_vid: ValueId,
    next_vid: ValueId,
) -> Option<ValRepr> {
    let opt = fl.mctx.opt;
    let tainted = |v: ValueId| opt.atom_tainted.get(v.index()).copied().unwrap_or(false);
    if tainted(param_vid) || tainted(init_vid) || tainted(next_vid) {
        return None;
    }
    let ir = opt.repr(init_vid);
    let nr = opt.repr(next_vid);
    if is_unboxed_scalar_repr(ir) && ir == nr {
        return Some(ir);
    }
    None
}

/// Classifies all carried parameters of a high-arity (`9..=32`) scalar `Theta`
/// loop, returning `None` if the loop falls outside the scalar unboxing budget
/// or carries incompatible RC/fuel/promotion requirements.
pub(crate) fn plan_high_arity_scalar_theta<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    inputs: &[ValueId],
    body_params: &[ValueId],
) -> Option<HighArityThetaPlan> {
    let arity = body_params.len();
    if !fl.mctx.opt.enabled
        || fl.mctx.ext.active_fuel.is_some()
        || fl.mctx.par_bool.active_cancel_flag.is_some()
        || !(HIGH_ARITY_MIN_PARAMS..=MAX_HIGH_ARITY_THETA_PARAMS).contains(&arity)
        || inputs.len() != arity
        || fl.mctx.share.has_region_exit_promotions(body)
    {
        return None;
    }
    if let Some(rc_reg) = fl.mctx.rc.region(body)
        && (!rc_reg.entry_ops.is_empty() || !rc_reg.exit_ops.is_empty())
    {
        return None;
    }
    let zir = fl.mctx.zir;
    let body_reg = zir.regions.get(body)?;
    if body_reg.results.len() != 1 + arity {
        return None;
    }
    let used_in = collect_used_node_inputs(zir, body);
    let cond_res = body_reg.results[0];
    let mut slots = Vec::with_capacity(arity);
    let mut active_indices = Vec::with_capacity(arity);
    let mut active_reprs = Vec::with_capacity(arity);
    let mut scalar_count = 0usize;

    for (k, &pvid) in body_params.iter().enumerate() {
        let next_v = body_reg.results[1 + k];
        if next_v == pvid || is_gamma_invariant_carried(zir, pvid, next_v) {
            slots.push(HighAritySlot::Invariant);
            continue;
        }
        if !used_in.contains(&pvid) && is_exit_only_slot(zir, pvid, next_v, cond_res) {
            slots.push(HighAritySlot::ExitOnly);
            continue;
        }
        let prepr = fl.mctx.opt.repr(pvid);
        if is_unboxed_scalar_repr(prepr) {
            slots.push(HighAritySlot::ActiveScalar(prepr));
            active_indices.push(k);
            active_reprs.push(prepr);
            scalar_count += 1;
        } else if let Some(promoted) = infer_promoted_scalar_repr(fl, inputs[k], pvid, next_v) {
            slots.push(HighAritySlot::ActiveScalar(promoted));
            active_indices.push(k);
            active_reprs.push(promoted);
            scalar_count += 1;
        } else if prepr == ValRepr::BoxedWord && is_guaranteed_heap_array(fl.mctx.opt, zir, pvid) {
            slots.push(HighAritySlot::ActiveHeapPtr);
            active_indices.push(k);
            active_reprs.push(ValRepr::UnboxedI64);
        } else {
            return None;
        }
    }

    if scalar_count == 0 || active_indices.len() > MAX_HIGH_ARITY_THETA_PARAMS {
        return None;
    }
    Some(HighArityThetaPlan {
        slots,
        active_indices,
        active_reprs,
    })
}

fn pack_active_values<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    vals: &[SsaVal],
    plan: &HighArityThetaPlan,
) -> Vec<SsaVal> {
    plan.active_indices
        .iter()
        .map(|&k| {
            let v = vals.get(k).copied().unwrap_or(SsaVal::Unit);
            match plan.slots[k] {
                HighAritySlot::ActiveHeapPtr => SsaVal::I64(box_to_word(&mut fl.builder, v).1),
                HighAritySlot::ActiveScalar(r) => convert_repr(&mut fl.builder, v, r),
                HighAritySlot::Invariant | HighAritySlot::ExitOnly => v,
            }
        })
        .collect()
}

fn bind_high_arity_header_params<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    header_blk: Block,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
    param_reprs: &[ValRepr],
    plan: &HighArityThetaPlan,
) -> Result<(), CodegenError> {
    let active_vals = unpack_block_results(&fl.builder, header_blk, &plan.active_reprs)?;
    let mut active_pos = 0usize;
    for (k, &pvid) in body_params.iter().enumerate() {
        let bound = match plan.slots[k] {
            HighAritySlot::Invariant | HighAritySlot::ExitOnly => {
                let iv = init_vals.get(k).copied().unwrap_or(SsaVal::Unit);
                convert_repr(&mut fl.builder, iv, param_reprs[k])
            }
            HighAritySlot::ActiveHeapPtr => {
                let ptr = match active_vals[active_pos] {
                    SsaVal::I64(p) => p,
                    other => box_to_word(&mut fl.builder, other).1,
                };
                active_pos += 1;
                let ht = fl.builder.ins().iconst(types::I64, tag::HEAP_PTR as i64);
                SsaVal::Word(ht, ptr)
            }
            HighAritySlot::ActiveScalar(_) => {
                let av = active_vals[active_pos];
                active_pos += 1;
                av
            }
        };
        fl.set_val(pvid, bound);
    }
    Ok(())
}

/// Attempts to lower a high-arity (`9..=32`) scalar `Theta` loop with elided
/// invariant/exit-only slots and unboxed scalar header parameters.
pub(crate) fn try_emit_high_arity_scalar_theta<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    body_params: &[ValueId],
) -> Result<Option<Vec<SsaVal>>, CodegenError> {
    let Some(plan) = plan_high_arity_scalar_theta(fl, body, inputs, body_params) else {
        return Ok(None);
    };
    let param_reprs: Vec<ValRepr> = body_params.iter().map(|&p| fl.mctx.opt.repr(p)).collect();
    let out_reprs: Vec<ValRepr> = outputs.iter().map(|&v| fl.mctx.opt.repr(v)).collect();
    let mut init_vals = fl.vals(inputs);
    prealloc_theta_builders(fl, body, inputs, body_params, &mut init_vals);
    let licm_arr = crate::ssa_flat_licm::hoist_theta_flat_arrays(fl, body);
    let mut_licm =
        crate::ssa_flat_mut_licm::hoist_theta_mut_flat_headers(fl, body, body_params, &init_vals);
    let licm = hoist_theta_flat_headers(fl, body, body_params, inputs, &init_vals);

    let header_blk = fl.builder.create_block();
    let exit_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, header_blk, &plan.active_reprs);
    append_merge_params(&mut fl.builder, exit_blk, &out_reprs);

    let entry_active = pack_active_values(fl, &init_vals, &plan);
    jump_with_results(
        &mut fl.builder,
        header_blk,
        &entry_active,
        &plan.active_reprs,
    );

    fl.builder.switch_to_block(header_blk);
    bind_high_arity_header_params(fl, header_blk, body_params, &init_vals, &param_reprs, &plan)?;
    fl.mctx
        .ext
        .active_frame_slots
        .init_scope_slots(&mut fl.builder, body);
    fl.mctx.ext.theta_depth += 1;
    let body_res = lower_region(fl, body);
    fl.mctx.ext.theta_depth -= 1;
    mut_licm.restore(fl);
    licm.restore(fl);
    fl.mctx.ext.active_frame_slots.flat_licm.restore(licm_arr);
    let body_res = body_res?;

    let (&cond_val, next_carried) =
        crate::need(body_res.split_first(), "high-arity theta missing cond")?;
    let cond_i8 = match cond_val {
        SsaVal::Bool(b) => b,
        SsaVal::I64(v) => fl.builder.ins().icmp_imm_s(IntCC::NotEqual, v, 0),
        other => {
            let (_, p) = box_to_word(&mut fl.builder, other);
            fl.builder.ins().icmp_imm_s(IntCC::NotEqual, p, 0)
        }
    };
    let cont_blk = fl.builder.create_block();
    let done_blk = fl.builder.create_block();
    fl.builder.ins().brif(cond_i8, cont_blk, &[], done_blk, &[]);

    fl.builder.switch_to_block(cont_blk);
    fl.builder.seal_block(cont_blk);
    let next_active = pack_active_values(fl, next_carried, &plan);
    jump_with_results(
        &mut fl.builder,
        header_blk,
        &next_active,
        &plan.active_reprs,
    );

    fl.builder.switch_to_block(done_blk);
    fl.builder.seal_block(done_blk);
    jump_with_results(&mut fl.builder, exit_blk, next_carried, &out_reprs);

    fl.builder.seal_block(header_blk);
    fl.builder.switch_to_block(exit_blk);
    fl.builder.seal_block(exit_blk);
    unpack_block_results(&fl.builder, exit_blk, &out_reprs).map(Some)
}

#[cfg(test)]
mod tests {
    use super::{HIGH_ARITY_MIN_PARAMS, MAX_HIGH_ARITY_THETA_PARAMS, is_unboxed_scalar_repr};
    use crate::abi_map::ValRepr;

    #[test]
    fn high_arity_bounds_and_scalar_classifier() {
        assert_eq!(HIGH_ARITY_MIN_PARAMS, 9);
        assert_eq!(MAX_HIGH_ARITY_THETA_PARAMS, 32);
        assert!(is_unboxed_scalar_repr(ValRepr::UnboxedI64));
        assert!(is_unboxed_scalar_repr(ValRepr::UnboxedF64));
        assert!(is_unboxed_scalar_repr(ValRepr::UnboxedF32));
        assert!(is_unboxed_scalar_repr(ValRepr::UnboxedBool));
        assert!(is_unboxed_scalar_repr(ValRepr::UnboxedAtom));
        assert!(is_unboxed_scalar_repr(ValRepr::UnboxedUnit));
        assert!(!is_unboxed_scalar_repr(ValRepr::BoxedWord));
    }
}
