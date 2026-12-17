//! Production codegen bridge lowering structurally recognized ML kernels
//! directly into `OptLevel::Speed` Cranelift SSA kernels (`Wave O27`).
//!
//! Invoked from [`super::lower_bridge::try_define_linalg_func`] when a
//! top-level function carries no explicit `ZirLinalgTag`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{
    InstBuilder, MachMemFlags, SourceLoc, StackSlotData, StackSlotKind, Value, types,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_zir::{OwnershipMode, ValueId};

use super::ml_ir::{
    emit_adamw_kernel, emit_elem_f64_map_kernel, emit_pow2_i64_to_f64, emit_q4_q8_gemv_kernel,
    emit_rms_norm_kernel, emit_trunc_f64_to_i64,
};
use super::ml_ir_attn::{emit_exp_f64, emit_mha_attn_kernel};
use super::ml_ir_dense::{
    emit_flat_linear_db_kernel, emit_flat_linear_dw_kernel, emit_flat_linear_dx_kernel,
    emit_flat_linear_fwd_kernel,
};
use super::ml_match::{MlKernel, recognize_ml_kernel};
use super::ml_match_dense::DimVal;
use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::rt_linalg::op_tag;
use crate::ssa_entry::FuncMeta;
use crate::ssa_lower::LowerModuleCtx;
use crate::ssa_lower_ext::{finish_top_func_define, top_func_signature};

fn encode_dim(d: DimVal) -> i64 {
    match d {
        DimVal::Const(c) => c,
        DimVal::Param(idx) => -(idx as i64) - 1,
    }
}

/// Attempts to recognize and lower an untagged ML kernel function.
pub(crate) fn try_define_ml_func<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<bool, CodegenError> {
    let Some(kernel) = recognize_ml_kernel(mctx.zir, meta.zir_id) else {
        return Ok(false);
    };
    let (sig, fuel_worker) = top_func_signature(mctx, meta);
    let reg = mctx.zir.regions.get(meta.body);
    let param_vids: Vec<ValueId> = reg.map_or(&[][..], |r| &r.params).to_vec();
    let result_reprs: Vec<ValRepr> = reg
        .map_or(&[][..], |r| &r.results)
        .iter()
        .map(|&r| mctx.opt.repr(r))
        .collect();
    if fuel_worker.is_some()
        || mctx.ext.tail_borrow.has_mask(meta.zir_id)
        || result_reprs.len() != 1
    {
        return Ok(false);
    }
    let target_cfg = mctx.clif.target_config();
    let init_loc = if mctx.record_debug {
        mctx.alloc_srcloc(meta.span)
    } else {
        SourceLoc::default()
    };

    let Some((kernel_clif, op, meta_vals)) = compile_ml_kernel(mctx, meta.zir_id.0, &kernel)?
    else {
        return define_inline_scalar(
            mctx,
            meta,
            sig,
            init_loc,
            target_cfg,
            &param_vids,
            result_reprs[0],
            &kernel,
            fb_ctx,
        );
    };
    let mut ctx = mctx.clif.make_context();
    ctx.func.signature = sig;
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, fb_ctx);
        b.set_srcloc(init_loc);
        emit_ml_trampoline(
            mctx,
            &mut b,
            meta,
            kernel_clif,
            op,
            &meta_vals,
            &param_vids,
            result_reprs[0],
        )?;
        b.finalize(target_cfg);
    }
    mctx.linalg_kernels_lowered += 1;
    finish_top_func_define(mctx, meta, None, 0, &mut ctx, fb_ctx).map(|()| true)
}

#[expect(
    clippy::too_many_arguments,
    reason = "Cranelift lowering context and ABI descriptors"
)]
fn define_inline_scalar<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    sig: cranelift_codegen::ir::Signature,
    init_loc: SourceLoc,
    target_cfg: cranelift_codegen::isa::TargetFrontendConfig,
    param_vids: &[ValueId],
    result_repr: ValRepr,
    kernel: &MlKernel,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<bool, CodegenError> {
    let p_repr = mctx.opt.repr(param_vids[0]);
    let mut ctx = mctx.clif.make_context();
    ctx.func.signature = sig;
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, fb_ctx);
        b.set_srcloc(init_loc);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        b.seal_block(entry);
        let raw = b.block_params(entry).to_vec();
        let arg_f64 = |b: &mut FunctionBuilder<'_>| {
            let v = raw[raw.len() - 1];
            if matches!(p_repr, ValRepr::UnboxedF64) {
                v
            } else {
                b.ins().bitcast(types::F64, MachMemFlags::new(), v)
            }
        };
        let res_ssa = match kernel {
            MlKernel::TruncF64ToInt => {
                let xf = arg_f64(&mut b);
                SsaVal::I64(emit_trunc_f64_to_i64(&mut b, xf))
            }
            MlKernel::Pow2IntToF64 => {
                let xi = raw[raw.len() - 1];
                SsaVal::F64(emit_pow2_i64_to_f64(&mut b, xi))
            }
            _ => {
                let xf = arg_f64(&mut b);
                SsaVal::F64(emit_exp_f64(&mut b, xf))
            }
        };
        let conv = convert_repr(&mut b, res_ssa, result_repr);
        let mut ret_raw = Vec::new();
        conv.push_values(&mut ret_raw);
        b.ins().return_(&ret_raw);
        b.finalize(target_cfg);
    }
    mctx.linalg_kernels_lowered += 1;
    finish_top_func_define(mctx, meta, None, 0, &mut ctx, fb_ctx).map(|()| true)
}

fn compile_ml_kernel<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    fid_raw: u32,
    kernel: &MlKernel,
) -> Result<Option<(ClifFuncId, u32, Vec<i64>)>, CodegenError> {
    let sym = format!("__zed_ml_k_{fid_raw}");
    let (k_res, op, meta) = match kernel {
        MlKernel::Q4Q8Gemv {
            w_fields,
            x_fields,
            block_size,
            nibble_mask,
            nibble_shift,
            zero_point,
        } => (
            emit_q4_q8_gemv_kernel(mctx.clif, &sym, *nibble_mask, *nibble_shift, *zero_point),
            op_tag::ML_Q4_Q8_GEMV,
            vec![
                i64::from(w_fields.rows.0),
                i64::from(w_fields.cols.0),
                i64::from(w_fields.scales.0),
                i64::from(w_fields.qs.0),
                i64::from(x_fields.scales.0),
                i64::from(x_fields.qs.0),
                *block_size,
                *nibble_mask,
                *nibble_shift,
                *zero_point,
            ],
        ),
        MlKernel::FlatLinearFwd { dims, .. } => (
            emit_flat_linear_fwd_kernel(mctx.clif, &sym),
            op_tag::ML_LINEAR_FWD,
            vec![
                encode_dim(dims.rows),
                encode_dim(dims.in_d),
                encode_dim(dims.out_d),
            ],
        ),
        MlKernel::FlatLinearDw { dims } => (
            emit_flat_linear_dw_kernel(mctx.clif, &sym),
            op_tag::ML_LINEAR_DW,
            vec![
                encode_dim(dims.rows),
                encode_dim(dims.in_d),
                encode_dim(dims.out_d),
            ],
        ),
        MlKernel::FlatLinearDx { dims } => (
            emit_flat_linear_dx_kernel(mctx.clif, &sym),
            op_tag::ML_LINEAR_DX,
            vec![
                encode_dim(dims.rows),
                encode_dim(dims.in_d),
                encode_dim(dims.out_d),
            ],
        ),
        MlKernel::FlatLinearDb { rows, out_d } => (
            emit_flat_linear_db_kernel(mctx.clif, &sym),
            op_tag::ML_LINEAR_DB,
            vec![encode_dim(*rows), encode_dim(*out_d)],
        ),
        other => return compile_ml_extra(mctx, &sym, other),
    };
    k_res.map(|k| Some((k, op, meta)))
}

fn compile_ml_extra<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    sym: &str,
    kernel: &MlKernel,
) -> Result<Option<(ClifFuncId, u32, Vec<i64>)>, CodegenError> {
    let (k_res, op, meta) = match kernel {
        MlKernel::RmsNorm { eps } => (
            emit_rms_norm_kernel(mctx.clif, sym),
            op_tag::ML_RMS_NORM,
            vec![eps.to_bits() as i64],
        ),
        MlKernel::AdamW {
            w_field,
            m_field,
            v_field,
            lr,
            beta1,
            beta2,
            eps,
            wd,
        } => {
            let decay = 1.0 - lr * wd;
            (
                emit_adamw_kernel(mctx.clif, sym),
                op_tag::ML_ADAMW,
                vec![
                    i64::from(w_field.0),
                    i64::from(m_field.0),
                    i64::from(v_field.0),
                    lr.to_bits() as i64,
                    beta1.to_bits() as i64,
                    beta2.to_bits() as i64,
                    eps.to_bits() as i64,
                    decay.to_bits() as i64,
                ],
            )
        }
        MlKernel::ElemF64Map { expr } => (
            emit_elem_f64_map_kernel(mctx.clif, sym, expr),
            op_tag::ML_ELEM_MAP,
            Vec::new(),
        ),
        MlKernel::MultiHeadAttnStep {
            k_field,
            v_field,
            n_heads,
            head_dim,
            d_model,
        } => (
            emit_mha_attn_kernel(mctx.clif, sym),
            op_tag::ML_MHA_ATTN,
            vec![
                i64::from(k_field.0),
                i64::from(v_field.0),
                *n_heads,
                *head_dim,
                *d_model,
            ],
        ),
        _ => return Ok(None),
    };
    k_res.map(|k| Some((k, op, meta)))
}

#[expect(
    clippy::too_many_arguments,
    reason = "Cranelift lowering context and ABI descriptors"
)]
fn emit_ml_trampoline<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    b: &mut FunctionBuilder<'_>,
    meta: FuncMeta,
    kernel_clif: ClifFuncId,
    op: u32,
    meta_vals: &[i64],
    param_vids: &[ValueId],
    result_repr: ValRepr,
) -> Result<(), CodegenError> {
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let raw_params = b.block_params(entry).to_vec();
    let ctx_val = raw_params[0];
    let mut pos = 1usize;
    let mut boxed = Vec::with_capacity(param_vids.len());
    for &pvid in param_vids {
        let ssa = SsaVal::from_slice(mctx.opt.repr(pvid), &raw_params, &mut pos)?;
        boxed.push(box_to_word(b, ssa));
    }
    let ((a_tag, a_pay), (b_tag, b_pay)) = pack_ml_slots(b, &boxed, meta_vals);

    let atoms_ptr = if let Some(did) = mctx.atoms_data {
        let gv = mctx.clif.declare_data_in_func(did, b.func);
        b.ins().symbol_value(types::I64, gv)
    } else {
        b.ins().iconst(types::I64, mctx.atoms_ptr)
    };
    let kref = mctx.clif.declare_func_in_func(kernel_clif, b.func);
    let kptr = b.ins().func_addr(types::I64, kref);
    let opv = b.ins().iconst(types::I32, i64::from(op));
    let z32 = b.ins().iconst(types::I32, 0);
    let shim = mctx
        .clif
        .declare_func_in_func(mctx.rt.linalg.dyn_f64, b.func);
    let call_inst = b.ins().call(
        shim,
        &[
            ctx_val, atoms_ptr, kptr, opv, z32, z32, a_tag, a_pay, b_tag, b_pay,
        ],
    );
    let res_vals = b.inst_results(call_inst);
    let res_ssa = SsaVal::Word(res_vals[0], res_vals[1]);

    emit_owned_drops(mctx, b, ctx_val, meta, param_vids, &boxed);
    let conv = convert_repr(b, res_ssa, result_repr);
    let mut ret_raw = Vec::new();
    conv.push_values(&mut ret_raw);
    b.ins().return_(&ret_raw);
    Ok(())
}

fn emit_owned_drops<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    b: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    meta: FuncMeta,
    param_vids: &[ValueId],
    boxed: &[(Value, Value)],
) {
    let modes = mctx.rc.func_params(meta.zir_id);
    for (idx, (&pvid, &(wt, wp))) in param_vids.iter().zip(boxed.iter()).enumerate() {
        if modes.get(idx).copied() == Some(OwnershipMode::Owned) {
            let sym = mctx.share.rc_dec_sym(mctx.zir, &mctx.rt, pvid);
            let dec = mctx.clif.declare_func_in_func(sym, b.func);
            b.ins().call(dec, &[ctx_val, wt, wp]);
        }
    }
}

fn pack_ml_slots(
    b: &mut FunctionBuilder<'_>,
    boxed: &[(Value, Value)],
    meta_vals: &[i64],
) -> ((Value, Value), (Value, Value)) {
    let args_slot = b.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        (boxed.len().max(1) * 16) as u32,
        3,
    ));
    for (idx, &(wt, wp)) in boxed.iter().enumerate() {
        let off = (idx * 16) as i32;
        b.ins().stack_store(types::I64, wt, args_slot, off);
        b.ins().stack_store(types::I64, wp, args_slot, off + 8);
    }
    let a_pair = (
        b.ins().iconst(types::I64, boxed.len() as i64),
        b.ins().stack_addr(types::I64, args_slot, 0),
    );
    let b_pair = if meta_vals.is_empty() {
        let z = b.ins().iconst(types::I64, 0);
        (z, z)
    } else {
        let mslot = b.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            (meta_vals.len() * 8) as u32,
            3,
        ));
        for (idx, &mv) in meta_vals.iter().enumerate() {
            let v = b.ins().iconst(types::I64, mv);
            b.ins().stack_store(types::I64, v, mslot, (idx * 8) as i32);
        }
        (
            b.ins().iconst(types::I64, meta_vals.len() as i64),
            b.ins().stack_addr(types::I64, mslot, 0),
        )
    };
    (a_pair, b_pair)
}

#[cfg(test)]
#[path = "ml_ir_tests.rs"]
mod ml_ir_tests;
