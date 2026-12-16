//! Production codegen bridge wiring [`zed_zir::ZirLinalgTag`] functions directly
//! into `crates/zed-codegen/src/linalg/` Cranelift SSA kernels (`R6-02a/linalg-lower`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, SourceLoc, Value, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_zir::{
    LayoutDim, LayoutSwizzle, OwnershipMode, ValueId, ZirLayout, ZirLinalgOp, ZirLinalgTag,
    ZirStructuredKind,
};

use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::rt_linalg::op_tag;
use crate::ssa_entry::FuncMeta;
use crate::ssa_lower::LowerModuleCtx;
use crate::ssa_lower_ext::{finish_top_func_define, top_func_signature};
use crate::{CodegenError, backend_err};

use super::desc::ScalarElemType;
use super::emit::lower_linalg_plan_with_linkage;
use super::plan::{LinalgKernelOp, LinalgKernelPlan, StructuredKind, TileConfig};
use super::tiling::{plan_swizzle_addr_eval, plan_tiled_matmul};

const fn map_structured_kind(kind: ZirStructuredKind) -> StructuredKind {
    match kind {
        ZirStructuredKind::Diagonal => StructuredKind::Diagonal,
        ZirStructuredKind::UpperTriangular => StructuredKind::UpperTriangular,
        ZirStructuredKind::LowerTriangular => StructuredKind::LowerTriangular,
        ZirStructuredKind::Symmetric => StructuredKind::Symmetric,
    }
}

enum CompiledLinalgTarget {
    Tiled {
        kernel_clif: ClifFuncId,
        swizzle_clif: Option<ClifFuncId>,
        m: usize,
        k: usize,
        n: usize,
    },
    Dyn {
        kernel_clif: ClifFuncId,
        op: u32,
    },
}

fn compile_tiled_kernel<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    tag: &ZirLinalgTag,
    (m, k, n): (usize, usize, usize),
    swizzle: Option<LayoutSwizzle>,
) -> Result<CompiledLinalgTarget, CodegenError> {
    let base_sym = format!("__zed_la_k_{}", tag.func.0);
    let eff_swizzle = swizzle.or_else(|| tag.layout.as_ref().and_then(|l| l.swizzle.clone()));
    let mut a_lay = ZirLayout::row_major(
        &[LayoutDim::from_usize(m), LayoutDim::from_usize(k)],
        &[None, None],
    )
    .map_err(backend_err)?;
    if let Some(sw) = eff_swizzle {
        a_lay = a_lay.with_swizzle(sw);
    }
    let b_lay = ZirLayout::row_major(
        &[LayoutDim::from_usize(k), LayoutDim::from_usize(n)],
        &[None, None],
    )
    .map_err(backend_err)?;
    let c_lay = ZirLayout::row_major(
        &[LayoutDim::from_usize(m), LayoutDim::from_usize(n)],
        &[None, None],
    )
    .map_err(backend_err)?;
    let mode = if a_lay.is_affine() {
        super::SwizzleAddrMode::LinearStrideStep
    } else {
        super::SwizzleAddrMode::ExactAffineXor
    };
    let plan = plan_tiled_matmul(
        &base_sym,
        &a_lay,
        &b_lay,
        &c_lay,
        ScalarElemType::F64,
        TileConfig::DEFAULT,
        mode,
    )
    .map_err(backend_err)?;
    let kernel_clif =
        lower_linalg_plan_with_linkage(mctx.clif, &plan, Linkage::Local).map_err(backend_err)?;
    let swizzle_clif = if !a_lay.is_affine() {
        let sw_sym = format!("__zed_la_sw_{}", tag.func.0);
        let sw_plan =
            plan_swizzle_addr_eval(&sw_sym, &a_lay, super::SwizzleAddrMode::ExactAffineXor)
                .map_err(backend_err)?;
        Some(
            lower_linalg_plan_with_linkage(mctx.clif, &sw_plan, Linkage::Local)
                .map_err(backend_err)?,
        )
    } else {
        None
    };
    Ok(CompiledLinalgTarget::Tiled {
        kernel_clif,
        swizzle_clif,
        m,
        k,
        n,
    })
}

fn compile_dyn_kernel<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    tag: &ZirLinalgTag,
) -> Result<CompiledLinalgTarget, CodegenError> {
    let base_sym = format!("__zed_la_k_{}", tag.func.0);
    let (kernel_op, tag_code) = match &tag.op {
        ZirLinalgOp::MatmulDense { .. } => (LinalgKernelOp::DynGemm, op_tag::DYN_GEMM),
        ZirLinalgOp::MatmulBatched { .. } => {
            (LinalgKernelOp::DynBatchedGemm, op_tag::DYN_BATCHED_GEMM)
        }
        ZirLinalgOp::MatmulStructured { kind, .. } => {
            let code = if *kind == ZirStructuredKind::Diagonal {
                op_tag::DYN_STRUCT_MATMUL_DIAG
            } else {
                op_tag::DYN_STRUCT_MATMUL_MAT
            };
            (
                LinalgKernelOp::DynStructuredMatmul {
                    kind: map_structured_kind(*kind),
                },
                code,
            )
        }
        ZirLinalgOp::MatvecDense { .. } => (LinalgKernelOp::DynGemv, op_tag::DYN_GEMV),
        ZirLinalgOp::MatvecStructured { kind, .. } => {
            let code = if *kind == ZirStructuredKind::Diagonal {
                op_tag::DYN_STRUCT_MATVEC_DIAG
            } else {
                op_tag::DYN_STRUCT_MATVEC_MAT
            };
            (
                LinalgKernelOp::DynStructuredMatvec {
                    kind: map_structured_kind(*kind),
                },
                code,
            )
        }
        ZirLinalgOp::Dot { .. } => (LinalgKernelOp::DynDot, op_tag::DYN_DOT),
        ZirLinalgOp::Outer { .. } => (LinalgKernelOp::DynOuter, op_tag::DYN_OUTER),
        ZirLinalgOp::Cross3 => (LinalgKernelOp::Cross3, op_tag::CROSS3),
        ZirLinalgOp::Cross7 => (LinalgKernelOp::Cross7, op_tag::CROSS7),
        ZirLinalgOp::Solve => (LinalgKernelOp::DynSolve, op_tag::DYN_SOLVE),
        ZirLinalgOp::Inv => (LinalgKernelOp::DynSolve, op_tag::DYN_INV),
    };
    let plan = LinalgKernelPlan::new(base_sym, kernel_op).map_err(backend_err)?;
    let kernel_clif =
        lower_linalg_plan_with_linkage(mctx.clif, &plan, Linkage::Local).map_err(backend_err)?;
    Ok(CompiledLinalgTarget::Dyn {
        kernel_clif,
        op: tag_code,
    })
}

fn emit_atoms_ptr<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    b: &mut FunctionBuilder<'_>,
) -> Value {
    if let Some(did) = mctx.atoms_data {
        let gv = mctx.clif.declare_data_in_func(did, b.func);
        b.ins().symbol_value(types::I64, gv)
    } else {
        b.ins().iconst(types::I64, mctx.atoms_ptr)
    }
}

fn emit_owned_param_drops<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    b: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    meta: FuncMeta,
    param_vids: &[ValueId],
    boxed_args: &[(Value, Value)],
) {
    let modes = mctx.rc.func_params(meta.zir_id);
    for (idx, (&pvid, &(wt, wp))) in param_vids.iter().zip(boxed_args.iter()).enumerate() {
        if modes.get(idx).copied() == Some(OwnershipMode::Owned) {
            let sym = mctx.share.rc_dec_sym(mctx.zir, &mctx.rt, pvid);
            let dec = mctx.clif.declare_func_in_func(sym, b.func);
            b.ins().call(dec, &[ctx_val, wt, wp]);
        }
    }
}

fn emit_linalg_dispatch_call<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    b: &mut FunctionBuilder<'_>,
    tag: &ZirLinalgTag,
    compiled: CompiledLinalgTarget,
    ctx_val: Value,
    (a_t, a_p): (Value, Value),
    (b_t, b_p): (Value, Value),
) -> (Value, Value) {
    let atoms_ptr = emit_atoms_ptr(mctx, b);
    let dim_atom = b
        .ins()
        .iconst(types::I32, i64::from(tag.dim_mismatch_atom.0));
    let sing_atom = b.ins().iconst(types::I32, i64::from(tag.singular_atom.0));
    let call_inst = match compiled {
        CompiledLinalgTarget::Tiled {
            kernel_clif,
            swizzle_clif,
            m,
            k,
            n,
        } => {
            let kref = mctx.clif.declare_func_in_func(kernel_clif, b.func);
            let kptr = b.ins().func_addr(types::I64, kref);
            let swptr = match swizzle_clif {
                Some(sfid) => {
                    let sref = mctx.clif.declare_func_in_func(sfid, b.func);
                    b.ins().func_addr(types::I64, sref)
                }
                None => b.ins().iconst(types::I64, 0),
            };
            let mv = b.ins().iconst(types::I64, m as i64);
            let kv = b.ins().iconst(types::I64, k as i64);
            let nv = b.ins().iconst(types::I64, n as i64);
            let shim = mctx
                .clif
                .declare_func_in_func(mctx.rt.linalg.tiled_gemm_f64, b.func);
            b.ins().call(
                shim,
                &[
                    ctx_val, atoms_ptr, kptr, swptr, mv, kv, nv, dim_atom, a_t, a_p, b_t, b_p,
                ],
            )
        }
        CompiledLinalgTarget::Dyn { kernel_clif, op } => {
            let kref = mctx.clif.declare_func_in_func(kernel_clif, b.func);
            let kptr = b.ins().func_addr(types::I64, kref);
            let opv = b.ins().iconst(types::I32, i64::from(op));
            let shim = mctx
                .clif
                .declare_func_in_func(mctx.rt.linalg.dyn_f64, b.func);
            b.ins().call(
                shim,
                &[
                    ctx_val, atoms_ptr, kptr, opv, dim_atom, sing_atom, a_t, a_p, b_t, b_p,
                ],
            )
        }
    };
    let res_vals = b.inst_results(call_inst);
    (res_vals[0], res_vals[1])
}

fn emit_linalg_trampoline<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    b: &mut FunctionBuilder<'_>,
    meta: FuncMeta,
    tag: &ZirLinalgTag,
    compiled: CompiledLinalgTarget,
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
    let tail_borrow_mask = mctx
        .ext
        .tail_borrow
        .has_mask(meta.zir_id)
        .then(|| raw_params[pos]);
    let arg_a = boxed[0];
    let arg_b = boxed.get(1).copied().unwrap_or_else(|| {
        let z = b.ins().iconst(types::I64, 0);
        (z, z)
    });
    let (rt_tag, rt_pay) = emit_linalg_dispatch_call(mctx, b, tag, compiled, ctx_val, arg_a, arg_b);
    let res_ssa = SsaVal::Word(rt_tag, rt_pay);
    emit_owned_param_drops(mctx, b, ctx_val, meta, param_vids, &boxed);
    if let Some(mask_val) = tail_borrow_mask {
        crate::tail_lower::tail_return_call::emit_tail_borrow_mask_prologue_drops(
            mctx,
            b,
            ctx_val,
            meta.zir_id,
            mask_val,
            |idx, _| boxed.get(idx).map(|&(t, p)| SsaVal::Word(t, p)),
        );
    }
    let conv = convert_repr(b, res_ssa, result_repr);
    let mut ret_raw = Vec::new();
    conv.push_values(&mut ret_raw);
    b.ins().return_(&ret_raw);
    Ok(())
}

/// If `meta.zir_id` carries a [`ZirLinalgTag`], defines its Cranelift body by
/// emitting the native `zed-codegen/src/linalg/` kernel into `mctx.clif` and
/// wiring a thin RC-balanced marshal trampoline, returning `Ok(true)`.
pub(crate) fn try_define_linalg_func<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<bool, CodegenError> {
    let Some(tag) = mctx.zir.linalg_tag_of(meta.zir_id).cloned() else {
        return super::ml_bridge::try_define_ml_func(mctx, meta, fb_ctx);
    };
    let (sig, fuel_worker) = top_func_signature(mctx, meta);
    if fuel_worker.is_some() {
        return Ok(false);
    }
    let param_vids: Vec<ValueId> = mctx
        .zir
        .regions
        .get(meta.body)
        .map_or(&[][..], |r| &r.params)
        .to_vec();
    let result_reprs: Vec<ValRepr> = mctx
        .zir
        .regions
        .get(meta.body)
        .map_or(&[][..], |r| &r.results)
        .iter()
        .map(|&r| mctx.opt.repr(r))
        .collect();
    let want_arity = if matches!(tag.op, ZirLinalgOp::Inv) {
        1
    } else {
        2
    };
    if param_vids.len() != want_arity || result_reprs.len() != 1 {
        return Ok(false);
    }
    let compiled = match &tag.op {
        ZirLinalgOp::MatmulDense {
            m: Some(m),
            k: Some(k),
            n: Some(n),
            swizzle,
        } if *m > 0 && *k > 0 && *n > 0 => {
            compile_tiled_kernel(mctx, &tag, (*m, *k, *n), swizzle.clone())?
        }
        _ => compile_dyn_kernel(mctx, &tag)?,
    };
    let target_cfg = mctx.clif.target_config();
    let init_loc = if mctx.record_debug {
        mctx.alloc_srcloc(meta.span)
    } else {
        SourceLoc::default()
    };
    let mut ctx = mctx.clif.make_context();
    ctx.func.signature = sig;
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, fb_ctx);
        b.set_srcloc(init_loc);
        emit_linalg_trampoline(
            mctx,
            &mut b,
            meta,
            &tag,
            compiled,
            &param_vids,
            result_reprs[0],
        )?;
        b.finalize(target_cfg);
    }
    mctx.linalg_kernels_lowered += 1;
    finish_top_func_define(mctx, meta, None, 0, &mut ctx, fb_ctx)?;
    Ok(true)
}
