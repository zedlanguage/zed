//! Closure environment packing and `CallConv::Tail` trampoline generation
//! (`R1-08a`, `R2-04`). Direct-argument indirect call emission lives in
//! `crate::tail_lower::tail_return_indirect`.

use std::fmt::Write as _;

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, SourceLoc, StackSlotData, StackSlotKind, Value, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{DataDescription, DataId, FuncId as ClifFuncId, Linkage, Module};
use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_rt::tag;
use zed_span::Span;
use zed_zir::{NodeId, NodeKind, RegionId, ValueId, ZirModule};

use crate::CodegenError;
use crate::abi_map::{
    SsaVal, box_to_word, closure_tail_sig, closure_trampoline_sig, unbox_from_word,
};
use crate::ssa_ctrl_branch::emit_lambda_param_tag_guard;
use crate::ssa_entry::{expected_word_tag, param_i64_bounds};
use crate::ssa_lower::{FuncLowerCtx, FuncValMap, LowerModuleCtx, lower_region_outcome};
use crate::tail_call::{analyze_lambda_tail_calls, region_has_non_tail_calls};
use crate::tail_lower::tail_return_indirect::{
    emit_c_closure_wrapper, emit_conditional_clo_drop, emit_direct_word_drops,
};
use crate::tail_lower::{
    LambdaCloOwned, RegionOutcome, TailLoopState, emit_tail_borrowed_exit_drops,
};

pub use crate::tail_lower::tail_return_indirect::emit_indirect_apply;

/// Metadata for one discovered `NodeKind::Lambda` trampoline and C-ABI adapter.
#[derive(Clone, Copy, Debug)]
pub struct LambdaMeta {
    /// Source `NodeKind::Lambda` node handle.
    pub node: NodeId,
    /// Lambda body region handle.
    pub body: RegionId,
    /// Formal call argument count (`body.params[0..param_count]`).
    pub param_count: u32,
    /// Captured environment slot count (`body.params[param_count..]`).
    pub capture_count: u32,
    /// Declared `CallConv::Tail` direct-argument trampoline handle (`zed_lam_{nid}`).
    pub clif_id: ClifFuncId,
    /// Declared SystemV/C-ABI adapter handle (`zed_lam_{nid}_c`).
    pub c_clif_id: ClifFuncId,
    /// Read-only 16-byte align-8 descriptor `[zed_lam_{nid}, zed_lam_{nid}_c]`.
    pub desc_id: DataId,
}

/// Discovers and declares Cranelift `CallConv::Tail` trampolines, C-ABI
/// adapters, and read-only dispatch descriptors for every `NodeKind::Lambda`
/// in `zir` in deterministic node-ID order.
pub fn declare_lambdas<M: Module>(
    zir: &ZirModule,
    clif: &mut M,
) -> Result<(Vec<LambdaMeta>, FastHashMap<NodeId, LambdaMeta>), CodegenError> {
    let c_sig = closure_trampoline_sig(clif);
    let mut list = Vec::new();
    let mut by_node = FastHashMap::default();
    for (nid, node) in zir.nodes.iter_enumerated() {
        if let NodeKind::Lambda {
            body, param_count, ..
        } = node.kind
        {
            let cap_count =
                u32::try_from(zir.node_inputs(nid).map_or(0, <[ValueId]>::len)).unwrap_or(u32::MAX);
            let tail_sig = closure_tail_sig(clif, param_count as usize);
            let clif_id =
                clif.declare_function(&format!("zed_lam_{}", nid.0), Linkage::Local, &tail_sig)?;
            let c_clif_id =
                clif.declare_function(&format!("zed_lam_{}_c", nid.0), Linkage::Local, &c_sig)?;
            let desc_id = clif.declare_data(
                &format!("zed_lam_desc_{}", nid.0),
                Linkage::Local,
                false,
                false,
            )?;
            let mut desc = DataDescription::new();
            desc.set_align(8);
            desc.define(vec![0u8; 16].into_boxed_slice());
            let tail_ref = clif.declare_func_in_data(clif_id, &mut desc);
            let c_ref = clif.declare_func_in_data(c_clif_id, &mut desc);
            desc.write_function_addr(0, tail_ref);
            desc.write_function_addr(8, c_ref);
            clif.define_data(desc_id, &desc)?;
            let meta = LambdaMeta {
                node: nid,
                body,
                param_count,
                capture_count: cap_count,
                clif_id,
                c_clif_id,
                desc_id,
            };
            list.push(meta);
            by_node.insert(nid, meta);
        }
    }
    Ok((list, by_node))
}

/// Emits stack-packed `[Word; N]` storage for `vals` and returns `(ptr: I64, len: I64)`.
pub fn pack_words_to_slot(builder: &mut FunctionBuilder<'_>, vals: &[SsaVal]) -> (Value, Value) {
    let len = builder.ins().iconst(types::I64, vals.len() as i64);
    if vals.is_empty() {
        let null = builder.ins().iconst(types::I64, 0);
        return (null, len);
    }
    let byte_size = (vals.len() * 16) as u32;
    let slot = builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        byte_size,
        3,
    ));
    for (idx, &v) in vals.iter().enumerate() {
        let (t, p) = box_to_word(builder, v);
        let off = (idx * 16) as i32;
        builder.ins().stack_store(types::I64, t, slot, off);
        builder.ins().stack_store(types::I64, p, slot, off + 8);
    }
    let ptr = builder.ins().stack_addr(types::I64, slot, 0);
    (ptr, len)
}

/// Emits the tagged pointer `(desc_addr | 1)` stored in closure `fn_ptr` slots.
pub(crate) fn emit_tagged_lambda_desc_addr<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    desc_id: DataId,
) -> Value {
    let gv = fl.mctx.clif.declare_data_in_func(desc_id, fl.builder.func);
    let desc_addr = fl.builder.ins().symbol_value(types::I64, gv);
    fl.builder.ins().bor_imm_u(desc_addr, 1)
}

/// Lowers `NodeKind::Lambda` by allocating a refcounted closure holding `captures`.
pub fn emit_lambda_alloc<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    captures: &[ValueId],
    reuse_from: Option<ValueId>,
) -> Result<SsaVal, CodegenError> {
    let meta = *crate::need(fl.mctx.lambdas.get(&nid), "missing lambda meta")?;
    let cap_vals = fl.vals(captures);
    let (cap_ptr, cap_len) = pack_words_to_slot(&mut fl.builder, &cap_vals);
    let fn_addr = emit_tagged_lambda_desc_addr(fl, meta.desc_id);
    let arity = fl
        .builder
        .ins()
        .iconst(types::I16, i64::from(meta.param_count));

    let atoms_ptr = fl.atoms_ptr_val();
    let call = if let Some(old_vid) = reuse_from {
        let old_val = fl.val(old_vid);
        let (ot, op) = box_to_word(&mut fl.builder, old_val);
        let callee = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.closure_reuse, fl.builder.func);
        fl.builder.ins().call(
            callee,
            &[
                fl.ctx_val, atoms_ptr, ot, op, fn_addr, arity, cap_ptr, cap_len,
            ],
        )
    } else {
        let callee = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.closure_new, fl.builder.func);
        fl.builder.ins().call(
            callee,
            &[fl.ctx_val, atoms_ptr, fn_addr, arity, cap_ptr, cap_len],
        )
    };
    let res = fl.builder.inst_results(call);
    Ok(SsaVal::Word(res[0], res[1]))
}

/// Defines the `CallConv::Tail` closure trampoline `zed_lam_{nid}` and its
/// SystemV/C-ABI adapter `zed_lam_{nid}_c`.
pub fn define_lambda_function<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: LambdaMeta,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    let region_params = crate::need(mctx.zir.regions.get(meta.body), "missing lambda region")?
        .params
        .clone();
    let tail_plan = analyze_lambda_tail_calls(
        mctx.zir,
        mctx.rc,
        mctx.opt,
        &mctx.ext.tail_borrow,
        meta.body,
    );
    let needs_stack_guard = region_has_non_tail_calls(mctx.zir, mctx.opt, meta.body, &tail_plan);
    let par_body = mctx.share.is_region_parallel(meta.body);
    let clo_atomic = par_body
        || mctx
            .zir
            .node_outputs(meta.node)
            .and_then(|o| o.first())
            .is_some_and(|&v| mctx.share.is_atomic(mctx.zir, v));
    let lam_span = mctx
        .zir
        .node_spans
        .get(meta.node.index())
        .copied()
        .unwrap_or_else(Span::synthetic);
    let init_loc = if mctx.record_debug {
        mctx.alloc_srcloc(lam_span)
    } else {
        SourceLoc::default()
    };
    let target_cfg = mctx.clif.target_config();
    let mut ctx = mctx.clif.make_context();
    ctx.func.signature = closure_tail_sig(mctx.clif, meta.param_count as usize);

    build_lambda_body_ir(
        mctx,
        meta,
        &region_params,
        tail_plan,
        needs_stack_guard,
        par_body,
        clo_atomic,
        init_loc,
        target_cfg,
        &mut ctx,
        fb_ctx,
    )?;

    if let Some(buf) = &mut mctx.clif_dump {
        let _ = writeln!(
            buf,
            "; zed_lam_{} clif=u0:{}",
            meta.node.0,
            meta.clif_id.as_u32()
        );
        buf.push_str(&ctx.func.display().to_string());
        buf.push('\n');
    }
    mctx.clif.define_function(meta.clif_id, &mut ctx)?;
    mctx.record_compiled_debug(
        meta.clif_id,
        format!("zed_lam_{}", meta.node.0),
        lam_span,
        &ctx,
    );
    mctx.clif.clear_context(&mut ctx);
    emit_c_closure_wrapper(mctx, meta, fb_ctx)
}

#[expect(
    clippy::too_many_arguments,
    reason = "lambda IR builder threads metadata, region params, tail plan, stack guard, atomic flags, and Cranelift builder"
)]
fn build_lambda_body_ir<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: LambdaMeta,
    region_params: &[ValueId],
    tail_plan: crate::tail_call::FuncTailPlan,
    needs_stack_guard: bool,
    par_body: bool,
    clo_atomic: bool,
    init_loc: SourceLoc,
    target_cfg: cranelift_codegen::isa::TargetFrontendConfig,
    ctx: &mut cranelift_codegen::Context,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    let mut builder = FunctionBuilder::new(&mut ctx.func, fb_ctx);
    builder.set_srcloc(init_loc);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    builder.seal_block(entry);

    let params = builder.block_params(entry).to_vec();
    let (ctx_val, clo_t, clo_p, clo_owned) = (params[0], params[1], params[2], params[3]);
    let mut arg_words = Vec::with_capacity(meta.param_count as usize);
    for idx in 0..(meta.param_count as usize) {
        arg_words.push((params[4 + idx * 2], params[5 + idx * 2]));
    }
    if needs_stack_guard {
        emit_lambda_stack_guard(
            mctx,
            &mut builder,
            ctx_val,
            (clo_t, clo_p, clo_owned),
            clo_atomic,
            &arg_words,
            par_body,
        );
    }
    let val_map = load_lambda_params(
        mctx,
        &mut builder,
        meta,
        region_params,
        needs_stack_guard,
        ctx_val,
        (clo_t, clo_p, clo_owned),
        clo_atomic,
        &arg_words,
    );
    let tail_loop = TailLoopState::for_lambda(
        meta.body,
        tail_plan,
        needs_stack_guard,
        LambdaCloOwned {
            clo_t,
            clo_p,
            clo_owned,
            use_atomic: clo_atomic,
        },
    );
    let fl = FuncLowerCtx {
        mctx,
        builder,
        ctx_val,
        val_map,
        tail_loop: Some(tail_loop),
        restitute_mask: None,
        rc_ledger: crate::ssa_lower_fuel::ledger::FuelRcLedger::new(false),
    };
    finish_lambda_body(fl, meta.body, needs_stack_guard, target_cfg)
}

fn finish_lambda_body<M: Module>(
    mut fl: FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    needs_stack_guard: bool,
    target_cfg: cranelift_codegen::isa::TargetFrontendConfig,
) -> Result<(), CodegenError> {
    let outcome = match lower_region_outcome(&mut fl, body, true) {
        Ok(o) => o,
        Err(err) => {
            let val_map = fl.val_map;
            fl.mctx.return_val_map(val_map);
            return Err(err);
        }
    };
    if let RegionOutcome::Value(results) = outcome {
        emit_tail_borrowed_exit_drops(&mut fl);
        if needs_stack_guard {
            let leave_fn = fl
                .mctx
                .clif
                .declare_func_in_func(fl.mctx.rt.stack_leave, fl.builder.func);
            fl.builder.ins().call(leave_fn, &[fl.ctx_val]);
        }
        let ret_val = results.first().copied().unwrap_or(SsaVal::Unit);
        let (rt, rp) = box_to_word(&mut fl.builder, ret_val);
        fl.builder.ins().return_(&[rt, rp]);
    }
    fl.builder.finalize(target_cfg);
    let val_map = fl.val_map;
    fl.mctx.return_val_map(val_map);
    Ok(())
}

fn emit_lambda_stack_guard<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    clo: (Value, Value, Value),
    clo_atomic: bool,
    arg_words: &[(Value, Value)],
    args_atomic: bool,
) {
    let (clo_t, clo_p, clo_owned) = clo;
    let enter_fn = mctx
        .clif
        .declare_func_in_func(mctx.rt.stack_enter, builder.func);
    let call = builder.ins().call(enter_fn, &[ctx_val]);
    let (st, sp) = {
        let r = builder.inst_results(call);
        (r[0], r[1])
    };
    let ok = builder.ins().icmp_imm_s(IntCC::Equal, st, tag::UNIT as i64);
    let is_cancel = builder.ins().icmp_imm_s(
        IntCC::Equal,
        sp,
        i64::from(zed_rt::abi::PAR_BOOL_CANCELLED_ATOM),
    );
    let ovf_id = builder
        .ins()
        .iconst(types::I64, i64::from(mctx.atoms.stack_overflow));
    let ret_p = builder.ins().select(is_cancel, sp, ovf_id);

    let (body_blk, fail_blk) = (builder.create_block(), builder.create_block());
    builder.ins().brif(ok, body_blk, &[], fail_blk, &[]);
    builder.switch_to_block(fail_blk);
    builder.seal_block(fail_blk);
    emit_direct_word_drops(mctx, builder, ctx_val, arg_words, args_atomic);
    emit_conditional_clo_drop(mctx, builder, ctx_val, clo_t, clo_p, clo_owned, clo_atomic);
    builder.ins().return_(&[st, ret_p]);
    builder.switch_to_block(body_blk);
    builder.seal_block(body_blk);
}

#[expect(
    clippy::too_many_arguments,
    reason = "unpacks direct-arg closure parameters with tag validation and captured environment slots into SSA registers"
)]
fn load_lambda_params<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    meta: LambdaMeta,
    region_params: &[ValueId],
    needs_stack_guard: bool,
    ctx_val: Value,
    clo: (Value, Value, Value),
    clo_atomic: bool,
    arg_words: &[(Value, Value)],
) -> FuncValMap {
    let (clo_t, clo_p, _) = clo;
    let param_count = meta.param_count as usize;
    let mut val_map = mctx.take_val_map();
    let par_body = mctx.share.is_region_parallel(meta.body);
    for (idx, &pvid) in region_params.iter().enumerate() {
        let repr = mctx.opt.repr(pvid);
        let (wt, wp) = if idx < param_count {
            let (wt, wp) = arg_words[idx];
            if let Some(want_tag) = expected_word_tag(repr) {
                let bounds = param_i64_bounds(mctx.zir, pvid, repr);
                let use_atomic = par_body || mctx.share.value_is_shared(pvid);
                emit_lambda_param_tag_guard(
                    mctx,
                    builder,
                    want_tag,
                    bounds,
                    needs_stack_guard,
                    use_atomic,
                    ctx_val,
                    clo,
                    clo_atomic,
                    arg_words,
                    wt,
                    wp,
                );
            }
            (wt, wp)
        } else {
            let cap_idx = builder.ins().iconst(types::I64, (idx - param_count) as i64);
            let cap_fn = mctx
                .clif
                .declare_func_in_func(mctx.rt.closure_capture, builder.func);
            let call = builder
                .ins()
                .call(cap_fn, &[ctx_val, clo_t, clo_p, cap_idx]);
            let res = builder.inst_results(call);
            (res[0], res[1])
        };
        val_map.insert(pvid, unbox_from_word(builder, repr, wt, wp));
    }
    val_map
}
