//! Stack-guard prologue and uniform C-ABI entrypoint wrapper generation for
//! top-level ZIR functions (`R1-08a` `ssa-lower`).

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    AbiParam, InstBuilder, MachMemFlags, Signature, SourceLoc, Value, types,
};
use cranelift_codegen::isa::CallConv;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_ds::DenseMap;
use zed_intern::SymId;
use zed_rt::abi::PAR_BOOL_CANCELLED_ATOM;
use zed_rt::tag;
use zed_span::Span;
use zed_zir::{OwnershipMode, RcOp, RegionId, ValueId, ZirModule};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr, entry_wrapper_sig};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_lower::{FuncLowerCtx, FuncValMap, LowerModuleCtx, lower_region_outcome};
#[cfg(test)]
pub(crate) use crate::ssa_lower_ext::resolve_mach_srcloc;
pub(crate) use crate::ssa_lower_ext::{extract_compiled_debug, finish_top_frame_and_fuel};
use crate::ssa_restitute::{emit_guarded_drop, emit_unconditional_dec_rc};
use crate::tail_lower::tail_return_call::{emit_tail_borrow_mask_prologue_drops, func_tail_sig};
use crate::tail_lower::{RegionOutcome, emit_tail_borrowed_exit_drops, seal_tail_loop_header};

/// Mutually exclusive entry-mask cleanup mode for [`emit_stack_guard_prologue`].
#[derive(Clone, Copy)]
pub(crate) enum PrologueGuardMask {
    None,
    Restitute(Value, u64),
    TailBorrow(zed_zir::FuncId, Value),
}

/// Declared Cranelift handles for one top-level ZIR function.
#[derive(Clone, Copy, Debug)]
pub struct FuncMeta {
    /// Source ZIR function handle.
    pub zir_id: zed_zir::FuncId,
    /// Interned top-level function name.
    pub name: SymId,
    /// Body region handle.
    pub body: RegionId,
    /// Source span of the function definition.
    pub span: Span,
    /// Declared specialized SSA function handle.
    pub clif_id: ClifFuncId,
    /// Declared uniform C-ABI wrapper handle `(ctx, args_ptr, args_len) -> Word`.
    pub wrapper_id: ClifFuncId,
}

pub(crate) fn declare_top_funcs<M: Module>(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    rest_funcs: &zed_hash::FastHashMap<zed_zir::FuncId, ClifFuncId>,
    ext: &crate::ssa_lower_ext::LowerExtState,
    clif: &mut M,
) -> Result<DenseMap<zed_zir::FuncId, FuncMeta>, CodegenError> {
    let mut funcs = DenseMap::with_capacity(zir.funcs.len());
    let wrap_sig = entry_wrapper_sig(clif);
    let live_funcs =
        crate::intrinsics_emit::compute_live_top_funcs(zir, opt, rest_funcs, clif.isa());
    for (fid, fdef) in zir.funcs.iter_enumerated() {
        if !live_funcs[fid.0 as usize] {
            continue;
        }
        let mut sig = func_tail_sig(zir, opt, clif, fid, fdef.body, &ext.tail_borrow);
        crate::scalar_ret_lower::apply_scalar_ret_sig(&ext.scalar.plan, fid, &mut sig);
        let clif_id = clif.declare_function(&format!("zed_fn_{}", fid.0), Linkage::Local, &sig)?;
        let wrapper_id =
            clif.declare_function(&format!("zed_entry_{}", fid.0), Linkage::Export, &wrap_sig)?;
        funcs.insert(
            fid,
            FuncMeta {
                zir_id: fid,
                name: fdef.name,
                body: fdef.body,
                span: fdef.span,
                clif_id,
                wrapper_id,
            },
        );
    }
    Ok(funcs)
}

pub(crate) fn finish_top_func_body<M: Module>(
    mut fl: FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    result_reprs: &[ValRepr],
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
    seal_tail_loop_header(&mut fl);
    if let RegionOutcome::Value(results) = outcome {
        emit_tail_borrowed_exit_drops(&mut fl);
        finish_top_frame_and_fuel(&mut fl, body, &results, result_reprs, needs_stack_guard);
        if needs_stack_guard {
            crate::ssa_stack_fast::emit_stack_leave_inline(&mut fl.builder, fl.ctx_val);
        }
        crate::ssa_memo::emit_memo_epilogue(&mut fl, &results, result_reprs);
        let mut ret_raw = Vec::new();
        if !crate::scalar_ret_lower::try_push_scalar_return(&mut fl, body, &mut ret_raw) {
            for (idx, &repr) in result_reprs.iter().enumerate() {
                let v = results.get(idx).copied().unwrap_or(SsaVal::Unit);
                convert_repr(&mut fl.builder, v, repr).push_values(&mut ret_raw);
            }
        }
        fl.builder.ins().return_(&ret_raw);
    }
    fl.builder.finalize(target_cfg);
    let val_map = fl.val_map;
    fl.mctx.return_val_map(val_map);
    Ok(())
}

/// Machine-code size and sorted PC-offset source locations for one compiled function.
#[derive(Clone, Debug)]
pub struct FuncDebugInfo {
    /// Cranelift function handle matching `ObjectProduct::function_symbol`.
    pub clif_id: ClifFuncId,
    /// Human-readable symbol/source name for DWARF5 `DW_AT_name`.
    pub name: String,
    /// Function declaration source span.
    pub span: Span,
    /// Total emitted machine code byte length.
    pub code_size: u32,
    /// Sorted `(code_offset, Span)` pairs extracted from Cranelift `MachSrcLoc`.
    pub line_locs: Vec<(u32, Span)>,
}

impl<M: Module> LowerModuleCtx<'_, M> {
    /// Interns `span` into `span_table` and returns its Cranelift [`SourceLoc`].
    pub fn alloc_srcloc(&mut self, span: Span) -> SourceLoc {
        if span.is_synthetic() {
            return SourceLoc::default();
        }
        let idx = self.span_table.len() as u32;
        self.span_table.push(span);
        SourceLoc::new(idx)
    }

    /// Resolves a human-readable DWARF function name for `meta`.
    #[must_use]
    pub fn func_debug_name(&self, meta: FuncMeta) -> String {
        self.names
            .and_then(|i| i.resolve(meta.name))
            .map_or_else(|| format!("zed_fn_{}", meta.zir_id.0), str::to_owned)
    }

    /// Extracts machine-code size and sorted `(offset, Span)` locations from `ctx`.
    pub fn record_compiled_debug(
        &mut self,
        clif_id: ClifFuncId,
        name: String,
        span: Span,
        ctx: &cranelift_codegen::Context,
    ) {
        if self.record_debug
            && let Some(info) = extract_compiled_debug(clif_id, name, span, &self.span_table, ctx)
        {
            self.debug_funcs.push(info);
        }
    }
}

pub(crate) fn func_specialized_sig<M: Module>(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    _clif: &M,
    body: RegionId,
) -> Signature {
    let mut sig = Signature::new(CallConv::Tail);
    sig.params.push(AbiParam::new(types::I64));
    if let Some(reg) = zir.regions.get(body) {
        for &pvid in &reg.params {
            opt.repr(pvid).push_abi_params(&mut sig.params);
        }
        for &rvid in &reg.results {
            opt.repr(rvid).push_abi_params(&mut sig.returns);
        }
    }
    sig
}

pub(crate) fn emit_rc_ops<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    ops: &[RcOp],
    active_reuse: Option<ValueId>,
) {
    for &op in ops {
        match op {
            _ if crate::scalar_ret_lower::is_scalar_pair_rc_op(fl, op)
                || matches!(op, RcOp::Drop(v) if fl.mctx.ext.o15b.borrowed_tuple_gets.contains(&v)) =>
                {}
            RcOp::Dup(vid) => crate::ssa_niche_pair::emit_heap_or_niched_inc_rc(fl, vid),
            RcOp::Drop(vid) => emit_guarded_drop(fl, rid, vid),
            RcOp::DropResidual { agg, .. } => emit_unconditional_dec_rc(fl, agg),
            RcOp::TryReuse { from, .. } if active_reuse != Some(from) => {
                emit_unconditional_dec_rc(fl, from);
            }
            RcOp::TryReuse { .. } | RcOp::Restitute { .. } | RcOp::DismantleTake { .. } => {}
        }
    }
}

pub(crate) fn emit_stack_guard_prologue<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    body: RegionId,
    param_vids: &[ValueId],
    val_map: &FuncValMap,
    guard_mask: PrologueGuardMask,
) {
    let (body_blk, ovf_blk) = crate::ssa_stack_fast::emit_stack_enter_fast(mctx, builder, ctx_val);

    builder.switch_to_block(ovf_blk);
    builder.seal_block(ovf_blk);
    let (st, sp) = {
        let ps = builder.block_params(ovf_blk);
        (ps[0], ps[1])
    };
    let rest_guard = match guard_mask {
        PrologueGuardMask::Restitute(mv, om) => Some((mv, om)),
        PrologueGuardMask::None | PrologueGuardMask::TailBorrow(_, _) => None,
    };
    if let Some(rp) = mctx.rc.region(body) {
        for (idx, (&pvid, &mode)) in param_vids.iter().zip(rp.param_modes.iter()).enumerate() {
            if mode == OwnershipMode::Owned
                && let Some(&v) = val_map.get(pvid)
            {
                let skip_on_rest = rest_guard
                    .filter(|&(_, ovf_mask)| idx < 64 && (ovf_mask & (1u64 << idx)) != 0)
                    .map(|(mask_val, _)| mask_val);
                if let SsaVal::NichedPtr(raw, _) = v {
                    crate::ssa_niche_pair::emit_niched_pair_dec_rc_raw(mctx, builder, ctx_val, raw);
                    continue;
                }
                let dec_sym = mctx.share.rc_dec_sym(mctx.zir, &mctx.rt, pvid);
                let (wt, wp) = box_to_word(builder, v);
                let dec = mctx.clif.declare_func_in_func(dec_sym, builder.func);
                if let Some(mask_val) = skip_on_rest {
                    let bit = builder.ins().iconst(types::I64, 1i64 << idx);
                    let masked = builder.ins().band(mask_val, bit);
                    let should_drop = builder.ins().icmp_imm_s(IntCC::Equal, masked, 0);
                    let (d_blk, n_blk) = (builder.create_block(), builder.create_block());
                    builder.ins().brif(should_drop, d_blk, &[], n_blk, &[]);
                    builder.switch_to_block(d_blk);
                    builder.seal_block(d_blk);
                    builder.ins().call(dec, &[ctx_val, wt, wp]);
                    builder.ins().jump(n_blk, &[]);
                    builder.switch_to_block(n_blk);
                    builder.seal_block(n_blk);
                } else {
                    builder.ins().call(dec, &[ctx_val, wt, wp]);
                }
            }
        }
    }
    if let PrologueGuardMask::TailBorrow(fid, mask_val) = guard_mask {
        emit_tail_borrow_mask_prologue_drops(mctx, builder, ctx_val, fid, mask_val, |_, pv| {
            val_map.get(pv).copied()
        });
    }
    let is_cancel = builder
        .ins()
        .icmp_imm_s(IntCC::Equal, sp, i64::from(PAR_BOOL_CANCELLED_ATOM));
    let ovf_id = builder
        .ins()
        .iconst(types::I64, i64::from(mctx.atoms.stack_overflow));
    let ret_p = builder.ins().select(is_cancel, sp, ovf_id);
    crate::ssa_niche_pair::emit_stack_guard_return(mctx, builder, body, st, ret_p);

    builder.switch_to_block(body_blk);
    builder.seal_block(body_blk);
}

pub(crate) const fn expected_word_tag(repr: ValRepr) -> Option<u64> {
    match repr {
        ValRepr::UnboxedUnit => Some(tag::UNIT),
        ValRepr::UnboxedBool => Some(tag::BOOL),
        ValRepr::UnboxedI64 => Some(tag::INT),
        ValRepr::UnboxedF32 | ValRepr::UnboxedF64 => Some(tag::F64),
        ValRepr::UnboxedAtom => Some(tag::ATOM),
        ValRepr::BoxedWord | ValRepr::NichedPtr(_) => None,
    }
}

pub(crate) fn param_i64_bounds(zir: &ZirModule, vid: ValueId, repr: ValRepr) -> Option<(i64, i64)> {
    if repr != ValRepr::UnboxedI64 {
        return None;
    }
    let dom = zir.edge_fact(vid)?.domain.as_ref()?;
    let (lo, hi) = crate::proof_fold::domain_i128_bounds(dom)?;
    let lo64 = i64::try_from(lo).ok()?;
    let hi64 = i64::try_from(hi).ok()?;
    (lo64 > i64::MIN || hi64 < i64::MAX).then_some((lo64, hi64))
}

#[expect(
    clippy::too_many_arguments,
    reason = "wrapper tag validation threads body region, param ValueIds, specs, and ownership modes"
)]
fn emit_wrapper_tag_guard<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    body_rid: RegionId,
    ctx_val: Value,
    args_ptr: Value,
    param_vids: &[ValueId],
    param_specs: &[(ValRepr, Option<(i64, i64)>)],
    param_modes: &[OwnershipMode],
) -> Vec<(ValRepr, Value, Value)> {
    let mf = MachMemFlags::trusted();
    let mut loaded_args = Vec::with_capacity(param_specs.len());
    let mut tag_ok: Option<Value> = None;
    for (idx, &(repr, bounds)) in param_specs.iter().enumerate() {
        let off = (idx * 16) as i32;
        let wt = builder.ins().load(types::I64, mf, args_ptr, off);
        let wp = builder.ins().load(types::I64, mf, args_ptr, off + 8);
        if let Some(want_tag) = expected_word_tag(repr) {
            let mut ok = builder.ins().icmp_imm_s(IntCC::Equal, wt, want_tag as i64);
            if let Some((lo, hi)) = bounds {
                let ge = builder
                    .ins()
                    .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, wp, lo);
                let le = builder
                    .ins()
                    .icmp_imm_s(IntCC::SignedLessThanOrEqual, wp, hi);
                let in_range = builder.ins().band(ge, le);
                ok = builder.ins().band(ok, in_range);
            }
            tag_ok = Some(tag_ok.map_or(ok, |prev| builder.ins().band(prev, ok)));
        }
        loaded_args.push((repr, wt, wp));
    }
    if let Some(all_ok) = tag_ok {
        let call_blk = builder.create_block();
        let mismatch_blk = builder.create_block();
        builder.ins().brif(all_ok, call_blk, &[], mismatch_blk, &[]);
        builder.switch_to_block(mismatch_blk);
        builder.seal_block(mismatch_blk);
        let par_body = mctx.share.is_region_parallel(body_rid);
        for (idx, &(_, wt, wp)) in loaded_args.iter().enumerate() {
            if param_modes.get(idx).copied() == Some(OwnershipMode::Owned) {
                let atomic = par_body
                    || param_vids
                        .get(idx)
                        .is_some_and(|&p| mctx.share.is_atomic(mctx.zir, p));
                let dec_sym = mctx.share.rc_dec_for_flag(&mctx.rt, atomic);
                let dec = mctx.clif.declare_func_in_func(dec_sym, builder.func);
                builder.ins().call(dec, &[ctx_val, wt, wp]);
            }
        }
        let ot = builder.ins().iconst(types::I64, tag::ATOM as i64);
        let op = builder
            .ins()
            .iconst(types::I64, i64::from(mctx.atoms.type_mismatch));
        builder.ins().return_(&[ot, op]);
        builder.switch_to_block(call_blk);
        builder.seal_block(call_blk);
    }
    loaded_args
}

pub(crate) fn define_entry_wrapper<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    let reg = crate::need(mctx.zir.regions.get(meta.body), "missing wrapper region")?;
    let param_vids: Vec<ValueId> = reg.params.clone();
    let param_specs: Vec<(ValRepr, Option<(i64, i64)>)> = param_vids
        .iter()
        .map(|&p| {
            let r = mctx.opt.repr(p);
            (r, param_i64_bounds(mctx.zir, p, r))
        })
        .collect();
    let param_modes: Vec<OwnershipMode> = mctx.rc.func_params(meta.zir_id).to_vec();
    let ret_reprs: Vec<ValRepr> = reg.results.iter().map(|&r| mctx.opt.repr(r)).collect();
    let target_cfg = mctx.clif.target_config();

    let mut ctx = mctx.clif.make_context();
    ctx.func.signature = entry_wrapper_sig(mctx.clif);
    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, fb_ctx);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);
        let params = builder.block_params(entry).to_vec();
        let (ctx_val, args_ptr, args_len) = (params[0], params[1], params[2]);
        let expected = builder.ins().iconst(types::I64, param_specs.len() as i64);
        let ok = builder.ins().icmp(IntCC::Equal, args_len, expected);
        let (bad_blk, check_blk) = (builder.create_block(), builder.create_block());
        builder.ins().brif(ok, check_blk, &[], bad_blk, &[]);
        builder.switch_to_block(bad_blk);
        builder.seal_block(bad_blk);
        let et = builder.ins().iconst(types::I64, tag::ATOM as i64);
        let ep = builder
            .ins()
            .iconst(types::I64, i64::from(mctx.atoms.arity_mismatch));
        builder.ins().return_(&[et, ep]);
        builder.switch_to_block(check_blk);
        builder.seal_block(check_blk);
        let loaded = emit_wrapper_tag_guard(
            mctx,
            &mut builder,
            meta.body,
            ctx_val,
            args_ptr,
            &param_vids,
            &param_specs,
            &param_modes,
        );
        let mut call_args = vec![ctx_val];
        let borrowed_niched_temps = crate::ssa_niche_pair::emit_entry_unbox_args(
            mctx,
            &mut builder,
            ctx_val,
            loaded,
            &param_modes,
            &mut call_args,
        );
        if mctx.ext.tail_borrow.has_mask(meta.zir_id) {
            call_args.push(builder.ins().iconst(types::I64, 0));
        }
        let target_ref = mctx.clif.declare_func_in_func(meta.clif_id, builder.func);
        crate::ssa_memo::emit_memo_scope_enter(mctx, &mut builder, ctx_val);
        let call = builder.ins().call(target_ref, &call_args);
        let raw_res = builder.inst_results(call).to_vec();
        crate::ssa_memo::emit_memo_scope_exit(mctx, &mut builder, ctx_val);
        for temp in borrowed_niched_temps {
            crate::ssa_niche_pair::emit_niched_pair_dec_rc_raw(mctx, &mut builder, ctx_val, temp);
        }
        let (rt, rp) = if let Some(spec) = mctx.ext.scalar.plan.get(meta.zir_id) {
            crate::scalar_ret::box_scalar_pair_in_wrapper(
                mctx,
                &mut builder,
                ctx_val,
                spec,
                &raw_res,
            )?
        } else {
            crate::ssa_niche_pair::emit_entry_box_ret(
                mctx,
                &mut builder,
                ctx_val,
                &ret_reprs,
                &raw_res,
            )?
        };
        builder.ins().return_(&[rt, rp]);
        builder.finalize(target_cfg);
    }

    mctx.clif.define_function(meta.wrapper_id, &mut ctx)?;
    mctx.clif.clear_context(&mut ctx);
    Ok(())
}

pub(crate) fn intern_blob_in_func<M: Module>(
    fl: &mut crate::ssa_lower::FuncLowerCtx<'_, '_, M>,
    bytes: &[u8],
) -> Result<(cranelift_codegen::ir::Value, cranelift_codegen::ir::Value), CodegenError> {
    if bytes.is_empty() {
        let z = fl.builder.ins().iconst(types::I64, 0);
        return Ok((z, z));
    }
    if fl.mctx.atoms_data.is_some() {
        let did = fl.mctx.clif.declare_anonymous_data(false, false)?;
        let mut desc = cranelift_module::DataDescription::new();
        desc.define(bytes.to_vec().into_boxed_slice());
        fl.mctx.clif.define_data(did, &desc)?;
        let gv = fl.mctx.clif.declare_data_in_func(did, fl.builder.func);
        let pv = fl.builder.ins().symbol_value(types::I64, gv);
        let lv = fl.builder.ins().iconst(types::I64, bytes.len() as i64);
        return Ok((pv, lv));
    }
    let (ptr, len) = fl.mctx.blobs.intern_bytes(bytes);
    let pv = fl.builder.ins().iconst(types::I64, ptr);
    let lv = fl.builder.ins().iconst(types::I64, len);
    Ok((pv, lv))
}
