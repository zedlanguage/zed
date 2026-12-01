//! Stack-guard prologue and uniform C-ABI entrypoint wrapper generation for
//! top-level ZIR functions (`R1-08a` `ssa-lower`).

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    AbiParam, InstBuilder, MachMemFlags, MaybeRelSourceLoc, Signature, SourceLoc, Value, types,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{DataDescription, FuncId as ClifFuncId, Module};
use zed_ds::DenseMap;
use zed_intern::SymId;
use zed_rt::tag;
use zed_span::Span;
use zed_zir::{NodeKind, OwnershipMode, PortOp, RcOp, RegionId, ValueId, ZirModule};

use crate::CodegenError;
use crate::abi_map::{
    SsaVal, ValRepr, box_to_word, convert_repr, entry_wrapper_sig, unbox_from_word,
};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx, lower_region_outcome};
use crate::ssa_restitute::{emit_guarded_drop, emit_unconditional_dec_rc};
use crate::tail_lower::{RegionOutcome, emit_tail_borrowed_exit_drops, seal_tail_loop_header};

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

pub(crate) fn finish_top_func_body<M: Module>(
    mut fl: FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    result_reprs: &[ValRepr],
    needs_stack_guard: bool,
    target_cfg: cranelift_codegen::isa::TargetFrontendConfig,
) -> Result<(), CodegenError> {
    let outcome = lower_region_outcome(&mut fl, body, true)?;
    seal_tail_loop_header(&mut fl);
    if let RegionOutcome::Value(results) = outcome {
        emit_tail_borrowed_exit_drops(&mut fl);
        if needs_stack_guard {
            let leave = fl
                .mctx
                .clif
                .declare_func_in_func(fl.mctx.rt.stack_leave, fl.builder.func);
            fl.builder.ins().call(leave, &[fl.ctx_val]);
        }
        let mut ret_raw = Vec::new();
        for (idx, &repr) in result_reprs.iter().enumerate() {
            let v = results.get(idx).copied().unwrap_or(SsaVal::Unit);
            convert_repr(&mut fl.builder, v, repr).push_values(&mut ret_raw);
        }
        fl.builder.ins().return_(&ret_raw);
    }
    fl.builder.finalize(target_cfg);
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
    clif: &M,
    body: RegionId,
) -> Signature {
    let mut sig = clif.make_signature();
    sig.params.push(AbiParam::new(types::I64));
    for &pvid in zir.regions.get(body).map_or(&[][..], |r| &r.params) {
        opt.repr(pvid).push_abi_params(&mut sig.params);
    }
    for &rvid in zir.regions.get(body).map_or(&[][..], |r| &r.results) {
        opt.repr(rvid).push_abi_params(&mut sig.returns);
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
            RcOp::Dup(vid) => {
                let val = fl.val(vid);
                let (wt, wp) = box_to_word(&mut fl.builder, val);
                let callee = fl
                    .mctx
                    .clif
                    .declare_func_in_func(fl.mctx.rt.inc_rc, fl.builder.func);
                fl.builder.ins().call(callee, &[fl.ctx_val, wt, wp]);
            }
            RcOp::Drop(vid) => emit_guarded_drop(fl, rid, vid),
            RcOp::DropResidual { agg, .. } => emit_unconditional_dec_rc(fl, agg),
            RcOp::TryReuse { from, .. } if active_reuse != Some(from) => {
                emit_unconditional_dec_rc(fl, from);
            }
            RcOp::TryReuse { .. } | RcOp::Restitute { .. } | RcOp::DismantleTake { .. } => {}
        }
    }
}

pub(crate) fn region_has_calls(zir: &ZirModule, root: RegionId) -> bool {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        if let Some(reg) = zir.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(node) = zir.nodes.get(nid) {
                    match node.kind {
                        NodeKind::Apply { .. } => return true,
                        NodeKind::Gamma { branches } => {
                            stack.extend_from_slice(zir.gamma_branches(branches).unwrap_or(&[]));
                        }
                        NodeKind::Theta { body } => stack.push(body),
                        NodeKind::ElseHandle {
                            body,
                            arms,
                            default_arm,
                        } => {
                            stack.push(body);
                            for arm in zir.else_arms(arms).unwrap_or(&[]) {
                                stack.push(arm.handler);
                            }
                            if let Some(def) = default_arm {
                                stack.push(def);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    false
}

pub(crate) fn emit_stack_guard_prologue<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    body: RegionId,
    param_vids: &[ValueId],
    val_map: &DenseMap<ValueId, SsaVal>,
    rest_guard: Option<(Value, u64)>,
) {
    let enter_fn = mctx
        .clif
        .declare_func_in_func(mctx.rt.stack_enter, builder.func);
    let call = builder.ins().call(enter_fn, &[ctx_val]);
    let st = builder.inst_results(call)[0];
    let unit_tag = builder.ins().iconst(types::I64, tag::UNIT as i64);
    let ok = builder.ins().icmp(IntCC::Equal, st, unit_tag);
    let body_blk = builder.create_block();
    let ovf_blk = builder.create_block();
    builder.ins().brif(ok, body_blk, &[], ovf_blk, &[]);

    builder.switch_to_block(ovf_blk);
    builder.seal_block(ovf_blk);
    if let Some(rp) = mctx.rc.region(body) {
        for (idx, (&pvid, &mode)) in param_vids.iter().zip(rp.param_modes.iter()).enumerate() {
            if mode == OwnershipMode::Owned
                && let Some(&v) = val_map.get(pvid)
            {
                let skip_on_rest = rest_guard
                    .filter(|&(_, ovf_mask)| idx < 64 && (ovf_mask & (1u64 << idx)) != 0)
                    .map(|(mask_val, _)| mask_val);
                if let Some(mask_val) = skip_on_rest {
                    let bit = builder.ins().iconst(types::I64, 1i64 << idx);
                    let masked = builder.ins().band(mask_val, bit);
                    let zero = builder.ins().iconst(types::I64, 0);
                    let should_drop = builder.ins().icmp(IntCC::Equal, masked, zero);
                    let d_blk = builder.create_block();
                    let n_blk = builder.create_block();
                    builder.ins().brif(should_drop, d_blk, &[], n_blk, &[]);
                    builder.switch_to_block(d_blk);
                    builder.seal_block(d_blk);
                    let (wt, wp) = box_to_word(builder, v);
                    let dec = mctx.clif.declare_func_in_func(mctx.rt.dec_rc, builder.func);
                    builder.ins().call(dec, &[ctx_val, wt, wp]);
                    builder.ins().jump(n_blk, &[]);
                    builder.switch_to_block(n_blk);
                    builder.seal_block(n_blk);
                } else {
                    let (wt, wp) = box_to_word(builder, v);
                    let dec = mctx.clif.declare_func_in_func(mctx.rt.dec_rc, builder.func);
                    builder.ins().call(dec, &[ctx_val, wt, wp]);
                }
            }
        }
    }
    let ot = builder.ins().iconst(types::I64, tag::ATOM as i64);
    let op = builder
        .ins()
        .iconst(types::I64, i64::from(mctx.atoms.stack_overflow));
    builder.ins().return_(&[ot, op]);

    builder.switch_to_block(body_blk);
    builder.seal_block(body_blk);
}

pub(crate) fn define_entry_wrapper<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    let reg = crate::need(mctx.zir.regions.get(meta.body), "missing wrapper region")?;
    let param_reprs: Vec<ValRepr> = reg.params.iter().map(|&p| mctx.opt.repr(p)).collect();
    let ret_reprs: Vec<ValRepr> = reg.results.iter().map(|&r| mctx.opt.repr(r)).collect();
    let target_cfg = mctx.clif.target_config();
    let mf = MachMemFlags::trusted();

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
        let expected = builder.ins().iconst(types::I64, param_reprs.len() as i64);
        let ok = builder.ins().icmp(IntCC::Equal, args_len, expected);
        let call_blk = builder.create_block();
        let bad_blk = builder.create_block();
        builder.ins().brif(ok, call_blk, &[], bad_blk, &[]);

        builder.switch_to_block(bad_blk);
        builder.seal_block(bad_blk);
        let et = builder.ins().iconst(types::I64, tag::ATOM as i64);
        let ep = builder
            .ins()
            .iconst(types::I64, i64::from(mctx.atoms.arity_mismatch));
        builder.ins().return_(&[et, ep]);

        builder.switch_to_block(call_blk);
        builder.seal_block(call_blk);

        let mut call_args = vec![ctx_val];
        for (idx, &repr) in param_reprs.iter().enumerate() {
            let off = (idx * 16) as i32;
            let wt = builder.ins().load(types::I64, mf, args_ptr, off);
            let wp = builder.ins().load(types::I64, mf, args_ptr, off + 8);
            unbox_from_word(&mut builder, repr, wt, wp).push_values(&mut call_args);
        }

        let target_ref = mctx.clif.declare_func_in_func(meta.clif_id, builder.func);
        let call = builder.ins().call(target_ref, &call_args);
        let raw_res = builder.inst_results(call).to_vec();

        let (rt, rp) = if let Some(&first_r) = ret_reprs.first() {
            let mut pos = 0;
            let val = SsaVal::from_slice(first_r, &raw_res, &mut pos)?;
            box_to_word(&mut builder, val)
        } else {
            box_to_word(&mut builder, SsaVal::Unit)
        };
        builder.ins().return_(&[rt, rp]);
        builder.finalize(target_cfg);
    }

    mctx.clif.define_function(meta.wrapper_id, &mut ctx)?;
    mctx.clif.clear_context(&mut ctx);
    Ok(())
}

/// Lowers `NodeKind::PortCall` to `zed-rt`'s `zed_rt_port_*` C-ABI symbols.
pub fn emit_port_call<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    port: SymId,
    op: PortOp,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Vec<SsaVal> {
    match op {
        PortOp::Read => {
            let sym = fl.mctx.rt.port_stdin;
            let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
            let call = fl.builder.ins().call(callee, &[fl.ctx_val]);
            let (r0, r1) = {
                let r = fl.builder.inst_results(call);
                (r[0], r[1])
            };
            let v_repr = outputs
                .first()
                .map_or(ValRepr::BoxedWord, |&v| fl.mctx.opt.repr(v));
            let val = unbox_from_word(&mut fl.builder, v_repr, r0, r1);
            vec![val, SsaVal::Unit]
        }
        PortOp::Push => {
            let pv = inputs.get(1).map_or(SsaVal::Unit, |&v| fl.val(v));
            let (wt, wp) = box_to_word(&mut fl.builder, pv);
            let sym = if port.0 == fl.mctx.atoms.stderr_port {
                fl.mctx.rt.port_stderr
            } else {
                fl.mctx.rt.port_stdout
            };
            let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
            let call = fl.builder.ins().call(callee, &[fl.ctx_val, wt, wp]);
            let (r0, r1) = {
                let r = fl.builder.inst_results(call);
                (r[0], r[1])
            };
            let dec = fl
                .mctx
                .clif
                .declare_func_in_func(fl.mctx.rt.dec_rc, fl.builder.func);
            fl.builder.ins().call(dec, &[fl.ctx_val, wt, wp]);
            fl.builder.ins().call(dec, &[fl.ctx_val, r0, r1]);
            vec![SsaVal::Unit]
        }
        PortOp::Sync => emit_port_sync(fl, inputs, outputs),
    }
}

fn emit_port_sync<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Vec<SsaVal> {
    let dec = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.dec_rc, fl.builder.func);
    for &inp in inputs.iter().skip(1) {
        let v = fl.val(inp);
        let (wt, wp) = box_to_word(&mut fl.builder, v);
        fl.builder.ins().call(dec, &[fl.ctx_val, wt, wp]);
    }
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.port_clock, fl.builder.func);
    let call = fl.builder.ins().call(callee, &[fl.ctx_val]);
    let (r0, r1) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    if outputs.len() <= 1 {
        fl.builder.ins().call(dec, &[fl.ctx_val, r0, r1]);
        return vec![SsaVal::Unit];
    }
    let mut out = vec![SsaVal::Unit];
    let inc = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.inc_rc, fl.builder.func);
    for (idx, &ov) in outputs.iter().skip(1).enumerate() {
        if idx > 0 {
            fl.builder.ins().call(inc, &[fl.ctx_val, r0, r1]);
        }
        let repr = fl.mctx.opt.repr(ov);
        out.push(unbox_from_word(&mut fl.builder, repr, r0, r1));
    }
    out
}

pub(crate) fn resolve_mach_srcloc(loc: MaybeRelSourceLoc, base: SourceLoc) -> SourceLoc {
    if loc.is_abs() {
        loc.as_abs()
    } else {
        loc.relocate(base)
    }
}

pub(crate) fn extract_compiled_debug(
    clif_id: ClifFuncId,
    name: String,
    span: Span,
    span_table: &[Span],
    ctx: &cranelift_codegen::Context,
) -> Option<FuncDebugInfo> {
    let code = ctx.compiled_code()?;
    let code_size = code.buffer.data().len() as u32;
    let base = ctx.func.params.base_srcloc();
    let mut line_locs = Vec::new();
    for msl in code.buffer.get_srclocs_sorted() {
        let sl = resolve_mach_srcloc(msl.loc, base);
        if let Some(&sp) = span_table.get(sl.bits() as usize)
            && !sp.is_synthetic()
        {
            line_locs.push((msl.start, sp));
        }
    }
    Some(FuncDebugInfo {
        clif_id,
        name,
        span,
        code_size,
        line_locs,
    })
}

pub(crate) fn intern_blob_in_func<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    bytes: &[u8],
) -> Result<(Value, Value), CodegenError> {
    if bytes.is_empty() {
        return Ok((
            fl.builder.ins().iconst(types::I64, 0),
            fl.builder.ins().iconst(types::I64, 0),
        ));
    }
    if fl.mctx.atoms_data.is_some() {
        let did = fl.mctx.clif.declare_anonymous_data(false, false)?;
        let mut desc = DataDescription::new();
        desc.define(bytes.to_vec().into_boxed_slice());
        fl.mctx.clif.define_data(did, &desc)?;
        let gv = fl.mctx.clif.declare_data_in_func(did, fl.builder.func);
        let pv = fl.builder.ins().symbol_value(types::I64, gv);
        let lv = fl.builder.ins().iconst(types::I64, bytes.len() as i64);
        return Ok((pv, lv));
    }
    let (ptr, len) = fl.mctx.blobs.intern_bytes(bytes);
    Ok((
        fl.builder.ins().iconst(types::I64, ptr),
        fl.builder.ins().iconst(types::I64, len),
    ))
}
