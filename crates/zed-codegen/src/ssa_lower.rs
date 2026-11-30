//! RVSDG [`ZirModule`] region-to-Cranelift SSA CFG translator (`R1-08a` `ssa-lower`).

use cranelift_codegen::ir::{InstBuilder, SourceLoc, Value, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{DataId, FuncId as ClifFuncId, Linkage, Module};
use zed_ds::{DenseMap, Id};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{ApplyTarget, FuncId, ModuleRcPlan, NodeId, NodeKind, RegionId, ValueId, ZirModule};

use crate::CodegenError;
use crate::abi_map::{
    AtomTable, ConstBlobPool, RtSymbols, SsaVal, ValRepr, convert_repr, entry_wrapper_sig,
};
use crate::closure_gen::{
    LambdaMeta, declare_lambdas, define_lambda_function, emit_indirect_apply, emit_lambda_alloc,
};
use crate::proof_opts::{ModuleOptPlan, NodeOptInfo};
use crate::ssa_ctrl::{
    emit_direct_apply, emit_else_handle, emit_gamma, emit_port_call, emit_theta,
};
pub use crate::ssa_entry::{FuncDebugInfo, FuncMeta};
use crate::ssa_entry::{
    define_entry_wrapper, emit_rc_ops, emit_stack_guard_prologue, extract_compiled_debug,
    finish_top_func_body, func_specialized_sig, intern_blob_in_func, region_has_calls,
};
use crate::ssa_prim::{emit_const, emit_const_scalar, emit_prim};

/// Output handles returned by [`lower_module`] and [`lower_module_aot`].
#[derive(Debug)]
pub struct LoweredModule {
    /// Per-ZIR-function Cranelift specialized and wrapper IDs.
    pub funcs: DenseMap<FuncId, FuncMeta>,
    /// Pinned constant byte buffers referenced by JIT machine code.
    pub blobs: ConstBlobPool,
    /// Per-function DWARF5 source-location records (populated in AOT mode).
    pub debug_funcs: Vec<FuncDebugInfo>,
}

/// Module-wide lowering state shared across top-level functions and lambdas.
pub struct LowerModuleCtx<'a, M: Module> {
    /// Validated source ZIR module.
    pub zir: &'a ZirModule,
    /// Verified Perceus RC plan.
    pub rc: &'a ModuleRcPlan,
    /// Proof-driven optimization plan.
    pub opt: &'a ModuleOptPlan,
    /// Target Cranelift module (`JITModule` or `ObjectModule`).
    pub clif: &'a mut M,
    /// Declared `zed_rt_*` and `zed_jit_*` runtime symbols.
    pub rt: RtSymbols,
    /// Built-in failure atom IDs.
    pub atoms: AtomTable,
    /// Pinned pointer address of the module's [`AtomTable`] as `i64` (JIT mode).
    pub atoms_ptr: i64,
    /// Optional `.rodata` [`DataId`] for [`AtomTable`] (AOT object mode).
    pub atoms_data: Option<DataId>,
    /// Declared top-level ZIR functions.
    pub funcs: DenseMap<FuncId, FuncMeta>,
    /// Declared closure trampolines indexed by `NodeKind::Lambda` [`NodeId`].
    pub lambdas: FastHashMap<NodeId, LambdaMeta>,
    /// Pinned constant byte buffers (JIT mode).
    pub blobs: ConstBlobPool,
    /// Optional interner for resolving human-readable function names in DWARF5.
    pub names: Option<&'a Interner>,
    /// Whether to record Cranelift `SourceLoc` mappings for DWARF5 emission.
    pub record_debug: bool,
    /// Indexed source spans mapped by Cranelift `SourceLoc::new(idx)`.
    pub span_table: Vec<Span>,
    /// Collected per-function machine-code debug records.
    pub debug_funcs: Vec<FuncDebugInfo>,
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

/// Per-function SSA lowering state holding one [`FunctionBuilder`].
pub struct FuncLowerCtx<'a, 'b, M: Module> {
    /// Shared module lowering context.
    pub mctx: &'a mut LowerModuleCtx<'b, M>,
    /// Active Cranelift SSA builder.
    pub builder: FunctionBuilder<'a>,
    /// Current `ctx: *mut RtContext` SSA register (`I64`).
    pub ctx_val: Value,
    /// SSA register bindings for ZIR [`ValueId`]s (zero per-def stack slots).
    pub val_map: DenseMap<ValueId, SsaVal>,
}

impl<M: Module> FuncLowerCtx<'_, '_, M> {
    /// Looks up the SSA register(s) bound to `vid` (all values are pre-verified
    /// in topological order by `verify_rc_balance`).
    #[must_use]
    pub fn val(&self, vid: ValueId) -> SsaVal {
        self.val_map.get(vid).copied().unwrap_or(SsaVal::Unit)
    }

    /// Resolves a slice of [`ValueId`]s into their native SSA register values.
    #[must_use]
    pub fn vals(&self, vids: &[ValueId]) -> Vec<SsaVal> {
        vids.iter().map(|&v| self.val(v)).collect()
    }

    /// Binds `vid` to native SSA register(s) `val`.
    pub fn set_val(&mut self, vid: ValueId, val: SsaVal) {
        self.val_map.insert(vid, val);
    }

    /// Emits the [`AtomTable`] pointer (`symbol_value` in AOT, `iconst` in JIT).
    pub fn atoms_ptr_val(&mut self) -> Value {
        if let Some(did) = self.mctx.atoms_data {
            let gv = self.mctx.clif.declare_data_in_func(did, self.builder.func);
            self.builder.ins().symbol_value(types::I64, gv)
        } else {
            self.builder.ins().iconst(types::I64, self.mctx.atoms_ptr)
        }
    }

    /// Interns static read-only `bytes`, returning `(ptr: I64, len: I64)`.
    pub fn intern_blob_val(&mut self, bytes: &[u8]) -> Result<(Value, Value), CodegenError> {
        intern_blob_in_func(self, bytes)
    }
}

/// Lowers every top-level function, closure trampoline, and uniform C-ABI
/// entrypoint wrapper in `zir` into JIT module `clif`.
pub fn lower_module<M: Module>(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    opt: &ModuleOptPlan,
    clif: &mut M,
    rt: RtSymbols,
    atoms: AtomTable,
    atoms_ptr: i64,
) -> Result<LoweredModule, CodegenError> {
    lower_module_inner(zir, rc, opt, clif, rt, atoms, atoms_ptr, None, None, false)
}

/// Lowers every top-level function, closure trampoline, and uniform C-ABI
/// entrypoint wrapper in `zir` into an AOT object module with `.rodata` blobs
/// and optional Cranelift `SourceLoc` tracking for DWARF5 emission.
#[expect(
    clippy::too_many_arguments,
    reason = "AOT lowering threads validated ZIR, RC/opt plans, object module, symbols, .rodata atoms, names, and debug toggle"
)]
pub fn lower_module_aot<M: Module>(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    opt: &ModuleOptPlan,
    clif: &mut M,
    rt: RtSymbols,
    atoms: AtomTable,
    atoms_data: DataId,
    names: Option<&Interner>,
    record_debug: bool,
) -> Result<LoweredModule, CodegenError> {
    lower_module_inner(
        zir,
        rc,
        opt,
        clif,
        rt,
        atoms,
        0,
        Some(atoms_data),
        names,
        record_debug,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "shared JIT/AOT module lowering entry threads mode-specific storage and debug flags"
)]
fn lower_module_inner<M: Module>(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    opt: &ModuleOptPlan,
    clif: &mut M,
    rt: RtSymbols,
    atoms: AtomTable,
    atoms_ptr: i64,
    atoms_data: Option<DataId>,
    names: Option<&Interner>,
    record_debug: bool,
) -> Result<LoweredModule, CodegenError> {
    let mut funcs: DenseMap<FuncId, FuncMeta> = DenseMap::with_capacity(zir.funcs.len());
    let wrap_sig = entry_wrapper_sig(clif);
    for (fid, fdef) in zir.funcs.iter_enumerated() {
        let sig = func_specialized_sig(zir, opt, clif, fdef.body);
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

    let (lambda_list, lambdas) = declare_lambdas(zir, clif)?;
    let mut mctx = LowerModuleCtx {
        zir,
        rc,
        opt,
        clif,
        rt,
        atoms,
        atoms_ptr,
        atoms_data,
        funcs,
        lambdas,
        blobs: ConstBlobPool::default(),
        names,
        record_debug,
        span_table: Vec::new(),
        debug_funcs: Vec::new(),
    };

    let mut fb_ctx = FunctionBuilderContext::new();
    let func_metas: Vec<FuncMeta> = mctx.funcs.iter().map(|(_, &m)| m).collect();
    for meta in &func_metas {
        define_top_function(&mut mctx, *meta, &mut fb_ctx)?;
        define_entry_wrapper(&mut mctx, *meta, &mut fb_ctx)?;
    }
    for lmeta in lambda_list {
        define_lambda_function(&mut mctx, lmeta, &mut fb_ctx)?;
    }

    Ok(LoweredModule {
        funcs: mctx.funcs,
        blobs: mctx.blobs,
        debug_funcs: mctx.debug_funcs,
    })
}

fn define_top_function<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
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
    let needs_stack_guard = region_has_calls(mctx.zir, meta.body)
        && result_reprs.len() == 1
        && result_reprs[0] == ValRepr::BoxedWord;
    let target_cfg = mctx.clif.target_config();
    let init_loc = if mctx.record_debug {
        mctx.alloc_srcloc(meta.span)
    } else {
        SourceLoc::default()
    };
    let mut ctx = mctx.clif.make_context();
    ctx.func.signature = func_specialized_sig(mctx.zir, mctx.opt, mctx.clif, meta.body);
    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, fb_ctx);
        builder.set_srcloc(init_loc);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);
        let raw_params = builder.block_params(entry).to_vec();
        let ctx_val = raw_params[0];
        let mut val_map: DenseMap<ValueId, SsaVal> = DenseMap::with_capacity(mctx.zir.values.len());
        let mut pos = 1usize;
        for &pvid in &param_vids {
            val_map.insert(
                pvid,
                SsaVal::from_slice(mctx.opt.repr(pvid), &raw_params, &mut pos)?,
            );
        }
        if needs_stack_guard {
            emit_stack_guard_prologue(
                mctx,
                &mut builder,
                ctx_val,
                meta.body,
                &param_vids,
                &val_map,
            );
        }
        let fl = FuncLowerCtx {
            mctx,
            builder,
            ctx_val,
            val_map,
        };
        finish_top_func_body(fl, meta.body, &result_reprs, needs_stack_guard, target_cfg)?;
    }

    mctx.clif.define_function(meta.clif_id, &mut ctx)?;
    let dbg_name = mctx.func_debug_name(meta);
    mctx.record_compiled_debug(meta.clif_id, dbg_name, meta.span, &ctx);
    mctx.clif.clear_context(&mut ctx);
    Ok(())
}

/// Lowers one RVSDG region in its verified [`ModuleRcPlan`] topological order,
/// executing `entry_ops`, per-node `pre`/`post` RC ops, and `exit_ops`.
pub fn lower_region<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
) -> Result<Vec<SsaVal>, CodegenError> {
    let entry_ops = fl
        .mctx
        .rc
        .region(rid)
        .map_or(&[][..], |r| &r.entry_ops)
        .to_vec();
    let node_order = fl
        .mctx
        .rc
        .region(rid)
        .map_or(&[][..], |r| &r.node_order)
        .to_vec();
    let exit_ops = fl
        .mctx
        .rc
        .region(rid)
        .map_or(&[][..], |r| &r.exit_ops)
        .to_vec();
    let region_results = fl
        .mctx
        .zir
        .regions
        .get(rid)
        .map_or(&[][..], |r| &r.results)
        .to_vec();

    emit_rc_ops(fl, &entry_ops, None);
    for &nid in &node_order {
        lower_node(fl, rid, nid)?;
    }
    emit_rc_ops(fl, &exit_ops, None);
    Ok(fl.vals(&region_results))
}

fn lower_node<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    nid: NodeId,
) -> Result<(), CodegenError> {
    let opt = fl.mctx.opt.node(nid);
    if opt.is_dead {
        return Ok(());
    }
    if fl.mctx.record_debug
        && let Some(&sp) = fl.mctx.zir.node_spans.get(nid.index())
        && !sp.is_synthetic()
    {
        let loc = fl.mctx.alloc_srcloc(sp);
        fl.builder.set_srcloc(loc);
    }
    let kind = fl
        .mctx
        .zir
        .nodes
        .get(nid)
        .map_or(NodeKind::Return, |n| n.kind);
    let inputs = fl.mctx.zir.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = fl.mctx.zir.node_outputs(nid).unwrap_or(&[]).to_vec();
    let nops = fl.mctx.rc.node(nid).cloned().unwrap_or_default();

    emit_rc_ops(fl, &nops.pre, opt.reuse_from);

    let out_vals: Vec<SsaVal> = if let Some(alias) = opt.cse_alias {
        let src = fl.val(alias);
        let want = outputs
            .first()
            .map_or(ValRepr::BoxedWord, |&v| fl.mctx.opt.repr(v));
        vec![convert_repr(&mut fl.builder, src, want)]
    } else if let Some(scalar) = opt.const_fold {
        let want = outputs
            .first()
            .map_or(ValRepr::BoxedWord, |&v| fl.mctx.opt.repr(v));
        vec![emit_const_scalar(fl, scalar, want)]
    } else {
        lower_node_kind(fl, rid, nid, kind, &inputs, &outputs, opt)?
    };

    for (&ovid, val) in outputs.iter().zip(out_vals) {
        let want = fl.mctx.opt.repr(ovid);
        let conv = convert_repr(&mut fl.builder, val, want);
        fl.set_val(ovid, conv);
    }

    emit_rc_ops(fl, &nops.post, None);
    Ok(())
}

fn lower_node_kind<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    nid: NodeId,
    kind: NodeKind,
    inputs: &[ValueId],
    outputs: &[ValueId],
    opt: NodeOptInfo,
) -> Result<Vec<SsaVal>, CodegenError> {
    let first_repr = outputs
        .first()
        .map_or(ValRepr::BoxedWord, |&v| fl.mctx.opt.repr(v));
    match kind {
        NodeKind::Const(cid) => Ok(vec![emit_const(fl, cid, first_repr)?]),
        NodeKind::Prim(op) => Ok(vec![emit_prim(fl, op, inputs, first_repr, opt)]),
        NodeKind::Lambda { .. } => Ok(vec![emit_lambda_alloc(fl, nid, inputs, opt.reuse_from)?]),
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => emit_direct_apply(fl, fid, inputs, outputs),
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => Ok(vec![emit_indirect_apply(fl, inputs, first_repr)?]),
        NodeKind::Gamma { branches } => emit_gamma(fl, branches, inputs, outputs, opt),
        NodeKind::Theta { body } => emit_theta(fl, body, inputs, outputs),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => emit_else_handle(fl, body, arms, default_arm, inputs, outputs),
        NodeKind::PortCall { port, op } => Ok(emit_port_call(fl, port, op, inputs, outputs)),
        NodeKind::LoadParam { index } => {
            let pvid = fl
                .mctx
                .zir
                .regions
                .get(rid)
                .and_then(|r| r.params.get(index as usize))
                .copied();
            Ok(vec![pvid.map_or(SsaVal::Unit, |v| fl.val(v))])
        }
        NodeKind::Return => Ok(Vec::new()),
    }
}
