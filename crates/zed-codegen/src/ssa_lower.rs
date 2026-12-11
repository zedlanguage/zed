//! RVSDG [`ZirModule`] region-to-Cranelift SSA CFG translator (`R1-08a` `ssa-lower`).

use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{DataId, FuncId as ClifFuncId, Module};
use zed_ds::{DenseMap, Id};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, FuncId, ModuleRcPlan, NodeId, NodeKind, PrimOp, RegionId, SharePlan, ShareRoots,
    ShareStats, ValueId, ZirModule,
};

use crate::CodegenError;
use crate::abi_map::{AtomTable, ConstBlobPool, RtSymbols, SsaVal, ValRepr, convert_repr};
use crate::closure_gen::{
    LambdaMeta, declare_lambdas, define_lambda_function, emit_indirect_apply,
};
use crate::proof_opts::{ModuleOptPlan, NodeOptInfo};
use crate::ssa_ctrl::ssa_lower_par_bool::{
    ParBoolLowerState, declare_par_bool_thunks, define_par_bool_thunks, emit_par_bool,
};
use crate::ssa_ctrl::{
    emit_direct_apply, emit_else_handle, emit_gamma, emit_gamma_outcome, emit_port_call, emit_theta,
};
pub use crate::ssa_ctrl_branch::FuncValMap;
pub use crate::ssa_entry::{FuncDebugInfo, FuncMeta};
use crate::ssa_entry::{declare_top_funcs, define_entry_wrapper, emit_rc_ops, intern_blob_in_func};
use crate::ssa_lower_ext::{LowerExtState, enter_lambda_frame_scope, lower_lambda_node};
use crate::ssa_lower_frame::drop_frame_scope_slots;
pub(crate) use crate::ssa_lower_frame::{LowerInnerOut, LowerOpts};
use crate::ssa_lower_fuel::ledger::FuelRcLedger;
use crate::ssa_prim::{emit_const, emit_const_scalar, emit_prim};
use crate::ssa_restitute::{declare_restitute_funcs, define_restitute_funcs, emit_region_refills};
use crate::ssa_share::{ShareLowerIndex, emit_node_promotions, emit_region_exit_promotions};
use crate::ssa_vec_backends::{finalize_vec_backends, prepare_vec_backends};
use crate::tail_lower::{RegionOutcome, TailLoopState, define_top_function, lower_tail_node};

/// Output handles returned by [`lower_module`] and [`lower_module_aot`].
#[derive(Debug)]
pub struct LoweredModule {
    /// Per-ZIR-function Cranelift specialized and wrapper IDs.
    pub funcs: DenseMap<FuncId, FuncMeta>,
    /// Pinned constant byte buffers referenced by JIT machine code.
    pub blobs: ConstBlobPool,
    /// Per-function DWARF5 source-location records (populated in AOT mode).
    pub debug_funcs: Vec<FuncDebugInfo>,
    /// Count of self-recursive tail calls lowered to zero-frame loop jumps.
    pub tail_calls_lowered: usize,
    /// Count of non-escaping lambdas lowered as zero-alloc stack `FrameCallable`s.
    pub frame_callables_lowered: usize,
    /// Count of scalar `Theta` loop bodies lowered via `loop_gen` fast path.
    pub loop_gen_thetas_lowered: usize,
    /// Count of native Cranelift linalg kernels lowered via `zed-codegen/src/linalg/`.
    pub linalg_kernels_lowered: usize,
    /// `true` when the module compiled at least one `NodeKind::Lambda` trampoline.
    pub has_lambdas: bool,
    /// `true` when the module contains at least one `ApplyTarget::Indirect` site.
    pub has_indirect_apply: bool,
    /// Verified static share-analysis plan lowered into atomic/non-atomic RC ops.
    pub share_plan: SharePlan,
    /// Summary counters for `share_plan`.
    pub share_stats: ShareStats,
    /// Summary counters for wired `R7-02b` SIMD/quant/approx/abi_dual/ParFork backends.
    pub vec_backends: crate::ssa_vec_backends::VecBackendSummary,
}

/// Module-wide lowering state shared across top-level functions and lambdas.
pub struct LowerModuleCtx<'a, M: Module> {
    /// Validated source ZIR module.
    pub zir: &'a ZirModule,
    /// Verified Perceus RC plan.
    pub rc: &'a ModuleRcPlan,
    /// Proof-driven optimization plan.
    pub opt: &'a ModuleOptPlan,
    /// Indexed verified static share-analysis plan.
    pub(crate) share: ShareLowerIndex,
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
    /// Optional companion `zed_fn_{fid}_rest` handles for §2.4.1 restituting callees.
    pub rest_funcs: FastHashMap<FuncId, ClifFuncId>,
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
    /// Precomputed total module use counts per [`ValueId`] for `O(1)` switch analysis.
    pub val_uses: Vec<u32>,
    /// Optional textual CLIF dump accumulator (used only by [`crate::dump_module_clif`]).
    pub clif_dump: Option<String>,
    /// Optional per-function CLIF/vcode inspection capture (`code_inspect`).
    pub(crate) inspect_capture: Option<crate::code_inspect::InspectCapture>,
    /// Running count of self-tail-calls lowered across top-level functions.
    pub tail_calls_lowered: usize,
    /// Running count of scalar `Theta` loop bodies lowered via `loop_gen` fast path.
    pub loop_gen_thetas_lowered: usize,
    /// Running count of native Cranelift linalg kernels lowered via `zed-codegen/src/linalg/`.
    pub linalg_kernels_lowered: usize,
    /// Reusable per-function SSA value binding scratch table.
    pub(crate) val_map_scratch: FuncValMap,
    /// Per-module `FrameCallable` stack-slot and `@fuel(n)` lowering state.
    pub(crate) ext: LowerExtState,
    /// Per-module flat N-ary `ParBool` thunk registry and active cancellation state.
    pub(crate) par_bool: ParBoolLowerState,
}

impl<M: Module> LowerModuleCtx<'_, M> {
    pub(crate) fn take_val_map(&mut self) -> FuncValMap {
        std::mem::take(&mut self.val_map_scratch)
    }
    pub(crate) fn return_val_map(&mut self, mut map: FuncValMap) {
        map.clear();
        self.val_map_scratch = map;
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
    pub val_map: FuncValMap,
    /// Active zero-frame self-tail-call loop state for top-level functions.
    pub(crate) tail_loop: Option<TailLoopState>,
    /// Optional runtime `restitute_mask: I64` parameter inside `zed_fn_*_rest` companions.
    pub(crate) restitute_mask: Option<Value>,
    /// Incremental live-RC ledger for `O(V + sum |live|)` fueled early exits.
    pub(crate) rc_ledger: FuelRcLedger,
}

impl<M: Module> FuncLowerCtx<'_, '_, M> {
    /// Looks up the SSA register(s) bound to `vid` (pre-verified in topological order).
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
/// Lowers every top-level function, closure trampoline, and C-ABI wrapper into `clif`.
pub fn lower_module<M: Module>(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    opt: &ModuleOptPlan,
    clif: &mut M,
    rt: RtSymbols,
    atoms: AtomTable,
    atoms_ptr: i64,
) -> Result<LoweredModule, CodegenError> {
    let opts = LowerOpts {
        atoms_ptr,
        ..LowerOpts::default()
    };
    lower_module_inner(zir, rc, opt, clif, rt, atoms, opts).map(|r| r.0)
}

pub(crate) fn lower_module_with_clif_dump<M: Module>(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    opt: &ModuleOptPlan,
    clif: &mut M,
    rt: RtSymbols,
    atoms: AtomTable,
    share_roots: Option<&ShareRoots>,
) -> Result<(LoweredModule, String), CodegenError> {
    let opts = LowerOpts {
        capture_clif: true,
        share_roots,
        strict_share: true,
        ..LowerOpts::default()
    };
    lower_module_inner(zir, rc, opt, clif, rt, atoms, opts).map(|r| (r.0, r.1))
}

/// Lowers every top-level function, closure trampoline, and C-ABI wrapper into an AOT object.
#[expect(
    clippy::too_many_arguments,
    reason = "AOT lowering threads ZIR, RC/opt, module, symbols, debug"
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
    let opts = LowerOpts {
        atoms_data: Some(atoms_data),
        names,
        record_debug,
        strict_share: true,
        ..LowerOpts::default()
    };
    lower_module_inner(zir, rc, opt, clif, rt, atoms, opts).map(|r| r.0)
}

pub(crate) fn lower_module_inner<M: Module>(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    opt: &ModuleOptPlan,
    clif: &mut M,
    rt: RtSymbols,
    atoms: AtomTable,
    opts: LowerOpts<'_>,
) -> Result<LowerInnerOut, CodegenError> {
    let share = ShareLowerIndex::build(zir, opts.share_roots, opts.strict_share)?;
    let rest_funcs = declare_restitute_funcs(zir, rc, opt, clif)?;
    let mut ext = LowerExtState::build(zir, rc, opt, &rest_funcs, opts.fuel_limits, clif)?;
    let funcs = declare_top_funcs(zir, opt, &rest_funcs, &ext.tail_borrow, clif)?;
    let vec_prep = prepare_vec_backends(zir, clif, opts.backends, &mut ext)?;
    let (lambda_list, lambdas) = declare_lambdas(zir, clif)?;
    let par_bool = declare_par_bool_thunks(zir, opt, clif)?;
    let has_lambdas = !lambda_list.is_empty();
    let ind = NodeKind::Apply {
        target: ApplyTarget::Indirect,
    };
    let has_indirect_apply = zir.nodes.iter_enumerated().any(|(_, n)| n.kind == ind);
    let mut mctx = Box::new(LowerModuleCtx {
        zir,
        rc,
        opt,
        share,
        clif,
        rt,
        atoms,
        atoms_ptr: opts.atoms_ptr,
        atoms_data: opts.atoms_data,
        funcs,
        rest_funcs,
        lambdas,
        blobs: ConstBlobPool::default(),
        names: opts.names,
        record_debug: opts.record_debug,
        span_table: Vec::new(),
        debug_funcs: Vec::new(),
        val_uses: crate::proof_opts::count_value_uses(zir),
        clif_dump: opts.capture_clif.then(String::new),
        inspect_capture: opts.inspect,
        tail_calls_lowered: 0,
        loop_gen_thetas_lowered: 0,
        linalg_kernels_lowered: 0,
        val_map_scratch: FuncValMap::with_len(zir.values.len()),
        ext,
        par_bool,
    });
    let mut fb_ctx = Box::new(FunctionBuilderContext::new());
    let func_metas: Vec<FuncMeta> = mctx.funcs.iter().map(|(_, &m)| m).collect();
    for meta in &func_metas {
        define_top_function(&mut mctx, *meta, &mut fb_ctx)?;
        define_entry_wrapper(&mut mctx, *meta, &mut fb_ctx)?;
    }
    mctx.ext.clear_func();
    define_restitute_funcs(&mut mctx, &func_metas, &mut fb_ctx)?;
    for lmeta in lambda_list {
        mctx.ext.clear_func();
        define_lambda_function(&mut mctx, lmeta, &mut fb_ctx)?;
    }
    define_par_bool_thunks(&mut mctx, &mut fb_ctx)?;
    let vec_backends =
        finalize_vec_backends(zir, mctx.clif, opts.backends, opts.strict_share, vec_prep)?;
    let (dump, inspect) = (mctx.clif_dump.unwrap_or_default(), mctx.inspect_capture);
    let (share_plan, share_stats) = mctx.share.into_plan_and_stats();
    let lowered = LoweredModule {
        funcs: mctx.funcs,
        blobs: mctx.blobs,
        debug_funcs: mctx.debug_funcs,
        tail_calls_lowered: mctx.tail_calls_lowered,
        frame_callables_lowered: mctx.ext.frame_index.lowered_count,
        loop_gen_thetas_lowered: mctx.loop_gen_thetas_lowered,
        linalg_kernels_lowered: mctx.linalg_kernels_lowered,
        has_lambdas,
        has_indirect_apply,
        share_plan,
        share_stats,
        vec_backends,
    };
    Ok((lowered, dump, inspect))
}

/// Lowers one RVSDG region in its verified [`ModuleRcPlan`] topological order,
/// executing `entry_ops`, per-node `pre`/`post` RC ops, and `exit_ops`.
pub fn lower_region<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
) -> Result<Vec<SsaVal>, CodegenError> {
    lower_region_outcome(fl, rid, false).map(RegionOutcome::into_values)
}

pub(crate) fn lower_region_outcome<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    in_tail: bool,
) -> Result<RegionOutcome, CodegenError> {
    let (entry_ops, node_order, exit_ops) =
        fl.mctx.rc.region(rid).map_or_else(Default::default, |r| {
            (
                r.entry_ops.clone(),
                r.node_order.clone(),
                r.exit_ops.clone(),
            )
        });
    let region_results = fl
        .mctx
        .zir
        .regions
        .get(rid)
        .map_or(&[][..], |r| &r.results)
        .to_vec();
    let tail_nid = in_tail
        .then(|| fl.tail_loop.as_ref()?.plan.tail_node_of(rid))
        .flatten();
    let is_lambda_root = enter_lambda_frame_scope(fl, rid);
    fl.rc_ledger.enter_region(fl.mctx.zir, fl.mctx.rc, rid);
    emit_rc_ops(fl, rid, &entry_ops, None);
    emit_region_refills(fl, rid);
    for &nid in &node_order {
        let step = if tail_nid == Some(nid) {
            lower_tail_node(fl, rid, nid, &exit_ops).map(|o| matches!(o, RegionOutcome::TailJumped))
        } else {
            lower_node(fl, rid, nid).map(|()| false)
        };
        match step {
            Ok(true) => {
                fl.rc_ledger.pop_scope();
                return Ok(RegionOutcome::TailJumped);
            }
            Ok(false) => {}
            Err(err) => {
                fl.rc_ledger.pop_scope();
                return Err(err);
            }
        }
    }
    emit_region_exit_promotions(fl, rid);
    emit_rc_ops(fl, rid, &exit_ops, None);
    fl.rc_ledger.pop_scope();
    if is_lambda_root {
        drop_frame_scope_slots(fl, rid);
    }
    Ok(RegionOutcome::Value(fl.vals(&region_results)))
}

fn lower_node<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    nid: NodeId,
) -> Result<(), CodegenError> {
    let kind = fl
        .mctx
        .zir
        .nodes
        .get(nid)
        .map_or(NodeKind::Return, |n| n.kind);
    let opt = fl.mctx.opt.node(nid);
    if opt.is_dead && !matches!(kind, NodeKind::Prim(PrimOp::WriteHoleSlot)) {
        return Ok(());
    }
    if fl.mctx.record_debug
        && let Some(&sp) = fl.mctx.zir.node_spans.get(nid.index())
        && !sp.is_synthetic()
    {
        let loc = fl.mctx.alloc_srcloc(sp);
        fl.builder.set_srcloc(loc);
    }
    let inputs = fl.mctx.zir.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = fl.mctx.zir.node_outputs(nid).unwrap_or(&[]).to_vec();
    let nops = fl.mctx.rc.node(nid).cloned().unwrap_or_default();
    let is_compound = matches!(
        kind,
        NodeKind::Gamma { .. }
            | NodeKind::Theta { .. }
            | NodeKind::ElseHandle { .. }
            | NodeKind::ParBool { .. }
            | NodeKind::ParFork { .. }
            | NodeKind::DagSchedule { .. }
    );
    fl.rc_ledger
        .before_node(fl.mctx.zir, fl.mctx.rc, rid, nid, is_compound);
    emit_node_promotions(fl, nid);
    emit_rc_ops(fl, rid, &nops.pre, opt.reuse_from);
    let out_vals: Vec<SsaVal> = if let Some(alias) = opt.cse_alias {
        let (v, want) = (fl.val(alias), first_out_repr(fl, &outputs));
        vec![convert_repr(&mut fl.builder, v, want)]
    } else if let Some(scalar) = opt.const_fold {
        vec![emit_const_scalar(fl, scalar, first_out_repr(fl, &outputs))]
    } else {
        lower_node_kind(fl, rid, nid, kind, &inputs, &outputs, opt)?
    };
    for (&ovid, val) in outputs.iter().zip(out_vals) {
        let conv = convert_repr(&mut fl.builder, val, fl.mctx.opt.repr(ovid));
        fl.set_val(ovid, conv);
    }
    emit_rc_ops(fl, rid, &nops.post, None);
    fl.rc_ledger
        .after_node(fl.mctx.zir, fl.mctx.rc, rid, nid, is_compound);
    Ok(())
}

fn first_out_repr<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, outputs: &[ValueId]) -> ValRepr {
    outputs
        .first()
        .map_or(ValRepr::BoxedWord, |&v| fl.mctx.opt.repr(v))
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
    let first_repr = first_out_repr(fl, outputs);
    match kind {
        NodeKind::Const(cid) => {
            emit_const(fl, cid, outputs.first().copied(), first_repr).map(|v| vec![v])
        }
        NodeKind::Prim(op) => emit_prim(fl, nid, op, inputs, first_repr, opt).map(|v| vec![v]),
        NodeKind::Lambda { .. } => lower_lambda_node(fl, nid, inputs, opt.reuse_from),
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => emit_direct_apply(fl, nid, fid, inputs, outputs),
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => emit_indirect_apply(fl, nid, inputs, outputs, first_repr).map(|v| vec![v]),
        NodeKind::Gamma { branches } if outputs.is_empty() => {
            emit_gamma_outcome(fl, Some(nid), branches, inputs, outputs, opt, false)
                .map(RegionOutcome::into_values)
        }
        NodeKind::Gamma { branches } => emit_gamma(fl, branches, inputs, outputs, opt),
        NodeKind::Theta { body } => emit_theta(fl, body, inputs, outputs),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => emit_else_handle(fl, rid, body, arms, default_arm, inputs, outputs),
        NodeKind::ParBool {
            op,
            full_scan,
            branches,
        } => emit_par_bool(fl, nid, op, full_scan, branches, inputs, outputs),
        NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. } => {
            crate::ssa_par_fork::emit_guarded_par_fork_or_dag(fl, nid, kind, inputs, outputs)
        }
        NodeKind::PortCall { port, op } => emit_port_call(fl, port, op, inputs, outputs),
        NodeKind::LoadParam { index } => {
            let r = fl.mctx.zir.regions.get(rid);
            let pvid = r.and_then(|r| r.params.get(index as usize)).copied();
            Ok(vec![pvid.map_or(SsaVal::Unit, |v| fl.val(v))])
        }
        NodeKind::Return => Ok(Vec::new()),
    }
}
