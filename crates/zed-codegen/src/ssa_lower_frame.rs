//! Zero-allocation stack `FrameCallable` (`RC_FRAME_IMMORTAL = u64::MAX`) and
//! single-pass Value-Hole TRMC (`BoxAllocZeroed` / `WriteHoleSlot`) Cranelift
//! SSA lowering (`design/05-01 §2.4.3`, `0` `unsafe`).

use cranelift_codegen::ir::{
    AbiParam, InstBuilder, StackSlot, StackSlotData, StackSlotKind, types,
};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{DataId, FuncId as ClifFuncId, Linkage, Module};
use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_rt::heap::RC_FRAME_IMMORTAL;
use zed_rt::{ObjTag, RcHeader, Word, tag};
use zed_zir::{
    ClosureAllocMode, ConstVal, EdgeFact, FuncId, ModuleRcPlan, NodeId, NodeKind, REFCOUNT_FRAME,
    RegionId, ShareRoots, ValueId, ValueOrigin, ZirModule, analyze_frame_callables,
};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, unbox_from_word};
use crate::closure_gen::emit_tagged_lambda_desc_addr;
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_coll::{emit_atom_wrap, emit_word_seq_alloc};
use crate::ssa_entry::func_specialized_sig;
use crate::ssa_lower::{FuncLowerCtx, LoweredModule};
use crate::ssa_lower_fuel::{FuelLimits, FuelSccPlan};
use crate::ssa_restitute::emit_unconditional_dec_rc;
use crate::tail_call::tail_borrow::{TailBorrowPlan, disable_tail_arg_lambdas};

const _: () = {
    assert!(std::mem::size_of::<RcHeader>() == 24);
    assert!(std::mem::offset_of!(RcHeader, refcount) == 0);
    assert!(std::mem::offset_of!(RcHeader, tag) == 8);
    assert!(std::mem::offset_of!(RcHeader, aux) == 9);
    assert!(std::mem::offset_of!(RcHeader, flags) == 10);
    assert!(std::mem::offset_of!(RcHeader, len) == 12);
    assert!(std::mem::offset_of!(RcHeader, cap) == 16);
    assert!(std::mem::offset_of!(RcHeader, reserved) == 20);
    assert!(std::mem::size_of::<Word>() == 16);
    assert!(RC_FRAME_IMMORTAL == u64::MAX);
    assert!(REFCOUNT_FRAME as u64 == RC_FRAME_IMMORTAL);
};

/// Module-wide index of non-escaping `NodeKind::Lambda` nodes eligible for
/// zero-allocation stack `FrameCallable` lowering.
#[derive(Clone, Debug, Default)]
pub(crate) struct FrameLowerIndex {
    is_frame: Vec<bool>,
    pub(crate) lowered_count: usize,
}

impl FrameLowerIndex {
    pub(crate) fn build(
        zir: &ZirModule,
        rc: &ModuleRcPlan,
        opt: &ModuleOptPlan,
        fuel_scc: &FuelSccPlan,
        borrow: &TailBorrowPlan,
    ) -> Self {
        let mut is_frame = vec![false; zir.nodes.len()];
        if let Ok((_, sites)) = analyze_frame_callables(zir) {
            for site in sites {
                if site.alloc_mode != ClosureAllocMode::FrameCallable
                    || site.refcount_sentinel != Some(REFCOUNT_FRAME)
                {
                    continue;
                }
                let ok_shape = zir.nodes.get(site.lambda_node).is_some_and(|n| {
                    matches!(
                        n.kind,
                        NodeKind::Lambda { param_count, .. } if param_count <= u32::from(u16::MAX)
                    )
                }) && zir.node_inputs(site.lambda_node).is_some_and(|ins| {
                    ins.len()
                        .checked_mul(16)
                        .and_then(|b| b.checked_add(40))
                        .is_some_and(|b| i32::try_from(b).is_ok())
                });
                if ok_shape && let Some(slot) = is_frame.get_mut(site.lambda_node.index()) {
                    *slot = true;
                }
            }
        }
        disable_tail_arg_lambdas(zir, rc, opt, fuel_scc, borrow, &mut is_frame);
        Self {
            is_frame,
            lowered_count: 0,
        }
    }

    #[inline]
    pub(crate) fn is_frame_callable(&self, nid: NodeId) -> bool {
        self.is_frame.get(nid.index()).copied().unwrap_or(false)
    }
}

/// Appends every direct child region (`Gamma`, `Theta`, `ElseHandle`) of `kind` to `out`.
pub(crate) fn push_child_regions(zir: &ZirModule, kind: NodeKind, out: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            out.extend_from_slice(zir.gamma_branches(branches).unwrap_or(&[]));
        }
        NodeKind::Theta { body } => out.push(body),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            out.push(body);
            for arm in zir.else_arms(arms).unwrap_or(&[]) {
                out.push(arm.handler);
            }
            out.extend(default_arm);
        }
        _ => {}
    }
}

/// Declares `zed_fn_{fid}_rest_fueled(ctx, params..., restitute_mask, fuel_ptr)` workers
/// for every restituted function with an active `@fuel(n)` budget.
pub(crate) fn declare_fueled_rest_workers<M: Module>(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    rest_funcs: &FastHashMap<FuncId, ClifFuncId>,
    fuel: &FuelLimits,
    clif: &mut M,
) -> Result<FastHashMap<FuncId, ClifFuncId>, CodegenError> {
    let mut workers = FastHashMap::default();
    for (fid, fdef) in zir.funcs.iter_enumerated() {
        if !rest_funcs.contains_key(&fid) || fuel.limit_of(fid).is_none() {
            continue;
        }
        let mut sig = func_specialized_sig(zir, opt, clif, fdef.body);
        sig.params.push(AbiParam::new(types::I64));
        sig.params.push(AbiParam::new(types::I64));
        let wid = clif.declare_function(
            &format!("zed_fn_{}_rest_fueled", fid.0),
            Linkage::Local,
            &sig,
        )?;
        workers.insert(fid, wid);
    }
    Ok(workers)
}

/// Pre-allocated per-function stack slots for `FrameCallable` closures whose
/// captured values require RC drops at their owning scope exit.
#[derive(Clone, Debug, Default)]
pub(crate) struct FuncFrameSlots {
    slot_by_node: FastHashMap<NodeId, (StackSlot, usize)>,
    slots_by_scope: std::collections::BTreeMap<RegionId, Vec<(StackSlot, usize)>>,
}

impl FuncFrameSlots {
    pub(crate) fn clear(&mut self) {
        self.slot_by_node.clear();
        self.slots_by_scope.clear();
    }

    pub(crate) fn prepare_for_root(
        &mut self,
        zir: &ZirModule,
        frame_index: &FrameLowerIndex,
        root_rid: RegionId,
        inline_par_bool: bool,
        builder: &mut FunctionBuilder<'_>,
    ) {
        self.clear();
        let mut work = vec![(root_rid, root_rid)];
        while let Some((rid, scope_rid)) = work.pop() {
            let Some(reg) = zir.regions.get(rid) else {
                continue;
            };
            for &nid in &reg.nodes {
                let Some(node) = zir.nodes.get(nid) else {
                    continue;
                };
                match node.kind {
                    NodeKind::Lambda { .. } if frame_index.is_frame_callable(nid) => {
                        self.alloc_frame_slot_if_rc(zir, nid, scope_rid, builder);
                    }
                    other => push_frame_children(zir, other, scope_rid, inline_par_bool, &mut work),
                }
            }
        }
    }

    fn alloc_frame_slot_if_rc(
        &mut self,
        zir: &ZirModule,
        nid: NodeId,
        scope_rid: RegionId,
        builder: &mut FunctionBuilder<'_>,
    ) {
        let inputs = zir.node_inputs(nid).unwrap_or(&[]);
        if inputs
            .iter()
            .any(|&v| zir.edge_fact(v).is_none_or(EdgeFact::needs_rc))
        {
            let bytes = (32 + inputs.len() * 16) as u32;
            let slot = builder.create_sized_stack_slot(StackSlotData::new(
                StackSlotKind::ExplicitSlot,
                bytes,
                3,
            ));
            self.slot_by_node.insert(nid, (slot, inputs.len()));
            self.slots_by_scope
                .entry(scope_rid)
                .or_default()
                .push((slot, inputs.len()));
        }
    }

    pub(crate) fn slot_for(&self, nid: NodeId) -> Option<StackSlot> {
        self.slot_by_node.get(&nid).map(|&(slot, _)| slot)
    }

    pub(crate) fn init_scope_slots(&self, builder: &mut FunctionBuilder<'_>, scope_rid: RegionId) {
        let Some(slots) = self.slots_by_scope.get(&scope_rid) else {
            return;
        };
        let zero = builder.ins().iconst(types::I64, 0);
        for &(slot, cap_count) in slots {
            zero_capture_words(builder, slot, cap_count, zero);
        }
    }

    pub(crate) fn scope_slots(&self, scope_rid: RegionId) -> Vec<(StackSlot, usize)> {
        self.slots_by_scope
            .get(&scope_rid)
            .cloned()
            .unwrap_or_default()
    }

    pub(crate) fn all_slots(&self) -> Vec<(StackSlot, usize)> {
        let mut out = Vec::new();
        for slots in self.slots_by_scope.values() {
            out.extend_from_slice(slots);
        }
        out
    }
}

fn push_frame_children(
    zir: &ZirModule,
    kind: NodeKind,
    scope_rid: RegionId,
    inline_par_bool: bool,
    work: &mut Vec<(RegionId, RegionId)>,
) {
    match kind {
        NodeKind::Gamma { branches }
        | NodeKind::ParFork {
            fork_mode: zed_zir::ForkMode::Inline | zed_zir::ForkMode::Guarded,
            branches,
            ..
        }
        | NodeKind::DagSchedule {
            fork_mode: zed_zir::ForkMode::Inline | zed_zir::ForkMode::Guarded,
            chunks: branches,
            ..
        } => {
            work.extend(
                zir.gamma_branches(branches)
                    .unwrap_or(&[])
                    .iter()
                    .map(|&br| (br, scope_rid)),
            );
        }
        NodeKind::ParBool {
            full_scan,
            branches,
            ..
        } if full_scan || inline_par_bool => {
            work.extend(
                zir.par_bool_branches(branches)
                    .unwrap_or(&[])
                    .iter()
                    .map(|&br| (br, scope_rid)),
            );
        }
        NodeKind::Theta { body } => work.push((body, body)),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            work.push((body, scope_rid));
            for arm in zir.else_arms(arms).unwrap_or(&[]) {
                work.push((arm.handler, scope_rid));
            }
            if let Some(def) = default_arm {
                work.push((def, scope_rid));
            }
        }
        _ => {}
    }
}

fn zero_capture_words(
    builder: &mut FunctionBuilder<'_>,
    slot: StackSlot,
    cap_count: usize,
    zero: cranelift_codegen::ir::Value,
) {
    for i in 0..cap_count {
        let off = (32 + i * 16) as i32;
        builder.ins().stack_store(types::I64, zero, slot, off);
        builder.ins().stack_store(types::I64, zero, slot, off + 8);
    }
}

/// Drops and re-zeroes every RC-capture `FrameCallable` stack slot owned by `scope_rid`.
pub(crate) fn drop_frame_scope_slots<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    scope_rid: RegionId,
) {
    let slots = fl.mctx.ext.active_frame_slots.scope_slots(scope_rid);
    emit_drop_frame_slot_list(fl, &slots);
}

/// Drops and re-zeroes every active RC-capture `FrameCallable` stack slot in the function.
pub(crate) fn drop_all_frame_slots<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>) {
    let slots = fl.mctx.ext.active_frame_slots.all_slots();
    emit_drop_frame_slot_list(fl, &slots);
}

fn emit_drop_frame_slot_list<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    slots: &[(StackSlot, usize)],
) {
    if slots.is_empty() {
        return;
    }
    let drop_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.drop_words, fl.builder.func);
    let zero = fl.builder.ins().iconst(types::I64, 0);
    for &(slot, cap_count) in slots {
        let cap_ptr = fl.builder.ins().stack_addr(types::I64, slot, 32);
        let cap_len = fl.builder.ins().iconst(types::I64, cap_count as i64);
        fl.builder
            .ins()
            .call(drop_fn, &[fl.ctx_val, cap_ptr, cap_len]);
        zero_capture_words(&mut fl.builder, slot, cap_count, zero);
    }
}

/// Lowers a proven non-escaping `FrameCallable` `NodeKind::Lambda` directly onto
/// a stack slot carrying `[RcHeader(RC_FRAME_IMMORTAL) | fn_ptr | captures]` with
/// **zero heap allocation**.
pub(crate) fn emit_frame_callable_alloc<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    captures: &[ValueId],
    reuse_from: Option<ValueId>,
) -> Result<SsaVal, CodegenError> {
    if let Some(old_vid) = reuse_from {
        emit_unconditional_dec_rc(fl, old_vid);
    }
    let meta = *crate::need(fl.mctx.lambdas.get(&nid), "missing lambda meta")?;
    let cap_count = captures.len();
    let slot = if let Some(slot) = fl.mctx.ext.active_frame_slots.slot_for(nid) {
        slot
    } else {
        let bytes = (32 + cap_count * 16) as u32;
        fl.builder.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            bytes,
            3,
        ))
    };

    let immortal = fl
        .builder
        .ins()
        .iconst(types::I64, RC_FRAME_IMMORTAL as i64);
    let hdr_mid = u64::from(ObjTag::Closure as u8)
        | (u64::from(meta.param_count as u16) << 16)
        | (u64::from(cap_count as u32) << 32);
    let hdr_hi = u64::from(cap_count as u32);
    let mid_v = fl.builder.ins().iconst(types::I64, hdr_mid as i64);
    let hi_v = fl.builder.ins().iconst(types::I64, hdr_hi as i64);

    fl.builder.ins().stack_store(types::I64, immortal, slot, 0);
    fl.builder.ins().stack_store(types::I64, mid_v, slot, 8);
    fl.builder.ins().stack_store(types::I64, hi_v, slot, 16);

    let fn_addr = emit_tagged_lambda_desc_addr(fl, meta.desc_id);
    fl.builder.ins().stack_store(types::I64, fn_addr, slot, 24);

    for (idx, &cap_vid) in captures.iter().enumerate() {
        let cap_v = fl.val(cap_vid);
        let (ct, cp) = box_to_word(&mut fl.builder, cap_v);
        let off = (32 + idx * 16) as i32;
        fl.builder.ins().stack_store(types::I64, ct, slot, off);
        fl.builder.ins().stack_store(types::I64, cp, slot, off + 8);
    }

    fl.mctx.ext.frame_index.lowered_count += 1;
    let tag_v = fl.builder.ins().iconst(types::I64, tag::HEAP_PTR as i64);
    let ptr_v = fl.builder.ins().stack_addr(types::I64, slot, 0);
    Ok(SsaVal::Word(tag_v, ptr_v))
}

/// Lowers `PrimOp::BoxAllocZeroed(desc, fields...)` into Perceus reuse-aware
/// `Tuple`, `Array`, or `AtomPayload` allocation (pre-validated by `trmc_validate`).
pub(crate) fn emit_box_alloc_zeroed<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    reuse_from: Option<ValueId>,
) -> Result<SsaVal, CodegenError> {
    let (&desc_vid, fields) = crate::need(inputs.split_first(), "BoxAllocZeroed missing desc")?;
    let desc_node = fl
        .mctx
        .zir
        .values
        .get(desc_vid)
        .and_then(|vd| match vd.origin {
            ValueOrigin::NodeOutput { node, index: 0 } => fl.mctx.zir.nodes.get(node),
            _ => None,
        });
    let desc_const = desc_node
        .and_then(|n| match n.kind {
            NodeKind::Const(cid) => fl.mctx.zir.const_val(cid),
            _ => None,
        })
        .cloned();
    let val = match desc_const {
        Some(ConstVal::Int(n)) if n.is_zero() => {
            Some(emit_word_seq_alloc(fl, fields, reuse_from, true))
        }
        Some(ConstVal::Int(n)) if n.to_i64() == Some(1) => {
            Some(emit_word_seq_alloc(fl, fields, reuse_from, false))
        }
        Some(ConstVal::Atom(sym)) if fields.len() == 1 => {
            Some(emit_atom_wrap(fl, sym.0, fields, reuse_from))
        }
        _ => None,
    };
    crate::need(val, "invalid BoxAllocZeroed descriptor or arity")
}

/// Lowers `PrimOp::WriteHoleSlot(hole_cell, slot_idx, child_val) -> ()`.
pub(crate) fn emit_write_hole_slot<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Result<SsaVal, CodegenError> {
    let (cell_vid, idx_vid, val_vid) = crate::need(
        (inputs.len() == 3).then(|| (inputs[0], inputs[1], inputs[2])),
        "WriteHoleSlot expected 3 inputs",
    )?;
    let (cv, iv, vv) = (fl.val(cell_vid), fl.val(idx_vid), fl.val(val_vid));
    let (ht, hp) = box_to_word(&mut fl.builder, cv);
    let (it, ip) = box_to_word(&mut fl.builder, iv);
    let (vt, vp) = box_to_word(&mut fl.builder, vv);
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.write_hole_slot, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, ht, hp, it, ip, vt, vp]);
    let (rt, rp) = {
        let res = fl.builder.inst_results(call);
        (res[0], res[1])
    };
    Ok(unbox_from_word(&mut fl.builder, out_repr, rt, rp))
}

#[derive(Default)]
pub(crate) struct LowerOpts<'a> {
    pub(crate) atoms_ptr: i64,
    pub(crate) atoms_data: Option<DataId>,
    pub(crate) names: Option<&'a Interner>,
    pub(crate) record_debug: bool,
    pub(crate) capture_clif: bool,
    pub(crate) share_roots: Option<&'a ShareRoots>,
    pub(crate) strict_share: bool,
    pub(crate) inspect: Option<crate::code_inspect::InspectCapture>,
    pub(crate) fuel_limits: Option<&'a FuelLimits>,
    pub(crate) backends: Option<&'a crate::ssa_vec_backends::BackendKernelBundle>,
    pub(crate) par_lowering: crate::strategy::ParLowering,
}

pub(crate) type LowerInnerOut = (
    LoweredModule,
    String,
    Option<crate::code_inspect::InspectCapture>,
);
