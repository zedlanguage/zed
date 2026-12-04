//! Zero-allocation stack `@fuel(n)` runtime counter lowering for Cranelift JIT
//! and standalone AOT ELF (`design/03-04 §4.5`, `0` `unsafe`).

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    AbiParam, Block, InstBuilder, MachMemFlags, Signature, StackSlotData, StackSlotKind, Value,
    types,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_rt::tag;
use zed_zir::{ApplyTarget, FuncId, NodeKind, OwnershipMode, ValueId, ZirModule, ZirType};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_entry::func_specialized_sig;
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx};
use crate::ssa_lower_frame::drop_all_frame_slots;
use crate::ssa_restitute::{atom_untouched_mask, emit_maybe_masked_dec_rc};
use crate::tail_call::value_needs_rc;
use crate::tail_lower::{BorrowedLoopSlot, jump_with_results, unpack_block_results};

/// Sentinel stored in the 8-byte stack fuel counter once fuel is exhausted.
pub(crate) const FUEL_TRIPPED_SENTINEL: i64 = -1;

/// Per-function runtime `@fuel(n)` execution step budgets lowered into
/// zero-allocation native stack counters (`#fuelExhausted` on exhaustion).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FuelLimits {
    limits: Vec<(FuncId, u64)>,
}

impl FuelLimits {
    /// Creates an empty fuel-limit table.
    #[must_use]
    pub const fn new() -> Self {
        Self { limits: Vec::new() }
    }
    /// Builder-style insertion setting the runtime `@fuel(limit)` budget for `func`.
    #[must_use]
    pub fn with_limit(mut self, func: FuncId, limit: u64) -> Self {
        self.insert(func, limit);
        self
    }
    /// Inserts or replaces the runtime `@fuel(limit)` budget for `func`.
    pub fn insert(&mut self, func: FuncId, limit: u64) {
        if let Some((_, slot)) = self.limits.iter_mut().find(|(f, _)| *f == func) {
            *slot = limit;
        } else {
            self.limits.push((func, limit));
        }
    }
    /// Returns the configured fuel budget for `func`, if any.
    #[must_use]
    pub fn limit_of(&self, func: FuncId) -> Option<u64> {
        self.limits
            .iter()
            .find(|(f, _)| *f == func)
            .map(|&(_, l)| l)
    }
    /// Returns `true` when no function has an attached fuel budget.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.limits.is_empty()
    }
}

/// Active per-function fuel lowering state held on [`LowerModuleCtx`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct ActiveFuelCtx {
    pub(crate) func_id: FuncId,
    pub(crate) fuel_ptr: Value,
    pub(crate) needs_stack_guard: bool,
}

/// Widens return `EdgeFact`s of fueled functions (and their direct call sites)
/// to admit `#fuelExhausted`, keeping `needs_rc()` invariant so `rc_plan` stays valid.
#[must_use]
pub(crate) fn widen_zir_for_fuel(zir: &ZirModule, fuel: &FuelLimits, fuel_atom: u32) -> ZirModule {
    let mut patched = zir.clone();
    let atom_ty = ZirType::Atom(Some(SymId(fuel_atom)));
    for (fid, fdef) in zir.funcs.iter_enumerated() {
        if fuel.limit_of(fid).is_none() {
            continue;
        }
        if let Some(reg) = zir.regions.get(fdef.body) {
            for &rv in &reg.results {
                widen_value_with_atom(&mut patched, rv, &atom_ty);
            }
        }
    }
    for (nid, node) in zir.nodes.iter_enumerated() {
        if let NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } = node.kind
            && fuel.limit_of(fid).is_some()
        {
            for &ov in zir.node_outputs(nid).unwrap_or(&[]) {
                widen_value_with_atom(&mut patched, ov, &atom_ty);
            }
        }
    }
    patched
}

fn widen_value_with_atom(module: &mut ZirModule, vid: ValueId, atom_ty: &ZirType) {
    let Some(ef) = module.edge_facts.get_mut(vid.index()) else {
        return;
    };
    match &mut ef.ty {
        ZirType::Unknown => {}
        ZirType::Union(arms) => {
            if !arms.contains(atom_ty) {
                arms.push(atom_ty.clone());
            }
        }
        other => {
            let prev = std::mem::replace(other, ZirType::Unknown);
            *other = ZirType::Union(vec![prev, atom_ty.clone()]);
        }
    }
}

/// Declares companion `zed_fn_{fid}_fueled(ctx, params..., fuel_ptr: I64)` workers
/// for every function configured in `fuel`.
pub(crate) fn declare_fueled_workers<M: Module>(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    fuel: &FuelLimits,
    clif: &mut M,
) -> Result<FastHashMap<FuncId, ClifFuncId>, CodegenError> {
    let mut workers = FastHashMap::default();
    for (fid, fdef) in zir.funcs.iter_enumerated() {
        if fuel.limit_of(fid).is_none() {
            continue;
        }
        let sig = fueled_worker_sig(zir, opt, clif, fdef.body);
        let wid =
            clif.declare_function(&format!("zed_fn_{}_fueled", fid.0), Linkage::Local, &sig)?;
        workers.insert(fid, wid);
    }
    Ok(workers)
}

pub(crate) fn fueled_worker_sig<M: Module>(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    clif: &M,
    body: zed_zir::RegionId,
) -> Signature {
    let mut sig = func_specialized_sig(zir, opt, clif, body);
    sig.params.push(AbiParam::new(types::I64));
    sig
}

/// Defines a stack-slot fuel trampoline for `target_id` with signature `sig`
/// forwarding all arguments plus `&fuel_slot` to `worker_id`.
pub(crate) fn define_fuel_trampoline_sig<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    target_id: ClifFuncId,
    sig: Signature,
    worker_id: ClifFuncId,
    limit: u64,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    let target_cfg = mctx.clif.target_config();
    let mut ctx = mctx.clif.make_context();
    ctx.func.signature = sig;
    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, fb_ctx);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);
        let mut args = builder.block_params(entry).to_vec();
        let slot =
            builder.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, 8, 3));
        let init_v = builder
            .ins()
            .iconst(types::I64, limit.min(u64::MAX - 1) as i64);
        builder.ins().stack_store(types::I64, init_v, slot, 0);
        let fuel_ptr = builder.ins().stack_addr(types::I64, slot, 0);
        args.push(fuel_ptr);
        let wref = mctx.clif.declare_func_in_func(worker_id, builder.func);
        let call = builder.ins().call(wref, &args);
        let rets = builder.inst_results(call).to_vec();
        builder.ins().return_(&rets);
        builder.finalize(target_cfg);
    }
    mctx.clif.define_function(target_id, &mut ctx)?;
    mctx.clif.clear_context(&mut ctx);
    Ok(())
}

/// Emits a zero-alloc fuel decrement check on `fuel_ptr`, branching to
/// `(ok_blk, exhausted_blk)` and storing `FUEL_TRIPPED_SENTINEL` on exhaustion.
fn emit_fuel_step_branch(builder: &mut FunctionBuilder<'_>, fuel_ptr: Value) -> (Block, Block) {
    let rem = builder
        .ins()
        .load(types::I64, MachMemFlags::trusted(), fuel_ptr, 0);
    let is_zero = builder.ins().icmp_imm_s(IntCC::Equal, rem, 0);
    let is_trip = builder
        .ins()
        .icmp_imm_s(IntCC::Equal, rem, FUEL_TRIPPED_SENTINEL);
    let exhausted = builder.ins().bor(is_zero, is_trip);
    let ok_blk = builder.create_block();
    let exh_blk = builder.create_block();
    builder.ins().brif(exhausted, exh_blk, &[], ok_blk, &[]);

    builder.switch_to_block(ok_blk);
    builder.seal_block(ok_blk);
    let next_rem = builder.ins().iadd_imm_s(rem, -1);
    builder
        .ins()
        .store(MachMemFlags::trusted(), next_rem, fuel_ptr, 0);
    (ok_blk, exh_blk)
}

/// Emits a fuel-checked recursive direct call to `worker_id` inside a fueled function.
pub(crate) fn emit_fueled_self_apply<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    fid: FuncId,
    worker_id: ClifFuncId,
    inputs: &[ValueId],
    mut call_args: Vec<Value>,
    ret_reprs: &[ValRepr],
    call_rest_mask: Option<Value>,
) -> Result<Vec<Value>, CodegenError> {
    let fuel_ptr = crate::need(fl.mctx.ext.active_fuel, "missing active fuel")?.fuel_ptr;
    let (_, exh_blk) = emit_fuel_step_branch(&mut fl.builder, fuel_ptr);

    let merge_blk = fl.builder.create_block();
    let mut raw_tys = Vec::new();
    for &rr in ret_reprs {
        rr.push_block_types(&mut raw_tys);
    }
    for ty in raw_tys {
        fl.builder.append_block_param(merge_blk, ty);
    }

    call_args.push(fuel_ptr);
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(worker_id, fl.builder.func);
    let call = fl.builder.ins().call(callee, &call_args);
    let ok_raw: Vec<cranelift_codegen::ir::BlockArg> = fl
        .builder
        .inst_results(call)
        .iter()
        .copied()
        .map(cranelift_codegen::ir::BlockArg::Value)
        .collect();
    fl.builder.ins().jump(merge_blk, &ok_raw);

    fl.builder.switch_to_block(exh_blk);
    fl.builder.seal_block(exh_blk);
    let trip_v = fl.builder.ins().iconst(types::I64, FUEL_TRIPPED_SENTINEL);
    fl.builder
        .ins()
        .store(MachMemFlags::trusted(), trip_v, fuel_ptr, 0);
    let fuel_untouched = atom_untouched_mask(
        fl.mctx.rc,
        fid,
        inputs.len(),
        SymId(fl.mctx.atoms.fuel_exhausted),
    );
    let param_modes = fl.mctx.rc.func_params(fid).to_vec();
    for (idx, (&inp, &mode)) in inputs.iter().zip(param_modes.iter()).enumerate() {
        if mode == OwnershipMode::Owned && value_needs_rc(fl.mctx.zir, inp) {
            let guard = call_rest_mask
                .filter(|_| idx < 64 && (fuel_untouched & (1u64 << idx)) != 0)
                .map(|m| (m, idx as u32));
            emit_maybe_masked_dec_rc(fl, guard, inp);
        }
    }
    let atom_val = fuel_exhausted_word(fl);
    let mut exh_vals = Vec::with_capacity(ret_reprs.len());
    for (idx, &rr) in ret_reprs.iter().enumerate() {
        let v = if idx == 0 {
            atom_val
        } else {
            placeholder_ssa(&mut fl.builder, rr)
        };
        exh_vals.push(v);
    }
    jump_with_results(&mut fl.builder, merge_blk, &exh_vals, ret_reprs);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    Ok(fl.builder.block_params(merge_blk).to_vec())
}

/// Emits a fuel check on a self-tail-call back-edge, releasing owned/loop-owned
/// parameters and active frame-callable captures cleanly on exhaustion.
pub(crate) fn emit_fuel_tail_jump_check<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    param_count: usize,
    jump_vals: &[SsaVal],
    borrowed_slots: &[BorrowedLoopSlot],
    result_reprs: &[ValRepr],
) {
    let Some(af) = fl.mctx.ext.active_fuel else {
        return;
    };
    let (_, exh_blk) = emit_fuel_step_branch(&mut fl.builder, af.fuel_ptr);
    let cont_blk = fl.builder.create_block();
    fl.builder.ins().jump(cont_blk, &[]);

    fl.builder.switch_to_block(exh_blk);
    fl.builder.seal_block(exh_blk);
    let trip_v = fl.builder.ins().iconst(types::I64, FUEL_TRIPPED_SENTINEL);
    fl.builder
        .ins()
        .store(MachMemFlags::trusted(), trip_v, af.fuel_ptr, 0);

    let fbody = fl.mctx.zir.funcs.get(af.func_id).map(|f| f.body);
    let param_vids: Vec<ValueId> = fbody
        .and_then(|r| fl.mctx.zir.regions.get(r))
        .map_or(&[][..], |r| &r.params)
        .to_vec();
    let param_modes = fl.mctx.rc.func_params(af.func_id).to_vec();
    for (idx, (&pvid, &mode)) in param_vids.iter().zip(param_modes.iter()).enumerate() {
        if mode == OwnershipMode::Owned && value_needs_rc(fl.mctx.zir, pvid) {
            emit_dec_ssa_val(fl, pvid, jump_vals[idx]);
        }
    }
    for (slot_i, slot) in borrowed_slots.iter().enumerate() {
        if let SsaVal::Bool(flag) = jump_vals[param_count + slot_i] {
            let d_blk = fl.builder.create_block();
            let n_blk = fl.builder.create_block();
            fl.builder.ins().brif(flag, d_blk, &[], n_blk, &[]);
            fl.builder.switch_to_block(d_blk);
            fl.builder.seal_block(d_blk);
            emit_dec_ssa_val(fl, slot.param_vid, jump_vals[slot.param_idx]);
            fl.builder.ins().jump(n_blk, &[]);
            fl.builder.switch_to_block(n_blk);
            fl.builder.seal_block(n_blk);
        }
    }
    drop_all_frame_slots(fl);
    emit_fuel_exhausted_return(fl, af.needs_stack_guard, result_reprs);

    fl.builder.switch_to_block(cont_blk);
    fl.builder.seal_block(cont_blk);
}

/// Lowers a `Theta` back-edge block that decrements `@fuel(n)` before jumping to
/// `header_blk`, or drops carried RC values and jumps to `exit_blk` on exhaustion.
pub(crate) fn emit_theta_fuel_backedge<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    backedge_blk: Block,
    header_blk: Block,
    exit_blk: Block,
    body_params: &[ValueId],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
) -> Result<(), CodegenError> {
    let fuel_ptr = crate::need(fl.mctx.ext.active_fuel, "missing active fuel")?.fuel_ptr;
    fl.builder.switch_to_block(backedge_blk);
    fl.builder.seal_block(backedge_blk);
    let next_vals = unpack_block_results(&fl.builder, backedge_blk, param_reprs)?;
    let (_, exh_blk) = emit_fuel_step_branch(&mut fl.builder, fuel_ptr);
    jump_with_results(&mut fl.builder, header_blk, &next_vals, param_reprs);

    fl.builder.switch_to_block(exh_blk);
    fl.builder.seal_block(exh_blk);
    let trip_v = fl.builder.ins().iconst(types::I64, FUEL_TRIPPED_SENTINEL);
    fl.builder
        .ins()
        .store(MachMemFlags::trusted(), trip_v, fuel_ptr, 0);
    for (&pvid, &val) in body_params.iter().zip(next_vals.iter()) {
        if value_needs_rc(fl.mctx.zir, pvid) {
            emit_dec_ssa_val(fl, pvid, val);
        }
    }
    let atom_val = fuel_exhausted_word(fl);
    let mut placeholders = Vec::with_capacity(out_reprs.len());
    for (idx, &r) in out_reprs.iter().enumerate() {
        let v = if idx == 0 && r == ValRepr::BoxedWord {
            atom_val
        } else {
            placeholder_ssa(&mut fl.builder, r)
        };
        placeholders.push(v);
    }
    jump_with_results(&mut fl.builder, exit_blk, &placeholders, out_reprs);
    Ok(())
}

/// Checks whether the active fuel counter tripped before returning `results` from
/// a fueled function; if tripped, releases RC results and returns `#fuelExhausted`.
pub(crate) fn emit_fuel_return_check<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: zed_zir::RegionId,
    results: &[SsaVal],
    result_reprs: &[ValRepr],
    needs_stack_guard: bool,
) {
    let Some(af) = fl.mctx.ext.active_fuel else {
        return;
    };
    let rem = fl
        .builder
        .ins()
        .load(types::I64, MachMemFlags::trusted(), af.fuel_ptr, 0);
    let tripped = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, rem, FUEL_TRIPPED_SENTINEL);
    let trip_blk = fl.builder.create_block();
    let ok_blk = fl.builder.create_block();
    fl.builder.ins().brif(tripped, trip_blk, &[], ok_blk, &[]);

    fl.builder.switch_to_block(trip_blk);
    fl.builder.seal_block(trip_blk);
    let res_vids = fl
        .mctx
        .zir
        .regions
        .get(body)
        .map_or(&[][..], |r| &r.results)
        .to_vec();
    for (&rvid, &rval) in res_vids.iter().zip(results.iter()) {
        if value_needs_rc(fl.mctx.zir, rvid) {
            emit_dec_ssa_val(fl, rvid, rval);
        }
    }
    emit_fuel_exhausted_return(fl, needs_stack_guard, result_reprs);

    fl.builder.switch_to_block(ok_blk);
    fl.builder.seal_block(ok_blk);
}

fn emit_fuel_exhausted_return<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    needs_stack_guard: bool,
    result_reprs: &[ValRepr],
) {
    if needs_stack_guard {
        let leave = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.stack_leave, fl.builder.func);
        fl.builder.ins().call(leave, &[fl.ctx_val]);
    }
    let atom_val = fuel_exhausted_word(fl);
    let mut ret_raw = Vec::new();
    for (idx, &repr) in result_reprs.iter().enumerate() {
        let v = if idx == 0 {
            atom_val
        } else {
            placeholder_ssa(&mut fl.builder, repr)
        };
        convert_repr(&mut fl.builder, v, repr).push_values(&mut ret_raw);
    }
    fl.builder.ins().return_(&ret_raw);
}

fn emit_dec_ssa_val<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, vid: ValueId, val: SsaVal) {
    let (wt, wp) = box_to_word(&mut fl.builder, val);
    let sym = fl.mctx.share.rc_dec_sym(fl.mctx.zir, &fl.mctx.rt, vid);
    let dec = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    fl.builder.ins().call(dec, &[fl.ctx_val, wt, wp]);
}

fn fuel_exhausted_word<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>) -> SsaVal {
    let t = fl.builder.ins().iconst(types::I64, tag::ATOM as i64);
    let p = fl
        .builder
        .ins()
        .iconst(types::I64, i64::from(fl.mctx.atoms.fuel_exhausted));
    SsaVal::Word(t, p)
}

fn placeholder_ssa(builder: &mut FunctionBuilder<'_>, repr: ValRepr) -> SsaVal {
    match repr {
        ValRepr::UnboxedUnit => SsaVal::Unit,
        ValRepr::UnboxedBool => SsaVal::Bool(builder.ins().iconst(types::I8, 0)),
        ValRepr::UnboxedI64 => SsaVal::I64(builder.ins().iconst(types::I64, 0)),
        ValRepr::UnboxedF32 => SsaVal::F32(builder.ins().f32const(0.0)),
        ValRepr::UnboxedF64 => SsaVal::F64(builder.ins().f64const(0.0)),
        ValRepr::UnboxedAtom => SsaVal::Atom(builder.ins().iconst(types::I64, 0)),
        ValRepr::BoxedWord => {
            let z = builder.ins().iconst(types::I64, 0);
            SsaVal::Word(z, z)
        }
    }
}
