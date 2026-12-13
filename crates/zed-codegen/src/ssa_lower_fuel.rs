//! Zero-allocation stack `@fuel(n)` runtime counter lowering for Cranelift JIT
//! and standalone AOT ELF (`design/03-04 §4.5`, `0` `unsafe`).

mod cleanup;
pub(crate) mod ledger;
mod scc;
mod trampoline;

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{AbiParam, Block, InstBuilder, MachMemFlags, Signature, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_rt::tag;
use zed_zir::{ApplyTarget, FuncId, NodeId, NodeKind, OwnershipMode, ValueId, ZirModule, ZirType};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_lower_frame::drop_all_frame_slots;
use crate::tail_call::tail_borrow::TailBorrowPlan;
use crate::tail_call::value_needs_rc;
use crate::tail_lower::tail_return_call::func_tail_sig;
use crate::tail_lower::{BorrowedLoopSlot, jump_with_results, unpack_block_results};

pub(crate) use self::cleanup::emit_fuel_shadow_inc;
pub use self::scc::FuelSccPlan;
pub(crate) use self::trampoline::{
    define_fuel_trampoline_sig, emit_post_external_direct_fuel_check, emit_post_non_scc_fuel_check,
};

/// Byte offset of the `tripped: u64` flag (`0` = active, `1` = exhausted) inside
/// the 16-byte stack fuel counter `[rem: u64, tripped: u64]`.
pub(super) const FUEL_TRIPPED_OFFSET: i32 = 8;

/// Per-function runtime `@fuel(n)` execution step budgets lowered into
/// zero-allocation native stack counters (`#fuelExhausted` on exhaustion).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FuelLimits {
    limits: FastHashMap<FuncId, u64>,
    scc_overrides: FastHashMap<FuncId, u32>,
}

impl FuelLimits {
    /// Creates an empty fuel-limit table.
    #[must_use]
    pub fn new() -> Self {
        Self {
            limits: FastHashMap::default(),
            scc_overrides: FastHashMap::default(),
        }
    }
    /// Builder-style insertion setting the runtime `@fuel(limit)` budget for `func`.
    #[must_use]
    pub fn with_limit(mut self, func: FuncId, limit: u64) -> Self {
        self.insert(func, limit);
        self
    }
    /// Attaches a canonical [`FuelSccPlan`] so every lowering tier (Pre-PE JIT,
    /// Post-PE JIT, AOT) uses the exact same fueled SCC partition even if later
    /// partial evaluation prunes statically dead branches.
    #[must_use]
    pub fn with_scc_plan(mut self, plan: &FuelSccPlan) -> Self {
        self.scc_overrides = plan.entries().collect();
        self
    }
    /// Inserts or replaces the runtime `@fuel(limit)` budget for `func` in `O(1)`.
    pub fn insert(&mut self, func: FuncId, limit: u64) {
        self.limits.insert(func, limit);
    }
    pub(crate) fn insert_if_absent(&mut self, func: FuncId, limit: u64) {
        self.limits.entry(func).or_insert(limit);
    }
    pub(crate) fn scc_overrides(&self) -> &FastHashMap<FuncId, u32> {
        &self.scc_overrides
    }
    /// Returns the configured fuel budget for `func` in `O(1)`, if any.
    #[must_use]
    pub fn limit_of(&self, func: FuncId) -> Option<u64> {
        self.limits.get(&func).copied()
    }
    /// Returns `true` when no function has an attached fuel budget.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.limits.is_empty()
    }
    /// Returns the number of functions with an attached fuel budget.
    #[must_use]
    pub fn len(&self) -> usize {
        self.limits.len()
    }
    /// Remaps all configured [`FuncId`] keys and SCC overrides through a dense
    /// tree-shaking `func_remap` table in `O(|limits| + |scc_overrides|)`.
    #[must_use]
    pub fn remap(&self, func_remap: &[Option<FuncId>]) -> Self {
        let mut limits = FastHashMap::default();
        for (&old_fid, &lim) in &self.limits {
            if let Some(new_fid) = func_remap.get(old_fid.index()).copied().flatten() {
                limits.insert(new_fid, lim);
            }
        }
        let mut scc_overrides = FastHashMap::default();
        for (&old_fid, &scc) in &self.scc_overrides {
            if let Some(new_fid) = func_remap.get(old_fid.index()).copied().flatten() {
                scc_overrides.insert(new_fid, scc);
            }
        }
        Self {
            limits,
            scc_overrides,
        }
    }
}

/// Active per-function fuel lowering state held on [`LowerModuleCtx`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct ActiveFuelCtx {
    pub(crate) func_id: FuncId,
    pub(crate) fuel_ptr: Value,
    pub(crate) needs_stack_guard: bool,
    pub(crate) fuel_shadow_mask: u64,
}

/// Widens return `EdgeFact`s of fueled functions (including all members of any
/// fueled mutual-recursion SCC and their direct call sites) to admit
/// `#fuelExhausted`, keeping `needs_rc()` invariant so `rc_plan` stays valid.
#[must_use]
pub(crate) fn widen_zir_for_fuel(zir: &ZirModule, fuel: &FuelLimits, fuel_atom: u32) -> ZirModule {
    let scc_plan = FuelSccPlan::build(zir, fuel);
    let eff = &scc_plan.effective;
    let mut patched = zir.clone();
    let atom_ty = ZirType::Atom(Some(SymId(fuel_atom)));
    for (fid, fdef) in zir.funcs.iter_enumerated() {
        if eff.limit_of(fid).is_none() {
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
            && eff.limit_of(fid).is_some()
        {
            for &ov in zir.node_outputs(nid).unwrap_or(&[]) {
                widen_value_with_atom(&mut patched, ov, &atom_ty);
            }
        }
    }
    patched
}

fn widen_value_with_atom(module: &mut ZirModule, vid: ValueId, atom_ty: &ZirType) {
    if let Some(ef) = module.edge_facts.get_mut(vid.index()) {
        match &mut ef.ty {
            ZirType::Unknown | ZirType::State(_) => {}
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
}

/// Declares companion `zed_fn_{fid}_fueled(ctx, params..., [tail_borrow_mask], fuel_ptr: I64)`
/// workers for every function configured in `fuel`.
pub(crate) fn declare_fueled_workers<M: Module>(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    fuel: &FuelLimits,
    borrow: &TailBorrowPlan,
    clif: &mut M,
) -> Result<FastHashMap<FuncId, ClifFuncId>, CodegenError> {
    let mut workers = FastHashMap::default();
    for (fid, fdef) in zir.funcs.iter_enumerated() {
        if fuel.limit_of(fid).is_none() {
            continue;
        }
        let sig = fueled_worker_sig(zir, opt, clif, fid, fdef.body, borrow);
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
    fid: FuncId,
    body: zed_zir::RegionId,
    borrow: &TailBorrowPlan,
) -> Signature {
    let mut sig = func_tail_sig(zir, opt, clif, fid, body, borrow);
    sig.params.push(AbiParam::new(types::I64));
    sig
}

/// Emits a zero-alloc fuel decrement check on the 16-byte `[rem, tripped]`
/// counter at `fuel_ptr`, branching to `(ok_blk, exhausted_blk)`.
pub(crate) fn emit_fuel_step_branch(
    builder: &mut FunctionBuilder<'_>,
    fuel_ptr: Value,
) -> (Block, Block) {
    let mf = MachMemFlags::trusted();
    let rem = builder.ins().load(types::I64, mf, fuel_ptr, 0);
    let tripped = builder
        .ins()
        .load(types::I64, mf, fuel_ptr, FUEL_TRIPPED_OFFSET);
    let is_zero = builder.ins().icmp_imm_s(IntCC::Equal, rem, 0);
    let is_trip = builder.ins().icmp_imm_s(IntCC::NotEqual, tripped, 0);
    let exhausted = builder.ins().bor(is_zero, is_trip);
    let ok_blk = builder.create_block();
    let exh_blk = builder.create_block();
    builder.ins().brif(exhausted, exh_blk, &[], ok_blk, &[]);

    builder.switch_to_block(ok_blk);
    builder.seal_block(ok_blk);
    let next_rem = builder.ins().iadd_imm_s(rem, -1);
    builder.ins().store(mf, next_rem, fuel_ptr, 0);
    (ok_blk, exh_blk)
}

pub(crate) fn mark_fuel_tripped(builder: &mut FunctionBuilder<'_>, fuel_ptr: Value) {
    let one = builder.ins().iconst(types::I64, 1);
    builder
        .ins()
        .store(MachMemFlags::trusted(), one, fuel_ptr, FUEL_TRIPPED_OFFSET);
}

/// Emits a fuel-checked intra-SCC recursive or mutually recursive direct call
/// to `worker_id`, branching immediately to live-RC early-exit cleanup on
/// pre-call OR post-call exhaustion so zero post-exhaustion work executes.
pub(crate) fn emit_fueled_self_apply<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    apply_nid: NodeId,
    worker_id: ClifFuncId,
    rest_callee: Option<FuncId>,
    mut call_args: Vec<Value>,
) -> Result<Vec<Value>, CodegenError> {
    let fuel_ptr = crate::need(fl.mctx.ext.active_fuel, "missing active fuel")?.fuel_ptr;
    let (_, exh_blk) = emit_fuel_step_branch(&mut fl.builder, fuel_ptr);

    call_args.push(fuel_ptr);
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(worker_id, fl.builder.func);
    let call = fl.builder.ins().call(callee, &call_args);
    let ok_raw = fl.builder.inst_results(call).to_vec();

    let tripped = fl.builder.ins().load(
        types::I64,
        MachMemFlags::trusted(),
        fuel_ptr,
        FUEL_TRIPPED_OFFSET,
    );
    let is_tripped = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, tripped, 0);
    let post_trip_blk = fl.builder.create_block();
    let cont_blk = fl.builder.create_block();
    fl.builder
        .ins()
        .brif(is_tripped, post_trip_blk, &[], cont_blk, &[]);

    fl.builder.switch_to_block(exh_blk);
    fl.builder.seal_block(exh_blk);
    mark_fuel_tripped(&mut fl.builder, fuel_ptr);
    cleanup::emit_apply_early_exit(fl, apply_nid, false, None);

    fl.builder.switch_to_block(post_trip_blk);
    fl.builder.seal_block(post_trip_blk);
    cleanup::emit_apply_early_exit(fl, apply_nid, true, rest_callee);

    fl.builder.switch_to_block(cont_blk);
    fl.builder.seal_block(cont_blk);
    Ok(ok_raw)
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
    mark_fuel_tripped(&mut fl.builder, af.fuel_ptr);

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
/// `header_blk`, or immediately drops carried + live outer RC values and returns
/// `#fuelExhausted` on exhaustion (never jumping to `exit_blk`).
pub(crate) fn emit_theta_fuel_backedge<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    theta_body: zed_zir::RegionId,
    backedge_blk: Block,
    header_blk: Block,
    body_params: &[ValueId],
    param_reprs: &[ValRepr],
) -> Result<(), CodegenError> {
    let fuel_ptr = crate::need(fl.mctx.ext.active_fuel, "missing active fuel")?.fuel_ptr;
    fl.builder.switch_to_block(backedge_blk);
    fl.builder.seal_block(backedge_blk);
    let next_vals = unpack_block_results(&fl.builder, backedge_blk, param_reprs)?;
    let (_, exh_blk) = emit_fuel_step_branch(&mut fl.builder, fuel_ptr);
    jump_with_results(&mut fl.builder, header_blk, &next_vals, param_reprs);

    fl.builder.switch_to_block(exh_blk);
    fl.builder.seal_block(exh_blk);
    mark_fuel_tripped(&mut fl.builder, fuel_ptr);
    cleanup::emit_theta_early_exit(fl, theta_body, body_params, &next_vals);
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
    let tripped = fl.builder.ins().load(
        types::I64,
        MachMemFlags::trusted(),
        af.fuel_ptr,
        FUEL_TRIPPED_OFFSET,
    );
    let is_tripped = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, tripped, 0);
    let trip_blk = fl.builder.create_block();
    let ok_blk = fl.builder.create_block();
    fl.builder
        .ins()
        .brif(is_tripped, trip_blk, &[], ok_blk, &[]);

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
    if af.fuel_shadow_mask != 0
        && let Some(pmask) = fl.restitute_mask
    {
        cleanup::emit_fuel_shadow_drops(fl, body, pmask, af.fuel_shadow_mask);
    }
}

pub(crate) fn emit_fuel_exhausted_return<M: Module>(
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
    for &repr in result_reprs {
        if let ValRepr::NichedPtr(s) = repr {
            let v = crate::ssa_niche_pair::niched_atom_const(fl.mctx.atoms.fuel_exhausted, s);
            ret_raw.push(fl.builder.ins().iconst(types::I64, v));
        } else {
            convert_repr(&mut fl.builder, atom_val, repr).push_values(&mut ret_raw);
        }
    }
    fl.builder.ins().return_(&ret_raw);
}

pub(crate) fn emit_dec_ssa_val<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    vid: ValueId,
    val: SsaVal,
) {
    if let SsaVal::NichedPtr(raw, _) = val {
        crate::ssa_niche_pair::emit_niched_pair_dec_rc(fl, raw);
        return;
    }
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
