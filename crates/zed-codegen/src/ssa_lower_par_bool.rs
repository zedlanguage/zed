//! Native Cranelift JIT and AOT lowering for flat N-ary [`NodeKind::ParBool`]
//! (`&&&` / `|||`) nodes (`design/03-02 §2.6`).
//!
//! - **`full_scan == true` (`@cryptosafe`):** Lowers every operand branch eagerly
//!   inline with zero short-circuit branches. Pure `UnboxedBool` operands reduce
//!   through branchless `band` / `bor`; atom-admitting operands combine through
//!   `zed_rt_par_bool_combine_full_scan` with full Perceus cleanup.
//! - **`full_scan == false` (temporal short-circuit):** Outlines each branch into
//!   a local C-ABI thunk `zed_par_bool_{nid}_{i}(ctx, env_ptr, cancel_ptr) -> Word`,
//!   executes all lanes concurrently via `zed_rt_par_bool_run` (`CancelGroup` +
//!   `HeartbeatScheduler`), and checks cooperative cancellation at thunk entry,
//!   `Theta` back-edges, and `zed_rt_stack_enter` frames (`live_objects() == 0`).
//!   Sub-`tau_fork` nodes (pure unboxed-`Bool`, static absorbing prefixes, or
//!   single-active-lane expressions) lower strictly inline in registers with
//!   zero thunks and zero heap allocation.

#![forbid(unsafe_code)]

#[path = "ssa_lower_par_bool_inline.rs"]
mod inline;

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    InstBuilder, MachMemFlags, SourceLoc, StackSlotData, StackSlotKind, Value, types,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_rt::abi::PAR_BOOL_CANCELLED_ATOM;
use zed_rt::tag;
use zed_span::Span;
use zed_zir::{
    IdSpan, NodeId, NodeKind, ParBoolOp, RegionId, ValueId, ZirModule,
    collect_branch_outer_captures,
};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, make_sig, unbox_from_word};
use crate::closure_gen::pack_words_to_slot;
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx, lower_region};
use crate::ssa_lower_frame::drop_frame_scope_slots;
use crate::ssa_par_fork::collect_cryptosafe_regions;
use crate::strategy::ParLowering;

#[derive(Clone, Debug)]
pub(crate) struct ParBoolLaneMeta {
    pub(crate) branch: RegionId,
    pub(crate) clif_id: ClifFuncId,
    pub(crate) outer_bindings: Vec<(usize, ValueId)>,
}

#[derive(Clone, Debug)]
pub(crate) struct ParBoolMeta {
    pub(crate) node: NodeId,
    pub(crate) lanes: Vec<ParBoolLaneMeta>,
    pub(crate) env_values: Vec<ValueId>,
    pub(crate) fwd_len: usize,
}

/// Module-wide `ParBool` thunk registry and active cancellation-flag pointer.
#[derive(Default)]
pub(crate) struct ParBoolLowerState {
    pub(crate) list: Vec<ParBoolMeta>,
    pub(crate) by_node: FastHashMap<NodeId, usize>,
    pub(crate) has_par_bool: bool,
    pub(crate) active_cancel_flag: Option<Value>,
    pub(crate) par_fork: crate::par_fork::ParForkLowerState,
    /// Active parallel-construct lowering policy (`SerialInline` lowers every
    /// `ParBool`, `ParFork`, `DagSchedule`, and `ParFold` with zero scheduler calls).
    pub(crate) policy: ParLowering,
}

/// Discovers every parallel (`full_scan == false`) `NodeKind::ParBool` in `zir`
/// that still needs concurrent lanes and declares local Cranelift branch thunks
/// `zed_par_bool_{nid}_{i}`. Pure unboxed-`Bool`, `@cryptosafe`, static-absorbing,
/// and single-active-lane nodes lower inline in registers and get no thunks.
pub(crate) fn declare_par_bool_thunks<M: Module>(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    clif: &mut M,
    policy: ParLowering,
) -> Result<ParBoolLowerState, CodegenError> {
    let sig = make_sig(
        clif,
        &[types::I64, types::I64, types::I64],
        &[types::I64, types::I64],
    );
    let mut state = ParBoolLowerState {
        policy,
        ..ParBoolLowerState::default()
    };
    let serial = policy.is_serial();
    let cs_regions = collect_cryptosafe_regions(zir);
    for (nid, node) in zir.nodes.iter_enumerated().filter(|_| !serial) {
        let NodeKind::ParBool {
            op,
            full_scan: false,
            branches,
        } = node.kind
        else {
            continue;
        };
        let br_ids = zir.par_bool_branches(branches).unwrap_or(&[]);
        let in_cs = cs_regions.contains(&node.region);
        if is_inline_par_bool(zir, opt, nid, op, br_ids, in_cs) {
            continue;
        }
        state.has_par_bool = true;
        let fwd_ins = zir.node_inputs(nid).unwrap_or(&[]);
        let mut env_values: Vec<ValueId> = fwd_ins.to_vec();
        let mut slot_of: FastHashMap<ValueId, usize> = FastHashMap::default();
        for (idx, &vid) in env_values.iter().enumerate() {
            slot_of.entry(vid).or_insert(idx);
        }
        let mut lanes = Vec::with_capacity(br_ids.len());
        for (lane_idx, &br_rid) in br_ids.iter().enumerate() {
            let outer = collect_branch_outer_captures(zir, br_rid);
            let mut outer_bindings = Vec::with_capacity(outer.len());
            for vid in outer {
                let slot = *slot_of.entry(vid).or_insert_with(|| {
                    let next = env_values.len();
                    env_values.push(vid);
                    next
                });
                outer_bindings.push((slot, vid));
            }
            let name = format!("zed_par_bool_{}_{}", nid.0, lane_idx);
            let clif_id = clif.declare_function(&name, Linkage::Local, &sig)?;
            lanes.push(ParBoolLaneMeta {
                branch: br_rid,
                clif_id,
                outer_bindings,
            });
        }
        let meta_idx = state.list.len();
        state.by_node.insert(nid, meta_idx);
        state.list.push(ParBoolMeta {
            node: nid,
            lanes,
            env_values,
            fwd_len: fwd_ins.len(),
        });
    }
    state.par_fork = crate::par_fork::declare_par_fork_thunks(zir, clif, policy)?;
    if !state.par_fork.forks.is_empty() || !state.par_fork.dags.is_empty() {
        state.has_par_bool = true;
    }
    Ok(state)
}

/// Returns `true` when the `ParBool` at `nid` lowers strictly inline without
/// outlining parallel thunks: `@cryptosafe` scopes, `<= 1` branch, taint-proven
/// unboxed-`Bool` output, static absorbing leading prefix (`false &&& _`,
/// `true ||| _`), or at most one non-identity branch.
fn is_inline_par_bool(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    nid: NodeId,
    op: ParBoolOp,
    br_ids: &[RegionId],
    in_cs: bool,
) -> bool {
    if in_cs || br_ids.len() <= 1 {
        return true;
    }
    let unboxed = zir
        .node_outputs(nid)
        .and_then(|o| o.first())
        .is_some_and(|&v| opt.repr(v) == ValRepr::UnboxedBool);
    unboxed
        || inline::static_absorbing_prefix_value(zir, op, br_ids).is_some()
        || inline::has_single_non_identity_branch(zir, op, br_ids)
}

/// Defines every declared Cranelift `ParBool` branch thunk in `mctx`.
pub(crate) fn define_par_bool_thunks<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    let metas = mctx.par_bool.list.clone();
    for meta in &metas {
        for (lane_idx, lane) in meta.lanes.iter().enumerate() {
            mctx.ext.clear_func();
            define_one_par_bool_thunk(mctx, meta, lane_idx, lane, fb_ctx)?;
        }
    }
    crate::par_fork::define_par_fork_thunks(mctx, fb_ctx)?;
    Ok(())
}

fn define_one_par_bool_thunk<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: &ParBoolMeta,
    lane_idx: usize,
    lane: &ParBoolLaneMeta,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    let br_params = crate::need(
        mctx.zir.regions.get(lane.branch),
        "missing par_bool branch region",
    )?
    .params
    .clone();
    let span = mctx
        .zir
        .node_spans
        .get(meta.node.index())
        .copied()
        .unwrap_or_else(Span::synthetic);
    let init_loc = if mctx.record_debug {
        mctx.alloc_srcloc(span)
    } else {
        SourceLoc::default()
    };
    let target_cfg = mctx.clif.target_config();
    let mut ctx = mctx.clif.make_context();
    ctx.func.signature = make_sig(
        mctx.clif,
        &[types::I64, types::I64, types::I64],
        &[types::I64, types::I64],
    );

    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, fb_ctx);
        builder.set_srcloc(init_loc);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);

        let params = builder.block_params(entry).to_vec();
        let (ctx_val, env_ptr, cancel_ptr) = (params[0], params[1], params[2]);
        emit_entry_cancel_check(&mut builder, cancel_ptr);

        let val_map = load_thunk_env(mctx, &mut builder, meta, lane, &br_params, env_ptr);
        mctx.ext.active_frame_slots.prepare_for_root(
            mctx.zir,
            &mctx.ext.frame_index,
            lane.branch,
            false,
            &mut builder,
        );
        mctx.ext
            .active_frame_slots
            .init_scope_slots(&mut builder, lane.branch);
        mctx.par_bool.active_cancel_flag = Some(cancel_ptr);

        let fl = FuncLowerCtx {
            mctx,
            builder,
            ctx_val,
            val_map,
            tail_loop: None,
            restitute_mask: None,
            rc_ledger: crate::ssa_lower_fuel::ledger::FuelRcLedger::new(false),
        };
        finish_thunk_body(fl, lane.branch, target_cfg)?;
    }

    mctx.clif.define_function(lane.clif_id, &mut ctx)?;
    mctx.record_compiled_debug(
        lane.clif_id,
        format!("zed_par_bool_{}_{}", meta.node.0, lane_idx),
        span,
        &ctx,
    );
    mctx.clif.clear_context(&mut ctx);
    Ok(())
}

pub(crate) fn emit_entry_cancel_check(builder: &mut FunctionBuilder<'_>, cancel_ptr: Value) {
    let flag = builder
        .ins()
        .load(types::I8, MachMemFlags::trusted(), cancel_ptr, 0);
    let is_cancelled = builder.ins().icmp_imm_s(IntCC::NotEqual, flag, 0);
    let cancelled_blk = builder.create_block();
    let run_blk = builder.create_block();
    builder
        .ins()
        .brif(is_cancelled, cancelled_blk, &[], run_blk, &[]);

    builder.switch_to_block(cancelled_blk);
    builder.seal_block(cancelled_blk);
    let ct = builder.ins().iconst(types::I64, tag::ATOM as i64);
    let cp = builder
        .ins()
        .iconst(types::I64, i64::from(PAR_BOOL_CANCELLED_ATOM));
    builder.ins().return_(&[ct, cp]);

    builder.switch_to_block(run_blk);
    builder.seal_block(run_blk);
}

fn load_thunk_env<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    meta: &ParBoolMeta,
    lane: &ParBoolLaneMeta,
    br_params: &[ValueId],
    env_ptr: Value,
) -> crate::ssa_ctrl_branch::FuncValMap {
    let mut val_map = mctx.take_val_map();
    let mf = MachMemFlags::trusted();
    for (slot_idx, &pvid) in br_params.iter().take(meta.fwd_len).enumerate() {
        let off = (slot_idx * 16) as i32;
        let wt = builder.ins().load(types::I64, mf, env_ptr, off);
        let wp = builder.ins().load(types::I64, mf, env_ptr, off + 8);
        let repr = mctx.opt.repr(pvid);
        val_map.insert(pvid, unbox_from_word(builder, repr, wt, wp));
    }
    for &(slot_idx, vid) in &lane.outer_bindings {
        let off = (slot_idx * 16) as i32;
        let wt = builder.ins().load(types::I64, mf, env_ptr, off);
        let wp = builder.ins().load(types::I64, mf, env_ptr, off + 8);
        let repr = mctx.opt.repr(vid);
        val_map.insert(vid, unbox_from_word(builder, repr, wt, wp));
    }
    val_map
}

fn finish_thunk_body<M: Module>(
    mut fl: FuncLowerCtx<'_, '_, M>,
    branch: RegionId,
    target_cfg: cranelift_codegen::isa::TargetFrontendConfig,
) -> Result<(), CodegenError> {
    let res = lower_region(&mut fl, branch);
    fl.mctx.par_bool.active_cancel_flag = None;
    let results = match res {
        Ok(r) => r,
        Err(err) => {
            let val_map = fl.val_map;
            fl.mctx.return_val_map(val_map);
            return Err(err);
        }
    };
    drop_frame_scope_slots(&mut fl, branch);
    let ret_val = results.first().copied().unwrap_or(SsaVal::Unit);
    let (rt, rp) = box_to_word(&mut fl.builder, ret_val);
    fl.builder.ins().return_(&[rt, rp]);
    fl.builder.finalize(target_cfg);
    let val_map = fl.val_map;
    fl.mctx.return_val_map(val_map);
    Ok(())
}

/// Lowers `NodeKind::ParBool` inline branch-free (`full_scan == true` or
/// `@cryptosafe`), inline short-circuiting (`active_fuel.is_some()`, pure
/// unboxed-`Bool`, or sub-`tau_fork`), or via `zed_rt_par_bool_run` over
/// outlined `CancelGroup` thunks.
pub(crate) fn emit_par_bool<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    op: ParBoolOp,
    full_scan: bool,
    branches: IdSpan,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    let out_repr = outputs
        .first()
        .map_or(ValRepr::BoxedWord, |&v| fl.mctx.opt.repr(v));
    let in_cs = fl
        .mctx
        .ext
        .active_func_id
        .is_some_and(|fid| fl.mctx.zir.is_cryptosafe_func(fid));
    if full_scan || in_cs {
        return inline::emit_par_bool_full_scan(fl, op, branches, inputs, out_repr);
    }
    let declared = fl.mctx.par_bool.by_node.get(&nid).copied();
    let Some(meta_idx) = declared.filter(|_| fl.mctx.ext.active_fuel.is_none()) else {
        return inline::emit_par_bool_fueled_short_circuit(fl, op, branches, inputs, out_repr);
    };
    let meta = fl.mctx.par_bool.list[meta_idx].clone();
    let env_vals = fl.vals(&meta.env_values);
    let (env_ptr, env_len) = pack_words_to_slot(&mut fl.builder, &env_vals);
    let k = meta.lanes.len();
    let lanes_slot = fl.builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        (k * 8) as u32,
        3,
    ));
    for (idx, lane) in meta.lanes.iter().enumerate() {
        let fref = fl
            .mctx
            .clif
            .declare_func_in_func(lane.clif_id, fl.builder.func);
        let faddr = fl.builder.ins().func_addr(types::I64, fref);
        fl.builder
            .ins()
            .stack_store(types::I64, faddr, lanes_slot, (idx * 8) as i32);
    }
    let lanes_ptr = fl.builder.ins().stack_addr(types::I64, lanes_slot, 0);
    let lane_count = fl.builder.ins().iconst(types::I64, k as i64);
    let op_val = fl.builder.ins().iconst(types::I8, i64::from(op.to_tag()));
    let run_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.par_bool_run, fl.builder.func);
    let call = fl.builder.ins().call(
        run_fn,
        &[fl.ctx_val, op_val, lanes_ptr, lane_count, env_ptr, env_len],
    );
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    let out_val = unbox_from_word(&mut fl.builder, out_repr, rt, rp);
    Ok(vec![out_val])
}

/// Cooperatively forces a `Theta` loop's continue predicate to `false` when the
/// current execution lane has been cancelled by a winning `ParBool` sibling.
///
/// Emits **zero instructions** in modules without parallel `ParBool` nodes.
pub(crate) fn mask_theta_cond_for_cancel<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    cond_val: SsaVal,
) -> SsaVal {
    let flag = if let Some(cancel_ptr) = fl.mctx.par_bool.active_cancel_flag {
        fl.builder
            .ins()
            .load(types::I8, MachMemFlags::trusted(), cancel_ptr, 0)
    } else if fl.mctx.par_bool.has_par_bool {
        let check_fn = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.ctx_is_cancelled, fl.builder.func);
        let call = fl.builder.ins().call(check_fn, &[fl.ctx_val]);
        fl.builder.inst_results(call)[0]
    } else {
        return cond_val;
    };
    let is_cancelled = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, flag, 0);
    match cond_val {
        SsaVal::Bool(b) => {
            let zero = fl.builder.ins().iconst(types::I8, 0);
            SsaVal::Bool(fl.builder.ins().select(is_cancelled, zero, b))
        }
        SsaVal::Word(t, p) => {
            let is_bool = fl
                .builder
                .ins()
                .icmp_imm_s(IntCC::Equal, t, tag::BOOL as i64);
            let is_true = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, p, 0);
            let bool_true = fl.builder.ins().band(is_bool, is_true);
            let stop_now = fl.builder.ins().band(is_cancelled, bool_true);
            let zero = fl.builder.ins().iconst(types::I64, 0);
            let mp = fl.builder.ins().select(stop_now, zero, p);
            SsaVal::Word(t, mp)
        }
        other => other,
    }
}

#[cfg(test)]
#[test]
fn par_bool_parallel_thunk_outer_capture_and_cancel_gates() {
    use crate::{JitConfig, JitModule};
    use std::slice::from_ref as sr;
    use zed_intern::SymId as S;
    use zed_rt::{OwnedWord, RtContext, Word};
    use zed_zir::RegionKind::{ParBoolBranch as Pb, ThetaBody as Tb};
    use zed_zir::{ConstVal::Bool, EdgeFact as Ef, ModuleBuilder as Mb, ParamSpec as Ps, ZirType};
    let sp = zed_span::Span::synthetic();
    let (bf, unk) = (Ef::typed(ZirType::Bool), Ef::unknown());
    let (u, v) = (Ps::new(unk.clone()), Ps::new(bf.clone()));
    let th = |b: &mut Mb, r, x, c, f: &Ef| {
        let (t, tp) = b.create_region(Tb, &[Ps::new(f.clone())]).expect("t");
        b.set_region_results(t, &[c, tp[0]]).expect("r");
        let o = b.emit_theta(r, t, &[x], sr(f), sp).expect("e").1[0];
        b.set_region_results(r, &[o]).expect("r");
    };
    let mut b = Mb::new();
    let ps2 = [u.clone(), v.clone()];
    let (_, r, p) = b.begin_function(S(301), &ps2, true, sp).expect("f");
    let (_, oc) = b.emit_const(r, Bool(false), bf.clone(), sp).expect("oc");
    let (_, fu) = b.emit_const(r, Bool(false), unk.clone(), sp).expect("fu");
    let (p0, _) = b.create_region(Pb, sr(&u)).expect("p0");
    th(&mut b, p0, p[1], oc, &bf);
    let (p1, p1p) = b.create_region(Pb, &[u]).expect("p1");
    th(&mut b, p1, p1p[0], fu, &unk);
    let pr = b.emit_par_bool(r, ParBoolOp::And, false, &[p[0]], &[p0, p1], unk, sp);
    b.set_region_results(r, &[pr.expect("pb").1]).expect("r");
    let (_, rs, ps) = b.begin_function(S(302), &[v], true, sp).expect("s");
    let (_, fc) = b.emit_const(rs, Bool(false), bf.clone(), sp).expect("fc");
    th(&mut b, rs, ps[0], fc, &bf);
    let m = b.finish();
    let rc = zed_zir::plan_module_rc(&m).expect("rc");
    let j = JitModule::compile(&m, &rc, JitConfig::default()).expect("j");
    let (mut ctx, t, exp) = (RtContext::new(64), OwnedWord::bool(true), Word::bool(true));
    let w1 = j
        .call_by_name_owned(S(301), &mut ctx, &[&t, &t])
        .expect("1");
    let w2 = j.call_by_name_owned(S(302), &mut ctx, &[&t]).expect("2");
    assert_eq!((w1.as_raw_word(), w2.as_raw_word()), (exp, exp));
    assert_eq!(ctx.heap.live_objects(), 0);
}
