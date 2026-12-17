//! Inline sequential Cranelift lowering for [`NodeKind::ParFork`]
//! (`ForkMode::Inline`, `@fuel` fallback, and `ForkMode::Guarded` false arm)
//! (`R7-02b/par-fork-plan`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, MachMemFlags, StackSlot, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_rt::{builtin_atom, tag};
use zed_zir::{EdgeFact, IdSpan, JoinMode, ParBoolOp, RegionId, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr, unbox_from_word};
use crate::ssa_ctrl::bind_region_params;
use crate::ssa_lower::{FuncLowerCtx, lower_region};
use crate::tail_lower::{append_merge_params, jump_with_results, unpack_block_results};

pub(super) fn emit_par_fork_inline<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    join_mode: JoinMode,
    branches: IdSpan,
    fwd: &[ValueId],
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    let br_ids = fl
        .mctx
        .zir
        .par_fork_branches(branches)
        .unwrap_or(&[])
        .to_vec();
    let fwd_vals = fl.vals(fwd);
    match join_mode {
        JoinMode::All => emit_inline_all(fl, &br_ids, &fwd_vals, outputs),
        JoinMode::CancelOnFalse | JoinMode::CancelOnTrue => {
            let op = if matches!(join_mode, JoinMode::CancelOnFalse) {
                ParBoolOp::And
            } else {
                ParBoolOp::Or
            };
            let out_repr = outputs
                .first()
                .map_or(ValRepr::BoxedWord, |&v| fl.mctx.opt.repr(v));
            emit_inline_cancel_chain(fl, op, &br_ids, &fwd_vals, out_repr)
        }
        JoinMode::SpeculativeSelect => {
            let out_repr = outputs
                .first()
                .map_or(ValRepr::BoxedWord, |&v| fl.mctx.opt.repr(v));
            emit_inline_spec_select(fl, &br_ids, &fwd_vals, out_repr)
        }
    }
}

fn emit_inline_all<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    br_ids: &[RegionId],
    fwd_vals: &[SsaVal],
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    if br_ids.is_empty() {
        return Ok(Vec::new());
    }
    let out_reprs: Vec<ValRepr> = outputs.iter().map(|&v| fl.mctx.opt.repr(v)).collect();
    let merge_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, merge_blk, &out_reprs);
    let mut done_vals: Vec<(ValueId, SsaVal)> = Vec::with_capacity(br_ids.len());
    for (idx, &br) in br_ids.iter().enumerate() {
        bind_region_params(fl, br, fwd_vals);
        let val = lower_region(fl, br)?
            .first()
            .copied()
            .unwrap_or(SsaVal::Unit);
        if !is_provably_non_failure(val) {
            let (wt, wp) = box_to_word(&mut fl.builder, val);
            let is_err = emit_is_failure_word(fl, wt, wp);
            let err_blk = fl.builder.create_block();
            let ok_blk = fl.builder.create_block();
            fl.builder.ins().brif(is_err, err_blk, &[], ok_blk, &[]);
            fl.builder.switch_to_block(err_blk);
            fl.builder.seal_block(err_blk);
            emit_inline_all_err_exit(fl, &done_vals, (wt, wp), outputs, merge_blk, &out_reprs);
            fl.builder.switch_to_block(ok_blk);
            fl.builder.seal_block(ok_blk);
        }
        let ovid = outputs.get(idx).copied().unwrap_or(ValueId(0));
        done_vals.push((ovid, val));
    }
    let ok_outs: Vec<SsaVal> = done_vals.into_iter().map(|(_, v)| v).collect();
    jump_with_results(&mut fl.builder, merge_blk, &ok_outs, &out_reprs);
    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    unpack_block_results(&fl.builder, merge_blk, &out_reprs)
}

fn emit_inline_all_err_exit<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    done_vals: &[(ValueId, SsaVal)],
    err_word: (Value, Value),
    outputs: &[ValueId],
    merge_blk: cranelift_codegen::ir::Block,
    out_reprs: &[ValRepr],
) {
    for &(prev_vid, prev_val) in done_vals {
        emit_inline_drop_if_rc(fl, prev_vid, prev_val);
    }
    emit_broadcast_err_outputs(fl, err_word, outputs, merge_blk, out_reprs);
}

pub(super) fn emit_inc_word_atomic<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    wt: Value,
    wp: Value,
) {
    let sym = fl.mctx.share.rc_inc_for_flag(&fl.mctx.rt, true);
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    fl.builder.ins().call(callee, &[fl.ctx_val, wt, wp]);
}

/// Broadcasts winning failure word `err_word` across EVERY output slot of a
/// multi-output `ParFork::All` or `DagSchedule`, adjusting atomic RC refcounts
/// for heap-allocated `AtomPayload` failures to preserve exact Perceus balance.
pub(super) fn emit_broadcast_err_outputs<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    err_word: (Value, Value),
    outputs: &[ValueId],
    merge_blk: cranelift_codegen::ir::Block,
    out_reprs: &[ValRepr],
) {
    if outputs.is_empty() {
        emit_dec_word_atomic(fl, err_word.0, err_word.1);
    } else {
        let rc_slots = outputs
            .iter()
            .filter(|&&ovid| fl.mctx.zir.edge_fact(ovid).is_none_or(EdgeFact::needs_rc))
            .count();
        for _ in 1..rc_slots {
            emit_inc_word_atomic(fl, err_word.0, err_word.1);
        }
    }
    let err_outs = vec![SsaVal::Word(err_word.0, err_word.1); outputs.len()];
    jump_with_results(&mut fl.builder, merge_blk, &err_outs, out_reprs);
}

/// Zero-initializes `slot_count` `Word` slots in `out_slot` with `Word::unit()`.
pub(super) fn emit_zero_init_word_slot(
    builder: &mut FunctionBuilder<'_>,
    out_slot: StackSlot,
    slot_count: usize,
) {
    let ut = builder.ins().iconst(types::I64, tag::UNIT as i64);
    let up = builder.ins().iconst(types::I64, 0);
    for idx in 0..slot_count {
        let off = (idx * 16) as i32;
        builder.ins().stack_store(types::I64, ut, out_slot, off);
        builder.ins().stack_store(types::I64, up, out_slot, off + 8);
    }
}

/// Branches on parallel runtime status `(st, sp)`: on failure (`st != UNIT`)
/// broadcasts `(st, sp)` across ALL `outputs[0..k]` without reading `out_ptr`;
/// on success loads every `Word` from `out_ptr[0..k]`.
pub(super) fn emit_parallel_out_join<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    status: (Value, Value),
    out_ptr: Value,
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    let (st, sp) = status;
    let is_err = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::NotEqual, st, tag::UNIT as i64);
    let out_reprs: Vec<ValRepr> = outputs.iter().map(|&v| fl.mctx.opt.repr(v)).collect();
    let err_blk = fl.builder.create_block();
    let ok_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, merge_blk, &out_reprs);
    fl.builder.ins().brif(is_err, err_blk, &[], ok_blk, &[]);

    fl.builder.switch_to_block(err_blk);
    fl.builder.seal_block(err_blk);
    emit_broadcast_err_outputs(fl, (st, sp), outputs, merge_blk, &out_reprs);

    fl.builder.switch_to_block(ok_blk);
    fl.builder.seal_block(ok_blk);
    let mf = MachMemFlags::trusted();
    let mut ok_vals = Vec::with_capacity(outputs.len());
    for (idx, &ovid) in outputs.iter().enumerate() {
        let off = (idx * 16) as i32;
        let wt = fl.builder.ins().load(types::I64, mf, out_ptr, off);
        let wp = fl.builder.ins().load(types::I64, mf, out_ptr, off + 8);
        let repr = fl.mctx.opt.repr(ovid);
        ok_vals.push(unbox_from_word(&mut fl.builder, repr, wt, wp));
    }
    jump_with_results(&mut fl.builder, merge_blk, &ok_vals, &out_reprs);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    unpack_block_results(&fl.builder, merge_blk, &out_reprs)
}

/// Unboxed scalar SSA values can never carry `tag::ATOM` or a heap `AtomPayload`.
#[inline]
pub(super) const fn is_provably_non_failure(val: SsaVal) -> bool {
    matches!(
        val,
        SsaVal::I64(_) | SsaVal::Bool(_) | SsaVal::F32(_) | SsaVal::F64(_) | SsaVal::Unit
    )
}

pub(super) fn emit_is_failure_word<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    wt: Value,
    wp: Value,
) -> Value {
    let is_bare = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, wt, tag::ATOM as i64);
    let is_ptr = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, wt, tag::HEAP_PTR as i64);
    let ptr_blk = fl.builder.create_block();
    let done_blk = fl.builder.create_block();
    fl.builder.append_block_param(done_blk, types::I8);
    fl.builder
        .ins()
        .brif(is_ptr, ptr_blk, &[], done_blk, &[BlockArg::Value(is_bare)]);
    fl.builder.switch_to_block(ptr_blk);
    fl.builder.seal_block(ptr_blk);
    let check_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.user_atom_id, fl.builder.func);
    let id_call = fl.builder.ins().call(check_fn, &[fl.ctx_val, wt, wp]);
    let atom_id = fl.builder.inst_results(id_call)[0];
    let neg1 = fl.builder.ins().iconst(types::I64, -1);
    let is_user_atom = fl.builder.ins().icmp(IntCC::NotEqual, atom_id, neg1);
    fl.builder
        .ins()
        .jump(done_blk, &[BlockArg::Value(is_user_atom)]);
    fl.builder.switch_to_block(done_blk);
    fl.builder.seal_block(done_blk);
    fl.builder.block_params(done_blk)[0]
}

pub(super) fn emit_dec_word_atomic<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    wt: Value,
    wp: Value,
) {
    let sym = fl.mctx.share.rc_dec_for_flag(&fl.mctx.rt, true);
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    fl.builder.ins().call(callee, &[fl.ctx_val, wt, wp]);
}

fn emit_inline_drop_if_rc<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, vid: ValueId, val: SsaVal) {
    if !fl.mctx.zir.edge_fact(vid).is_some_and(|f| f.needs_rc()) {
        return;
    }
    let (wt, wp) = box_to_word(&mut fl.builder, val);
    let sym = fl.mctx.share.rc_dec_sym(fl.mctx.zir, &fl.mctx.rt, vid);
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    fl.builder.ins().call(callee, &[fl.ctx_val, wt, wp]);
}

fn emit_inline_cancel_chain<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: ParBoolOp,
    br_ids: &[RegionId],
    fwd_vals: &[SsaVal],
    out_repr: ValRepr,
) -> Result<Vec<SsaVal>, CodegenError> {
    let (&last_br, init_brs) = crate::need(br_ids.split_last(), "empty par_fork cancel branches")?;
    let out_reprs = [out_repr];
    let merge_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, merge_blk, &out_reprs);
    for &br in init_brs {
        bind_region_params(fl, br, fwd_vals);
        let res = lower_region(fl, br)?;
        let raw_val = res.first().copied().unwrap_or(SsaVal::Unit);
        let next_blk = fl.builder.create_block();
        let keep_going = is_non_absorbing(&mut fl.builder, op, raw_val);
        let out_val = convert_repr(&mut fl.builder, raw_val, out_repr);
        let mut raw_args = Vec::with_capacity(2);
        out_val.push_values(&mut raw_args);
        let merge_args: Vec<BlockArg> = raw_args.into_iter().map(BlockArg::Value).collect();
        fl.builder
            .ins()
            .brif(keep_going, next_blk, &[], merge_blk, &merge_args);
        fl.builder.switch_to_block(next_blk);
        fl.builder.seal_block(next_blk);
    }
    bind_region_params(fl, last_br, fwd_vals);
    let last_val = lower_region(fl, last_br)?
        .first()
        .copied()
        .unwrap_or(SsaVal::Unit);
    jump_with_results(&mut fl.builder, merge_blk, &[last_val], &out_reprs);
    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    unpack_block_results(&fl.builder, merge_blk, &out_reprs)
}

fn emit_inline_spec_select<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    br_ids: &[RegionId],
    fwd_vals: &[SsaVal],
    out_repr: ValRepr,
) -> Result<Vec<SsaVal>, CodegenError> {
    if br_ids.len() < 3 {
        return Err(CodegenError::Backend(
            "SpeculativeSelect requires cond + >=2 arms".to_owned(),
        ));
    }
    let cond_br = br_ids[0];
    let arms = &br_ids[1..];
    bind_region_params(fl, cond_br, fwd_vals);
    let cond_val = lower_region(fl, cond_br)?
        .first()
        .copied()
        .unwrap_or(SsaVal::Unit);
    let (ct, cp) = box_to_word(&mut fl.builder, cond_val);

    let out_reprs = [out_repr];
    let merge_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, merge_blk, &out_reprs);

    // Propagate bare OR payload condition failure atom directly without executing any arm.
    let is_atom = emit_is_failure_word(fl, ct, cp);
    let dispatch_blk = fl.builder.create_block();
    let atom_conv = convert_repr(&mut fl.builder, SsaVal::Word(ct, cp), out_repr);
    let mut atom_args = Vec::with_capacity(2);
    atom_conv.push_values(&mut atom_args);
    let atom_bargs: Vec<BlockArg> = atom_args.into_iter().map(BlockArg::Value).collect();
    fl.builder
        .ins()
        .brif(is_atom, merge_blk, &atom_bargs, dispatch_blk, &[]);

    fl.builder.switch_to_block(dispatch_blk);
    fl.builder.seal_block(dispatch_blk);

    // Validate Bool or in-bounds Int arm index (0 <= k < arms.len()); otherwise drop cond & return TYPE_MISMATCH.
    let (valid_cond, arm_idx) = decode_and_validate_spec_arm(&mut fl.builder, ct, cp, arms.len());
    let arms_blk = fl.builder.create_block();
    let bad_cond_blk = fl.builder.create_block();
    fl.builder
        .ins()
        .brif(valid_cond, arms_blk, &[], bad_cond_blk, &[]);

    fl.builder.switch_to_block(bad_cond_blk);
    fl.builder.seal_block(bad_cond_blk);
    emit_dec_word_atomic(fl, ct, cp);
    let tm_t = fl.builder.ins().iconst(types::I64, tag::ATOM as i64);
    let tm_p = fl
        .builder
        .ins()
        .iconst(types::I64, i64::from(builtin_atom::TYPE_MISMATCH));
    jump_with_results(
        &mut fl.builder,
        merge_blk,
        &[SsaVal::Word(tm_t, tm_p)],
        &out_reprs,
    );

    fl.builder.switch_to_block(arms_blk);
    fl.builder.seal_block(arms_blk);
    emit_inline_spec_arms(fl, arms, arm_idx, fwd_vals, merge_blk, &out_reprs)?;
    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    unpack_block_results(&fl.builder, merge_blk, &out_reprs)
}

fn emit_inline_spec_arms<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    arms: &[RegionId],
    arm_idx: Value,
    fwd_vals: &[SsaVal],
    merge_blk: cranelift_codegen::ir::Block,
    out_reprs: &[ValRepr],
) -> Result<(), CodegenError> {
    let (&last_arm, init_arms) = crate::need(arms.split_last(), "empty spec_select arms")?;
    for (i, &arm_rid) in init_arms.iter().enumerate() {
        let hit_blk = fl.builder.create_block();
        let next_blk = fl.builder.create_block();
        let cmp = fl.builder.ins().icmp_imm_s(IntCC::Equal, arm_idx, i as i64);
        fl.builder.ins().brif(cmp, hit_blk, &[], next_blk, &[]);
        fl.builder.switch_to_block(hit_blk);
        fl.builder.seal_block(hit_blk);
        bind_region_params(fl, arm_rid, fwd_vals);
        let av = lower_region(fl, arm_rid)?
            .first()
            .copied()
            .unwrap_or(SsaVal::Unit);
        jump_with_results(&mut fl.builder, merge_blk, &[av], out_reprs);
        fl.builder.switch_to_block(next_blk);
        fl.builder.seal_block(next_blk);
    }
    bind_region_params(fl, last_arm, fwd_vals);
    let lv = lower_region(fl, last_arm)?
        .first()
        .copied()
        .unwrap_or(SsaVal::Unit);
    jump_with_results(&mut fl.builder, merge_blk, &[lv], out_reprs);
    Ok(())
}

fn decode_and_validate_spec_arm(
    builder: &mut FunctionBuilder<'_>,
    ct: Value,
    cp: Value,
    arm_count: usize,
) -> (Value, Value) {
    let is_bool = builder.ins().icmp_imm_s(IntCC::Equal, ct, tag::BOOL as i64);
    let is_int = builder.ins().icmp_imm_s(IntCC::Equal, ct, tag::INT as i64);
    let in_range = builder
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThan, cp, arm_count as i64);
    let valid_int = builder.ins().band(is_int, in_range);
    let valid = builder.ins().bor(is_bool, valid_int);
    let bool_is_true = builder.ins().icmp_imm_s(IntCC::NotEqual, cp, 0);
    let zero = builder.ins().iconst(types::I64, 0);
    let one = builder.ins().iconst(types::I64, 1);
    let bool_arm = builder.ins().select(bool_is_true, zero, one);
    let arm_idx = builder.ins().select(is_bool, bool_arm, cp);
    (valid, arm_idx)
}

fn is_non_absorbing(builder: &mut FunctionBuilder<'_>, op: ParBoolOp, val: SsaVal) -> Value {
    match val {
        SsaVal::Bool(b) => match op {
            ParBoolOp::And => builder.ins().icmp_imm_s(IntCC::NotEqual, b, 0),
            ParBoolOp::Or => builder.ins().icmp_imm_s(IntCC::Equal, b, 0),
        },
        other => {
            let (wt, wp) = box_to_word(builder, other);
            let is_bool = builder.ins().icmp_imm_s(IntCC::Equal, wt, tag::BOOL as i64);
            let cond = match op {
                ParBoolOp::And => builder.ins().icmp_imm_s(IntCC::NotEqual, wp, 0),
                ParBoolOp::Or => builder.ins().icmp_imm_s(IntCC::Equal, wp, 0),
            };
            builder.ins().band(is_bool, cond)
        }
    }
}
