//! Tag-checked boxed `Gamma` selector short-circuiting and `Theta` boxed
//! condition failure-atom propagation helpers for [`crate::ssa_ctrl`].
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, Value, types};
use cranelift_module::Module;
use zed_ds::Id;
use zed_rt::tag;
use zed_zir::{NodeId, OwnershipMode, ValueId, ValueOrigin};

use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx};
use crate::ssa_niche_pair::emit_niched_is_node;
use crate::tail_lower::jump_to_lazy_merge;
use crate::tail_lower::tail_return_indirect::{emit_conditional_clo_drop, emit_direct_word_drops};

/// Reusable `O(1)` per-function SSA value binding table avoiding `Θ(F * V)` allocations.
#[derive(Debug, Default)]
pub struct FuncValMap {
    slots: Vec<Option<SsaVal>>,
    dirty: Vec<ValueId>,
}

impl FuncValMap {
    /// Allocates backing slots sized once for a module with `len` values.
    #[must_use]
    pub fn with_len(len: usize) -> Self {
        Self {
            slots: vec![None; len],
            dirty: Vec::new(),
        }
    }

    /// Returns the SSA value currently bound to `vid`, if any.
    #[must_use]
    #[inline]
    pub fn get(&self, vid: ValueId) -> Option<&SsaVal> {
        self.slots.get(vid.index()).and_then(Option::as_ref)
    }

    /// Binds `vid` to `val`, recording `vid` in the dirty list for `O(|func_vals|)` reset.
    #[inline]
    pub fn insert(&mut self, vid: ValueId, val: SsaVal) {
        let idx = vid.index();
        if idx >= self.slots.len() {
            self.slots.resize(idx + 1, None);
        }
        if self.slots[idx].is_none() {
            self.dirty.push(vid);
        }
        self.slots[idx] = Some(val);
    }

    /// Clears only the entries written during the current function in `O(|dirty|)` time.
    pub fn clear(&mut self) {
        for vid in self.dirty.drain(..) {
            if let Some(slot) = self.slots.get_mut(vid.index()) {
                *slot = None;
            }
        }
    }
}

fn dec_ssa<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, val: SsaVal, use_atomic: bool) {
    let (wt, wp) = box_to_word(&mut fl.builder, val);
    let sym = fl.mctx.share.rc_dec_for_flag(&fl.mctx.rt, use_atomic);
    let dec = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    fl.builder.ins().call(dec, &[fl.ctx_val, wt, wp]);
}

fn inc_word<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, wt: Value, wp: Value, use_atomic: bool) {
    let sym = fl.mctx.share.rc_inc_for_flag(&fl.mctx.rt, use_atomic);
    let inc = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    fl.builder.ins().call(inc, &[fl.ctx_val, wt, wp]);
}

pub(crate) fn find_gamma_node<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    outputs: &[ValueId],
) -> Option<NodeId> {
    outputs
        .first()
        .and_then(|&v| fl.mctx.zir.values.get(v))
        .and_then(|d| match d.origin {
            ValueOrigin::NodeOutput { node, .. } => Some(node),
            ValueOrigin::RegionParam { .. } => None,
        })
}

fn drop_gamma_aborted_inputs<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    gamma_nid: Option<NodeId>,
    fwd_vals: &[SsaVal],
) {
    let Some(nid) = gamma_nid else {
        return;
    };
    let modes: Vec<OwnershipMode> = fl
        .mctx
        .rc
        .node(nid)
        .map_or_else(Vec::new, |n| n.input_modes.clone());
    let gamma_inputs: Vec<ValueId> = fl.mctx.zir.node_inputs(nid).unwrap_or(&[]).to_vec();
    for (idx, &val) in fwd_vals.iter().enumerate() {
        if modes.get(idx + 1).copied() == Some(OwnershipMode::Owned) {
            let atomic = gamma_inputs
                .get(idx + 1)
                .is_some_and(|&v| fl.mctx.share.is_atomic(fl.mctx.zir, v));
            dec_ssa(fl, val, atomic);
        }
    }
    let moved: Vec<ValueId> = fl.mctx.rc.moved_outer_values(nid).to_vec();
    for ov in moved {
        let v = fl.val(ov);
        let atomic = fl.mctx.share.is_atomic(fl.mctx.zir, ov);
        dec_ssa(fl, v, atomic);
    }
}

struct GammaSc<'a> {
    nid: Option<NodeId>,
    fwd_vals: &'a [SsaVal],
    out_reprs: &'a [ValRepr],
    sel_atomic: bool,
}

fn jump_gamma_short_circuit<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    g: &GammaSc<'_>,
    merge_blk: &mut Option<Block>,
    ret_word: (Value, Value),
    retain_per_out: bool,
) {
    drop_gamma_aborted_inputs(fl, g.nid, g.fwd_vals);
    if retain_per_out {
        for &repr in g.out_reprs {
            if matches!(repr, ValRepr::BoxedWord) {
                inc_word(fl, ret_word.0, ret_word.1, g.sel_atomic);
            }
        }
    }
    let res = vec![SsaVal::Word(ret_word.0, ret_word.1); g.out_reprs.len()];
    jump_to_lazy_merge(&mut fl.builder, merge_blk, &res, g.out_reprs);
}

/// Validates a `Gamma` selector and returns `Some(sel_i64)` when branch dispatch
/// should proceed, or `None` when the selector statically short-circuited to `merge_blk`.
pub(crate) fn lower_gamma_selector<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    gamma_nid: Option<NodeId>,
    sel_vid: ValueId,
    fwd_vals: &[SsaVal],
    out_reprs: &[ValRepr],
    merge_blk: &mut Option<Block>,
) -> Option<Value> {
    let g = GammaSc {
        nid: gamma_nid,
        fwd_vals,
        out_reprs,
        sel_atomic: fl.mctx.share.is_atomic(fl.mctx.zir, sel_vid),
    };
    match fl.val(sel_vid) {
        SsaVal::Bool(b) => Some(fl.builder.ins().uextend(types::I64, b)),
        SsaVal::I64(v) => Some(v),
        SsaVal::NichedPtr(raw, _) => Some(emit_niched_is_node(&mut fl.builder, raw)),
        SsaVal::Atom(aid) => {
            let wt = fl.builder.ins().iconst(types::I64, tag::ATOM as i64);
            jump_gamma_short_circuit(fl, &g, merge_blk, (wt, aid), false);
            None
        }
        SsaVal::Word(wt, wp) => Some(emit_boxed_gamma_selector(fl, &g, merge_blk, wt, wp)),
        SsaVal::Unit | SsaVal::F64(_) | SsaVal::F32(_) => {
            let wt = fl.builder.ins().iconst(types::I64, tag::ATOM as i64);
            let wp = fl
                .builder
                .ins()
                .iconst(types::I64, i64::from(fl.mctx.atoms.type_mismatch));
            jump_gamma_short_circuit(fl, &g, merge_blk, (wt, wp), false);
            None
        }
    }
}

fn emit_boxed_gamma_selector<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    g: &GammaSc<'_>,
    merge_blk: &mut Option<Block>,
    wt: Value,
    wp: Value,
) -> Value {
    const _: () = assert!(tag::BOOL == 1 && tag::INT == 2);
    let b = &mut fl.builder;
    let shifted = b.ins().iadd_imm_s(wt, -(tag::BOOL as i64));
    let valid_tag = b
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, shifted, 1);

    let ok_blk = fl.builder.create_block();
    let slow_blk = fl.builder.create_block();
    fl.builder.ins().brif(valid_tag, ok_blk, &[], slow_blk, &[]);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let check_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.user_atom_id, fl.builder.func);
    let id_call = fl.builder.ins().call(check_fn, &[fl.ctx_val, wt, wp]);
    let atom_id = fl.builder.inst_results(id_call)[0];
    let is_user_atom = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, atom_id, -1);
    let is_bare_atom = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, wt, tag::ATOM as i64);
    let is_atom = fl.builder.ins().bor(is_user_atom, is_bare_atom);

    let atom_blk = fl.builder.create_block();
    let bad_blk = fl.builder.create_block();
    fl.builder.ins().brif(is_atom, atom_blk, &[], bad_blk, &[]);

    fl.builder.switch_to_block(atom_blk);
    fl.builder.seal_block(atom_blk);
    jump_gamma_short_circuit(fl, g, merge_blk, (wt, wp), true);

    fl.builder.switch_to_block(bad_blk);
    fl.builder.seal_block(bad_blk);
    let et = fl.builder.ins().iconst(types::I64, tag::ATOM as i64);
    let ep = fl
        .builder
        .ins()
        .iconst(types::I64, i64::from(fl.mctx.atoms.type_mismatch));
    jump_gamma_short_circuit(fl, g, merge_blk, (et, ep), false);

    fl.builder.switch_to_block(ok_blk);
    fl.builder.seal_block(ok_blk);
    wp
}

fn pack_block_args(
    builder: &mut cranelift_frontend::FunctionBuilder<'_>,
    vals: &[SsaVal],
    reprs: &[ValRepr],
) -> Vec<BlockArg> {
    let mut raw = Vec::new();
    for (idx, &r) in reprs.iter().enumerate() {
        let v = vals.get(idx).copied().unwrap_or(SsaVal::Unit);
        convert_repr(builder, v, r).push_values(&mut raw);
    }
    raw.into_iter().map(BlockArg::Value).collect()
}

/// Emits the tail condition branch of a `Theta` loop, requiring `tag == tag::BOOL`
/// to continue and propagating non-bool failure atoms cleanly to `exit_blk`.
#[expect(
    clippy::too_many_arguments,
    reason = "Theta condition dispatch threads body region, cond, carried vals, reprs, and loop blocks"
)]
pub(crate) fn emit_theta_cond_branch<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: zed_zir::RegionId,
    cond_val: SsaVal,
    next_carried: &[SsaVal],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
    header_blk: Block,
    exit_blk: Block,
) {
    let back_args = pack_block_args(&mut fl.builder, next_carried, param_reprs);
    let exit_args = pack_block_args(&mut fl.builder, next_carried, out_reprs);
    if let SsaVal::Bool(b) = cond_val {
        fl.builder
            .ins()
            .brif(b, header_blk, &back_args, exit_blk, &exit_args);
        return;
    }

    let (wt, wp) = box_to_word(&mut fl.builder, cond_val);
    let bool_t = fl.builder.ins().iconst(types::I64, tag::BOOL as i64);
    let zero = fl.builder.ins().iconst(types::I64, 0);
    let is_bool = fl.builder.ins().icmp(IntCC::Equal, wt, bool_t);
    let is_true = fl.builder.ins().icmp(IntCC::NotEqual, wp, zero);
    let cont = fl.builder.ins().band(is_bool, is_true);

    let non_cont_blk = fl.builder.create_block();
    fl.builder
        .ins()
        .brif(cont, header_blk, &back_args, non_cont_blk, &[]);

    fl.builder.switch_to_block(non_cont_blk);
    fl.builder.seal_block(non_cont_blk);
    let err_blk = fl.builder.create_block();
    fl.builder
        .ins()
        .brif(is_bool, exit_blk, &exit_args, err_blk, &[]);

    fl.builder.switch_to_block(err_blk);
    fl.builder.seal_block(err_blk);
    let body_res_vids: Vec<ValueId> = fl
        .mctx
        .zir
        .regions
        .get(body)
        .map_or_else(Vec::new, |r| r.results.clone());
    let par = fl.mctx.share.is_region_parallel(body);
    let cond_atomic = par
        || body_res_vids
            .first()
            .is_some_and(|&v| fl.mctx.share.is_atomic(fl.mctx.zir, v));
    if !out_reprs.is_empty() && out_reprs.iter().all(|&r| r == ValRepr::BoxedWord) {
        emit_theta_err_exit(
            fl,
            wt,
            wp,
            cond_atomic,
            par,
            &body_res_vids,
            next_carried,
            out_reprs,
            exit_blk,
        );
    } else {
        dec_ssa(fl, SsaVal::Word(wt, wp), cond_atomic);
        fl.builder.ins().jump(exit_blk, &exit_args);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "Theta error exit threads cond word, atomic flags, result ValueIds, carried vals, reprs, and exit block"
)]
fn emit_theta_err_exit<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    wt: Value,
    wp: Value,
    cond_atomic: bool,
    par: bool,
    body_res_vids: &[ValueId],
    next_carried: &[SsaVal],
    out_reprs: &[ValRepr],
    exit_blk: Block,
) {
    for (idx, &v) in next_carried.iter().enumerate() {
        let atomic = par
            || body_res_vids
                .get(idx + 1)
                .is_some_and(|&vid| fl.mctx.share.is_atomic(fl.mctx.zir, vid));
        dec_ssa(fl, v, atomic);
    }
    let check_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.user_atom_id, fl.builder.func);
    let id_call = fl.builder.ins().call(check_fn, &[fl.ctx_val, wt, wp]);
    let atom_id = fl.builder.inst_results(id_call)[0];
    let neg1 = fl.builder.ins().iconst(types::I64, -1);
    let is_user_atom = fl.builder.ins().icmp(IntCC::NotEqual, atom_id, neg1);
    let atom_tag = fl.builder.ins().iconst(types::I64, tag::ATOM as i64);
    let is_bare_atom = fl.builder.ins().icmp(IntCC::Equal, wt, atom_tag);
    let is_atom = fl.builder.ins().bor(is_user_atom, is_bare_atom);

    let atom_blk = fl.builder.create_block();
    let bad_blk = fl.builder.create_block();
    fl.builder.ins().brif(is_atom, atom_blk, &[], bad_blk, &[]);

    fl.builder.switch_to_block(atom_blk);
    fl.builder.seal_block(atom_blk);
    for _ in 1..out_reprs.len() {
        inc_word(fl, wt, wp, cond_atomic);
    }
    let atom_vals = vec![SsaVal::Word(wt, wp); out_reprs.len()];
    let atom_args = pack_block_args(&mut fl.builder, &atom_vals, out_reprs);
    fl.builder.ins().jump(exit_blk, &atom_args);

    fl.builder.switch_to_block(bad_blk);
    fl.builder.seal_block(bad_blk);
    dec_ssa(fl, SsaVal::Word(wt, wp), cond_atomic);
    let et = fl.builder.ins().iconst(types::I64, tag::ATOM as i64);
    let ep = fl
        .builder
        .ins()
        .iconst(types::I64, i64::from(fl.mctx.atoms.type_mismatch));
    let bad_vals = vec![SsaVal::Word(et, ep); out_reprs.len()];
    let bad_args = pack_block_args(&mut fl.builder, &bad_vals, out_reprs);
    fl.builder.ins().jump(exit_blk, &bad_args);
}

pub(crate) fn emit_drop_args<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut cranelift_frontend::FunctionBuilder<'_>,
    ctx_val: Value,
    args_ptr: Value,
    args_len: Value,
    leave_stack: bool,
) {
    let drop_fn = mctx
        .clif
        .declare_func_in_func(mctx.rt.drop_words, builder.func);
    builder.ins().call(drop_fn, &[ctx_val, args_ptr, args_len]);
    if leave_stack {
        let leave_fn = mctx
            .clif
            .declare_func_in_func(mctx.rt.stack_leave, builder.func);
        builder.ins().call(leave_fn, &[ctx_val]);
    }
}

fn emit_lambda_fail_cleanup<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut cranelift_frontend::FunctionBuilder<'_>,
    ctx_val: Value,
    clo: (Value, Value, Value, bool),
    args: (&[(Value, Value)], bool),
    leave_stack: bool,
) {
    emit_direct_word_drops(mctx, builder, ctx_val, args.0, args.1);
    emit_conditional_clo_drop(mctx, builder, ctx_val, clo.0, clo.1, clo.2, clo.3);
    if leave_stack {
        let leave_fn = mctx
            .clif
            .declare_func_in_func(mctx.rt.stack_leave, builder.func);
        builder.ins().call(leave_fn, &[ctx_val]);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "validates one unboxed closure argument tag/bounds and cleans up direct args and owned closure on failure"
)]
pub(crate) fn emit_lambda_param_tag_guard<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut cranelift_frontend::FunctionBuilder<'_>,
    want_tag: u64,
    bounds: Option<(i64, i64)>,
    needs_stack_guard: bool,
    use_atomic: bool,
    ctx_val: Value,
    clo: (Value, Value, Value),
    clo_atomic: bool,
    arg_words: &[(Value, Value)],
    wt: Value,
    wp: Value,
) {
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
    let (ok_blk, bad_blk) = (builder.create_block(), builder.create_block());
    builder.ins().brif(ok, ok_blk, &[], bad_blk, &[]);

    builder.switch_to_block(bad_blk);
    builder.seal_block(bad_blk);
    let check_fn = mctx
        .clif
        .declare_func_in_func(mctx.rt.user_atom_id, builder.func);
    let id_call = builder.ins().call(check_fn, &[ctx_val, wt, wp]);
    let atom_id = builder.inst_results(id_call)[0];
    let is_atom = builder.ins().icmp_imm_s(IntCC::NotEqual, atom_id, -1);
    let (atom_blk, tm_blk) = (builder.create_block(), builder.create_block());
    builder.ins().brif(is_atom, atom_blk, &[], tm_blk, &[]);

    builder.switch_to_block(atom_blk);
    builder.seal_block(atom_blk);
    let inc_sym = mctx.share.rc_inc_for_flag(&mctx.rt, use_atomic);
    let inc = mctx.clif.declare_func_in_func(inc_sym, builder.func);
    builder.ins().call(inc, &[ctx_val, wt, wp]);
    emit_lambda_fail_cleanup(
        mctx,
        builder,
        ctx_val,
        (clo.0, clo.1, clo.2, clo_atomic),
        (arg_words, use_atomic),
        needs_stack_guard,
    );
    builder.ins().return_(&[wt, wp]);

    builder.switch_to_block(tm_blk);
    builder.seal_block(tm_blk);
    emit_lambda_fail_cleanup(
        mctx,
        builder,
        ctx_val,
        (clo.0, clo.1, clo.2, clo_atomic),
        (arg_words, use_atomic),
        needs_stack_guard,
    );
    let et = builder.ins().iconst(types::I64, tag::ATOM as i64);
    let ep = builder
        .ins()
        .iconst(types::I64, i64::from(mctx.atoms.type_mismatch));
    builder.ins().return_(&[et, ep]);

    builder.switch_to_block(ok_blk);
    builder.seal_block(ok_blk);
}
