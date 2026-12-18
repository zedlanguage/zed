//! Tag-checked boxed `Gamma` selector short-circuiting and `Theta` boxed
//! condition failure-atom propagation helpers for [`crate::ssa_ctrl`].

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_ds::Id;
use zed_rt::tag;
use zed_zir::{NodeId, OwnershipMode, ValueId, ValueOrigin, ZirType};

use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx};
use crate::tail_lower::jump_to_lazy_merge;
use crate::tail_lower::tail_return_indirect::{emit_conditional_clo_drop, emit_direct_word_drops};

/// Lowered `Gamma` selector ready for direct 2-way `brif` or multi-way switch dispatch.
#[derive(Clone, Copy, Debug)]
pub(crate) enum GammaSel {
    /// Unboxed `I8` boolean predicate (`0` -> branch 0, `1` -> branch 1).
    Bool(Value),
    /// Unboxed `NichedPtr` raw word (`0`/odd-tag -> branch 0, heap ptr -> branch 1).
    Niched(Value),
    /// Unboxed `I64` branch index (`0..K`).
    Index(Value),
}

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
        let (slots, dirty) = (vec![None; len], Vec::new());
        Self { slots, dirty }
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

fn cold_blk(b: &mut FunctionBuilder<'_>) -> Block {
    let blk = b.create_block();
    b.set_cold_block(blk);
    blk
}

fn cold_pair(b: &mut FunctionBuilder<'_>) -> (Block, Block) {
    (cold_blk(b), cold_blk(b))
}

fn enter_blk(b: &mut FunctionBuilder<'_>, blk: Block) {
    b.switch_to_block(blk);
    b.seal_block(blk);
}

fn tm_word(b: &mut FunctionBuilder<'_>, tm_atom: u32) -> (Value, Value) {
    let et = b.ins().iconst(types::I64, tag::ATOM as i64);
    let ep = b.ins().iconst(types::I64, i64::from(tm_atom));
    (et, ep)
}

fn emit_atom_word_probe<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    b: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    wt: Value,
    wp: Value,
) -> (Value, Value, Value) {
    let check_fn = mctx.clif.declare_func_in_func(mctx.rt.user_atom_id, b.func);
    let id_call = b.ins().call(check_fn, &[ctx_val, wt, wp]);
    let user_id = b.inst_results(id_call)[0];
    let is_user = b.ins().icmp_imm_s(IntCC::NotEqual, user_id, -1);
    let is_bare = b.ins().icmp_imm_s(IntCC::Equal, wt, tag::ATOM as i64);
    (b.ins().bor(is_user, is_bare), is_bare, user_id)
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
    let Some(nid) = gamma_nid else { return };
    let modes = fl
        .mctx
        .rc
        .node(nid)
        .map_or_else(Vec::new, |n| n.input_modes.clone());
    let gamma_inputs = fl.mctx.zir.node_inputs(nid).unwrap_or(&[]).to_vec();
    for (idx, &val) in fwd_vals.iter().enumerate() {
        if modes.get(idx + 1).copied() == Some(OwnershipMode::Owned) {
            let atomic = gamma_inputs
                .get(idx + 1)
                .is_some_and(|&v| fl.mctx.share.is_atomic(fl.mctx.zir, v));
            dec_ssa(fl, val, atomic);
        }
    }
    for ov in fl.mctx.rc.moved_outer_values(nid).to_vec() {
        dec_ssa(fl, fl.val(ov), fl.mctx.share.is_atomic(fl.mctx.zir, ov));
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
    atom_id: Value,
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
    let res: Vec<SsaVal> = g
        .out_reprs
        .iter()
        .map(|&r| match r {
            ValRepr::NichedPtr(_) | ValRepr::UnboxedAtom => SsaVal::Atom(atom_id),
            _ => SsaVal::Word(ret_word.0, ret_word.1),
        })
        .collect();
    jump_to_lazy_merge(&mut fl.builder, merge_blk, &res, g.out_reprs);
}

fn is_untainted_bool_word<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, sel_vid: ValueId) -> bool {
    let tainted = fl
        .mctx
        .opt
        .atom_tainted
        .get(sel_vid.index())
        .copied()
        .unwrap_or(true);
    fl.mctx.opt.enabled
        && !tainted
        && fl
            .mctx
            .zir
            .edge_fact(sel_vid)
            .is_some_and(|f| !f.needs_rc() && f.ty == ZirType::Bool)
}

/// Validates a `Gamma` selector and returns `Some(GammaSel)` when branch dispatch
/// should proceed, or `None` when the selector statically short-circuited to `merge_blk`.
pub(crate) fn lower_gamma_selector<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: Option<NodeId>,
    sel_vid: ValueId,
    fwd_vals: &[SsaVal],
    out_reprs: &[ValRepr],
    merge_blk: &mut Option<Block>,
) -> Option<GammaSel> {
    let sel_atomic = fl.mctx.share.is_atomic(fl.mctx.zir, sel_vid);
    let g = GammaSc {
        nid,
        fwd_vals,
        out_reprs,
        sel_atomic,
    };
    match fl.val(sel_vid) {
        SsaVal::Bool(b) => Some(GammaSel::Bool(b)),
        SsaVal::I64(v) => Some(GammaSel::Index(v)),
        SsaVal::NichedPtr(raw, _) => Some(GammaSel::Niched(raw)),
        SsaVal::Atom(aid) => {
            let wt = fl.builder.ins().iconst(types::I64, tag::ATOM as i64);
            jump_gamma_short_circuit(fl, &g, merge_blk, (wt, aid), aid, false);
            None
        }
        SsaVal::Word(_, wp) if is_untainted_bool_word(fl, sel_vid) => Some(GammaSel::Bool(
            fl.builder.ins().icmp_imm_s(IntCC::NotEqual, wp, 0),
        )),
        SsaVal::Word(wt, wp) => Some(GammaSel::Index(emit_boxed_gamma_selector(
            fl, &g, merge_blk, wt, wp,
        ))),
        SsaVal::Unit | SsaVal::F64(_) | SsaVal::F32(_) => {
            let (wt, wp) = tm_word(&mut fl.builder, fl.mctx.atoms.type_mismatch);
            jump_gamma_short_circuit(fl, &g, merge_blk, (wt, wp), wp, false);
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
    let shifted = fl.builder.ins().iadd_imm_s(wt, -(tag::BOOL as i64));
    let valid = fl
        .builder
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, shifted, 1);

    let (ok_blk, slow_blk) = (fl.builder.create_block(), cold_blk(&mut fl.builder));
    fl.builder.ins().brif(valid, ok_blk, &[], slow_blk, &[]);

    enter_blk(&mut fl.builder, slow_blk);
    let (is_atom, is_bare, user_id) =
        emit_atom_word_probe(fl.mctx, &mut fl.builder, fl.ctx_val, wt, wp);
    let (atom_blk, bad_blk) = cold_pair(&mut fl.builder);
    fl.builder.ins().brif(is_atom, atom_blk, &[], bad_blk, &[]);

    enter_blk(&mut fl.builder, atom_blk);
    let aid = fl.builder.ins().select(is_bare, wp, user_id);
    jump_gamma_short_circuit(fl, g, merge_blk, (wt, wp), aid, true);

    enter_blk(&mut fl.builder, bad_blk);
    let (et, ep) = tm_word(&mut fl.builder, fl.mctx.atoms.type_mismatch);
    jump_gamma_short_circuit(fl, g, merge_blk, (et, ep), ep, false);

    enter_blk(&mut fl.builder, ok_blk);
    wp
}

fn pack_args(b: &mut FunctionBuilder<'_>, vals: &[SsaVal], rs: &[ValRepr]) -> Vec<BlockArg> {
    let mut raw = Vec::new();
    for (idx, &r) in rs.iter().enumerate() {
        let v = vals.get(idx).copied().unwrap_or(SsaVal::Unit);
        convert_repr(b, v, r).push_values(&mut raw);
    }
    raw.into_iter().map(BlockArg::Value).collect()
}

fn jump_rep_word(b: &mut FunctionBuilder<'_>, blk: Block, rs: &[ValRepr], w: (Value, Value)) {
    let args = pack_args(b, &vec![SsaVal::Word(w.0, w.1); rs.len()], rs);
    b.ins().jump(blk, &args);
}

/// Emits the tail condition branch of a `Theta` loop, requiring `tag == tag::BOOL`
/// to continue and propagating non-bool failure atoms on cold blocks to `exit_blk`.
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
    let back_args = pack_args(&mut fl.builder, next_carried, param_reprs);
    let exit_args = pack_args(&mut fl.builder, next_carried, out_reprs);
    if let SsaVal::Bool(b) = cond_val {
        fl.builder
            .ins()
            .brif(b, header_blk, &back_args, exit_blk, &exit_args);
        return;
    }
    let (wt, wp) = box_to_word(&mut fl.builder, cond_val);
    let is_bool = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, wt, tag::BOOL as i64);
    let is_true = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, wp, 0);
    let cont = fl.builder.ins().band(is_bool, is_true);
    let (non_cont_blk, err_blk) = (fl.builder.create_block(), cold_blk(&mut fl.builder));
    fl.builder
        .ins()
        .brif(cont, header_blk, &back_args, non_cont_blk, &[]);

    enter_blk(&mut fl.builder, non_cont_blk);
    fl.builder
        .ins()
        .brif(is_bool, exit_blk, &exit_args, err_blk, &[]);

    enter_blk(&mut fl.builder, err_blk);
    let res_vids = fl
        .mctx
        .zir
        .regions
        .get(body)
        .map_or_else(Vec::new, |r| r.results.clone());
    let par = fl.mctx.share.is_region_parallel(body);
    let cond_atomic = par
        || res_vids
            .first()
            .is_some_and(|&v| fl.mctx.share.is_atomic(fl.mctx.zir, v));
    if !out_reprs.is_empty() && out_reprs.iter().all(|&r| r == ValRepr::BoxedWord) {
        let pack = (&res_vids[..], next_carried, out_reprs);
        emit_theta_err_exit(fl, (wt, wp), (cond_atomic, par), pack, exit_blk);
    } else {
        dec_ssa(fl, SsaVal::Word(wt, wp), cond_atomic);
        fl.builder.ins().jump(exit_blk, &exit_args);
    }
}

fn emit_theta_err_exit<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    (wt, wp): (Value, Value),
    (cond_atomic, par): (bool, bool),
    (body_res_vids, next_carried, out_reprs): (&[ValueId], &[SsaVal], &[ValRepr]),
    exit_blk: Block,
) {
    for (idx, &v) in next_carried.iter().enumerate() {
        let atomic = par
            || body_res_vids
                .get(idx + 1)
                .is_some_and(|&vid| fl.mctx.share.is_atomic(fl.mctx.zir, vid));
        dec_ssa(fl, v, atomic);
    }
    let (is_atom, _, _) = emit_atom_word_probe(fl.mctx, &mut fl.builder, fl.ctx_val, wt, wp);
    let (atom_blk, bad_blk) = cold_pair(&mut fl.builder);
    fl.builder.ins().brif(is_atom, atom_blk, &[], bad_blk, &[]);

    enter_blk(&mut fl.builder, atom_blk);
    for _ in 1..out_reprs.len() {
        inc_word(fl, wt, wp, cond_atomic);
    }
    jump_rep_word(&mut fl.builder, exit_blk, out_reprs, (wt, wp));

    enter_blk(&mut fl.builder, bad_blk);
    dec_ssa(fl, SsaVal::Word(wt, wp), cond_atomic);
    let tm = tm_word(&mut fl.builder, fl.mctx.atoms.type_mismatch);
    jump_rep_word(&mut fl.builder, exit_blk, out_reprs, tm);
}

pub(crate) fn emit_drop_args<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    b: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    args_ptr: Value,
    args_len: Value,
    leave_stack: bool,
) {
    let drop_fn = mctx.clif.declare_func_in_func(mctx.rt.drop_words, b.func);
    b.ins().call(drop_fn, &[ctx_val, args_ptr, args_len]);
    if leave_stack {
        let leave_fn = mctx.clif.declare_func_in_func(mctx.rt.stack_leave, b.func);
        b.ins().call(leave_fn, &[ctx_val]);
    }
}

struct LambdaFailClean<'a> {
    ctx_val: Value,
    clo: (Value, Value, Value),
    clo_atomic: bool,
    arg_words: &'a [(Value, Value)],
    use_atomic: bool,
    leave_stack: bool,
}

impl LambdaFailClean<'_> {
    fn emit<M: Module>(&self, mctx: &mut LowerModuleCtx<'_, M>, b: &mut FunctionBuilder<'_>) {
        emit_direct_word_drops(mctx, b, self.ctx_val, self.arg_words, self.use_atomic);
        let (c0, c1, c2) = self.clo;
        emit_conditional_clo_drop(mctx, b, self.ctx_val, c0, c1, c2, self.clo_atomic);
        if self.leave_stack {
            let leave_fn = mctx.clif.declare_func_in_func(mctx.rt.stack_leave, b.func);
            b.ins().call(leave_fn, &[self.ctx_val]);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "validates one unboxed closure arg tag/bounds and cleans up direct args on failure"
)]
pub(crate) fn emit_lambda_param_tag_guard<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    b: &mut FunctionBuilder<'_>,
    want_tag: u64,
    bounds: Option<(i64, i64)>,
    leave_stack: bool,
    use_atomic: bool,
    ctx_val: Value,
    clo: (Value, Value, Value),
    clo_atomic: bool,
    arg_words: &[(Value, Value)],
    wt: Value,
    wp: Value,
) {
    let mut ok = b.ins().icmp_imm_s(IntCC::Equal, wt, want_tag as i64);
    if let Some((lo, hi)) = bounds {
        let ge = b.ins().icmp_imm_s(IntCC::SignedGreaterThanOrEqual, wp, lo);
        let le = b.ins().icmp_imm_s(IntCC::SignedLessThanOrEqual, wp, hi);
        let in_range = b.ins().band(ge, le);
        ok = b.ins().band(ok, in_range);
    }
    let (ok_blk, bad_blk) = (b.create_block(), cold_blk(b));
    b.ins().brif(ok, ok_blk, &[], bad_blk, &[]);

    enter_blk(b, bad_blk);
    let check_fn = mctx.clif.declare_func_in_func(mctx.rt.user_atom_id, b.func);
    let id_call = b.ins().call(check_fn, &[ctx_val, wt, wp]);
    let atom_id = b.inst_results(id_call)[0];
    let is_atom = b.ins().icmp_imm_s(IntCC::NotEqual, atom_id, -1);
    let (atom_blk, tm_blk) = cold_pair(b);
    b.ins().brif(is_atom, atom_blk, &[], tm_blk, &[]);

    let clean = LambdaFailClean {
        ctx_val,
        clo,
        clo_atomic,
        arg_words,
        use_atomic,
        leave_stack,
    };
    enter_blk(b, atom_blk);
    let inc_sym = mctx.share.rc_inc_for_flag(&mctx.rt, use_atomic);
    let inc = mctx.clif.declare_func_in_func(inc_sym, b.func);
    b.ins().call(inc, &[ctx_val, wt, wp]);
    clean.emit(mctx, b);
    b.ins().return_(&[wt, wp]);

    enter_blk(b, tm_blk);
    clean.emit(mctx, b);
    let (et, ep) = tm_word(b, mctx.atoms.type_mismatch);
    b.ins().return_(&[et, ep]);

    enter_blk(b, ok_blk);
}
