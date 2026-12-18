//! Inline Cranelift SSA lowering for 1-register `ValRepr::NichedPtr(sentinel)` values
//! backed by compact 24-byte `zed_rt::NichedPairNode` slab slots (`Wave O3-A` / `P0-5`).

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;

use crate::abi_map::{SsaVal, ValRepr, convert_repr};
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx};

const NICHE_LEFT_OFF: i32 = 8;
const NICHE_RIGHT_OFF: i32 = 16;
const RC_SATURATE_LIMIT: i64 = (1_i64 << 62) - 1;
const RC_INC_FAST_BOUND: i64 = RC_SATURATE_LIMIT - 1;
const RC_DEC_FAST_BOUND: i64 = RC_SATURATE_LIMIT - 2;

/// Encodes a compile-time bare atom ID into a 64-bit niched value (`0` for `sentinel`,
/// `((atom_id as i64) << 3) | 1` for any other atom such as `#stack_overflow`).
#[inline]
#[must_use]
pub(crate) const fn niched_atom_const(atom_id: u32, sentinel: u32) -> i64 {
    if atom_id == sentinel {
        0
    } else {
        ((atom_id as i64) << 3) | 1
    }
}

/// Emits `(raw != 0) && ((raw & 7) == 0)` (`I8` boolean `1` iff `raw` is a heap `NichedPairNode`).
#[inline]
pub(crate) fn emit_is_niched_heap_ptr(builder: &mut FunctionBuilder<'_>, raw: Value) -> Value {
    let nz = builder.ins().icmp_imm_s(IntCC::NotEqual, raw, 0);
    let low = builder.ins().band_imm_u(raw, 7);
    let aligned = builder.ins().icmp_imm_s(IntCC::Equal, low, 0);
    builder.ins().band(nz, aligned)
}

/// Emits `TupleMake(left, right)` for a closed `NichedPtr(sentinel)` component via
/// `zed_jit_niched_pair_alloc` (or `zed_jit_niched_pair_reuse` when `reuse_old` is set).
pub(crate) fn emit_niched_pair_alloc<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    left: Value,
    right: Value,
    reuse_old: Option<Value>,
    sentinel: u32,
) -> SsaVal {
    let call = if let Some(old_raw) = reuse_old {
        let callee = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.pair.niched_pair_reuse, fl.builder.func);
        fl.builder
            .ins()
            .call(callee, &[fl.ctx_val, old_raw, left, right])
    } else {
        let callee = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.pair.niched_pair_alloc, fl.builder.func);
        fl.builder.ins().call(callee, &[fl.ctx_val, left, right])
    };
    let res = fl.builder.inst_results(call)[0];
    SsaVal::NichedPtr(res, sentinel)
}

/// Emits inline `TupleGet(0 | 1)` on a `NichedPtr(sentinel)` value:
/// loads `[raw + 8]` (left) or `[raw + 16]` (right) and retains the child inline when non-zero.
pub(crate) fn emit_niched_pair_get<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    raw: Value,
    idx: u32,
    sentinel: u32,
) -> SsaVal {
    let is_heap = emit_is_niched_heap_ptr(&mut fl.builder, raw);
    let load_blk = fl.builder.create_block();
    let join_blk = fl.builder.create_block();
    fl.builder.append_block_param(join_blk, types::I64);
    fl.builder
        .ins()
        .brif(is_heap, load_blk, &[], join_blk, &[BlockArg::Value(raw)]);

    fl.builder.switch_to_block(load_blk);
    fl.builder.seal_block(load_blk);
    let off = if idx == 0 {
        NICHE_LEFT_OFF
    } else {
        NICHE_RIGHT_OFF
    };
    let child = fl
        .builder
        .ins()
        .load(types::I64, MachMemFlags::trusted(), raw, off);
    if !fl.mctx.ext.o15b.active_borrowed_tuple_get {
        emit_niched_pair_inc_rc(fl, child);
    }
    fl.builder.ins().jump(join_blk, &[BlockArg::Value(child)]);

    fl.builder.switch_to_block(join_blk);
    fl.builder.seal_block(join_blk);
    SsaVal::NichedPtr(fl.builder.block_params(join_blk)[0], sentinel)
}

/// Emits inline `AtomIs(atom_id)` on a `NichedPtr(sentinel)` value (single `icmp_imm_s`).
pub(crate) fn emit_niched_pair_atom_is<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    raw: Value,
    sentinel: u32,
    atom_id: u32,
    out_repr: ValRepr,
) -> SsaVal {
    let target = niched_atom_const(atom_id, sentinel);
    let eq = fl.builder.ins().icmp_imm_s(IntCC::Equal, raw, target);
    convert_repr(&mut fl.builder, SsaVal::Bool(eq), out_repr)
}

/// Emits inline `IsAnyAtom` on a `NichedPtr` value (`raw == 0 || (raw & 7) == 1`).
pub(crate) fn emit_niched_pair_is_any_atom<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    raw: Value,
    out_repr: ValRepr,
) -> SsaVal {
    let is_zero = fl.builder.ins().icmp_imm_s(IntCC::Equal, raw, 0);
    let low = fl.builder.ins().band_imm_u(raw, 7);
    let is_tagged = fl.builder.ins().icmp_imm_s(IntCC::Equal, low, 1);
    let hit = fl.builder.ins().bor(is_zero, is_tagged);
    convert_repr(&mut fl.builder, SsaVal::Bool(hit), out_repr)
}

/// Emits inline Perceus `inc_rc` for a `NichedPtr`: completely skips `0` (`#leaf`) and
/// low-bit tagged atoms; increments `[raw + 0]` inline for live local nodes.
pub(crate) fn emit_niched_pair_inc_rc<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, raw: Value) {
    let is_heap = emit_is_niched_heap_ptr(&mut fl.builder, raw);
    let inc_blk = fl.builder.create_block();
    let store_blk = fl.builder.create_block();
    let done_blk = fl.builder.create_block();
    fl.builder.ins().brif(is_heap, inc_blk, &[], done_blk, &[]);

    fl.builder.switch_to_block(inc_blk);
    fl.builder.seal_block(inc_blk);
    let mem = MachMemFlags::trusted();
    let rc = fl.builder.ins().load(types::I64, mem, raw, 0);
    // Single unsigned range check: `1 <= rc < RC_SATURATE_LIMIT` (excludes 0 and atomic bit).
    let rc_m1 = fl.builder.ins().iadd_imm_s(rc, -1);
    let ok = fl
        .builder
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThan, rc_m1, RC_INC_FAST_BOUND);
    fl.builder.ins().brif(ok, store_blk, &[], done_blk, &[]);

    fl.builder.switch_to_block(store_blk);
    fl.builder.seal_block(store_blk);
    let next_rc = fl.builder.ins().iadd_imm_s(rc, 1);
    fl.builder.ins().store(mem, next_rc, raw, 0);
    fl.builder.ins().jump(done_blk, &[]);

    fl.builder.switch_to_block(done_blk);
    fl.builder.seal_block(done_blk);
}

/// Emits inline Perceus `dec_rc` for a `NichedPtr`: completely skips `0` (`#leaf`) and
/// low-bit tagged atoms; decrements inline when `rc > 1`, calling cold `zed_jit_niched_pair_drop`
/// only when `rc == 1` (or atomic).
pub(crate) fn emit_niched_pair_dec_rc<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, raw: Value) {
    emit_niched_pair_dec_rc_raw(fl.mctx, &mut fl.builder, fl.ctx_val, raw);
}

/// Standalone `dec_rc` emitter usable in stack-guard prologues without `FuncLowerCtx`.
pub(crate) fn emit_niched_pair_dec_rc_raw<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    raw: Value,
) {
    let is_heap = emit_is_niched_heap_ptr(builder, raw);
    let check_blk = builder.create_block();
    let fast_blk = builder.create_block();
    let drop_blk = builder.create_block();
    let done_blk = builder.create_block();
    builder.ins().brif(is_heap, check_blk, &[], done_blk, &[]);

    builder.switch_to_block(check_blk);
    builder.seal_block(check_blk);
    let mem = MachMemFlags::trusted();
    let rc = builder.ins().load(types::I64, mem, raw, 0);
    // Single unsigned range check: `2 <= rc < RC_SATURATE_LIMIT` (excludes 0, 1, and atomic bit).
    let rc_m2 = builder.ins().iadd_imm_s(rc, -2);
    let fast_ok = builder
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThan, rc_m2, RC_DEC_FAST_BOUND);
    builder.ins().brif(fast_ok, fast_blk, &[], drop_blk, &[]);

    builder.switch_to_block(fast_blk);
    builder.seal_block(fast_blk);
    let next_rc = builder.ins().iadd_imm_s(rc, -1);
    builder.ins().store(mem, next_rc, raw, 0);
    builder.ins().jump(done_blk, &[]);

    builder.switch_to_block(drop_blk);
    builder.set_cold_block(drop_blk);
    builder.seal_block(drop_blk);
    let drop_fn = mctx
        .clif
        .declare_func_in_func(mctx.rt.pair.niched_pair_drop, builder.func);
    builder.ins().call(drop_fn, &[ctx_val, raw]);
    builder.ins().jump(done_blk, &[]);

    builder.switch_to_block(done_blk);
    builder.seal_block(done_blk);
}

/// Converts a `Word` `(wt, wp)` into a `NichedPtr(sentinel)` at a C-ABI entry wrapper boundary.
pub(crate) fn emit_entry_word_to_niched<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    wt: Value,
    wp: Value,
    sentinel: u32,
) -> Value {
    let atoms_ptr = entry_atoms_ptr(mctx, builder);
    let s_v = builder.ins().iconst(types::I32, i64::from(sentinel));
    let callee = mctx
        .clif
        .declare_func_in_func(mctx.rt.pair.word_to_niched_pair, builder.func);
    let call = builder
        .ins()
        .call(callee, &[ctx_val, atoms_ptr, wt, wp, s_v]);
    builder.inst_results(call)[0]
}

/// Materializes a `NichedPtr(sentinel)` into a `Word` `(rt, rp)` at a C-ABI entry wrapper boundary.
pub(crate) fn emit_entry_niched_to_word<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    raw: Value,
    sentinel: u32,
) -> (Value, Value) {
    let atoms_ptr = entry_atoms_ptr(mctx, builder);
    let s_v = builder.ins().iconst(types::I32, i64::from(sentinel));
    let callee = mctx
        .clif
        .declare_func_in_func(mctx.rt.pair.niched_pair_to_word, builder.func);
    let call = builder.ins().call(callee, &[ctx_val, atoms_ptr, raw, s_v]);
    let (rt, rp) = {
        let res = builder.inst_results(call);
        (res[0], res[1])
    };
    emit_niched_pair_dec_rc_raw(mctx, builder, ctx_val, raw);
    (rt, rp)
}

fn entry_atoms_ptr<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
) -> Value {
    if let Some(did) = mctx.atoms_data {
        let gv = mctx.clif.declare_data_in_func(did, builder.func);
        builder.ins().symbol_value(types::I64, gv)
    } else {
        builder.ins().iconst(types::I64, mctx.atoms_ptr)
    }
}

/// Returns `I64` (`1` if `raw` is a live heap `NichedPairNode*`,
/// i.e. `raw != 0 && (raw & 7) == 0`, else `0`).
pub(crate) fn emit_niched_is_node(builder: &mut FunctionBuilder<'_>, raw: Value) -> Value {
    let is_heap = emit_is_niched_heap_ptr(builder, raw);
    builder.ins().uextend(types::I64, is_heap)
}

/// Decrements `val` using the specialized niched-pair path or boxed `Word` RC helper.
pub(crate) fn emit_dec_val<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    pvid: zed_zir::ValueId,
    val: SsaVal,
) {
    if let SsaVal::NichedPtr(raw, _) = val {
        emit_niched_pair_dec_rc_raw(mctx, builder, ctx_val, raw);
        return;
    }
    let (wt, wp) = crate::abi_map::box_to_word(builder, val);
    let sym = mctx.share.rc_dec_sym(mctx.zir, &mctx.rt, pvid);
    let dec = mctx.clif.declare_func_in_func(sym, builder.func);
    builder.ins().call(dec, &[ctx_val, wt, wp]);
}

/// Increments `val` using the specialized niched-pair path or boxed `Word` RC helper.
pub(crate) fn emit_inc_val<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    vid: zed_zir::ValueId,
    val: SsaVal,
) {
    if let SsaVal::NichedPtr(raw, _) = val {
        emit_niched_pair_inc_rc(fl, raw);
        return;
    }
    let (wt, wp) = crate::abi_map::box_to_word(&mut fl.builder, val);
    let sym = fl.mctx.share.rc_inc_sym(fl.mctx.zir, &fl.mctx.rt, vid);
    let inc = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    fl.builder.ins().call(inc, &[fl.ctx_val, wt, wp]);
}

/// Emits the stack-guard overflow/cancel return for either a `NichedPtr` or boxed `Word` function.
pub(crate) fn emit_stack_guard_return<M: Module>(
    mctx: &LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    body: zed_zir::RegionId,
    st: Value,
    ret_p: Value,
) {
    let first_ret = mctx
        .zir
        .regions
        .get(body)
        .and_then(|r| r.results.first())
        .map(|&rv| mctx.opt.repr(rv));
    if matches!(first_ret, Some(crate::abi_map::ValRepr::NichedPtr(_))) {
        let shifted = builder.ins().ishl_imm_u(ret_p, 3);
        let tagged = builder.ins().bor_imm_u(shifted, 1);
        builder.ins().return_(&[tagged]);
    } else {
        builder.ins().return_(&[st, ret_p]);
    }
}

/// Unboxes loaded entry-wrapper arguments, converting `NichedPtr` inputs and tracking borrowed temps.
pub(crate) fn emit_entry_unbox_args<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    loaded: Vec<(crate::abi_map::ValRepr, Value, Value)>,
    param_modes: &[zed_zir::OwnershipMode],
    call_args: &mut Vec<Value>,
) -> Vec<Value> {
    let mut borrowed_temps = Vec::new();
    for (idx, (repr, wt, wp)) in loaded.into_iter().enumerate() {
        if let crate::abi_map::ValRepr::NichedPtr(s) = repr {
            let raw = emit_entry_word_to_niched(mctx, builder, ctx_val, wt, wp, s);
            if param_modes.get(idx).copied() == Some(zed_zir::OwnershipMode::Owned) {
                let dec = mctx
                    .clif
                    .declare_func_in_func(mctx.rt.dec_rc_atomic, builder.func);
                builder.ins().call(dec, &[ctx_val, wt, wp]);
            } else {
                borrowed_temps.push(raw);
            }
            call_args.push(raw);
        } else {
            crate::abi_map::unbox_from_word(builder, repr, wt, wp).push_values(call_args);
        }
    }
    borrowed_temps
}

/// Boxes an entry-wrapper return value, materializing `NichedPtr` back into a boxed `Word`.
pub(crate) fn emit_entry_box_ret<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    ret_reprs: &[crate::abi_map::ValRepr],
    raw_res: &[Value],
) -> Result<(Value, Value), crate::CodegenError> {
    if let Some(&first_r) = ret_reprs.first() {
        let mut pos = 0;
        Ok(match SsaVal::from_slice(first_r, raw_res, &mut pos)? {
            SsaVal::NichedPtr(raw, s) => emit_entry_niched_to_word(mctx, builder, ctx_val, raw, s),
            other => crate::abi_map::box_to_word(builder, other),
        })
    } else {
        Ok(crate::abi_map::box_to_word(builder, SsaVal::Unit))
    }
}

/// Lowers `PrimOp::TupleMake`, using the 24-byte niched pair slab when `out_repr` is `NichedPtr`.
pub(crate) fn emit_tuple_make_or_niched<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[zed_zir::ValueId],
    reuse_from: Option<zed_zir::ValueId>,
    out_repr: crate::abi_map::ValRepr,
) -> SsaVal {
    if let crate::abi_map::ValRepr::NichedPtr(sentinel) = out_repr
        && inputs.len() == 2
        && let (SsaVal::NichedPtr(l, _), SsaVal::NichedPtr(r, _)) =
            (fl.val(inputs[0]), fl.val(inputs[1]))
    {
        let reuse_raw = reuse_from.and_then(|rv| match fl.val(rv) {
            SsaVal::NichedPtr(raw, s) if s == sentinel => Some(raw),
            _ => {
                crate::ssa_restitute::emit_unconditional_dec_rc(fl, rv);
                None
            }
        });
        return emit_niched_pair_alloc(fl, l, r, reuse_raw, sentinel);
    }
    let boxed_reuse = match reuse_from {
        Some(rv) if matches!(fl.val(rv), SsaVal::Word(..)) => Some(rv),
        Some(rv) => {
            crate::ssa_restitute::emit_unconditional_dec_rc(fl, rv);
            None
        }
        None => None,
    };
    crate::ssa_coll::emit_word_seq_alloc(fl, inputs, boxed_reuse, true)
}

/// Lowers `PrimOp::TupleGet`, reading directly from `NichedPairNode` when the subject is `NichedPtr`.
pub(crate) fn emit_tuple_get_or_niched<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[zed_zir::ValueId],
    idx: u32,
    out_repr: crate::abi_map::ValRepr,
    is_take: bool,
) -> SsaVal {
    if idx <= 1
        && let Some(SsaVal::NichedPtr(raw, sentinel)) = inputs.first().map(|&v| fl.val(v))
    {
        return emit_niched_pair_get(fl, raw, idx, sentinel);
    }
    crate::scalar_ret_lower::tuple_get_or_scalar(fl, inputs, idx, out_repr, is_take)
}

/// Increments RC for `vid`, taking the niched-pair fast path or inline/boxed Word RC path.
pub(crate) fn emit_heap_or_niched_inc_rc<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    vid: zed_zir::ValueId,
) {
    match fl.val(vid) {
        SsaVal::NichedPtr(raw, _) => emit_niched_pair_inc_rc(fl, raw),
        _ => crate::ssa_flat_mut::emit_inline_rc_inc(fl, vid),
    }
}

/// Decrements RC for `vid`, taking the niched-pair fast path or inline/boxed Word RC path.
pub(crate) fn emit_heap_or_niched_dec_rc<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    vid: zed_zir::ValueId,
) {
    match fl.val(vid) {
        SsaVal::NichedPtr(raw, _) => emit_niched_pair_dec_rc(fl, raw),
        _ => crate::ssa_flat_mut::emit_inline_rc_dec(fl, vid),
    }
}
