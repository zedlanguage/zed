//! Tuple, array, record, and failure-atom primitive SSA lowering helpers.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_rt::{ObjTag, tag};
use zed_zir::ValueId;

use crate::abi_map::{
    INTERNAL_RESOURCE_TAG, SsaVal, ValRepr, box_to_word, convert_repr, unbox_from_word,
};
use crate::closure_gen::pack_words_to_slot;
use crate::ssa_coll_pair::{emit_atom_is_fast, emit_tuple_get_fast, emit_tuple_pair_alloc};
use crate::ssa_flat_vec::{
    FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_TAG_OFF, emit_array_get_fast, emit_array_len_fast, guard_step,
};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_prim_euclid::emit_atom_is_inline_word;

/// Unboxes an owned runtime-returned [`zed_rt::Word`] into `out_repr`, releasing
/// any unexpected heap object (such as `#errs(PSet)` from malformed dynamic inputs)
/// on a cold branch whenever `out_repr` is unboxed so Perceus never leaks RC heap slots.
pub(crate) fn unbox_owned_word<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    out_repr: ValRepr,
    rt: Value,
    rp: Value,
) -> SsaVal {
    if out_repr == ValRepr::BoxedWord {
        return SsaVal::Word(rt, rp);
    }
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, rt, tag::HEAP_PTR as i64);
    let dec_blk = fl.builder.create_block();
    fl.builder.set_cold_block(dec_blk);
    let cont_blk = fl.builder.create_block();
    fl.builder.ins().brif(is_heap, dec_blk, &[], cont_blk, &[]);
    fl.builder.switch_to_block(dec_blk);
    fl.builder.seal_block(dec_blk);
    let dec = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.dec_rc_atomic, fl.builder.func);
    fl.builder.ins().call(dec, &[fl.ctx_val, rt, rp]);
    fl.builder.ins().jump(cont_blk, &[]);
    fl.builder.switch_to_block(cont_blk);
    fl.builder.seal_block(cont_blk);
    unbox_from_word(&mut fl.builder, out_repr, rt, rp)
}

pub(crate) fn emit_word_seq_alloc<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    reuse_from: Option<ValueId>,
    is_tuple: bool,
) -> SsaVal {
    let vals = fl.vals(inputs);
    if is_tuple && reuse_from.is_none() && vals.len() == 2 {
        return emit_tuple_pair_alloc(fl, vals[0], vals[1]);
    }
    let (ptr, len) = pack_words_to_slot(&mut fl.builder, &vals);
    let atoms_ptr = fl.atoms_ptr_val();
    let call = if let Some(old_vid) = reuse_from {
        let old_val = fl.val(old_vid);
        let (ot, op) = box_to_word(&mut fl.builder, old_val);
        let sym = if is_tuple {
            crate::ssa_lower_ext::ssa_ump_reuse::select_tuple_reuse_sym(fl, old_vid, ot, op)
        } else {
            fl.mctx.rt.array_reuse
        };
        let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
        fl.builder
            .ins()
            .call(callee, &[fl.ctx_val, atoms_ptr, ot, op, ptr, len])
    } else {
        let sym = if is_tuple {
            fl.mctx.rt.tuple_new
        } else {
            fl.mctx.rt.array_new
        };
        let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
        fl.builder
            .ins()
            .call(callee, &[fl.ctx_val, atoms_ptr, ptr, len])
    };
    let res = fl.builder.inst_results(call);
    SsaVal::Word(res[0], res[1])
}

fn emit_tuple_get_slow<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    tup_vid: Option<ValueId>,
    (tt, tp): (Value, Value),
    idx: u32,
    dismantle_take: bool,
) -> (Value, Value) {
    let idx_v = fl.builder.ins().iconst(types::I64, i64::from(idx));
    let atoms_ptr = fl.atoms_ptr_val();
    let sym = if dismantle_take {
        crate::ssa_lower_ext::ssa_ump_reuse::select_tuple_take_sym(fl, tup_vid, tt, tp)
    } else {
        fl.mctx.rt.tuple_get
    };
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, tt, tp, idx_v]);
    let r = fl.builder.inst_results(call);
    (r[0], r[1])
}

pub(crate) fn emit_tuple_get<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    idx: u32,
    out_repr: ValRepr,
    dismantle_take: bool,
) -> SsaVal {
    if !dismantle_take && fl.mctx.zir.funcs.len() <= 32 {
        return emit_tuple_get_fast(fl, inputs, idx, out_repr);
    }
    let tup_val = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let (tt, tp) = box_to_word(&mut fl.builder, tup_val);
    let byte_off = i32::try_from(idx)
        .ok()
        .and_then(|i| i.checked_mul(16))
        .and_then(|o| o.checked_add(FLAT_DATA_OFF));
    let Some(off) = byte_off.filter(|_| {
        !dismantle_take
            && (fl.mctx.ext.o15b.active_borrowed_tuple_get
                || crate::ssa_flat_mut::in_hot_loop_or_small_module(fl))
    }) else {
        let (rt, rp) =
            emit_tuple_get_slow(fl, inputs.first().copied(), (tt, tp), idx, dismantle_take);
        return unbox_owned_word(fl, out_repr, rt, rp);
    };
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);

    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, tt, tag::HEAP_PTR as i64);
    guard_step(&mut fl.builder, is_heap, slow_blk);
    let non_null = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, tp, 0);
    guard_step(&mut fl.builder, non_null, slow_blk);
    let mf = MachMemFlags::trusted();
    let obj_tag = fl.builder.ins().uload8(types::I64, mf, tp, FLAT_TAG_OFF);
    let is_tup = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, obj_tag, ObjTag::Tuple as i64);
    guard_step(&mut fl.builder, is_tup, slow_blk);
    let len = fl.builder.ins().uload32(mf, tp, FLAT_LEN_OFF);
    let in_b = fl
        .builder
        .ins()
        .icmp_imm_u(IntCC::UnsignedGreaterThan, len, i64::from(idx));
    guard_step(&mut fl.builder, in_b, slow_blk);

    let et = fl.builder.ins().load(types::I64, mf, tp, off);
    let ep = fl.builder.ins().load(types::I64, mf, tp, off + 8);
    if fl.mctx.ext.o15b.active_borrowed_tuple_get {
        fl.builder
            .ins()
            .jump(merge_blk, &[BlockArg::Value(et), BlockArg::Value(ep)]);
    } else {
        crate::ssa_stack_fast::emit_tuple_elem_inc_rc(fl, mf, et, ep, merge_blk);
    }

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (st, sp) = emit_tuple_get_slow(fl, None, (tt, tp), idx, false);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(st), BlockArg::Value(sp)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    let (mt, mp) = (ps[0], ps[1]);
    unbox_owned_word(fl, out_repr, mt, mp)
}

pub(crate) fn emit_array_get<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
    elide_bounds: bool,
) -> SsaVal {
    emit_array_get_fast(fl, inputs, out_repr, elide_bounds)
}

pub(crate) fn emit_array_get_slow<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    ct: Value,
    cp: Value,
    idx_v: SsaVal,
    out_repr: ValRepr,
    elide_bounds: bool,
) -> SsaVal {
    let (rt, rp) = if elide_bounds && let SsaVal::I64(idx_i64) = idx_v {
        let callee = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.array_get_unchecked, fl.builder.func);
        let call = fl
            .builder
            .ins()
            .call(callee, &[fl.ctx_val, ct, cp, idx_i64]);
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    } else {
        let (it, ip) = box_to_word(&mut fl.builder, idx_v);
        let atoms_ptr = fl.atoms_ptr_val();
        let callee = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.array_get, fl.builder.func);
        let call = fl
            .builder
            .ins()
            .call(callee, &[fl.ctx_val, atoms_ptr, ct, cp, it, ip]);
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    unbox_owned_word(fl, out_repr, rt, rp)
}

pub(crate) fn emit_array_len<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    emit_array_len_fast(fl, inputs, out_repr)
}

pub(crate) fn emit_array_slice<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let av = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let sv = inputs.get(1).map_or(SsaVal::Unit, |&v| fl.val(v));
    let ev = inputs.get(2).map_or(SsaVal::Unit, |&v| fl.val(v));
    let (at, ap) = box_to_word(&mut fl.builder, av);
    let (st, sp) = box_to_word(&mut fl.builder, sv);
    let (et, ep) = box_to_word(&mut fl.builder, ev);
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.array_slice, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, at, ap, st, sp, et, ep]);
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    unbox_owned_word(fl, out_repr, rt, rp)
}

pub(crate) fn emit_unary_rt_word<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    rt_sym: ClifFuncId,
    out_repr: ValRepr,
) -> SsaVal {
    let val = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let (wt, wp) = box_to_word(&mut fl.builder, val);
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl.mctx.clif.declare_func_in_func(rt_sym, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, wt, wp]);
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    unbox_owned_word(fl, out_repr, rt, rp)
}

pub(crate) fn emit_atom_wrap<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    atom_id: u32,
    inputs: &[ValueId],
    reuse_from: Option<ValueId>,
) -> SsaVal {
    let vals = fl.vals(inputs);
    let (ptr, len) = pack_words_to_slot(&mut fl.builder, &vals);
    let atoms_ptr = fl.atoms_ptr_val();
    let id_v = fl.builder.ins().iconst(types::I32, i64::from(atom_id));
    let call = if let Some(old_vid) = reuse_from {
        let old_val = fl.val(old_vid);
        let (ot, op) = box_to_word(&mut fl.builder, old_val);
        let sym =
            crate::ssa_lower_ext::ssa_ump_reuse::select_atom_wrap_reuse_sym(fl, old_vid, ot, op);
        let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
        fl.builder
            .ins()
            .call(callee, &[fl.ctx_val, atoms_ptr, ot, op, id_v, ptr, len])
    } else {
        let callee = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.atom_wrap, fl.builder.func);
        fl.builder
            .ins()
            .call(callee, &[fl.ctx_val, atoms_ptr, id_v, ptr, len])
    };
    let r = fl.builder.inst_results(call);
    SsaVal::Word(r[0], r[1])
}

pub(crate) fn emit_atom_is<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    atom_id: u32,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let val = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    if let SsaVal::NichedPtr(raw, sentinel) = val {
        return crate::ssa_niche_pair::emit_niched_pair_atom_is(
            fl, raw, sentinel, atom_id, out_repr,
        );
    }
    if fl.mctx.zir.funcs.len() <= 32 {
        return emit_atom_is_fast(fl, atom_id, val, out_repr);
    }
    let raw_bool = match val {
        SsaVal::Unit | SsaVal::Bool(_) | SsaVal::I64(_) | SsaVal::F32(_) | SsaVal::F64(_) => {
            fl.builder.ins().iconst(types::I8, 0)
        }
        SsaVal::Atom(p) => fl
            .builder
            .ins()
            .icmp_imm_s(IntCC::Equal, p, i64::from(atom_id)),
        SsaVal::NichedPtr(raw, sentinel) => {
            return crate::ssa_niche_pair::emit_niched_pair_atom_is(
                fl, raw, sentinel, atom_id, out_repr,
            );
        }
        SsaVal::Word(wt, wp)
            if atom_id < INTERNAL_RESOURCE_TAG
                && crate::ssa_flat_mut::in_direct_loop_or_small_module(fl) =>
        {
            emit_atom_is_inline_word(fl, wt, wp, atom_id)
        }
        SsaVal::Word(wt, wp) => {
            let id_v = fl.builder.ins().iconst(types::I32, i64::from(atom_id));
            let callee = fl
                .mctx
                .clif
                .declare_func_in_func(fl.mctx.rt.atom_is, fl.builder.func);
            let call = fl.builder.ins().call(callee, &[fl.ctx_val, wt, wp, id_v]);
            fl.builder.inst_results(call)[0]
        }
    };
    convert_repr(&mut fl.builder, SsaVal::Bool(raw_bool), out_repr)
}

pub(crate) fn emit_is_any_atom<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let val = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let raw_bool = match val {
        SsaVal::Unit | SsaVal::Bool(_) | SsaVal::I64(_) | SsaVal::F32(_) | SsaVal::F64(_) => {
            fl.builder.ins().iconst(types::I8, 0)
        }
        SsaVal::Atom(_) => fl.builder.ins().iconst(types::I8, 1),
        SsaVal::NichedPtr(raw, _) => {
            return crate::ssa_niche_pair::emit_niched_pair_is_any_atom(fl, raw, out_repr);
        }
        SsaVal::Word(wt, wp) => {
            let callee = fl
                .mctx
                .clif
                .declare_func_in_func(fl.mctx.rt.user_atom_id, fl.builder.func);
            let call = fl.builder.ins().call(callee, &[fl.ctx_val, wt, wp]);
            let id = fl.builder.inst_results(call)[0];
            let neg1 = fl.builder.ins().iconst(types::I64, -1);
            fl.builder.ins().icmp(IntCC::NotEqual, id, neg1)
        }
    };
    convert_repr(&mut fl.builder, SsaVal::Bool(raw_bool), out_repr)
}

pub(crate) fn emit_record_make<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    reuse_from: Option<ValueId>,
) -> SsaVal {
    let vals = fl.vals(inputs);
    let (ptr, len) = pack_words_to_slot(&mut fl.builder, &vals);
    let atoms_ptr = fl.atoms_ptr_val();
    let call = if let Some(old_vid) = reuse_from {
        let old_val = fl.val(old_vid);
        let (ot, op) = box_to_word(&mut fl.builder, old_val);
        let sym =
            crate::ssa_lower_ext::ssa_ump_reuse::select_record_make_reuse_sym(fl, old_vid, ot, op);
        let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
        fl.builder
            .ins()
            .call(callee, &[fl.ctx_val, atoms_ptr, ot, op, ptr, len])
    } else {
        let callee = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.record_make, fl.builder.func);
        fl.builder
            .ins()
            .call(callee, &[fl.ctx_val, atoms_ptr, ptr, len])
    };
    let res = fl.builder.inst_results(call);
    SsaVal::Word(res[0], res[1])
}

pub(crate) fn emit_record_get_slow<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rt: Value,
    rp: Value,
    field_id: u32,
    dismantle_take: bool,
) -> (Value, Value) {
    let fid = fl.builder.ins().iconst(types::I32, i64::from(field_id));
    let atoms_ptr = fl.atoms_ptr_val();
    let sym = if dismantle_take {
        fl.mctx.rt.record_take
    } else {
        fl.mctx.rt.record_get
    };
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, rt, rp, fid]);
    let r = fl.builder.inst_results(call);
    (r[0], r[1])
}

pub(crate) fn emit_record_get<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    field_id: u32,
    out_repr: ValRepr,
    dismantle_take: bool,
) -> SsaVal {
    crate::ssa_flat_mut::emit_record_get_fast(fl, inputs, field_id, out_repr, dismantle_take)
}

pub(crate) fn emit_record_with_slow<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    bt: Value,
    bp: Value,
    field_id: u32,
    vt: Value,
    vp: Value,
) -> (Value, Value) {
    let fid = fl.builder.ins().iconst(types::I32, i64::from(field_id));
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.record_with, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, bt, bp, fid, vt, vp]);
    let r = fl.builder.inst_results(call);
    (r[0], r[1])
}

pub(crate) fn emit_record_with<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    field_id: u32,
    out_repr: ValRepr,
) -> SsaVal {
    crate::ssa_flat_mut::emit_record_with_fast(fl, inputs, field_id, out_repr)
}
