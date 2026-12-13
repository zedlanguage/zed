//! Tuple, array, record, and failure-atom primitive SSA lowering helpers.

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_rt::tag;
use zed_zir::ValueId;

use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr, unbox_from_word};
use crate::closure_gen::pack_words_to_slot;
use crate::ssa_flat_vec::{emit_array_get_fast, emit_array_len_fast};
use crate::ssa_lower::FuncLowerCtx;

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
    let (ptr, len) = pack_words_to_slot(&mut fl.builder, &vals);
    let atoms_ptr = fl.atoms_ptr_val();
    let call = if let Some(old_vid) = reuse_from {
        let old_val = fl.val(old_vid);
        let (ot, op) = box_to_word(&mut fl.builder, old_val);
        let sym = if is_tuple {
            fl.mctx.rt.tuple_reuse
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

pub(crate) fn emit_tuple_get<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    idx: u32,
    out_repr: ValRepr,
    dismantle_take: bool,
) -> SsaVal {
    let tup_val = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let (tt, tp) = box_to_word(&mut fl.builder, tup_val);
    let idx_v = fl.builder.ins().iconst(types::I64, i64::from(idx));
    let atoms_ptr = fl.atoms_ptr_val();
    let sym = if dismantle_take {
        fl.mctx.rt.tuple_take
    } else {
        fl.mctx.rt.tuple_get
    };
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, tt, tp, idx_v]);
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    unbox_owned_word(fl, out_repr, rt, rp)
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
        let callee = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.atom_wrap_reuse, fl.builder.func);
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
    let (wt, wp) = box_to_word(&mut fl.builder, val);
    let id_v = fl.builder.ins().iconst(types::I32, i64::from(atom_id));
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.atom_is, fl.builder.func);
    let call = fl.builder.ins().call(callee, &[fl.ctx_val, wt, wp, id_v]);
    let b = fl.builder.inst_results(call)[0];
    convert_repr(&mut fl.builder, SsaVal::Bool(b), out_repr)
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
        let callee = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.record_make_reuse, fl.builder.func);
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

pub(crate) fn emit_record_get<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    field_id: u32,
    out_repr: ValRepr,
    dismantle_take: bool,
) -> SsaVal {
    let rec_val = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let (rt, rp) = box_to_word(&mut fl.builder, rec_val);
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
    let (ot, op) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    unbox_owned_word(fl, out_repr, ot, op)
}

pub(crate) fn emit_record_with<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    field_id: u32,
    out_repr: ValRepr,
) -> SsaVal {
    let base_val = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let new_val = inputs.get(1).map_or(SsaVal::Unit, |&v| fl.val(v));
    let (bt, bp) = box_to_word(&mut fl.builder, base_val);
    let (vt, vp) = box_to_word(&mut fl.builder, new_val);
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
    let (ot, op) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    unbox_owned_word(fl, out_repr, ot, op)
}
