//! Inline Cranelift SSA fast paths for flat unboxed `i64`/`f64` arrays
//! ([`ObjTag::FlatI64`], [`ObjTag::FlatF64`]).
//!
//! Layout invariants (verified against [`zed_rt::RcHeader`]):
//! - `+0`: `u64` refcount (`== 1` iff uniquely owned and non-atomic)
//! - `+8`: `u8` [`ObjTag`] (`20` = `FlatI64`, `21` = `FlatF64`, `6` = `AtomPayload`)
//! - `+12`: `u32` logical length `len`
//! - `+16`: `u32` allocated capacity `cap`
//! - `+24`: inline 8-byte-aligned `[i64; cap]` or canonical-NaN `[f64; cap]`

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_rt::{ObjTag, tag};
use zed_zir::{NodeId, ValueId};

use crate::abi_map::{SsaVal, ValRepr, box_to_word, canonicalize_f64_ssa, unbox_from_word};
use crate::ssa_coll::{emit_array_get_slow, emit_unary_rt_word, unbox_owned_word};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_restitute::compute_call_restitute_mask;

pub(crate) const FLAT_RC_OFF: i32 = 0;
pub(crate) const FLAT_TAG_OFF: i32 = 8;
pub(crate) const FLAT_LEN_OFF: i32 = 12;
pub(crate) const FLAT_CAP_OFF: i32 = 16;
pub(crate) const FLAT_DATA_OFF: i32 = 24;

const _: () = {
    assert!(ObjTag::FlatI64 as u64 == 20);
    assert!(ObjTag::FlatF64 as u64 == 21);
    assert!(ObjTag::AtomPayload as u64 == 6);
    assert!(tag::INT == 2);
    assert!(tag::F64 == 3);
    assert!((ObjTag::FlatI64 as u64) - 18 == tag::INT);
    assert!((ObjTag::FlatF64 as u64) - 18 == tag::F64);
};

#[derive(Clone, Copy)]
pub(crate) enum FlatElemSsa {
    I64(Value),
    F64(Value),
    Word(Value, Value),
}

impl FlatElemSsa {
    pub(crate) fn from_ssa(v: SsaVal) -> Option<Self> {
        match v {
            SsaVal::I64(x) => Some(Self::I64(x)),
            SsaVal::F64(x) => Some(Self::F64(x)),
            SsaVal::Word(t, p) => Some(Self::Word(t, p)),
            _ => None,
        }
    }
}

pub(crate) fn classify_index(
    b: &mut FunctionBuilder<'_>,
    idx_v: SsaVal,
    elide_bounds: bool,
) -> Option<(Option<Value>, Value, bool)> {
    match idx_v {
        SsaVal::I64(i) => Some((None, i, elide_bounds)),
        SsaVal::Word(it, ip) => Some((
            Some(b.ins().icmp_imm_s(IntCC::Equal, it, tag::INT as i64)),
            ip,
            false,
        )),
        _ => None,
    }
}

pub(crate) fn emit_flat_get_tag_ok(
    b: &mut FunctionBuilder<'_>,
    obj_tag: Value,
    out_repr: ValRepr,
) -> Value {
    match out_repr {
        ValRepr::UnboxedI64 => b
            .ins()
            .icmp_imm_s(IntCC::Equal, obj_tag, ObjTag::FlatI64 as i64),
        ValRepr::UnboxedF64 => b
            .ins()
            .icmp_imm_s(IntCC::Equal, obj_tag, ObjTag::FlatF64 as i64),
        _ => {
            let delta = b.ins().iadd_imm_s(obj_tag, -(ObjTag::FlatI64 as i64));
            b.ins().icmp_imm_u(IntCC::UnsignedLessThanOrEqual, delta, 1)
        }
    }
}

pub(crate) fn emit_flat_elem_store(
    b: &mut FunctionBuilder<'_>,
    elem_ptr: Value,
    elem: FlatElemSsa,
) {
    let mf = MachMemFlags::trusted();
    match elem {
        FlatElemSsa::I64(v) | FlatElemSsa::Word(_, v) => {
            b.ins().store(mf, v, elem_ptr, FLAT_DATA_OFF);
        }
        FlatElemSsa::F64(v) => {
            let canon = canonicalize_f64_ssa(b, v);
            b.ins().store(mf, canon, elem_ptr, FLAT_DATA_OFF);
        }
    }
}

/// Emits sequential short-circuit guard `if cond { next_blk } else { slow_blk }`,
/// avoiding `setcc` + `testb` register materialization on x86-64.
pub(crate) fn guard_step(b: &mut FunctionBuilder<'_>, cond: Value, slow_blk: Block) {
    let next_blk = b.create_block();
    b.ins().brif(cond, next_blk, &[], slow_blk, &[]);
    b.switch_to_block(next_blk);
    b.seal_block(next_blk);
}

pub(crate) fn guard_heap_pre(
    b: &mut FunctionBuilder<'_>,
    ct: Value,
    extra: Option<Value>,
    slow_blk: Block,
) {
    let is_heap = b.ins().icmp_imm_s(IntCC::Equal, ct, tag::HEAP_PTR as i64);
    guard_step(b, is_heap, slow_blk);
    if let Some(e) = extra {
        guard_step(b, e, slow_blk);
    }
}

pub(crate) fn emit_flat_get_load(
    b: &mut FunctionBuilder<'_>,
    cp: Value,
    idx_reg: Value,
    obj_tag: Value,
    out_repr: ValRepr,
) -> SsaVal {
    let mf = MachMemFlags::trusted();
    let off = b.ins().ishl_imm_s(idx_reg, 3);
    let ptr = b.ins().iadd(cp, off);
    match out_repr {
        ValRepr::UnboxedI64 => SsaVal::I64(b.ins().load(types::I64, mf, ptr, FLAT_DATA_OFF)),
        ValRepr::UnboxedF64 => SsaVal::F64(b.ins().load(types::F64, mf, ptr, FLAT_DATA_OFF)),
        _ => {
            let v = b.ins().load(types::I64, mf, ptr, FLAT_DATA_OFF);
            let wt = b
                .ins()
                .iadd_imm_s(obj_tag, (tag::INT as i64) - (ObjTag::FlatI64 as i64));
            SsaVal::Word(wt, v)
        }
    }
}

pub(crate) fn jump_ssa(b: &mut FunctionBuilder<'_>, dst: Block, val: SsaVal) {
    let mut vals = Vec::with_capacity(2);
    val.push_values(&mut vals);
    let args: Vec<BlockArg> = vals.into_iter().map(BlockArg::Value).collect();
    b.ins().jump(dst, &args);
}

pub(crate) fn create_slow_merge<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    repr: ValRepr,
) -> (Block, Block) {
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    let mut tys = Vec::with_capacity(2);
    repr.push_block_types(&mut tys);
    for ty in tys {
        fl.builder.append_block_param(merge_blk, ty);
    }
    (slow_blk, merge_blk)
}

fn finish_merge_val<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    merge_blk: Block,
    repr: ValRepr,
) -> SsaVal {
    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    match repr {
        ValRepr::UnboxedI64 => SsaVal::I64(ps[0]),
        ValRepr::UnboxedF64 => SsaVal::F64(ps[0]),
        _ => SsaVal::Word(ps[0], ps[1]),
    }
}

pub(crate) fn finish_word_merge<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    merge_blk: Block,
    out_repr: ValRepr,
) -> SsaVal {
    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    let (mt, mp) = (ps[0], ps[1]);
    unbox_from_word(&mut fl.builder, out_repr, mt, mp)
}

/// Emits `PrimOp::ArrayGet` with an inline `FlatI64`/`FlatF64` fast path
/// (eliding the bounds check when `elide_bounds == true`) and cold C-ABI fallback.
pub(crate) fn emit_array_get_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
    elide_bounds: bool,
) -> SsaVal {
    let coll_v = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let idx_v = inputs.get(1).map_or(SsaVal::Unit, |&v| fl.val(v));
    let (ct, cp) = box_to_word(&mut fl.builder, coll_v);
    let hoisted = fl.mctx.ext.hoisted_flat_vecs.get(cp);
    let hoisted_arr = inputs
        .first()
        .and_then(|&v| fl.mctx.ext.active_frame_slots.flat_licm.lookup(v, out_repr));
    if hoisted.is_none()
        && hoisted_arr.is_none()
        && let Some(v) =
            crate::ssa_flat_field_load::try_emit_flat_field_get(fl, inputs, out_repr, elide_bounds)
    {
        return v;
    }
    let idx_fast = classify_index(&mut fl.builder, idx_v, elide_bounds);
    if !matches!(
        out_repr,
        ValRepr::UnboxedI64 | ValRepr::UnboxedF64 | ValRepr::BoxedWord
    ) {
        return emit_array_get_slow(fl, ct, cp, idx_v, out_repr, elide_bounds);
    }
    let Some((idx_ok, idx_reg, elide)) = idx_fast else {
        return emit_array_get_slow(fl, ct, cp, idx_v, out_repr, elide_bounds);
    };
    let (slow_blk, merge_blk) = create_slow_merge(fl, out_repr);
    let fast_val = if let Some(h) = hoisted_arr {
        crate::ssa_flat_licm::emit_hoisted_flat_get(fl, h, idx_ok, idx_reg, out_repr, slow_blk)
    } else {
        if hoisted.is_none() {
            guard_heap_pre(&mut fl.builder, ct, idx_ok, slow_blk);
        } else if let Some(ok) = idx_ok {
            guard_step(&mut fl.builder, ok, slow_blk);
        }
        let mf = MachMemFlags::trusted();
        let obj_tag = hoisted.map_or_else(
            || fl.builder.ins().uload8(types::I64, mf, cp, FLAT_TAG_OFF),
            |h| h.obj_tag,
        );
        let tag_ok = emit_flat_get_tag_ok(&mut fl.builder, obj_tag, out_repr);
        guard_step(&mut fl.builder, tag_ok, slow_blk);
        if !elide {
            let len =
                hoisted.map_or_else(|| fl.builder.ins().uload32(mf, cp, FLAT_LEN_OFF), |h| h.len);
            let in_b = fl.builder.ins().icmp(IntCC::UnsignedLessThan, idx_reg, len);
            guard_step(&mut fl.builder, in_b, slow_blk);
        }
        emit_flat_get_load(&mut fl.builder, cp, idx_reg, obj_tag, out_repr)
    };
    jump_ssa(&mut fl.builder, merge_blk, fast_val);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let slow_val = emit_array_get_slow(fl, ct, cp, idx_v, out_repr, elide);
    jump_ssa(&mut fl.builder, merge_blk, slow_val);
    finish_merge_val(fl, merge_blk, out_repr)
}

/// Emits `PrimOp::ArrayLen` with an inline `FlatI64`/`FlatF64` header-load fast path.
pub(crate) fn emit_array_len_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    if !matches!(out_repr, ValRepr::UnboxedI64 | ValRepr::BoxedWord) {
        return emit_unary_rt_word(fl, inputs, fl.mctx.rt.len, out_repr);
    }
    let val = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let (ct, cp) = box_to_word(&mut fl.builder, val);
    let hoisted = fl.mctx.ext.hoisted_flat_vecs.get(cp);
    let (slow_blk, merge_blk) = create_slow_merge(fl, out_repr);
    if hoisted.is_none() {
        guard_heap_pre(&mut fl.builder, ct, None, slow_blk);
    }
    let mf = MachMemFlags::trusted();
    let obj_tag = hoisted.map_or_else(
        || fl.builder.ins().uload8(types::I64, mf, cp, FLAT_TAG_OFF),
        |h| h.obj_tag,
    );
    let delta = fl
        .builder
        .ins()
        .iadd_imm_s(obj_tag, -(ObjTag::FlatI64 as i64));
    let is_flat = fl
        .builder
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, delta, 1);
    guard_step(&mut fl.builder, is_flat, slow_blk);
    let len = hoisted.map_or_else(|| fl.builder.ins().uload32(mf, cp, FLAT_LEN_OFF), |h| h.len);
    let fast_val = if out_repr == ValRepr::UnboxedI64 {
        SsaVal::I64(len)
    } else {
        SsaVal::Word(fl.builder.ins().iconst(types::I64, tag::INT as i64), len)
    };
    jump_ssa(&mut fl.builder, merge_blk, fast_val);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.len, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, ct, cp]);
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    let slow_val = unbox_owned_word(fl, out_repr, rt, rp);
    jump_ssa(&mut fl.builder, merge_blk, slow_val);
    finish_merge_val(fl, merge_blk, out_repr)
}

pub(crate) fn call_array_set_slow_word<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    mask: Option<Value>,
    at: Value,
    ap: Value,
    idx_v: SsaVal,
    val_v: SsaVal,
) -> (Value, Value) {
    let (bt, bp) = box_to_word(&mut fl.builder, idx_v);
    let (ct, cp) = box_to_word(&mut fl.builder, val_v);
    let atoms_ptr = fl.atoms_ptr_val();
    let call = if let Some(m) = mask {
        let callee = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.pvec_set_restitute, fl.builder.func);
        fl.builder
            .ins()
            .call(callee, &[fl.ctx_val, atoms_ptr, m, at, ap, bt, bp, ct, cp])
    } else {
        let callee = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.coll.pvec_set, fl.builder.func);
        fl.builder
            .ins()
            .call(callee, &[fl.ctx_val, atoms_ptr, at, ap, bt, bp, ct, cp])
    };
    let r = fl.builder.inst_results(call);
    (r[0], r[1])
}

pub(crate) fn guard_uniq_and_tag(
    b: &mut FunctionBuilder<'_>,
    ap: Value,
    elem: FlatElemSsa,
    slow_blk: Block,
) {
    let mf = MachMemFlags::trusted();
    let rc = b.ins().load(types::I64, mf, ap, FLAT_RC_OFF);
    let obj_tag = b.ins().uload8(types::I64, mf, ap, FLAT_TAG_OFF);
    let hdr_ok = match elem {
        FlatElemSsa::I64(_) | FlatElemSsa::F64(_) => {
            let want = if matches!(elem, FlatElemSsa::I64(_)) {
                ObjTag::FlatI64 as i64
            } else {
                ObjTag::FlatF64 as i64
            };
            let rc_bad = b.ins().bxor_imm_s(rc, 1);
            let tag_bad = b.ins().bxor_imm_s(obj_tag, want);
            let both_bad = b.ins().bor(rc_bad, tag_bad);
            b.ins().icmp_imm_s(IntCC::Equal, both_bad, 0)
        }
        FlatElemSsa::Word(vt, _) => {
            let is_uniq = b.ins().icmp_imm_s(IntCC::Equal, rc, 1);
            guard_step(b, is_uniq, slow_blk);
            let delta = b.ins().iadd_imm_s(obj_tag, -(ObjTag::FlatI64 as i64));
            let is_flat = b.ins().icmp_imm_u(IntCC::UnsignedLessThanOrEqual, delta, 1);
            let exp_vt = b
                .ins()
                .iadd_imm_s(obj_tag, (tag::INT as i64) - (ObjTag::FlatI64 as i64));
            let vt_ok = b.ins().icmp(IntCC::Equal, vt, exp_vt);
            b.ins().band(is_flat, vt_ok)
        }
    };
    guard_step(b, hdr_ok, slow_blk);
}

/// Emits `PrimOp::ArraySet` with an inline Perceus `rc == 1` `FlatI64`/`FlatF64`
/// fast path (for both restituting and non-restituting calls) and cold C-ABI fallback.
pub(crate) fn emit_array_set_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    inputs: &[ValueId],
    out_repr: ValRepr,
    elide_bounds: bool,
) -> SsaVal {
    let mask = compute_call_restitute_mask(fl, nid);
    let arr_v = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let idx_v = inputs.get(1).map_or(SsaVal::Unit, |&v| fl.val(v));
    let val_v = inputs.get(2).map_or(SsaVal::Unit, |&v| fl.val(v));
    let (at, ap) = box_to_word(&mut fl.builder, arr_v);
    let idx_fast = classify_index(&mut fl.builder, idx_v, elide_bounds);
    let (Some((idx_ok, idx_reg, elide)), Some(elem)) = (idx_fast, FlatElemSsa::from_ssa(val_v))
    else {
        let (rt, rp) = call_array_set_slow_word(fl, mask, at, ap, idx_v, val_v);
        return unbox_from_word(&mut fl.builder, out_repr, rt, rp);
    };
    let (slow_blk, merge_blk) = create_slow_merge(fl, ValRepr::BoxedWord);
    guard_heap_pre(&mut fl.builder, at, idx_ok, slow_blk);
    guard_uniq_and_tag(&mut fl.builder, ap, elem, slow_blk);
    let mf = MachMemFlags::trusted();
    if !elide {
        let len = fl.builder.ins().uload32(mf, ap, FLAT_LEN_OFF);
        let in_b = fl.builder.ins().icmp(IntCC::UnsignedLessThan, idx_reg, len);
        guard_step(&mut fl.builder, in_b, slow_blk);
    }
    let off = fl.builder.ins().ishl_imm_s(idx_reg, 3);
    let ptr = fl.builder.ins().iadd(ap, off);
    emit_flat_elem_store(&mut fl.builder, ptr, elem);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(at), BlockArg::Value(ap)]);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (rt, rp) = call_array_set_slow_word(fl, mask, at, ap, idx_v, val_v);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);
    finish_word_merge(fl, merge_blk, out_repr)
}

fn call_array_push_slow_word<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    at: Value,
    ap: Value,
    val_v: SsaVal,
) -> (Value, Value) {
    let (vt, vp) = box_to_word(&mut fl.builder, val_v);
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.coll.pvec_push, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, at, ap, vt, vp]);
    let r = fl.builder.inst_results(call);
    (r[0], r[1])
}

/// Emits `PrimOp::ArrayPush` with an inline Perceus `rc == 1 && len < cap`
/// `FlatI64`/`FlatF64` fast path and cold growth/promotion fallback.
pub(crate) fn emit_array_push_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let arr_v = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let val_v = inputs.get(1).map_or(SsaVal::Unit, |&v| fl.val(v));
    let (at, ap) = box_to_word(&mut fl.builder, arr_v);
    let Some(elem) = FlatElemSsa::from_ssa(val_v) else {
        let (rt, rp) = call_array_push_slow_word(fl, at, ap, val_v);
        return unbox_from_word(&mut fl.builder, out_repr, rt, rp);
    };
    let (slow_blk, merge_blk) = create_slow_merge(fl, ValRepr::BoxedWord);
    let mf = MachMemFlags::trusted();
    let len =
        if let Some(l) = crate::ssa_o15b_push::try_fast_push_len(fl, inputs, elem, ap, slow_blk) {
            l
        } else {
            guard_heap_pre(&mut fl.builder, at, None, slow_blk);
            guard_uniq_and_tag(&mut fl.builder, ap, elem, slow_blk);
            let l = fl.builder.ins().uload32(mf, ap, FLAT_LEN_OFF);
            let cap = fl.builder.ins().uload32(mf, ap, FLAT_CAP_OFF);
            let has_cap = fl.builder.ins().icmp(IntCC::UnsignedLessThan, l, cap);
            guard_step(&mut fl.builder, has_cap, slow_blk);
            l
        };
    let off = fl.builder.ins().ishl_imm_s(len, 3);
    let ptr = fl.builder.ins().iadd(ap, off);
    emit_flat_elem_store(&mut fl.builder, ptr, elem);
    let next_len64 = fl.builder.ins().iadd_imm_s(len, 1);
    let next_len32 = fl.builder.ins().ireduce(types::I32, next_len64);
    fl.builder.ins().store(mf, next_len32, ap, FLAT_LEN_OFF);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(at), BlockArg::Value(ap)]);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (rt, rp) = call_array_push_slow_word(fl, at, ap, val_v);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);
    finish_word_merge(fl, merge_blk, out_repr)
}
