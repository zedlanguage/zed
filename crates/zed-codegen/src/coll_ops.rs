//! Native Cranelift SSA lowering and C-ABI symbol registration for `R3-01`
//! persistent collections (`PVec`, `PMap`, `PSet`), zero-copy `Bytes`, and
//! exact integer `Range` primitives (`coll-codegen`).

#![forbid(unsafe_code)]

#[path = "ssa_type_test.rs"]
mod ssa_type_test;

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, Type, Value, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_rt::{SMALL_INLINE_CAP, tag};
use zed_zir::{NodeId, PrimOp, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, make_sig};
use crate::closure_gen::pack_words_to_slot;
use crate::match_gen::interval_set::{emit_interval_set_pack, emit_test_interval_set_ssa};
use crate::ssa_flat_map::{
    emit_flat_map_contains_fast, emit_flat_map_get_fast, emit_flat_map_len_fast,
    emit_flat_map_set_fast,
};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_restitute::{
    emit_array_push_fast, emit_array_set_fast, try_emit_pvec_pop_restitute,
};
use crate::{rt_coll, rt_coll_map, rt_coll_seq};

const I64: Type = types::I64;
const WORD: &[Type] = &[I64, I64];
const W1: &[Type] = &[I64, I64, I64, I64];
const W1_F: &[Type] = &[I64, I64, I64, I64, types::I8];
const W2: &[Type] = &[I64, I64, I64, I64, I64, I64];
const W2_F: &[Type] = &[I64, I64, I64, I64, I64, I64, types::I8];
const W2_OP: &[Type] = &[I64, types::I32, I64, I64, I64, I64, I64];
const W3: &[Type] = &[I64, I64, I64, I64, I64, I64, I64, I64];

macro_rules! define_coll_rt_symbols {
    ($(($field:ident, $mod:ident :: $sym:ident, $sig:expr)),* $(,)?) => {
        /// Declared Cranelift `FuncId` handles for `R3-01` collection runtime shims.
        #[derive(Clone, Copy, Debug)]
        #[allow(missing_docs, reason = "self-describing R3-01 C-ABI FuncId table")]
        pub struct CollRtSymbols { $(pub $field: ClifFuncId,)* }

        /// Registers all `R3-01` collection runtime C-ABI symbols with Cranelift JIT.
        pub(crate) fn register_coll_rt_symbols(builder: &mut JITBuilder) {
            $(builder.symbol(stringify!($sym), $mod::$sym as *const u8);)*
        }

        /// Declares all `R3-01` collection runtime symbols as imports in `module`.
        pub(crate) fn declare_coll_rt_symbols<M: Module>(
            module: &mut M,
        ) -> Result<CollRtSymbols, CodegenError> {
            Ok(CollRtSymbols {
                $($field: {
                    let sig = make_sig(module, $sig, WORD);
                    module.declare_function(stringify!($sym), Linkage::Import, &sig)?
                },)*
            })
        }
    };
}

define_coll_rt_symbols!(
    (pvec_push, rt_coll::zed_jit_pvec_push_owned, W2),
    (pvec_pop, rt_coll::zed_jit_pvec_pop_owned, W1),
    (pvec_set, rt_coll::zed_jit_pvec_set_owned, W3),
    (pvec_concat, rt_coll::zed_jit_pvec_concat_owned, W2),
    (pmap_make, rt_coll_map::zed_jit_pmap_make_owned, W1),
    (pmap_get, rt_coll_map::zed_jit_pmap_get_owned, W2),
    (pmap_set, rt_coll_map::zed_jit_pmap_set_owned, W3),
    (pmap_remove, rt_coll_map::zed_jit_pmap_remove_owned, W2),
    (pmap_contains, rt_coll_map::zed_jit_pmap_contains, W2),
    (pmap_extract, rt_coll_map::zed_jit_pmap_extract_owned, W1_F),
    (pset_make, rt_coll_map::zed_jit_pset_make_owned, W1),
    (pset_insert, rt_coll_map::zed_jit_pset_insert_owned, W2),
    (pset_remove, rt_coll_map::zed_jit_pset_remove_owned, W2),
    (pset_binary, rt_coll_map::zed_jit_pset_binary_owned, W2_OP),
    (bytes_make, rt_coll_seq::zed_jit_bytes_make_owned, W1),
    (bytes_get, rt_coll_seq::zed_jit_bytes_get, W2),
    (bytes_slice, rt_coll_seq::zed_jit_bytes_slice_owned, W3),
    (bytes_concat, rt_coll_seq::zed_jit_bytes_concat_owned, W2),
    (range_make, rt_coll_seq::zed_jit_range_make_owned, W2_F),
    (
        range_make_open,
        rt_coll_seq::zed_jit_range_make_open_owned,
        W1
    ),
    (range_get, rt_coll_seq::zed_jit_range_get, W2),
    (range_contains, rt_coll_seq::zed_jit_range_contains, W2),
    (range_slice, rt_coll_seq::zed_jit_range_slice_owned, W3),
);

/// Lowers any `R3-01` collection/bytes/range [`PrimOp`] into Cranelift SSA,
/// returning `None` for non-R3-01 primitives.
pub(crate) fn try_emit_r3_coll_prim<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    op: PrimOp,
    inputs: &[ValueId],
    out_repr: ValRepr,
    reuse_from: Option<ValueId>,
    elide_bounds: bool,
) -> Result<Option<SsaVal>, CodegenError> {
    let c = fl.mctx.rt.coll;
    let out = match op {
        PrimOp::ArrayPush => emit_array_push_fast(fl, inputs, out_repr),
        PrimOp::ArrayPop => try_emit_pvec_pop_restitute(fl, nid, inputs, out_repr)
            .unwrap_or_else(|| emit_w(fl, 1, c.pvec_pop, inputs, out_repr)),
        PrimOp::ArraySet => emit_array_set_fast(fl, nid, inputs, out_repr, elide_bounds),
        PrimOp::ArrayConcat => emit_w(fl, 2, c.pvec_concat, inputs, out_repr),
        PrimOp::MapMake => emit_pack(fl, c.pmap_make, inputs),
        PrimOp::MapGet => emit_flat_map_get_fast(fl, inputs, c.pmap_get, out_repr),
        PrimOp::MapSet => emit_flat_map_set_fast(fl, inputs, c.pmap_set, out_repr),
        PrimOp::MapRemove => emit_w(fl, 2, c.pmap_remove, inputs, out_repr),
        PrimOp::MapLen => emit_flat_map_len_fast(fl, inputs, out_repr),
        PrimOp::SetLen => emit_w(fl, 1, fl.mctx.rt.len, inputs, out_repr),
        PrimOp::BytesLen => crate::ssa_bytes_fast::emit_bytes_len_fast(fl, inputs, out_repr),
        PrimOp::RangeLen => emit_w_flag(fl, 1, c.pmap_extract, inputs, 2, out_repr),
        PrimOp::MapContains => emit_flat_map_contains_fast(fl, inputs, c.pmap_contains, out_repr),
        PrimOp::SetContains => emit_w(fl, 2, c.pmap_contains, inputs, out_repr),
        PrimOp::MapKeys => emit_w_flag(fl, 1, c.pmap_extract, inputs, 0, out_repr),
        PrimOp::MapValues => emit_w_flag(fl, 1, c.pmap_extract, inputs, 1, out_repr),
        PrimOp::SetMake
            if inputs.len() >= 2 && zed_zir::is_interval_set_make_value(fl.mctx.zir, inputs[0]) =>
        {
            emit_interval_set_pack(fl, c.pset_make, &inputs[1..])
        }
        PrimOp::SetMake => emit_pack(fl, c.pset_make, inputs),
        PrimOp::SetInsert => emit_w(fl, 2, c.pset_insert, inputs, out_repr),
        PrimOp::SetRemove => emit_w(fl, 2, c.pset_remove, inputs, out_repr),
        PrimOp::SetUnion => emit_w2_op(fl, c.pset_binary, 0, inputs, out_repr),
        PrimOp::SetInter => emit_w2_op(fl, c.pset_binary, 1, inputs, out_repr),
        PrimOp::SetDiff => emit_w2_op(fl, c.pset_binary, 2, inputs, out_repr),
        PrimOp::BytesMake => emit_pack(fl, c.bytes_make, inputs),
        PrimOp::BytesGet => {
            crate::ssa_bytes_fast::emit_bytes_get_fast(fl, inputs, out_repr, elide_bounds)
        }
        PrimOp::BytesSlice => emit_small_inline_slice_fast(
            fl,
            inputs,
            c.bytes_slice,
            tag::SMALL_BYTES,
            false,
            out_repr,
        ),
        PrimOp::BytesConcat => emit_w(fl, 2, c.bytes_concat, inputs, out_repr),
        PrimOp::RangeMake { inclusive } => {
            let res = emit_w_flag(fl, 2, c.range_make, inputs, i64::from(inclusive), out_repr);
            release_deferred_reuse(fl, reuse_from);
            res
        }
        PrimOp::RangeMakeOpen => {
            let res = emit_w(fl, 1, c.range_make_open, inputs, out_repr);
            release_deferred_reuse(fl, reuse_from);
            res
        }
        PrimOp::RangeGet => emit_w(fl, 2, c.range_get, inputs, out_repr),
        PrimOp::RangeContains => emit_range_contains(fl, nid, c.range_contains, inputs, out_repr)?,
        PrimOp::RangeSlice => {
            let res = emit_w(fl, 3, c.range_slice, inputs, out_repr);
            release_deferred_reuse(fl, reuse_from);
            res
        }
        _ => return Ok(None),
    };
    Ok(Some(out))
}

fn emit_range_contains<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    fallback: ClifFuncId,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Result<SsaVal, CodegenError> {
    if inputs.len() == 2
        && let Some(spec) = zed_zir::decode_test_interval_set_value(fl.mctx.zir, inputs[0])
    {
        return emit_test_interval_set_ssa(fl, nid, &spec, inputs[1], out_repr);
    }
    if inputs.len() == 2
        && let Some(raw) = zed_zir::type_test_spec_bytes(fl.mctx.zir, inputs[0])
    {
        return ssa_type_test::emit_type_test_ssa(fl, raw, inputs[1], out_repr);
    }
    Ok(emit_w(fl, 2, fallback, inputs, out_repr))
}

/// Returns `true` when the active function requires `@cryptosafe` constant-time lowering.
pub(crate) fn is_cryptosafe_func<M: Module>(fl: &FuncLowerCtx<'_, '_, M>) -> bool {
    fl.mctx
        .ext
        .active_func_id
        .map_or(!fl.mctx.zir.cryptosafe_funcs.is_empty(), |f| {
            fl.mctx.ext.tier_index.is_cryptosafe(f)
        })
}

fn release_deferred_reuse<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    reuse_from: Option<ValueId>,
) {
    let Some(old_vid) = reuse_from else { return };
    let old_val = fl.val(old_vid);
    if matches!(
        old_val,
        SsaVal::Unit
            | SsaVal::Bool(_)
            | SsaVal::I64(_)
            | SsaVal::F32(_)
            | SsaVal::F64(_)
            | SsaVal::Atom(_)
    ) {
        return;
    }
    let (ot, op) = box_to_word(&mut fl.builder, old_val);
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, ot, tag::HEAP_PTR as i64);
    let (dec_blk, cont_blk) = (fl.builder.create_block(), fl.builder.create_block());
    fl.builder.set_cold_block(dec_blk);
    fl.builder.ins().brif(is_heap, dec_blk, &[], cont_blk, &[]);
    fl.builder.switch_to_block(dec_blk);
    fl.builder.seal_block(dec_blk);
    let sym = fl.mctx.share.rc_dec_sym(fl.mctx.zir, &fl.mctx.rt, old_vid);
    let dec = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    fl.builder.ins().call(dec, &[fl.ctx_val, ot, op]);
    fl.builder.ins().jump(cont_blk, &[]);
    fl.builder.switch_to_block(cont_blk);
    fl.builder.seal_block(cont_blk);
}

fn extract_small_slice_word(
    b: &mut cranelift_frontend::FunctionBuilder<'_>,
    (bt, bp): (Value, Value),
    (s_i64, e_i64): (Value, Value),
    slen: Value,
    kind_tag: u64,
) -> (Value, Value) {
    let zero = b.ins().iconst(I64, 0);
    let lo0 = b.ins().smax(s_i64, zero);
    let lo = b.ins().smin(lo0, slen);
    let hi0 = b.ins().smax(e_i64, zero);
    let hi1 = b.ins().smin(hi0, slen);
    let hi = b.ins().smax(hi1, lo);
    let new_len = b.ins().isub(hi, lo);

    let (t_hi, p_lo) = (b.ins().ushr_imm_u(bt, 16), b.ins().ishl_imm_u(bp, 48));
    let (low64, high64) = (b.ins().bor(t_hi, p_lo), b.ins().ushr_imm_u(bp, 16));
    let lo_lt8 = b.ins().icmp_imm_u(IntCC::UnsignedLessThan, lo, 8);
    let sh = b.ins().ishl_imm_u(lo, 3);
    let (sh_is0, c64) = (
        b.ins().icmp_imm_s(IntCC::Equal, sh, 0),
        b.ins().iconst(I64, 64),
    );
    let inv_sh = b.ins().isub(c64, sh);
    let hi_sh = b.ins().ishl(high64, inv_sh);
    let carry = b.ins().select(sh_is0, zero, hi_sh);
    let lo_sh = b.ins().ushr(low64, sh);
    let s_lo_a = b.ins().bor(lo_sh, carry);
    let sh_ge8 = b.ins().isub(sh, c64);
    let (s_lo_b, s_hi_a) = (b.ins().ushr(high64, sh_ge8), b.ins().ushr(high64, sh));
    let (s_lo, s_hi) = (
        b.ins().select(lo_lt8, s_lo_a, s_lo_b),
        b.ins().select(lo_lt8, s_hi_a, zero),
    );

    let (one, all1) = (b.ins().iconst(I64, 1), b.ins().iconst(I64, -1));
    let nl_lt8 = b.ins().icmp_imm_u(IntCC::UnsignedLessThan, new_len, 8);
    let nl_bits = b.ins().ishl_imm_u(new_len, 3);
    let sh_lo = b.ins().ishl(one, nl_bits);
    let m_lo_s = b.ins().isub(sh_lo, one);
    let m_lo_mask = b.ins().select(nl_lt8, m_lo_s, all1);
    let m_lo = b.ins().band(s_lo, m_lo_mask);
    let nl_gt8 = b.ins().icmp_imm_u(IntCC::UnsignedGreaterThan, new_len, 8);
    let hi_bytes = b.ins().iadd_imm_s(new_len, -8);
    let hi_bits = b.ins().ishl_imm_u(hi_bytes, 3);
    let sh_hi = b.ins().ishl(one, hi_bits);
    let m_hi_b = b.ins().isub(sh_hi, one);
    let m_hi_mask = b.ins().select(nl_gt8, m_hi_b, zero);
    let m_hi = b.ins().band(s_hi, m_hi_mask);

    let (kv, len_sh) = (
        b.ins().iconst(I64, kind_tag as i64),
        b.ins().ishl_imm_u(new_len, 8),
    );
    let (hdr, d_lo) = (b.ins().bor(kv, len_sh), b.ins().ishl_imm_u(m_lo, 16));
    let new_tag = b.ins().bor(hdr, d_lo);
    let (p_hi, p_lo2) = (b.ins().ushr_imm_u(m_lo, 48), b.ins().ishl_imm_u(m_hi, 16));
    (new_tag, b.ins().bor(p_hi, p_lo2))
}

fn guard_small_header(
    b: &mut cranelift_frontend::FunctionBuilder<'_>,
    (bt, bp): (Value, Value),
    kind_tag: u64,
    require_ascii: bool,
    slow_blk: cranelift_codegen::ir::Block,
) -> Value {
    let kind = b.ins().band_imm_u(bt, 0xFF);
    let is_kind = b.ins().icmp_imm_s(IntCC::Equal, kind, kind_tag as i64);
    crate::ssa_flat_vec::guard_step(b, is_kind, slow_blk);
    let bt_sh8 = b.ins().ushr_imm_u(bt, 8);
    let slen = b.ins().band_imm_u(bt_sh8, 0xFF);
    let cap_ok = b.ins().icmp_imm_u(
        IntCC::UnsignedLessThanOrEqual,
        slen,
        SMALL_INLINE_CAP as i64,
    );
    crate::ssa_flat_vec::guard_step(b, cap_ok, slow_blk);
    if require_ascii {
        let hi_t = b.ins().band_imm_u(bt, 0x8080_8080_8080_0000_u64 as i64);
        let hi_p = b.ins().band_imm_u(bp, 0x8080_8080_8080_8080_u64 as i64);
        let non_ascii = b.ins().bor(hi_t, hi_p);
        let is_ascii = b.ins().icmp_imm_s(IntCC::Equal, non_ascii, 0);
        crate::ssa_flat_vec::guard_step(b, is_ascii, slow_blk);
    }
    slen
}

fn guard_int_idx(
    b: &mut cranelift_frontend::FunctionBuilder<'_>,
    val: SsaVal,
    (wt, wp): (Value, Value),
    slow_blk: cranelift_codegen::ir::Block,
) -> Value {
    match val {
        SsaVal::I64(v) => v,
        _ => {
            let ok = b.ins().icmp_imm_s(IntCC::Equal, wt, tag::INT as i64);
            crate::ssa_flat_vec::guard_step(b, ok, slow_blk);
            wp
        }
    }
}

/// Inline zero-allocation register fast path for ASCII `SmallStr` and `SmallBytes`
/// slicing, sinking heap/Unicode/error cases onto a `cold` slow-path block.
pub(crate) fn emit_small_inline_slice_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    slow_sym: ClifFuncId,
    kind_tag: u64,
    require_ascii: bool,
    out_repr: ValRepr,
) -> SsaVal {
    if is_cryptosafe_func(fl) || inputs.len() < 3 {
        return emit_w(fl, 3, slow_sym, inputs, out_repr);
    }
    let (bv, sv, ev) = (fl.val(inputs[0]), fl.val(inputs[1]), fl.val(inputs[2]));
    let ((bt, bp), (st, sp), (et, ep)) = (
        box_to_word(&mut fl.builder, bv),
        box_to_word(&mut fl.builder, sv),
        box_to_word(&mut fl.builder, ev),
    );
    let (slow_blk, merge_blk) = (fl.builder.create_block(), fl.builder.create_block());
    fl.builder.set_cold_block(slow_blk);
    fl.builder.append_block_param(merge_blk, I64);
    fl.builder.append_block_param(merge_blk, I64);

    let slen = guard_small_header(&mut fl.builder, (bt, bp), kind_tag, require_ascii, slow_blk);
    let s_i64 = guard_int_idx(&mut fl.builder, sv, (st, sp), slow_blk);
    let e_i64 = guard_int_idx(&mut fl.builder, ev, (et, ep), slow_blk);
    let (nt, np) =
        extract_small_slice_word(&mut fl.builder, (bt, bp), (s_i64, e_i64), slen, kind_tag);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(nt), BlockArg::Value(np)]);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl.mctx.clif.declare_func_in_func(slow_sym, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, bt, bp, st, sp, et, ep]);
    let r = fl.builder.inst_results(call);
    let (rt, rp) = (r[0], r[1]);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    let (mt, mp) = (ps[0], ps[1]);
    crate::ssa_coll::unbox_owned_word(fl, out_repr, mt, mp)
}

fn call_unbox<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    args: &[Value],
    out_repr: ValRepr,
) -> SsaVal {
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    let call = fl.builder.ins().call(callee, args);
    let r = fl.builder.inst_results(call);
    let (rt, rp) = (r[0], r[1]);
    crate::ssa_coll::unbox_owned_word(fl, out_repr, rt, rp)
}

fn box_in<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    idx: usize,
) -> (Value, Value) {
    let v = inputs.get(idx).map_or(SsaVal::Unit, |&vid| fl.val(vid));
    box_to_word(&mut fl.builder, v)
}

fn emit_pack<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
) -> SsaVal {
    let vals = fl.vals(inputs);
    let (ptr, len) = pack_words_to_slot(&mut fl.builder, &vals);
    let atoms = fl.atoms_ptr_val();
    call_unbox(fl, sym, &[fl.ctx_val, atoms, ptr, len], ValRepr::BoxedWord)
}

fn emit_w<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    arity: usize,
    sym: ClifFuncId,
    inputs: &[ValueId],
    out: ValRepr,
) -> SsaVal {
    let mut args = Vec::with_capacity(2 + arity * 2);
    args.push(fl.ctx_val);
    args.push(fl.atoms_ptr_val());
    for i in 0..arity {
        let (t, p) = box_in(fl, inputs, i);
        args.push(t);
        args.push(p);
    }
    call_unbox(fl, sym, &args, out)
}

fn emit_w_flag<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    arity: usize,
    sym: ClifFuncId,
    inputs: &[ValueId],
    flag: i64,
    out: ValRepr,
) -> SsaVal {
    let mut args = Vec::with_capacity(3 + arity * 2);
    args.push(fl.ctx_val);
    args.push(fl.atoms_ptr_val());
    for i in 0..arity {
        let (t, p) = box_in(fl, inputs, i);
        args.push(t);
        args.push(p);
    }
    args.push(fl.builder.ins().iconst(types::I8, flag));
    call_unbox(fl, sym, &args, out)
}

fn emit_w2_op<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    op: i64,
    inputs: &[ValueId],
    out: ValRepr,
) -> SsaVal {
    let ((at, ap), (bt, bp)) = (box_in(fl, inputs, 0), box_in(fl, inputs, 1));
    let (ov, atoms) = (fl.builder.ins().iconst(types::I32, op), fl.atoms_ptr_val());
    call_unbox(fl, sym, &[fl.ctx_val, ov, atoms, at, ap, bt, bp], out)
}
