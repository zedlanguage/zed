//! Inline Cranelift SSA fast paths for 2-tuple slab allocation, `TupleGet`, and `AtomIs`
//! (`Wave O3-A` / `P0-5`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_rt::{ObjTag, tag};
use zed_zir::ValueId;

use crate::abi_map::{INTERNAL_RESOURCE_TAG, SsaVal, ValRepr, box_to_word, convert_repr};
use crate::ssa_coll::unbox_owned_word;
use crate::ssa_lower::FuncLowerCtx;

const HDR_TAG_OFFSET: i32 = 8;
const HDR_LEN_OFFSET: i32 = 12;
const HDR_WORDS_OFFSET: i32 = 24;
const WORD_BYTES: i32 = 16;
const RC_ATOMIC_BIT: i64 = 1_i64 << 63;
const RC_SATURATE_LIMIT: i64 = (1_i64 << 62) - 1;

/// Emits direct register-passed 2-tuple allocation via `zed_jit_tuple_pair_new_owned`
/// (zero stack-slot spill, zero redundant `inc_rc`/`dec_rc`, O(1) `Tuple2Slab` pop).
pub(crate) fn emit_tuple_pair_alloc<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    a: SsaVal,
    b: SsaVal,
) -> SsaVal {
    let (t0, p0) = box_to_word(&mut fl.builder, a);
    let (t1, p1) = box_to_word(&mut fl.builder, b);
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.pair.tuple_pair_new, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, t0, p0, t1, p1]);
    let res = fl.builder.inst_results(call);
    SsaVal::Word(res[0], res[1])
}

/// Emits an inline `AtomIs(atom_id)` check matching `user_atom_id_of(ctx, word) == Some(atom_id)`
/// with zero C-ABI calls for both bare atoms (`tag::ATOM`) and heap objects (`ObjTag::Tuple`,
/// `ObjTag::AtomPayload`, etc.).
pub(crate) fn emit_atom_is_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    atom_id: u32,
    val: SsaVal,
    out_repr: ValRepr,
) -> SsaVal {
    if atom_id == zed_rt::abi::PAR_BOOL_CANCELLED_ATOM || atom_id >= INTERNAL_RESOURCE_TAG {
        let f = fl.builder.ins().iconst(types::I8, 0);
        return convert_repr(&mut fl.builder, SsaVal::Bool(f), out_repr);
    }
    let raw_bool = match val {
        SsaVal::Unit | SsaVal::Bool(_) | SsaVal::I64(_) | SsaVal::F32(_) | SsaVal::F64(_) => {
            fl.builder.ins().iconst(types::I8, 0)
        }
        SsaVal::Atom(aid) => fl
            .builder
            .ins()
            .icmp_imm_s(IntCC::Equal, aid, i64::from(atom_id)),
        SsaVal::NichedPtr(raw, sentinel) => {
            return crate::ssa_niche_pair::emit_niched_pair_atom_is(
                fl, raw, sentinel, atom_id, out_repr,
            );
        }
        SsaVal::Word(wt, wp) => emit_atom_is_word_inline(fl, wt, wp, atom_id),
    };
    convert_repr(&mut fl.builder, SsaVal::Bool(raw_bool), out_repr)
}

fn emit_atom_is_word_inline<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    wt: Value,
    wp: Value,
    atom_id: u32,
) -> Value {
    let is_atom = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, wt, tag::ATOM as i64);
    let atom_blk = fl.builder.create_block();
    let check_heap_blk = fl.builder.create_block();
    let heap_blk = fl.builder.create_block();
    let join_blk = fl.builder.create_block();
    fl.builder.append_block_param(join_blk, types::I8);

    fl.builder
        .ins()
        .brif(is_atom, atom_blk, &[], check_heap_blk, &[]);

    fl.builder.switch_to_block(atom_blk);
    fl.builder.seal_block(atom_blk);
    let eq_bare = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, wp, i64::from(atom_id));
    fl.builder.ins().jump(join_blk, &[BlockArg::Value(eq_bare)]);

    fl.builder.switch_to_block(check_heap_blk);
    fl.builder.seal_block(check_heap_blk);
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, wt, tag::HEAP_PTR as i64);
    let non_null = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, wp, 0);
    let heap_ok = fl.builder.ins().band(is_heap, non_null);
    let zero_b = fl.builder.ins().iconst(types::I8, 0);
    fl.builder
        .ins()
        .brif(heap_ok, heap_blk, &[], join_blk, &[BlockArg::Value(zero_b)]);

    fl.builder.switch_to_block(heap_blk);
    fl.builder.seal_block(heap_blk);
    let mem = MachMemFlags::trusted();
    let obj_tag = fl.builder.ins().load(types::I8, mem, wp, HDR_TAG_OFFSET);
    let is_payload =
        fl.builder
            .ins()
            .icmp_imm_s(IntCC::Equal, obj_tag, i64::from(ObjTag::AtomPayload as u8));
    let hdr_len = fl.builder.ins().load(types::I32, mem, wp, HDR_LEN_OFFSET);
    let eq_len = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, hdr_len, i64::from(atom_id));
    let hit = fl.builder.ins().band(is_payload, eq_len);
    fl.builder.ins().jump(join_blk, &[BlockArg::Value(hit)]);

    fl.builder.switch_to_block(join_blk);
    fl.builder.seal_block(join_blk);
    fl.builder.block_params(join_blk)[0]
}

/// Emits an inline `TupleGet(idx)` fast path for non-dismantling projections:
/// checks `tag == HEAP_PTR && wp != 0 && hdr.tag == ObjTag::Tuple && idx < hdr.len`,
/// loads `(elem_t, elem_p)` directly from `[wp + 24 + idx * 16]`, and retains heap children
/// inline (skipping scalars like `#leaf` and falling back to cold `inc_rc_atomic` if atomic).
pub(crate) fn emit_tuple_get_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    idx: u32,
    out_repr: ValRepr,
) -> SsaVal {
    let tup_val = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let (tt, tp) = box_to_word(&mut fl.builder, tup_val);
    let byte_off = i32::try_from(idx)
        .ok()
        .and_then(|i| i.checked_mul(WORD_BYTES))
        .and_then(|o| o.checked_add(HDR_WORDS_OFFSET));
    let Some(elem_off) = byte_off else {
        return emit_tuple_get_slow(fl, tt, tp, idx, out_repr);
    };

    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, tt, tag::HEAP_PTR as i64);
    let non_null = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, tp, 0);
    let ptr_ok = fl.builder.ins().band(is_heap, non_null);

    let check_hdr_blk = fl.builder.create_block();
    let load_blk = fl.builder.create_block();
    let slow_blk = fl.builder.create_block();
    let join_blk = fl.builder.create_block();
    fl.builder.append_block_param(join_blk, types::I64);
    fl.builder.append_block_param(join_blk, types::I64);

    fl.builder
        .ins()
        .brif(ptr_ok, check_hdr_blk, &[], slow_blk, &[]);

    fl.builder.switch_to_block(check_hdr_blk);
    fl.builder.seal_block(check_hdr_blk);
    let mem = MachMemFlags::trusted();
    let obj_tag = fl.builder.ins().load(types::I8, mem, tp, HDR_TAG_OFFSET);
    let is_tup = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, obj_tag, i64::from(ObjTag::Tuple as u8));
    let hdr_len = fl.builder.ins().load(types::I32, mem, tp, HDR_LEN_OFFSET);
    let in_bounds =
        fl.builder
            .ins()
            .icmp_imm_u(IntCC::UnsignedGreaterThan, hdr_len, i64::from(idx));
    let ok = fl.builder.ins().band(is_tup, in_bounds);
    fl.builder.ins().brif(ok, load_blk, &[], slow_blk, &[]);

    fl.builder.switch_to_block(load_blk);
    fl.builder.seal_block(load_blk);
    let et = fl.builder.ins().load(types::I64, mem, tp, elem_off);
    let ep = fl.builder.ins().load(types::I64, mem, tp, elem_off + 8);
    if fl.mctx.ext.o15b.active_borrowed_tuple_get {
        fl.builder
            .ins()
            .jump(join_blk, &[BlockArg::Value(et), BlockArg::Value(ep)]);
    } else {
        emit_inline_heap_retain_to_join(fl, et, ep, join_blk);
    }

    fl.builder.switch_to_block(slow_blk);
    fl.builder.set_cold_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (st, sp) = call_tuple_get_owned(fl, tt, tp, idx);
    fl.builder
        .ins()
        .jump(join_blk, &[BlockArg::Value(st), BlockArg::Value(sp)]);

    fl.builder.switch_to_block(join_blk);
    fl.builder.seal_block(join_blk);
    let params = fl.builder.block_params(join_blk);
    unbox_owned_word(fl, out_repr, params[0], params[1])
}

fn emit_inline_heap_retain_to_join<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    et: Value,
    ep: Value,
    join_blk: Block,
) {
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, et, tag::HEAP_PTR as i64);
    let non_null = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, ep, 0);
    let need_retain = fl.builder.ins().band(is_heap, non_null);
    let retain_blk = fl.builder.create_block();
    let inc_done_blk = fl.builder.create_block();
    let atomic_inc_blk = fl.builder.create_block();

    fl.builder.ins().brif(
        need_retain,
        retain_blk,
        &[],
        join_blk,
        &[BlockArg::Value(et), BlockArg::Value(ep)],
    );

    fl.builder.switch_to_block(retain_blk);
    fl.builder.seal_block(retain_blk);
    let mem = MachMemFlags::trusted();
    let rc = fl.builder.ins().load(types::I64, mem, ep, 0);
    let is_atomic = fl.builder.ins().band_imm_u(rc, RC_ATOMIC_BIT);
    let is_local = fl.builder.ins().icmp_imm_s(IntCC::Equal, is_atomic, 0);
    let under_cap = fl
        .builder
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThan, rc, RC_SATURATE_LIMIT);
    let rc_live = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, rc, 0);
    let ok0 = fl.builder.ins().band(is_local, under_cap);
    let fast_inc_ok = fl.builder.ins().band(ok0, rc_live);
    fl.builder
        .ins()
        .brif(fast_inc_ok, inc_done_blk, &[], atomic_inc_blk, &[]);

    fl.builder.switch_to_block(inc_done_blk);
    fl.builder.seal_block(inc_done_blk);
    let rc_next = fl.builder.ins().iadd_imm_s(rc, 1);
    fl.builder.ins().store(mem, rc_next, ep, 0);
    fl.builder
        .ins()
        .jump(join_blk, &[BlockArg::Value(et), BlockArg::Value(ep)]);

    fl.builder.switch_to_block(atomic_inc_blk);
    fl.builder.set_cold_block(atomic_inc_blk);
    fl.builder.seal_block(atomic_inc_blk);
    let inc_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.inc_rc_atomic, fl.builder.func);
    fl.builder.ins().call(inc_fn, &[fl.ctx_val, et, ep]);
    fl.builder
        .ins()
        .jump(join_blk, &[BlockArg::Value(et), BlockArg::Value(ep)]);
}

fn call_tuple_get_owned<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    tt: Value,
    tp: Value,
    idx: u32,
) -> (Value, Value) {
    let idx_v = fl.builder.ins().iconst(types::I64, i64::from(idx));
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.tuple_get, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, tt, tp, idx_v]);
    let r = fl.builder.inst_results(call);
    (r[0], r[1])
}

fn emit_tuple_get_slow<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    tt: Value,
    tp: Value,
    idx: u32,
    out_repr: ValRepr,
) -> SsaVal {
    let (rt, rp) = call_tuple_get_owned(fl, tt, tp, idx);
    unbox_owned_word(fl, out_repr, rt, rp)
}
