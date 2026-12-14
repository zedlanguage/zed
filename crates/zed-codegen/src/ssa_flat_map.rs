//! Inline Cranelift SSA fast paths for open-addressed [`ObjTag::FlatMap`] (`tag = 22`):
//! 1. `MapLen`: inline `tag == tag::HEAP_PTR` + `ObjTag::FlatMap` guard + `RcHeader::len` load.
//! 2. `MapGet`: inline single-probe open-addressed lookup for `Int` and `SmallString` keys
//!    with exact canonical hash parity (`zed_rt::map_fast`), inline non-atomic RC retain for
//!    heap values, and cold fallback to `zed_jit_pmap_get_owned` on collision, miss, or
//!    non-`FlatMap` values.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_rt::map_fast::{
    FLAT_MAP_FNV_PRIME, FLAT_MAP_H_INT, FLAT_MAP_H_MUL, FLAT_MAP_H_STR, FLAT_MAP_HDR_CAP_OFF,
    FLAT_MAP_HDR_LEN_OFF, FLAT_MAP_MIX1, FLAT_MAP_MIX2, FLAT_MAP_SLOT_HASH_OFF,
    FLAT_MAP_SLOT_KEY_OFF, FLAT_MAP_SLOT_SIZE, FLAT_MAP_SLOT_VAL_OFF, FLAT_MAP_SLOTS_OFF,
};
use zed_rt::{ObjTag, RC_COUNT_MASK, SMALL_INLINE_CAP, tag};
use zed_zir::ValueId;

use crate::abi_map::{SsaVal, ValRepr, box_to_word, unbox_from_word};
use crate::ssa_flat_vec::{
    FLAT_CAP_OFF, FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_RC_OFF, FLAT_TAG_OFF, guard_step,
};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_small_inline::extract_small_inline_byte;

const SLOT_SIZE_I64: i64 = FLAT_MAP_SLOT_SIZE as i64;
const SLOT_HASH_OFF: i32 = FLAT_MAP_SLOT_HASH_OFF as i32;
const SLOT_KEY_TAG_OFF: i32 = FLAT_MAP_SLOT_KEY_OFF as i32;
const SLOT_KEY_PAY_OFF: i32 = (FLAT_MAP_SLOT_KEY_OFF + 8) as i32;
const SLOT_VAL_TAG_OFF: i32 = FLAT_MAP_SLOT_VAL_OFF as i32;
const SLOT_VAL_PAY_OFF: i32 = (FLAT_MAP_SLOT_VAL_OFF + 8) as i32;

const fn const_mix64(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(FLAT_MAP_MIX1);
    x = (x ^ (x >> 27)).wrapping_mul(FLAT_MAP_MIX2);
    let out = x ^ (x >> 31);
    if out == 0 { 1 } else { out }
}

const HASH_INT_ZERO: i64 = const_mix64(FLAT_MAP_H_INT) as i64;
const HASH_INT_POS_SEED: i64 = (FLAT_MAP_H_INT ^ FLAT_MAP_H_MUL) as i64;
const HASH_INT_NEG_SEED: i64 = (FLAT_MAP_H_INT ^ FLAT_MAP_H_MUL.wrapping_mul(2)) as i64;

const _: () = {
    assert!(ObjTag::FlatMap as u64 == 22);
    assert!(FLAT_MAP_HDR_LEN_OFF == FLAT_LEN_OFF as usize);
    assert!(FLAT_MAP_HDR_CAP_OFF == FLAT_CAP_OFF as usize);
    assert!(FLAT_MAP_SLOTS_OFF == FLAT_DATA_OFF as usize);
    assert!(FLAT_MAP_SLOT_SIZE == 40);
    assert!(SLOT_HASH_OFF == 0 && SLOT_KEY_TAG_OFF == 8 && SLOT_VAL_TAG_OFF == 24);
};

fn emit_mix64(b: &mut FunctionBuilder<'_>, mut x: Value) -> Value {
    let s30 = b.ins().ushr_imm_u(x, 30);
    x = b.ins().bxor(x, s30);
    let m1 = b.ins().iconst(types::I64, FLAT_MAP_MIX1 as i64);
    x = b.ins().imul(x, m1);
    let s27 = b.ins().ushr_imm_u(x, 27);
    x = b.ins().bxor(x, s27);
    let m2 = b.ins().iconst(types::I64, FLAT_MAP_MIX2 as i64);
    x = b.ins().imul(x, m2);
    let s31 = b.ins().ushr_imm_u(x, 31);
    let out = b.ins().bxor(x, s31);
    let is_zero = b.ins().icmp_imm_s(IntCC::Equal, out, 0);
    let one = b.ins().iconst(types::I64, 1);
    b.ins().select(is_zero, one, out)
}

/// Computes exact `RtHeap::fast_word_hash` for a `tag::INT` payload `n` in registers.
fn emit_hash_i64_key(b: &mut FunctionBuilder<'_>, n: Value) -> Value {
    let sign = b.ins().sshr_imm_s(n, 63);
    let xored = b.ins().bxor(n, sign);
    let mag = b.ins().isub(xored, sign);
    let is_pos = b.ins().icmp_imm_s(IntCC::SignedGreaterThan, n, 0);
    let pos_seed = b.ins().iconst(types::I64, HASH_INT_POS_SEED);
    let neg_seed = b.ins().iconst(types::I64, HASH_INT_NEG_SEED);
    let seed = b.ins().select(is_pos, pos_seed, neg_seed);
    let hmul = b.ins().iconst(types::I64, FLAT_MAP_H_MUL as i64);
    let a0 = b.ins().bxor(seed, mag);
    let a1 = b.ins().imul(a0, hmul);
    let s29 = b.ins().ushr_imm_u(a1, 29);
    let a2 = b.ins().bxor(a1, s29);
    let a3 = b.ins().bxor_imm_u(a2, 1);
    let nonzero_h = emit_mix64(b, a3);
    let is_zero = b.ins().icmp_imm_s(IntCC::Equal, n, 0);
    let zero_h = b.ins().iconst(types::I64, HASH_INT_ZERO);
    b.ins().select(is_zero, zero_h, nonzero_h)
}

/// Computes exact `RtHeap::fast_word_hash` for an inline `SmallString` `(kt, kp)` of `len <= 14`.
fn emit_hash_small_str_key(b: &mut FunctionBuilder<'_>, kt: Value, kp: Value, len: Value) -> Value {
    let loop_hdr = b.create_block();
    let loop_body = b.create_block();
    let loop_done = b.create_block();
    b.append_block_param(loop_hdr, types::I64);
    b.append_block_param(loop_hdr, types::I64);

    let init_acc = b.ins().iconst(types::I64, FLAT_MAP_H_STR as i64);
    let zero = b.ins().iconst(types::I64, 0);
    b.ins().jump(
        loop_hdr,
        &[BlockArg::Value(zero), BlockArg::Value(init_acc)],
    );

    b.switch_to_block(loop_hdr);
    let ps = b.block_params(loop_hdr);
    let (i, acc) = (ps[0], ps[1]);
    let cont = b.ins().icmp(IntCC::UnsignedLessThan, i, len);
    b.ins().brif(cont, loop_body, &[], loop_done, &[]);

    b.switch_to_block(loop_body);
    b.seal_block(loop_body);
    let byte = extract_small_inline_byte(b, kt, kp, i);
    let fnv = b.ins().iconst(types::I64, FLAT_MAP_FNV_PRIME as i64);
    let x = b.ins().bxor(acc, byte);
    let next_acc = b.ins().imul(x, fnv);
    let next_i = b.ins().iadd_imm_s(i, 1);
    b.ins().jump(
        loop_hdr,
        &[BlockArg::Value(next_i), BlockArg::Value(next_acc)],
    );
    b.seal_block(loop_hdr);

    b.switch_to_block(loop_done);
    b.seal_block(loop_done);
    let final_x = b.ins().bxor(acc, len);
    emit_mix64(b, final_x)
}

/// Emits an inline `MapLen` fast path for [`ObjTag::FlatMap`]: always checks
/// `mt == tag::HEAP_PTR` first, verifies non-null and `ObjTag::FlatMap`, then
/// loads `RcHeader::len` directly with cold fallback to `zed_jit_len`.
pub(crate) fn emit_flat_map_len_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let base_v = inputs.first().map_or(SsaVal::Unit, |&vid| fl.val(vid));
    let (mt, mp) = box_to_word(&mut fl.builder, base_v);
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);

    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, mt, tag::HEAP_PTR as i64);
    guard_step(&mut fl.builder, is_heap, slow_blk);
    let non_null = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, mp, 0);
    guard_step(&mut fl.builder, non_null, slow_blk);
    let mf = MachMemFlags::trusted();
    let obj_tag = fl.builder.ins().uload8(types::I64, mf, mp, FLAT_TAG_OFF);
    let is_flat = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, obj_tag, ObjTag::FlatMap as i64);
    guard_step(&mut fl.builder, is_flat, slow_blk);

    let len = fl.builder.ins().uload32(mf, mp, FLAT_LEN_OFF);
    let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(int_tag), BlockArg::Value(len)]);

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
        .call(callee, &[fl.ctx_val, atoms_ptr, mt, mp]);
    let (st, sp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(st), BlockArg::Value(sp)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    let (rt, rp) = (ps[0], ps[1]);
    unbox_from_word(&mut fl.builder, out_repr, rt, rp)
}

fn emit_retain_val_and_jump<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    mf: MachMemFlags,
    vt: Value,
    vp: Value,
    merge_blk: Block,
) {
    let inc_blk = fl.builder.create_block();
    let slow_inc = fl.builder.create_block();
    fl.builder.set_cold_block(slow_inc);
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, vt, tag::HEAP_PTR as i64);
    fl.builder.ins().brif(
        is_heap,
        inc_blk,
        &[],
        merge_blk,
        &[BlockArg::Value(vt), BlockArg::Value(vp)],
    );

    fl.builder.switch_to_block(inc_blk);
    fl.builder.seal_block(inc_blk);
    let rc = fl.builder.ins().load(types::I64, mf, vp, FLAT_RC_OFF);
    let shifted = fl.builder.ins().iadd_imm_s(rc, -1);
    let can_fast =
        fl.builder
            .ins()
            .icmp_imm_u(IntCC::UnsignedLessThan, shifted, (RC_COUNT_MASK - 1) as i64);
    let do_inc = fl.builder.create_block();
    fl.builder.ins().brif(can_fast, do_inc, &[], slow_inc, &[]);

    fl.builder.switch_to_block(do_inc);
    fl.builder.seal_block(do_inc);
    let rc1 = fl.builder.ins().iadd_imm_s(rc, 1);
    fl.builder.ins().store(mf, rc1, vp, FLAT_RC_OFF);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(vt), BlockArg::Value(vp)]);

    fl.builder.switch_to_block(slow_inc);
    fl.builder.seal_block(slow_inc);
    let inc_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.inc_rc, fl.builder.func);
    fl.builder.ins().call(inc_fn, &[fl.ctx_val, vt, vp]);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(vt), BlockArg::Value(vp)]);
}

fn emit_key_hash_dispatch(
    b: &mut FunctionBuilder<'_>,
    kt: Value,
    kp: Value,
    slow_blk: Block,
) -> Value {
    let hash_blk = b.create_block();
    b.append_block_param(hash_blk, types::I64);
    let int_blk = b.create_block();
    let str_chk = b.create_block();

    let is_int = b.ins().icmp_imm_s(IntCC::Equal, kt, tag::INT as i64);
    b.ins().brif(is_int, int_blk, &[], str_chk, &[]);

    b.switch_to_block(int_blk);
    b.seal_block(int_blk);
    let ih = emit_hash_i64_key(b, kp);
    b.ins().jump(hash_blk, &[BlockArg::Value(ih)]);

    b.switch_to_block(str_chk);
    b.seal_block(str_chk);
    let kind = b.ins().band_imm_u(kt, 0xFF);
    let is_sstr = b
        .ins()
        .icmp_imm_s(IntCC::Equal, kind, tag::SMALL_STR as i64);
    guard_step(b, is_sstr, slow_blk);
    let slen = b.ins().ushr_imm_u(kt, 8);
    let len = b.ins().band_imm_u(slen, 0xFF);
    let len_ok = b
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, len, SMALL_INLINE_CAP as i64);
    guard_step(b, len_ok, slow_blk);
    let sh = emit_hash_small_str_key(b, kt, kp, len);
    b.ins().jump(hash_blk, &[BlockArg::Value(sh)]);

    b.switch_to_block(hash_blk);
    b.seal_block(hash_blk);
    b.block_params(hash_blk)[0]
}

/// Emits an inline single-probe [`ObjTag::FlatMap`] `MapGet` fast path for `Int`
/// and `SmallString` keys, falling back cleanly to cold `zed_jit_pmap_get_owned`
/// on non-`FlatMap`, empty map, hash collision, miss (`#notFound`), or other key types.
pub(crate) fn emit_flat_map_get_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    slow_sym: ClifFuncId,
    out_repr: ValRepr,
) -> SsaVal {
    let map_v = inputs.first().map_or(SsaVal::Unit, |&vid| fl.val(vid));
    let key_v = inputs.get(1).map_or(SsaVal::Unit, |&vid| fl.val(vid));
    let (mt, mp) = box_to_word(&mut fl.builder, map_v);
    let (kt, kp) = box_to_word(&mut fl.builder, key_v);

    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);

    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, mt, tag::HEAP_PTR as i64);
    guard_step(&mut fl.builder, is_heap, slow_blk);
    let non_null = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, mp, 0);
    guard_step(&mut fl.builder, non_null, slow_blk);
    let mf = MachMemFlags::trusted();
    let obj_tag = fl.builder.ins().uload8(types::I64, mf, mp, FLAT_TAG_OFF);
    let is_flat = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, obj_tag, ObjTag::FlatMap as i64);
    guard_step(&mut fl.builder, is_flat, slow_blk);
    let cap = fl.builder.ins().uload32(mf, mp, FLAT_CAP_OFF);
    let has_cap = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, cap, 0);
    guard_step(&mut fl.builder, has_cap, slow_blk);

    let hash = emit_key_hash_dispatch(&mut fl.builder, kt, kp, slow_blk);
    let mask = fl.builder.ins().iadd_imm_s(cap, -1);
    let slot_idx = fl.builder.ins().band(hash, mask);
    let slot_off = fl.builder.ins().imul_imm_u(slot_idx, SLOT_SIZE_I64);
    let slots_base = fl.builder.ins().iadd_imm_s(mp, i64::from(FLAT_DATA_OFF));
    let slot_ptr = fl.builder.ins().iadd(slots_base, slot_off);

    let s_hash = fl
        .builder
        .ins()
        .load(types::I64, mf, slot_ptr, SLOT_HASH_OFF);
    let hash_eq = fl.builder.ins().icmp(IntCC::Equal, s_hash, hash);
    guard_step(&mut fl.builder, hash_eq, slow_blk);
    let s_kt = fl
        .builder
        .ins()
        .load(types::I64, mf, slot_ptr, SLOT_KEY_TAG_OFF);
    let kt_eq = fl.builder.ins().icmp(IntCC::Equal, s_kt, kt);
    guard_step(&mut fl.builder, kt_eq, slow_blk);
    let s_kp = fl
        .builder
        .ins()
        .load(types::I64, mf, slot_ptr, SLOT_KEY_PAY_OFF);
    let kp_eq = fl.builder.ins().icmp(IntCC::Equal, s_kp, kp);
    guard_step(&mut fl.builder, kp_eq, slow_blk);

    let vt = fl
        .builder
        .ins()
        .load(types::I64, mf, slot_ptr, SLOT_VAL_TAG_OFF);
    let vp = fl
        .builder
        .ins()
        .load(types::I64, mf, slot_ptr, SLOT_VAL_PAY_OFF);
    emit_retain_val_and_jump(fl, mf, vt, vp, merge_blk);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl.mctx.clif.declare_func_in_func(slow_sym, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, mt, mp, kt, kp]);
    let (st, sp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(st), BlockArg::Value(sp)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    let (rt, rp) = (ps[0], ps[1]);
    unbox_from_word(&mut fl.builder, out_repr, rt, rp)
}

/// Inline `MapSet` in-place update fast path for uniquely-owned (`rc == 1`)
/// [`ObjTag::FlatMap`] with `Int`/`SmallString` key and non-heap old/new values,
/// falling back coldly to `zed_jit_pmap_set_owned` on miss, collision, `rc > 1`, or heap values.
pub(crate) fn emit_flat_map_set_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    slow_sym: ClifFuncId,
    out_repr: ValRepr,
) -> SsaVal {
    let map_val = fl.val(inputs[0]);
    let key_val = fl.val(inputs[1]);
    let val_val = fl.val(inputs[2]);
    let (mt, mp) = box_to_word(&mut fl.builder, map_val);
    let (kt, kp) = box_to_word(&mut fl.builder, key_val);
    let (vt, vp) = box_to_word(&mut fl.builder, val_val);
    let b = &mut fl.builder;
    let slow_blk = b.create_block();
    let merge_blk = b.create_block();
    b.set_cold_block(slow_blk);
    b.append_block_param(merge_blk, types::I64);
    b.append_block_param(merge_blk, types::I64);
    let mf = MachMemFlags::trusted();

    let val_scalar = b
        .ins()
        .icmp_imm_s(IntCC::NotEqual, vt, tag::HEAP_PTR as i64);
    guard_step(b, val_scalar, slow_blk);
    let is_heap = b.ins().icmp_imm_s(IntCC::Equal, mt, tag::HEAP_PTR as i64);
    guard_step(b, is_heap, slow_blk);
    let non_null = b.ins().icmp_imm_s(IntCC::NotEqual, mp, 0);
    guard_step(b, non_null, slow_blk);
    let obj_tag = b.ins().uload8(types::I64, mf, mp, FLAT_TAG_OFF);
    let is_flat = b
        .ins()
        .icmp_imm_s(IntCC::Equal, obj_tag, ObjTag::FlatMap as i64);
    guard_step(b, is_flat, slow_blk);
    let rc_val = b.ins().load(types::I64, mf, mp, FLAT_RC_OFF);
    let is_uniq = b.ins().icmp_imm_s(IntCC::Equal, rc_val, 1);
    guard_step(b, is_uniq, slow_blk);
    let cap = b.ins().uload32(mf, mp, FLAT_CAP_OFF);
    let has_cap = b.ins().icmp_imm_s(IntCC::NotEqual, cap, 0);
    guard_step(b, has_cap, slow_blk);

    let hash = emit_key_hash_dispatch(b, kt, kp, slow_blk);
    let mask = b.ins().iadd_imm_s(cap, -1);
    let slot_idx = b.ins().band(hash, mask);
    let slot_off = b.ins().imul_imm_u(slot_idx, SLOT_SIZE_I64);
    let slots_base = b.ins().iadd_imm_s(mp, i64::from(FLAT_DATA_OFF));
    let slot_ptr = b.ins().iadd(slots_base, slot_off);
    let s_hash = b.ins().load(types::I64, mf, slot_ptr, SLOT_HASH_OFF);
    let h_eq = b.ins().icmp(IntCC::Equal, s_hash, hash);
    guard_step(b, h_eq, slow_blk);
    let s_kt = b.ins().load(types::I64, mf, slot_ptr, SLOT_KEY_TAG_OFF);
    let kt_eq = b.ins().icmp(IntCC::Equal, s_kt, kt);
    guard_step(b, kt_eq, slow_blk);
    let s_kp = b.ins().load(types::I64, mf, slot_ptr, SLOT_KEY_PAY_OFF);
    let kp_eq = b.ins().icmp(IntCC::Equal, s_kp, kp);
    guard_step(b, kp_eq, slow_blk);
    let old_vt = b.ins().load(types::I64, mf, slot_ptr, SLOT_VAL_TAG_OFF);
    let old_scalar = b
        .ins()
        .icmp_imm_s(IntCC::NotEqual, old_vt, tag::HEAP_PTR as i64);
    guard_step(b, old_scalar, slow_blk);
    b.ins().store(mf, vt, slot_ptr, SLOT_VAL_TAG_OFF);
    b.ins().store(mf, vp, slot_ptr, SLOT_VAL_PAY_OFF);
    b.ins()
        .jump(merge_blk, &[BlockArg::Value(mt), BlockArg::Value(mp)]);

    b.switch_to_block(slow_blk);
    b.seal_block(slow_blk);
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl.mctx.clif.declare_func_in_func(slow_sym, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, mt, mp, kt, kp, vt, vp]);
    let (st, sp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(st), BlockArg::Value(sp)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let (p0, p1) = {
        let ps = fl.builder.block_params(merge_blk);
        (ps[0], ps[1])
    };
    unbox_from_word(&mut fl.builder, out_repr, p0, p1)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn const_mix64_runtime_matches_compile_time_eval() {
        assert_eq!(const_mix64(0), const { const_mix64(0) });
        assert_eq!(const_mix64(1), const { const_mix64(1) });
        assert_ne!(const_mix64(0x517c_c1b7_2722_0a95), 0);
    }
}
