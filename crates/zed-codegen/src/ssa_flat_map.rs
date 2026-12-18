//! Inline Cranelift SSA fast paths for open-addressed [`ObjTag::FlatMap`] (`tag = 22`):
//! 1. `MapLen`: inline `tag == tag::HEAP_PTR` + `ObjTag::FlatMap` guard + `RcHeader::len` load.
//! 2. `MapGet`: inline open-addressed linear probe loop for `Int`, `Atom`, and `SmallString`
//!    keys with exact canonical hash parity (`zed_rt::map_fast`), inline non-atomic RC retain
//!    for heap values, inline `#notFound` miss return, and cold fallback to `zed_jit_pmap_get_owned`.
//! 3. `MapContains`, `MapSet`, and `Theta` preheader `(obj_tag, cap)` LICM (in
//!    `ssa_flat_map_probe.rs`), with fail-closed `@cryptosafe` isolation.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_ds::Id;
use zed_rt::map_fast::{
    FLAT_MAP_FNV_PRIME, FLAT_MAP_H_INT, FLAT_MAP_H_MUL, FLAT_MAP_H_STR, FLAT_MAP_HDR_CAP_OFF,
    FLAT_MAP_HDR_LEN_OFF, FLAT_MAP_MIX1, FLAT_MAP_MIX2, FLAT_MAP_SLOT_HASH_OFF,
    FLAT_MAP_SLOT_KEY_OFF, FLAT_MAP_SLOT_SIZE, FLAT_MAP_SLOT_VAL_OFF, FLAT_MAP_SLOTS_OFF,
};
use zed_rt::{ObjTag, RC_COUNT_MASK, SMALL_INLINE_CAP, tag};
use zed_zir::{ValueId, ZirType};

use crate::abi_map::{SsaVal, ValRepr, box_to_word, unbox_from_word};
use crate::ssa_flat_vec::{
    FLAT_CAP_OFF, FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_RC_OFF, FLAT_TAG_OFF, guard_step,
};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_o15b_push::FastPushGuard;
use crate::ssa_small_inline::extract_small_inline_byte;

#[path = "ssa_flat_map_probe.rs"]
mod probe;

pub(crate) use probe::{
    emit_flat_map_contains_fast, emit_flat_map_set_fast, hoist_theta_flat_maps,
};

pub(super) const SLOT_SIZE_I64: i64 = FLAT_MAP_SLOT_SIZE as i64;
pub(super) const SLOT_HASH_OFF: i32 = FLAT_MAP_SLOT_HASH_OFF as i32;
pub(super) const SLOT_KEY_TAG_OFF: i32 = FLAT_MAP_SLOT_KEY_OFF as i32;
pub(super) const SLOT_KEY_PAY_OFF: i32 = (FLAT_MAP_SLOT_KEY_OFF + 8) as i32;
pub(super) const SLOT_VAL_TAG_OFF: i32 = FLAT_MAP_SLOT_VAL_OFF as i32;
pub(super) const SLOT_VAL_PAY_OFF: i32 = (FLAT_MAP_SLOT_VAL_OFF + 8) as i32;

/// Canonical 64-bit hash seed for `tag::ATOM` keys (matches `H_ATOM` in `zed_rt::map_fast_hash`).
const HASH_ATOM_SEED: i64 = 0x4528_21e6_38d0_1377_u64 as i64;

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

/// Returns `true` when the active function is annotated `@cryptosafe` (fail-closed:
/// forbids secret-dependent inline open-addressing probe branches).
pub(super) fn is_cryptosafe_func<M: Module>(fl: &FuncLowerCtx<'_, '_, M>) -> bool {
    fl.mctx
        .ext
        .active_func_id
        .is_some_and(|fid| fl.mctx.zir.cryptosafe_funcs.contains(&fid))
}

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

/// Computes exact `RtHeap::fast_word_hash` for a `tag::ATOM` payload `atom_id` in registers.
fn emit_hash_atom_key(b: &mut FunctionBuilder<'_>, atom_id: Value) -> Value {
    let seed = b.ins().iconst(types::I64, HASH_ATOM_SEED);
    let x = b.ins().bxor(seed, atom_id);
    emit_mix64(b, x)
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

pub(super) fn call_map_rt_word<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    rest: &[Value],
) -> (Value, Value) {
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    let mut args = Vec::with_capacity(2 + rest.len());
    args.push(fl.ctx_val);
    args.push(atoms_ptr);
    args.extend_from_slice(rest);
    let call = fl.builder.ins().call(callee, &args);
    let r = fl.builder.inst_results(call);
    (r[0], r[1])
}

/// Emits an inline `MapLen` fast path for [`ObjTag::FlatMap`]: uses preheader-hoisted
/// `FlatMap` validation when available, otherwise checks `mt == tag::HEAP_PTR`, non-null,
/// and `ObjTag::FlatMap`, then loads `RcHeader::len` directly with cold fallback.
pub(crate) fn emit_flat_map_len_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let base_v = inputs.first().map_or(SsaVal::Unit, |&vid| fl.val(vid));
    let (mt, mp) = box_to_word(&mut fl.builder, base_v);
    if !fl.mctx.opt.enabled
        || is_cryptosafe_func(fl)
        || !crate::ssa_flat_mut::in_direct_loop_or_small_module(fl)
    {
        let (rt, rp) = call_map_rt_word(fl, fl.mctx.rt.len, &[mt, mp]);
        return unbox_from_word(&mut fl.builder, out_repr, rt, rp);
    }
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);
    let mf = MachMemFlags::trusted();

    if let Some(g) = lookup_hoisted_flat_map(fl, inputs.first().copied()) {
        guard_step(&mut fl.builder, g.fast_ok, slow_blk);
    } else {
        let is_heap = fl
            .builder
            .ins()
            .icmp_imm_s(IntCC::Equal, mt, tag::HEAP_PTR as i64);
        guard_step(&mut fl.builder, is_heap, slow_blk);
        let non_null = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, mp, 0);
        guard_step(&mut fl.builder, non_null, slow_blk);
        let ro = mf.with_readonly();
        let obj_tag = fl.builder.ins().uload8(types::I64, ro, mp, FLAT_TAG_OFF);
        let is_flat = fl
            .builder
            .ins()
            .icmp_imm_s(IntCC::Equal, obj_tag, ObjTag::FlatMap as i64);
        guard_step(&mut fl.builder, is_flat, slow_blk);
    }

    let len = fl.builder.ins().uload32(mf, mp, FLAT_LEN_OFF);
    let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(int_tag), BlockArg::Value(len)]);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (st, sp) = call_map_rt_word(fl, fl.mctx.rt.len, &[mt, mp]);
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
    let [int_blk, atom_chk, atom_blk, str_chk] = std::array::from_fn(|_| b.create_block());

    let is_int = b.ins().icmp_imm_s(IntCC::Equal, kt, tag::INT as i64);
    b.ins().brif(is_int, int_blk, &[], atom_chk, &[]);

    b.switch_to_block(int_blk);
    b.seal_block(int_blk);
    let ih = emit_hash_i64_key(b, kp);
    b.ins().jump(hash_blk, &[BlockArg::Value(ih)]);

    b.switch_to_block(atom_chk);
    b.seal_block(atom_chk);
    let is_atom = b.ins().icmp_imm_s(IntCC::Equal, kt, tag::ATOM as i64);
    b.ins().brif(is_atom, atom_blk, &[], str_chk, &[]);

    b.switch_to_block(atom_blk);
    b.seal_block(atom_blk);
    let ah = emit_hash_atom_key(b, kp);
    b.ins().jump(hash_blk, &[BlockArg::Value(ah)]);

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

pub(super) fn emit_key_hash<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    key_vid: Option<ValueId>,
    key_v: SsaVal,
    kt: Value,
    kp: Value,
    slow_blk: Block,
) -> Value {
    if matches!(key_v, SsaVal::I64(_)) {
        return emit_hash_i64_key(&mut fl.builder, kp);
    }
    if let Some(vid) = key_vid
        && fl.mctx.opt.enabled
        && !fl
            .mctx
            .opt
            .atom_tainted
            .get(vid.index())
            .copied()
            .unwrap_or(true)
        && matches!(
            fl.mctx.zir.edge_fact(vid).map(|f| &f.ty),
            Some(ZirType::Atom(_))
        )
    {
        return emit_hash_atom_key(&mut fl.builder, kp);
    }
    emit_key_hash_dispatch(&mut fl.builder, kt, kp, slow_blk)
}

/// Emits an inline open-addressed linear-probe [`ObjTag::FlatMap`] `MapGet` fast path
/// for `Int`, `Atom`, and `SmallString` keys, handling both hits (at any probe distance)
/// and misses (`#notFound`) completely inline, with cold fallback to `zed_jit_pmap_get_owned`
/// on non-`FlatMap`, empty table, `@cryptosafe`, or non-inline key types.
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
    if !fl.mctx.opt.enabled
        || is_cryptosafe_func(fl)
        || !crate::ssa_flat_mut::in_direct_loop_or_small_module(fl)
    {
        let (rt, rp) = call_map_rt_word(fl, slow_sym, &[mt, mp, kt, kp]);
        return unbox_from_word(&mut fl.builder, out_repr, rt, rp);
    }

    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);
    let mf = MachMemFlags::trusted();

    let cap = guard_flat_map_header_or_hoisted(fl, mf, inputs.first().copied(), mt, mp, slow_blk);
    let hash = emit_key_hash(fl, inputs.get(1).copied(), key_v, kt, kp, slow_blk);
    let pr =
        probe::emit_probe_flat_map_loop(&mut fl.builder, mf, mp, cap, hash, (kt, kp), slow_blk);

    fl.builder.switch_to_block(pr.hit_blk);
    fl.builder.seal_block(pr.hit_blk);
    let hit_ptr = fl.builder.block_params(pr.hit_blk)[0];
    let vt = fl
        .builder
        .ins()
        .load(types::I64, mf, hit_ptr, SLOT_VAL_TAG_OFF);
    let vp = fl
        .builder
        .ins()
        .load(types::I64, mf, hit_ptr, SLOT_VAL_PAY_OFF);
    emit_retain_val_and_jump(fl, mf, vt, vp, merge_blk);

    fl.builder.switch_to_block(pr.empty_blk);
    fl.builder.seal_block(pr.empty_blk);
    let nf_t = fl.builder.ins().iconst(types::I64, tag::ATOM as i64);
    let nf_p = fl
        .builder
        .ins()
        .iconst(types::I64, i64::from(fl.mctx.atoms.not_found));
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(nf_t), BlockArg::Value(nf_p)]);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (st, sp) = call_map_rt_word(fl, slow_sym, &[mt, mp, kt, kp]);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(st), BlockArg::Value(sp)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    let (rt, rp) = (ps[0], ps[1]);
    unbox_from_word(&mut fl.builder, out_repr, rt, rp)
}

/// Looks up a preheader-hoisted [`ObjTag::FlatMap`] `(fast_ok, cap)` guard for `map_vid`.
pub(super) fn lookup_hoisted_flat_map<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    map_vid: Option<ValueId>,
) -> Option<FastPushGuard> {
    map_vid
        .and_then(|v| fl.mctx.ext.o15b.fast_push_guards.get(&v).copied())
        .filter(|g| g.want_tag == ObjTag::FlatMap)
}

/// Verifies `mt == HEAP_PTR && mp != 0 && obj_tag == FlatMap && cap != 0`, returning `cap`.
pub(super) fn guard_flat_map_header(
    b: &mut FunctionBuilder<'_>,
    mf: MachMemFlags,
    mt: Value,
    mp: Value,
    slow_blk: Block,
) -> Value {
    let ro = mf.with_readonly();
    let is_heap = b.ins().icmp_imm_s(IntCC::Equal, mt, tag::HEAP_PTR as i64);
    guard_step(b, is_heap, slow_blk);
    let non_null = b.ins().icmp_imm_s(IntCC::NotEqual, mp, 0);
    guard_step(b, non_null, slow_blk);
    let obj_tag = b.ins().uload8(types::I64, ro, mp, FLAT_TAG_OFF);
    let is_flat = b
        .ins()
        .icmp_imm_s(IntCC::Equal, obj_tag, ObjTag::FlatMap as i64);
    guard_step(b, is_flat, slow_blk);
    let cap = b.ins().uload32(ro, mp, FLAT_CAP_OFF);
    let has_cap = b.ins().icmp_imm_s(IntCC::NotEqual, cap, 0);
    guard_step(b, has_cap, slow_blk);
    cap
}

/// Reuses a preheader-hoisted `FlatMap` `(fast_ok, cap)` guard when available,
/// eliminating per-iteration `tag` and `cap` memory loads inside `Theta` loops.
pub(super) fn guard_flat_map_header_or_hoisted<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    mf: MachMemFlags,
    map_vid: Option<ValueId>,
    mt: Value,
    mp: Value,
    slow_blk: Block,
) -> Value {
    if let Some(g) = lookup_hoisted_flat_map(fl, map_vid) {
        guard_step(&mut fl.builder, g.fast_ok, slow_blk);
        return g.base_off;
    }
    guard_flat_map_header(&mut fl.builder, mf, mt, mp, slow_blk)
}

#[cfg(test)]
#[path = "ssa_flat_map_tests.rs"]
mod tests;
