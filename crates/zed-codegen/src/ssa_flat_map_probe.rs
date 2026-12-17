//! Inline open-addressed linear probe loop, `MapContains`, and `MapSet` fast paths
//! for [`ObjTag::FlatMap`] (`tag = 22`).
//!
//! Preserves 100% canonical `FlatMap` invariants:
//! - Linear probing from `(hash & (cap - 1))` wrapping at `slots_base + cap * 40`
//!   terminates on the first empty slot (`slot.hash == 0`, guaranteed by `len < cap`
//!   and Robin-Hood backward-shift deletion with zero tombstones).
//! - Any equal-hash mismatch against a `HEAP_PTR` key (e.g. `SmallString` vs `Rope`)
//!   falls back coldly to the C-ABI shim so `keys_equal_fast` handles canonical
//!   cross-representation equality.
//! - `MapSet` updates existing scalar values in place at any probe distance and inserts
//!   new scalar `(key, val)` pairs directly into empty home slots (`probe_dist == 0`)
//!   when `rc == 1` and `(len + 1) * 10 <= cap * 7`, falling back coldly on non-home
//!   new inserts (Robin-Hood displacement), table growth, `rc > 1`, or heap values.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_rt::{ObjTag, tag};
use zed_zir::ValueId;

use crate::abi_map::{SsaVal, ValRepr, box_to_word, unbox_from_word};
use crate::ssa_flat_map::{
    SLOT_HASH_OFF, SLOT_KEY_PAY_OFF, SLOT_KEY_TAG_OFF, SLOT_SIZE_I64, SLOT_VAL_PAY_OFF,
    SLOT_VAL_TAG_OFF, call_map_rt_word, emit_key_hash,
};
use crate::ssa_flat_vec::{FLAT_CAP_OFF, FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_TAG_OFF, guard_step};
use crate::ssa_lower::FuncLowerCtx;

const LOAD_NUM_I64: i64 = 10;
const LOAD_DEN_I64: i64 = 7;

/// Outcome blocks of an inline open-addressed linear probe over a live non-empty
/// [`ObjTag::FlatMap`] (`cap > 0`, power-of-two, zero tombstones).
pub(super) struct ProbeBlocks {
    /// Reached on exact `(hash, key.tag, key.payload)` match; param 0 = `slot_ptr: I64`.
    pub(super) hit_blk: Block,
    /// Reached on first empty slot (`slot.hash == 0`); param 0 = `slot_ptr: I64`.
    pub(super) empty_blk: Block,
    /// Home bucket pointer (`slots_base + (hash & (cap - 1)) * 40`).
    pub(super) start_ptr: Value,
}

/// Verifies `mt == HEAP_PTR && mp != 0 && obj_tag == FlatMap && cap != 0`, returning `cap`.
pub(super) fn guard_flat_map_header(
    b: &mut FunctionBuilder<'_>,
    mf: MachMemFlags,
    mt: Value,
    mp: Value,
    slow_blk: Block,
) -> Value {
    let is_heap = b.ins().icmp_imm_s(IntCC::Equal, mt, tag::HEAP_PTR as i64);
    guard_step(b, is_heap, slow_blk);
    let non_null = b.ins().icmp_imm_s(IntCC::NotEqual, mp, 0);
    guard_step(b, non_null, slow_blk);
    let obj_tag = b.ins().uload8(types::I64, mf, mp, FLAT_TAG_OFF);
    let is_flat = b
        .ins()
        .icmp_imm_s(IntCC::Equal, obj_tag, ObjTag::FlatMap as i64);
    guard_step(b, is_flat, slow_blk);
    let cap = b.ins().uload32(mf, mp, FLAT_CAP_OFF);
    let has_cap = b.ins().icmp_imm_s(IntCC::NotEqual, cap, 0);
    guard_step(b, has_cap, slow_blk);
    cap
}

/// Emits an inline open-addressed linear probe loop from `hash & (cap - 1)`.
///
/// Branches to `hit_blk(slot_ptr)` on exact `(hash, kt, kp)` match, `empty_blk(slot_ptr)`
/// on the first `slot.hash == 0` slot, or `slow_blk` on an equal-hash mismatch against a
/// `HEAP_PTR` key (`SmallString` vs `Rope` canonical equality).
pub(super) fn emit_probe_flat_map_loop(
    b: &mut FunctionBuilder<'_>,
    mf: MachMemFlags,
    mp: Value,
    cap: Value,
    hash: Value,
    (kt, kp): (Value, Value),
    slow_blk: Block,
) -> ProbeBlocks {
    let mask = b.ins().iadd_imm_s(cap, -1);
    let slot_idx = b.ins().band(hash, mask);
    let slot_off = b.ins().imul_imm_u(slot_idx, SLOT_SIZE_I64);
    let slots_base = b.ins().iadd_imm_s(mp, i64::from(FLAT_DATA_OFF));
    let cap_bytes = b.ins().imul_imm_u(cap, SLOT_SIZE_I64);
    let slots_end = b.ins().iadd(slots_base, cap_bytes);
    let start_ptr = b.ins().iadd(slots_base, slot_off);

    let [
        loop_blk,
        check_blk,
        key_eq_blk,
        collision_blk,
        step_blk,
        hit_blk,
        empty_blk,
    ] = std::array::from_fn(|_| b.create_block());
    for blk in [loop_blk, hit_blk, empty_blk] {
        b.append_block_param(blk, types::I64);
    }

    b.ins().jump(loop_blk, &[BlockArg::Value(start_ptr)]);

    b.switch_to_block(loop_blk);
    let slot_ptr = b.block_params(loop_blk)[0];
    let s_hash = b.ins().load(types::I64, mf, slot_ptr, SLOT_HASH_OFF);
    let is_empty = b.ins().icmp_imm_s(IntCC::Equal, s_hash, 0);
    b.ins().brif(
        is_empty,
        empty_blk,
        &[BlockArg::Value(slot_ptr)],
        check_blk,
        &[],
    );

    b.switch_to_block(check_blk);
    b.seal_block(check_blk);
    let h_eq = b.ins().icmp(IntCC::Equal, s_hash, hash);
    b.ins().brif(h_eq, key_eq_blk, &[], step_blk, &[]);

    b.switch_to_block(key_eq_blk);
    b.seal_block(key_eq_blk);
    let s_kt = b.ins().load(types::I64, mf, slot_ptr, SLOT_KEY_TAG_OFF);
    let s_kp = b.ins().load(types::I64, mf, slot_ptr, SLOT_KEY_PAY_OFF);
    let kt_eq = b.ins().icmp(IntCC::Equal, s_kt, kt);
    let kp_eq = b.ins().icmp(IntCC::Equal, s_kp, kp);
    let both_eq = b.ins().band(kt_eq, kp_eq);
    let hit_arg = [BlockArg::Value(slot_ptr)];
    b.ins().brif(both_eq, hit_blk, &hit_arg, collision_blk, &[]);

    b.switch_to_block(collision_blk);
    b.seal_block(collision_blk);
    let is_heap_key = b.ins().icmp_imm_s(IntCC::Equal, s_kt, tag::HEAP_PTR as i64);
    b.ins().brif(is_heap_key, slow_blk, &[], step_blk, &[]);

    b.switch_to_block(step_blk);
    b.seal_block(step_blk);
    let next_raw = b.ins().iadd_imm_s(slot_ptr, SLOT_SIZE_I64);
    let at_end = b.ins().icmp(IntCC::Equal, next_raw, slots_end);
    let next_ptr = b.ins().select(at_end, slots_base, next_raw);
    b.ins().jump(loop_blk, &[BlockArg::Value(next_ptr)]);
    b.seal_block(loop_blk);

    ProbeBlocks {
        hit_blk,
        empty_blk,
        start_ptr,
    }
}

/// Inline `MapContains` fast path for [`ObjTag::FlatMap`] with `Int` or `SmallString` keys.
///
/// Handles both hits (`true`) and misses (`false`) completely inline across arbitrary
/// probe distances, falling back coldly to `zed_jit_pmap_contains` on non-`FlatMap`,
/// empty table (`cap == 0`), or non-inline key types.
pub(crate) fn emit_flat_map_contains_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    slow_sym: ClifFuncId,
    out_repr: ValRepr,
) -> SsaVal {
    let map_v = inputs.first().map_or(SsaVal::Unit, |&vid| fl.val(vid));
    let key_v = inputs.get(1).map_or(SsaVal::Unit, |&vid| fl.val(vid));
    let (mt, mp) = box_to_word(&mut fl.builder, map_v);
    let (kt, kp) = box_to_word(&mut fl.builder, key_v);
    if !crate::ssa_flat_mut::in_direct_loop_or_small_module(fl) {
        let (rt, rp) = call_map_rt_word(fl, slow_sym, &[mt, mp, kt, kp]);
        return unbox_from_word(&mut fl.builder, out_repr, rt, rp);
    }

    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);
    let mf = MachMemFlags::trusted();

    let cap = guard_flat_map_header(&mut fl.builder, mf, mt, mp, slow_blk);
    let hash = emit_key_hash(&mut fl.builder, key_v, kt, kp, slow_blk);
    let probe = emit_probe_flat_map_loop(&mut fl.builder, mf, mp, cap, hash, (kt, kp), slow_blk);

    fl.builder.switch_to_block(probe.hit_blk);
    fl.builder.seal_block(probe.hit_blk);
    let bt_hit = fl.builder.ins().iconst(types::I64, tag::BOOL as i64);
    let bp_hit = fl.builder.ins().iconst(types::I64, 1);
    fl.builder.ins().jump(
        merge_blk,
        &[BlockArg::Value(bt_hit), BlockArg::Value(bp_hit)],
    );

    fl.builder.switch_to_block(probe.empty_blk);
    fl.builder.seal_block(probe.empty_blk);
    let bt_miss = fl.builder.ins().iconst(types::I64, tag::BOOL as i64);
    let bp_miss = fl.builder.ins().iconst(types::I64, 0);
    fl.builder.ins().jump(
        merge_blk,
        &[BlockArg::Value(bt_miss), BlockArg::Value(bp_miss)],
    );

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (st, sp) = call_map_rt_word(fl, slow_sym, &[mt, mp, kt, kp]);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(st), BlockArg::Value(sp)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let (rt, rp) = {
        let ps = fl.builder.block_params(merge_blk);
        (ps[0], ps[1])
    };
    unbox_from_word(&mut fl.builder, out_repr, rt, rp)
}

#[expect(
    clippy::too_many_arguments,
    reason = "inline empty-home FlatMap insert writes slot fields and updates header len"
)]
fn emit_set_empty_home_insert(
    b: &mut FunctionBuilder<'_>,
    mf: MachMemFlags,
    (mt, mp): (Value, Value),
    cap: Value,
    hash: Value,
    (kt, kp): (Value, Value),
    (vt, vp): (Value, Value),
    empty_blk: Block,
    start_ptr: Value,
    slow_blk: Block,
    merge_blk: Block,
) {
    b.switch_to_block(empty_blk);
    b.seal_block(empty_blk);
    let slot_ptr = b.block_params(empty_blk)[0];
    let is_home = b.ins().icmp(IntCC::Equal, slot_ptr, start_ptr);
    let len = b.ins().uload32(mf, mp, FLAT_LEN_OFF);
    let next_len = b.ins().iadd_imm_s(len, 1);
    let lhs = b.ins().imul_imm_u(next_len, LOAD_NUM_I64);
    let rhs = b.ins().imul_imm_u(cap, LOAD_DEN_I64);
    let fits = b.ins().icmp(IntCC::UnsignedLessThanOrEqual, lhs, rhs);
    let can_insert = b.ins().band(is_home, fits);
    guard_step(b, can_insert, slow_blk);

    b.ins().store(mf, hash, slot_ptr, SLOT_HASH_OFF);
    b.ins().store(mf, kt, slot_ptr, SLOT_KEY_TAG_OFF);
    b.ins().store(mf, kp, slot_ptr, SLOT_KEY_PAY_OFF);
    b.ins().store(mf, vt, slot_ptr, SLOT_VAL_TAG_OFF);
    b.ins().store(mf, vp, slot_ptr, SLOT_VAL_PAY_OFF);
    b.ins().istore32(mf, next_len, mp, FLAT_LEN_OFF);
    b.ins()
        .jump(merge_blk, &[BlockArg::Value(mt), BlockArg::Value(mp)]);
}

fn emit_set_hit_update(
    b: &mut FunctionBuilder<'_>,
    mf: MachMemFlags,
    hit_blk: Block,
    (mt, mp): (Value, Value),
    (vt, vp): (Value, Value),
    slow_blk: Block,
    merge_blk: Block,
) {
    b.switch_to_block(hit_blk);
    b.seal_block(hit_blk);
    let hit_ptr = b.block_params(hit_blk)[0];
    let old_vt = b.ins().load(types::I64, mf, hit_ptr, SLOT_VAL_TAG_OFF);
    let old_scalar = b
        .ins()
        .icmp_imm_s(IntCC::NotEqual, old_vt, tag::HEAP_PTR as i64);
    guard_step(b, old_scalar, slow_blk);
    b.ins().store(mf, vt, hit_ptr, SLOT_VAL_TAG_OFF);
    b.ins().store(mf, vp, hit_ptr, SLOT_VAL_PAY_OFF);
    b.ins()
        .jump(merge_blk, &[BlockArg::Value(mt), BlockArg::Value(mp)]);
}

/// Inline `MapSet` in-place update and empty-home insert fast path for uniquely-owned
/// (`rc == 1`) [`ObjTag::FlatMap`] with `Int`/`SmallString` key and scalar values.
///
/// Updates existing keys at any probe distance and inserts new keys directly into empty
/// home slots (`probe_dist == 0`, `(len + 1) * 10 <= cap * 7`), falling back coldly to
/// `zed_jit_pmap_set_owned` on non-home new inserts, table growth, `rc > 1`, or heap values.
pub(crate) fn emit_flat_map_set_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    slow_sym: ClifFuncId,
    out_repr: ValRepr,
) -> SsaVal {
    let [map_val, key_val, val_val] =
        [0, 1, 2].map(|i| inputs.get(i).map_or(SsaVal::Unit, |&v| fl.val(v)));
    let (mt, mp) = box_to_word(&mut fl.builder, map_val);
    let (kt, kp) = box_to_word(&mut fl.builder, key_val);
    let (vt, vp) = box_to_word(&mut fl.builder, val_val);
    if !crate::ssa_flat_mut::in_direct_loop_or_small_module(fl) {
        let (rt, rp) = call_map_rt_word(fl, slow_sym, &[mt, mp, kt, kp, vt, vp]);
        return unbox_from_word(&mut fl.builder, out_repr, rt, rp);
    }

    let b = &mut fl.builder;
    let (slow_blk, merge_blk) = (b.create_block(), b.create_block());
    b.set_cold_block(slow_blk);
    for _ in 0..2 {
        b.append_block_param(merge_blk, types::I64);
    }
    let mf = MachMemFlags::trusted();

    let val_scalar = b
        .ins()
        .icmp_imm_s(IntCC::NotEqual, vt, tag::HEAP_PTR as i64);
    guard_step(b, val_scalar, slow_blk);
    let cap = guard_flat_map_header(b, mf, mt, mp, slow_blk);
    crate::ssa_lower_ext::ssa_ump_elide::emit_ump_cow_guard_or_elide(
        fl,
        None,
        inputs.first().copied(),
        mt,
        mp,
        false,
        slow_blk,
    );
    let b = &mut fl.builder;

    let hash = emit_key_hash(b, key_val, kt, kp, slow_blk);
    let probe = emit_probe_flat_map_loop(b, mf, mp, cap, hash, (kt, kp), slow_blk);

    emit_set_hit_update(
        b,
        mf,
        probe.hit_blk,
        (mt, mp),
        (vt, vp),
        slow_blk,
        merge_blk,
    );

    emit_set_empty_home_insert(
        b,
        mf,
        (mt, mp),
        cap,
        hash,
        (kt, kp),
        (vt, vp),
        probe.empty_blk,
        probe.start_ptr,
        slow_blk,
        merge_blk,
    );

    b.switch_to_block(slow_blk);
    b.seal_block(slow_blk);
    let (st, sp) = call_map_rt_word(fl, slow_sym, &[mt, mp, kt, kp, vt, vp]);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(st), BlockArg::Value(sp)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    let (p0, p1) = (ps[0], ps[1]);
    unbox_from_word(&mut fl.builder, out_repr, p0, p1)
}
