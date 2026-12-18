//! Inline open-addressed linear probe loop, `Theta` preheader `(obj_tag, cap)` LICM,
//! `MapContains`, and `MapSet` fast paths for [`ObjTag::FlatMap`] (`tag = 22`).
//!
//! Preserves canonical `FlatMap` invariants: power-of-two `cap > 0`, zero tombstones
//! (`slot.hash == 0` terminates probes), cold C-ABI fallback on `HEAP_PTR` key hash
//! collisions (`SmallString` vs `Rope` equality), non-home inserts, growth, or `rc != 1`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_hash::{FastHashMap, FastHashSet};
use zed_rt::{ObjTag, tag};
use zed_zir::{NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use crate::abi_map::{SsaVal, ValRepr, box_to_word, unbox_from_word};
use crate::ssa_flat_header_licm::{is_gamma_invariant_carried, resolve_alias};
use crate::ssa_flat_map::{
    SLOT_HASH_OFF, SLOT_KEY_PAY_OFF, SLOT_KEY_TAG_OFF, SLOT_SIZE_I64, SLOT_VAL_PAY_OFF,
    SLOT_VAL_TAG_OFF, call_map_rt_word, emit_key_hash, guard_flat_map_header,
    guard_flat_map_header_or_hoisted, is_cryptosafe_func,
};
use crate::ssa_flat_vec::{FLAT_CAP_OFF, FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_TAG_OFF, guard_step};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_o15b_push::FastPushGuard;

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

#[derive(Default)]
struct BodyMapScan {
    local_defs: FastHashSet<ValueId>,
    aliases: FastHashMap<ValueId, ValueId>,
    read_maps: Vec<ValueId>,
    mut_maps: FastHashSet<ValueId>,
}

fn bind_region_aliases(
    zir: &ZirModule,
    rid: RegionId,
    fwd: &[ValueId],
    aliases: &mut FastHashMap<ValueId, ValueId>,
) {
    if let Some(reg) = zir.regions.get(rid) {
        for (&p, &iv) in reg.params.iter().zip(fwd) {
            aliases.insert(p, resolve_alias(aliases, iv));
        }
    }
}

fn scan_theta_body_maps(zir: &ZirModule, body: RegionId) -> BodyMapScan {
    let mut scan = BodyMapScan::default();
    let mut stack = vec![body];
    while let Some(rid) = stack.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        scan.local_defs.extend(reg.params.iter().copied());
        for &nid in &reg.nodes {
            let Some(node) = zir.nodes.get(nid) else {
                continue;
            };
            let nins = zir.node_inputs(nid).unwrap_or(&[]);
            let nouts = zir.node_outputs(nid).unwrap_or(&[]);
            scan.local_defs.extend(nouts.iter().copied());
            match node.kind {
                NodeKind::LoadParam { index } => {
                    if let (Some(&p), Some(&o)) = (reg.params.get(index as usize), nouts.first()) {
                        scan.aliases.insert(o, resolve_alias(&scan.aliases, p));
                    }
                }
                NodeKind::Prim(PrimOp::MapGet | PrimOp::MapContains | PrimOp::MapLen) => {
                    scan.read_maps.extend(nins.first().copied());
                }
                NodeKind::Prim(PrimOp::MapSet | PrimOp::MapRemove) => {
                    if let Some(&m) = nins.first() {
                        scan.mut_maps.insert(m);
                        scan.mut_maps.insert(resolve_alias(&scan.aliases, m));
                    }
                }
                NodeKind::Gamma { branches } => {
                    let fwd = nins.get(1..).unwrap_or(&[]);
                    for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                        bind_region_aliases(zir, br, fwd, &mut scan.aliases);
                        stack.push(br);
                    }
                }
                NodeKind::ElseHandle {
                    body: eb,
                    arms,
                    default_arm,
                } => {
                    bind_region_aliases(zir, eb, nins, &mut scan.aliases);
                    stack.push(eb);
                    stack.extend(zir.else_arms(arms).unwrap_or(&[]).iter().map(|a| a.handler));
                    stack.extend(default_arm);
                }
                NodeKind::Theta { body: tb } => {
                    if let Some(treg) = zir.regions.get(tb) {
                        for ((&tp, &iv), &tn) in treg
                            .params
                            .iter()
                            .zip(nins)
                            .zip(treg.results.get(1..).unwrap_or(&[]))
                        {
                            if tn == tp {
                                scan.aliases.insert(tp, resolve_alias(&scan.aliases, iv));
                            }
                        }
                    }
                    stack.push(tb);
                }
                _ => {}
            }
        }
    }
    scan
}

fn emit_preheader_flat_map_guard(
    b: &mut FunctionBuilder<'_>,
    mt: Value,
    mp: Value,
) -> (Value, Value) {
    let [chk_ptr, chk_tag, load_cap, bad_blk, done_blk] = std::array::from_fn(|_| b.create_block());
    b.set_cold_block(bad_blk);
    b.append_block_param(done_blk, types::I8);
    b.append_block_param(done_blk, types::I64);
    let ro = MachMemFlags::trusted().with_readonly();

    let is_heap = b.ins().icmp_imm_s(IntCC::Equal, mt, tag::HEAP_PTR as i64);
    b.ins().brif(is_heap, chk_ptr, &[], bad_blk, &[]);
    b.switch_to_block(chk_ptr);
    b.seal_block(chk_ptr);
    let non_null = b.ins().icmp_imm_s(IntCC::NotEqual, mp, 0);
    b.ins().brif(non_null, chk_tag, &[], bad_blk, &[]);
    b.switch_to_block(chk_tag);
    b.seal_block(chk_tag);
    let obj_tag = b.ins().uload8(types::I64, ro, mp, FLAT_TAG_OFF);
    let is_flat = b
        .ins()
        .icmp_imm_s(IntCC::Equal, obj_tag, ObjTag::FlatMap as i64);
    b.ins().brif(is_flat, load_cap, &[], bad_blk, &[]);
    b.switch_to_block(load_cap);
    b.seal_block(load_cap);
    let cap = b.ins().uload32(ro, mp, FLAT_CAP_OFF);
    let ok = b.ins().icmp_imm_s(IntCC::NotEqual, cap, 0);
    b.ins()
        .jump(done_blk, &[BlockArg::Value(ok), BlockArg::Value(cap)]);
    b.switch_to_block(bad_blk);
    b.seal_block(bad_blk);
    let (f0, z0) = (b.ins().iconst(types::I8, 0), b.ins().iconst(types::I64, 0));
    b.ins()
        .jump(done_blk, &[BlockArg::Value(f0), BlockArg::Value(z0)]);
    b.switch_to_block(done_blk);
    b.seal_block(done_blk);
    let ps = b.block_params(done_blk);
    (ps[0], ps[1])
}

/// Hoists `(fast_ok, cap)` header validation once in the `Theta` preheader for
/// loop-invariant [`ObjTag::FlatMap`]s read inside `body` (skipping `@cryptosafe`).
pub(crate) fn hoist_theta_flat_maps<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    inputs: &[ValueId],
    body_params: &[ValueId],
    init_vals: &[SsaVal],
) {
    if !fl.mctx.opt.enabled || is_cryptosafe_func(fl) {
        return;
    }
    let zir = fl.mctx.zir;
    let Some(body_reg) = zir.regions.get(body) else {
        return;
    };
    let scan = scan_theta_body_maps(zir, body);
    if scan.read_maps.is_empty() {
        return;
    }
    let next_carried = body_reg.results.get(1..).unwrap_or(&[]);
    let mut inv_params: FastHashMap<ValueId, usize> = FastHashMap::default();
    for (k, (&pvid, &nvid)) in body_params.iter().zip(next_carried).enumerate() {
        if is_gamma_invariant_carried(zir, pvid, nvid)
            && !scan.mut_maps.contains(&pvid)
            && !inputs.get(k).is_some_and(|v| scan.mut_maps.contains(v))
        {
            inv_params.insert(pvid, k);
        }
    }
    let in_entry = fl.builder.current_block() == fl.builder.func.layout.entry_block();
    let mut hoisted: FastHashMap<ValueId, FastPushGuard> = FastHashMap::default();
    for raw in scan.read_maps {
        let root = resolve_alias(&scan.aliases, raw);
        if scan.mut_maps.contains(&raw) || scan.mut_maps.contains(&root) {
            continue;
        }
        let guard = if let Some(&g) = hoisted.get(&root) {
            g
        } else {
            let pre_v = if let Some(&k) = inv_params.get(&root) {
                init_vals[k]
            } else if in_entry && !scan.local_defs.contains(&root) {
                fl.val(root)
            } else {
                continue;
            };
            let (mt, mp) = box_to_word(&mut fl.builder, pre_v);
            let (fast_ok, cap) = emit_preheader_flat_map_guard(&mut fl.builder, mt, mp);
            let g = FastPushGuard {
                fast_ok,
                want_tag: ObjTag::FlatMap,
                iv_pvid: root,
                base_off: cap,
            };
            hoisted.insert(root, g);
            fl.mctx.ext.o15b.fast_push_guards.insert(root, g);
            g
        };
        if raw != root && scan.local_defs.contains(&raw) {
            fl.mctx.ext.o15b.fast_push_guards.insert(raw, guard);
        }
    }
}

/// Emits an inline open-addressed linear probe loop from `hash & (cap - 1)`.
///
/// Branches to `hit_blk(slot_ptr)` on exact `(hash, kt, kp)` match, `empty_blk(slot_ptr)`
/// on `slot.hash == 0`, or `slow_blk` on a `HEAP_PTR` key hash collision.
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

    let [lb, cb, eqb, colb, sb, hit_blk, empty_blk] = std::array::from_fn(|_| b.create_block());
    for blk in [lb, hit_blk, empty_blk] {
        b.append_block_param(blk, types::I64);
    }
    b.ins().jump(lb, &[BlockArg::Value(start_ptr)]);
    b.switch_to_block(lb);
    let slot_ptr = b.block_params(lb)[0];
    let sp = [BlockArg::Value(slot_ptr)];
    let s_hash = b.ins().load(types::I64, mf, slot_ptr, SLOT_HASH_OFF);
    let is_empty = b.ins().icmp_imm_s(IntCC::Equal, s_hash, 0);
    b.ins().brif(is_empty, empty_blk, &sp, cb, &[]);
    b.switch_to_block(cb);
    b.seal_block(cb);
    let h_eq = b.ins().icmp(IntCC::Equal, s_hash, hash);
    b.ins().brif(h_eq, eqb, &[], sb, &[]);
    b.switch_to_block(eqb);
    b.seal_block(eqb);
    let s_kt = b.ins().load(types::I64, mf, slot_ptr, SLOT_KEY_TAG_OFF);
    let s_kp = b.ins().load(types::I64, mf, slot_ptr, SLOT_KEY_PAY_OFF);
    let kt_eq = b.ins().icmp(IntCC::Equal, s_kt, kt);
    let kp_eq = b.ins().icmp(IntCC::Equal, s_kp, kp);
    let both_eq = b.ins().band(kt_eq, kp_eq);
    b.ins().brif(both_eq, hit_blk, &sp, colb, &[]);
    b.switch_to_block(colb);
    b.seal_block(colb);
    let is_heap_key = b.ins().icmp_imm_s(IntCC::Equal, s_kt, tag::HEAP_PTR as i64);
    b.ins().brif(is_heap_key, slow_blk, &[], sb, &[]);
    b.switch_to_block(sb);
    b.seal_block(sb);
    let next_raw = b.ins().iadd_imm_s(slot_ptr, SLOT_SIZE_I64);
    let at_end = b.ins().icmp(IntCC::Equal, next_raw, slots_end);
    let next_ptr = b.ins().select(at_end, slots_base, next_raw);
    b.ins().jump(lb, &[BlockArg::Value(next_ptr)]);
    b.seal_block(lb);
    ProbeBlocks {
        hit_blk,
        empty_blk,
        start_ptr,
    }
}

/// Inline `MapContains` fast path for [`ObjTag::FlatMap`] with `Int`, `Atom`, or `SmallString` keys.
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
    if !fl.mctx.opt.enabled
        || is_cryptosafe_func(fl)
        || !crate::ssa_flat_mut::in_direct_loop_or_small_module(fl)
    {
        let (rt, rp) = call_map_rt_word(fl, slow_sym, &[mt, mp, kt, kp]);
        return unbox_from_word(&mut fl.builder, out_repr, rt, rp);
    }

    let (slow_blk, merge_blk) = (fl.builder.create_block(), fl.builder.create_block());
    fl.builder.set_cold_block(slow_blk);
    for _ in 0..2 {
        fl.builder.append_block_param(merge_blk, types::I64);
    }
    let mf = MachMemFlags::trusted();
    let cap = guard_flat_map_header_or_hoisted(fl, mf, inputs.first().copied(), mt, mp, slow_blk);
    let hash = emit_key_hash(fl, inputs.get(1).copied(), key_v, kt, kp, slow_blk);
    let probe = emit_probe_flat_map_loop(&mut fl.builder, mf, mp, cap, hash, (kt, kp), slow_blk);

    for (blk, pay) in [(probe.hit_blk, 1i64), (probe.empty_blk, 0i64)] {
        fl.builder.switch_to_block(blk);
        fl.builder.seal_block(blk);
        let bt = fl.builder.ins().iconst(types::I64, tag::BOOL as i64);
        let bp = fl.builder.ins().iconst(types::I64, pay);
        fl.builder
            .ins()
            .jump(merge_blk, &[BlockArg::Value(bt), BlockArg::Value(bp)]);
    }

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
/// (`rc == 1`) [`ObjTag::FlatMap`] with `Int`/`Atom`/`SmallString` key and scalar values.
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
    if !fl.mctx.opt.enabled
        || is_cryptosafe_func(fl)
        || !crate::ssa_flat_mut::in_direct_loop_or_small_module(fl)
    {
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
    let hash = emit_key_hash(fl, inputs.get(1).copied(), key_val, kt, kp, slow_blk);
    let b = &mut fl.builder;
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
