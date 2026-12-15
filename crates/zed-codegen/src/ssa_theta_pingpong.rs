//! Outer-`Theta` Perceus ping-pong double-buffer reuse (`#![forbid(unsafe_code)]`).
//!
//! When an outer `Theta` loop carries a flat-array parameter `prev` (read-only
//! inside the iteration, non-escaping, dropped once after an inner push-loop
//! `Theta`—either direct or wrapped in a `while`-loop `Gamma` guard—that builds
//! `prev'`), threads a loop-carried spare buffer `(spare_t, spare_p)` across
//! iterations:
//! - On iteration 0, `spare` is `Unit`, so the seed `ArrayMake` allocates once
//!   with full preallocated capacity `trips + seed_elems.len()`.
//! - Before each outer back-edge, if `prev` is runtime-unique (`rc == 1` and
//!   matching `FlatI64`/`FlatF64` tag), `prev` becomes `spare` with zero
//!   `dec_rc` / `free`; otherwise `prev` is dropped normally (100% COW safe).
//! - On subsequent iterations, lowering the seed `ArrayMake` checks `spare`
//!   inline (`rc == 1`, matching tag, `cap >= needed_cap`) and reuses it in
//!   place with zero runtime allocation calls; failing any check drops `spare`
//!   and falls back to fresh preallocation.
//! - On outer `Theta` exit (including fuel/cancel exits), `spare` is dropped once.
//! - Strictly disabled in `@cryptosafe` regions.

#![forbid(unsafe_code)]

#[path = "ssa_theta_pingpong_plan.rs"]
mod plan;

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_frontend::Variable;
use cranelift_module::Module;
use zed_hash::{FastHashMap, FastHashSet};
use zed_rt::{ARRAY_PREALLOC_FLAT_F64, ARRAY_PREALLOC_FLAT_I64, ObjTag, tag};
use zed_zir::{NodeId, RegionId, ValueId};

use self::plan::{BoundSource, compute_trip_count, eval_bound_source, match_outer_slot};
use crate::abi_map::{SsaVal, box_to_word};
use crate::match_plan::is_cryptosafe_switch_scope;
use crate::ssa_flat_vec::{FLAT_CAP_OFF, FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_RC_OFF, FLAT_TAG_OFF};
use crate::ssa_lower::FuncLowerCtx;

#[derive(Clone, Copy)]
struct PingPongConsumer {
    inner_body: RegionId,
    inner_slot: usize,
    want_tag: ObjTag,
    kind: u8,
    iv0: BoundSource,
    bound: BoundSource,
    inclusive: bool,
    spare_t: Variable,
    spare_p: Variable,
}

struct OuterEntry {
    prev_pvid: ValueId,
    want_tag: ObjTag,
    seed_nid: NodeId,
    inner_body: RegionId,
    inner_slot: usize,
    spare_t: Variable,
    spare_p: Variable,
}

/// Active per-function ping-pong double-buffer lowering state.
#[derive(Default)]
pub(crate) struct PingPongState {
    pub(crate) suppressed_drops: FastHashSet<ValueId>,
    seed_consumers: FastHashMap<NodeId, (PingPongConsumer, Vec<ValueId>)>,
    claimed_slots: FastHashSet<(RegionId, usize)>,
}

impl PingPongState {
    pub(crate) fn clear(&mut self) {
        self.suppressed_drops.clear();
        self.seed_consumers.clear();
        self.claimed_slots.clear();
    }

    /// Returns `true` when `(inner_body, slot)` was already initialized via ping-pong.
    pub(crate) fn is_claimed(&self, inner_body: RegionId, slot: usize) -> bool {
        self.claimed_slots.contains(&(inner_body, slot))
    }
}

/// Guard scope returned by [`enter_outer_pingpong`] for an outer `Theta` loop.
pub(crate) struct PingPongOuterScope {
    entries: Vec<OuterEntry>,
}

/// Analyzes an outer `Theta` body for eligible ping-pong array slots and
/// initializes their loop-carried `(spare_t, spare_p)` SSA variables to `Unit`.
pub(crate) fn enter_outer_pingpong<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
) -> PingPongOuterScope {
    let mut entries = Vec::new();
    let zir = fl.mctx.zir;
    if !fl.mctx.opt.enabled || is_cryptosafe_switch_scope(zir, body) {
        return PingPongOuterScope { entries };
    }
    let Some(breg) = zir.regions.get(body) else {
        return PingPongOuterScope { entries };
    };
    let unit_tag = fl.builder.ins().iconst(types::I64, tag::UNIT as i64);
    let zero = fl.builder.ins().iconst(types::I64, 0);
    for (&prev_pvid, &next_vid) in body_params.iter().zip(breg.results.iter().skip(1)) {
        let Some(cand) = match_outer_slot(fl, body, breg, prev_pvid, next_vid) else {
            continue;
        };
        if fl
            .mctx
            .ext
            .pingpong
            .seed_consumers
            .contains_key(&cand.seed_nid)
        {
            continue;
        }
        let spare_t = fl.builder.declare_var(types::I64);
        let spare_p = fl.builder.declare_var(types::I64);
        fl.builder.def_var(spare_t, unit_tag);
        fl.builder.def_var(spare_p, zero);
        fl.mctx.ext.pingpong.suppressed_drops.insert(prev_pvid);
        fl.mctx.ext.pingpong.seed_consumers.insert(
            cand.seed_nid,
            (
                PingPongConsumer {
                    inner_body: cand.inner_body,
                    inner_slot: cand.inner_slot,
                    want_tag: cand.want_tag,
                    kind: cand.kind,
                    iv0: cand.iv0,
                    bound: cand.bound,
                    inclusive: cand.inclusive,
                    spare_t,
                    spare_p,
                },
                cand.seed_elems,
            ),
        );
        entries.push(OuterEntry {
            prev_pvid,
            want_tag: cand.want_tag,
            seed_nid: cand.seed_nid,
            inner_body: cand.inner_body,
            inner_slot: cand.inner_slot,
            spare_t,
            spare_p,
        });
    }
    PingPongOuterScope { entries }
}

impl PingPongOuterScope {
    /// Emits runtime uniqueness checks for each ping-pong `prev` slot before the
    /// outer `Theta` back-edge: unique (`rc == 1`, matching tag) buffers become
    /// `spare` for the next iteration; shared buffers are dropped normally.
    pub(crate) fn recycle_prev_before_backedge<M: Module>(&self, fl: &mut FuncLowerCtx<'_, '_, M>) {
        if self.entries.is_empty() {
            return;
        }
        let mf = MachMemFlags::trusted();
        for e in &self.entries {
            let prev_v = fl.val(e.prev_pvid);
            let (pt, pp) = box_to_word(&mut fl.builder, prev_v);
            if !fl.mctx.ext.pingpong.is_claimed(e.inner_body, e.inner_slot) {
                call_rc_if_heap(fl, pt, pp, fl.mctx.rt.dec_rc);
                continue;
            }
            let is_heap = fl
                .builder
                .ins()
                .icmp_imm_s(IntCC::Equal, pt, tag::HEAP_PTR as i64);
            let chk_blk = fl.builder.create_block();
            let keep_blk = fl.builder.create_block();
            let drop_blk = fl.builder.create_block();
            let done_blk = fl.builder.create_block();
            fl.builder.set_cold_block(drop_blk);
            fl.builder.ins().brif(is_heap, chk_blk, &[], drop_blk, &[]);

            fl.builder.switch_to_block(chk_blk);
            fl.builder.seal_block(chk_blk);
            let rc = fl.builder.ins().load(types::I64, mf, pp, FLAT_RC_OFF);
            let obj_tag = fl.builder.ins().uload8(types::I64, mf, pp, FLAT_TAG_OFF);
            let rc_diff = fl.builder.ins().bxor_imm_s(rc, 1);
            let tag_diff = fl.builder.ins().bxor_imm_s(obj_tag, e.want_tag as i64);
            let hdr_diff = fl.builder.ins().bor(rc_diff, tag_diff);
            let uniq = fl.builder.ins().icmp_imm_s(IntCC::Equal, hdr_diff, 0);
            fl.builder.ins().brif(uniq, keep_blk, &[], drop_blk, &[]);

            fl.builder.switch_to_block(keep_blk);
            fl.builder.seal_block(keep_blk);
            fl.builder.def_var(e.spare_t, pt);
            fl.builder.def_var(e.spare_p, pp);
            fl.builder.ins().jump(done_blk, &[]);

            fl.builder.switch_to_block(drop_blk);
            fl.builder.seal_block(drop_blk);
            call_rc_if_heap(fl, pt, pp, fl.mctx.rt.dec_rc);
            let unit_t = fl.builder.ins().iconst(types::I64, tag::UNIT as i64);
            let z0 = fl.builder.ins().iconst(types::I64, 0);
            fl.builder.def_var(e.spare_t, unit_t);
            fl.builder.def_var(e.spare_p, z0);
            fl.builder.ins().jump(done_blk, &[]);

            fl.builder.switch_to_block(done_blk);
            fl.builder.seal_block(done_blk);
        }
    }

    /// Restores per-outer-loop state and drops any remaining `spare` buffer once
    /// on outer `Theta` exit.
    pub(crate) fn finish_on_exit<M: Module>(self, fl: &mut FuncLowerCtx<'_, '_, M>) {
        for e in self.entries {
            fl.mctx.ext.pingpong.suppressed_drops.remove(&e.prev_pvid);
            fl.mctx.ext.pingpong.seed_consumers.remove(&e.seed_nid);
            fl.mctx
                .ext
                .pingpong
                .claimed_slots
                .remove(&(e.inner_body, e.inner_slot));
            let st = fl.builder.use_var(e.spare_t);
            let sp = fl.builder.use_var(e.spare_p);
            call_rc_if_heap(fl, st, sp, fl.mctx.rt.dec_rc);
        }
    }
}

/// Lowers a registered ping-pong seed `ArrayMake` node by claiming and seeding
/// the outer `Theta`'s `spare` buffer in place (or preallocating on miss).
pub(crate) fn try_lower_pingpong_seed<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
) -> Option<Vec<SsaVal>> {
    let (cons, seed_elems) = fl.mctx.ext.pingpong.seed_consumers.get(&nid)?.clone();
    let iv0 = eval_bound_source(fl, cons.iv0)?;
    let bound_v = eval_bound_source(fl, cons.bound)?;
    let trips = compute_trip_count(fl, iv0, bound_v, cons.inclusive);
    let need_cap = if seed_elems.is_empty() {
        trips
    } else {
        fl.builder.ins().iadd_imm_s(trips, seed_elems.len() as i64)
    };
    let st = fl.builder.use_var(cons.spare_t);
    let sp = fl.builder.use_var(cons.spare_p);
    let unit_t = fl.builder.ins().iconst(types::I64, tag::UNIT as i64);
    let z0 = fl.builder.ins().iconst(types::I64, 0);
    fl.builder.def_var(cons.spare_t, unit_t);
    fl.builder.def_var(cons.spare_p, z0);

    let (at, ap) = emit_reuse_or_prealloc(fl, cons, &seed_elems, st, sp, need_cap);
    fl.mctx
        .ext
        .pingpong
        .claimed_slots
        .insert((cons.inner_body, cons.inner_slot));
    Some(vec![SsaVal::Word(at, ap)])
}

fn emit_reuse_or_prealloc<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    cons: PingPongConsumer,
    seed_elems: &[ValueId],
    st: Value,
    sp: Value,
    need_cap: Value,
) -> (Value, Value) {
    let mf = MachMemFlags::trusted();
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, st, tag::HEAP_PTR as i64);
    let chk_blk = fl.builder.create_block();
    let reuse_blk = fl.builder.create_block();
    let alloc_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(alloc_blk);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.ins().brif(is_heap, chk_blk, &[], alloc_blk, &[]);

    fl.builder.switch_to_block(chk_blk);
    fl.builder.seal_block(chk_blk);
    let rc = fl.builder.ins().load(types::I64, mf, sp, FLAT_RC_OFF);
    let obj_tag = fl.builder.ins().uload8(types::I64, mf, sp, FLAT_TAG_OFF);
    let cap = fl.builder.ins().uload32(mf, sp, FLAT_CAP_OFF);
    let rc_diff = fl.builder.ins().bxor_imm_s(rc, 1);
    let tag_diff = fl.builder.ins().bxor_imm_s(obj_tag, cons.want_tag as i64);
    let hdr_diff = fl.builder.ins().bor(rc_diff, tag_diff);
    let hdr_ok = fl.builder.ins().icmp_imm_s(IntCC::Equal, hdr_diff, 0);
    let cap_ok = fl
        .builder
        .ins()
        .icmp(IntCC::UnsignedGreaterThanOrEqual, cap, need_cap);
    let ok = fl.builder.ins().band(hdr_ok, cap_ok);
    fl.builder.ins().brif(ok, reuse_blk, &[], alloc_blk, &[]);

    fl.builder.switch_to_block(reuse_blk);
    fl.builder.seal_block(reuse_blk);
    let (rt, rp) = write_seed_elems(fl, cons.kind, st, sp, seed_elems, true);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);

    fl.builder.switch_to_block(alloc_blk);
    fl.builder.seal_block(alloc_blk);
    call_rc_if_heap(fl, st, sp, fl.mctx.rt.dec_rc);
    let kind_v = fl.builder.ins().iconst(types::I64, i64::from(cons.kind));
    let atoms_ptr = fl.atoms_ptr_val();
    let alloc_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.array_with_capacity, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(alloc_fn, &[fl.ctx_val, atoms_ptr, kind_v, need_cap]);
    let (nt, np) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    let (nt, np) = write_seed_elems(fl, cons.kind, nt, np, seed_elems, false);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(nt), BlockArg::Value(np)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    (ps[0], ps[1])
}

fn write_seed_elems<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    kind: u8,
    mut at: Value,
    mut ap: Value,
    seed_elems: &[ValueId],
    header_verified: bool,
) -> (Value, Value) {
    let mf = MachMemFlags::trusted();
    if seed_elems.is_empty() {
        if header_verified {
            let z32 = fl.builder.ins().iconst(types::I32, 0);
            fl.builder.ins().store(mf, z32, ap, FLAT_LEN_OFF);
        }
        return (at, ap);
    }
    let inline_vals: Option<Vec<Value>> = match kind {
        ARRAY_PREALLOC_FLAT_I64 => seed_elems
            .iter()
            .map(|&ev| match fl.val(ev) {
                SsaVal::I64(x) => Some(x),
                _ => None,
            })
            .collect(),
        ARRAY_PREALLOC_FLAT_F64 => seed_elems
            .iter()
            .map(|&ev| match fl.val(ev) {
                SsaVal::F64(x) => Some(x),
                _ => None,
            })
            .collect(),
        _ => None,
    };
    if header_verified && let Some(vals) = inline_vals {
        for (idx, val) in vals.into_iter().enumerate() {
            fl.builder
                .ins()
                .store(mf, val, ap, FLAT_DATA_OFF + (idx as i32) * 8);
        }
        let len_v = fl.builder.ins().iconst(types::I32, seed_elems.len() as i64);
        fl.builder.ins().store(mf, len_v, ap, FLAT_LEN_OFF);
        return (at, ap);
    }
    if header_verified {
        let z32 = fl.builder.ins().iconst(types::I32, 0);
        fl.builder.ins().store(mf, z32, ap, FLAT_LEN_OFF);
    }
    let atoms_ptr = fl.atoms_ptr_val();
    let push_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.coll.pvec_push, fl.builder.func);
    for &ev in seed_elems {
        let ev_v = fl.val(ev);
        let (vt, vp) = box_to_word(&mut fl.builder, ev_v);
        call_rc_if_heap(fl, vt, vp, fl.mctx.rt.inc_rc);
        let pc = fl
            .builder
            .ins()
            .call(push_fn, &[fl.ctx_val, atoms_ptr, at, ap, vt, vp]);
        let r = fl.builder.inst_results(pc);
        at = r[0];
        ap = r[1];
    }
    (at, ap)
}

fn call_rc_if_heap<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    wt: Value,
    wp: Value,
    rc_fn_id: cranelift_module::FuncId,
) {
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, wt, tag::HEAP_PTR as i64);
    let call_blk = fl.builder.create_block();
    let cont_blk = fl.builder.create_block();
    fl.builder.set_cold_block(call_blk);
    fl.builder.ins().brif(is_heap, call_blk, &[], cont_blk, &[]);
    fl.builder.switch_to_block(call_blk);
    fl.builder.seal_block(call_blk);
    let callee = fl.mctx.clif.declare_func_in_func(rc_fn_id, fl.builder.func);
    fl.builder.ins().call(callee, &[fl.ctx_val, wt, wp]);
    fl.builder.ins().jump(cont_blk, &[]);
    fl.builder.switch_to_block(cont_blk);
    fl.builder.seal_block(cont_blk);
}

/// Emits `ops` while skipping `Drop(v)` for ping-pong recycled buffers.
pub(crate) fn emit_rc_ops_filtered<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    ops: &[zed_zir::RcOp],
    active_reuse: Option<ValueId>,
) {
    let supp = &fl.mctx.ext.pingpong.suppressed_drops;
    if supp.is_empty()
        || !ops
            .iter()
            .any(|o| matches!(o, zed_zir::RcOp::Drop(v) if supp.contains(v)))
    {
        crate::ssa_entry::emit_rc_ops(fl, rid, ops, active_reuse);
        return;
    }
    let filtered: Vec<_> = ops
        .iter()
        .copied()
        .filter(|o| !matches!(o, zed_zir::RcOp::Drop(v) if supp.contains(v)))
        .collect();
    crate::ssa_entry::emit_rc_ops(fl, rid, &filtered, active_reuse);
}

#[cfg(test)]
#[path = "theta_pingpong_tests.rs"]
mod tests;
