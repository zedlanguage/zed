//! Wave O14 general compiler-pushdown fast paths (`0` `unsafe`):
//! - Inline `O(log F)` `RecordGet` / `dismantle_take` (`rc == 1`) and `rc == 1`
//!   in-place `RecordWith` mutation (zero allocation, zero C-ABI calls).
//! - Inline `SmallString`/`RopeLeaf` (`StrByteAt`, `StrByteLen`) and
//!   `SmallBytes`/`BytesBuf` (`BytesGet`, `BytesLen`) fast paths.
//! - Inline non-atomic `RcOp::Dup` / `RcOp::Drop` (`rc > 1`) fast paths with
//!   static scalar elision.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_hash::FastHashSet;
use zed_rt::{ObjTag, tag};
use zed_zir::{NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::match_plan::collect_cryptosafe_switch_regions;
use crate::ssa_coll::{emit_record_with_slow, unbox_owned_word};
use crate::ssa_flat_vec::{
    FLAT_LEN_OFF, FLAT_RC_OFF, FLAT_TAG_OFF, create_slow_merge, finish_word_merge, guard_step,
};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_lower_ext::ssa_ump_reuse::emit_record_get_slow_ump;
use crate::ssa_prim_euclid::emit_heap_guarded_rc_call;
use crate::ssa_stack_fast::emit_tuple_elem_inc_rc;

const REC_PAYLOAD_OFF: i32 = 24;
const REC_FIELD_STRIDE: i64 = 24;
const REC_VAL_TAG_OFF: i32 = 32;
const REC_VAL_PAY_OFF: i32 = 40;
const NON_ATOMIC_RC_LIMIT: i64 = (1i64 << 62) - 2;
const LARGE_MODULE_INLINE_CAP: usize = 64;
const LARGE_MODULE_NODE_CAP: usize = 2048;

pub(crate) fn prefer_inline_fast_path<M: Module>(fl: &FuncLowerCtx<'_, '_, M>) -> bool {
    fl.mctx.zir.funcs.len() <= LARGE_MODULE_INLINE_CAP
        && fl.mctx.zir.nodes.len() <= LARGE_MODULE_NODE_CAP
}

fn in_direct_loop<M: Module>(fl: &FuncLowerCtx<'_, '_, M>) -> bool {
    fl.mctx.ext.theta_depth > 0
        || fl
            .tail_loop
            .as_ref()
            .is_some_and(|tl| tl.plan.has_self_tail())
}

pub(crate) fn in_hot_loop<M: Module>(fl: &FuncLowerCtx<'_, '_, M>) -> bool {
    in_direct_loop(fl)
        || fl
            .mctx
            .ext
            .loop_hot_funcs
            .is_hot(fl.mctx.ext.active_func_id)
}

pub(crate) fn in_hot_loop_or_small_module<M: Module>(fl: &FuncLowerCtx<'_, '_, M>) -> bool {
    in_hot_loop(fl) || prefer_inline_fast_path(fl)
}

pub(crate) fn in_direct_loop_or_small_module<M: Module>(fl: &FuncLowerCtx<'_, '_, M>) -> bool {
    in_direct_loop(fl) || prefer_inline_fast_path(fl)
}

fn guard_heap_tag_nonempty<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    container_vid: Option<ValueId>,
    (wt, wp): (Value, Value),
    want_tag: ObjTag,
    (require_uniq, is_dismantle): (bool, bool),
    slow_blk: Block,
) -> Value {
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, wt, tag::HEAP_PTR as i64);
    guard_step(&mut fl.builder, is_heap, slow_blk);
    let non_null = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, wp, 0);
    guard_step(&mut fl.builder, non_null, slow_blk);
    let mf = MachMemFlags::trusted();
    if require_uniq {
        use crate::ssa_lower_ext::ssa_ump_elide::emit_ump_cow_guard_or_elide;
        emit_ump_cow_guard_or_elide(fl, None, container_vid, wt, wp, is_dismantle, slow_blk);
    }
    let obj_tag = fl.builder.ins().uload8(types::I64, mf, wp, FLAT_TAG_OFF);
    let tag_ok = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, obj_tag, want_tag as i64);
    guard_step(&mut fl.builder, tag_ok, slow_blk);
    fl.builder.ins().uload32(mf, wp, FLAT_LEN_OFF)
}

fn emit_record_bsearch<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rp: Value,
    len: Value,
    field_id: u32,
    slow_blk: Block,
) -> Value {
    let mf = MachMemFlags::trusted();
    let loop_blk = fl.builder.create_block();
    fl.builder.append_block_param(loop_blk, types::I64);
    fl.builder.append_block_param(loop_blk, types::I64);
    let step_blk = fl.builder.create_block();
    let miss_blk = fl.builder.create_block();
    let found_blk = fl.builder.create_block();
    fl.builder.append_block_param(found_blk, types::I64);

    let zero = fl.builder.ins().iconst(types::I64, 0);
    fl.builder
        .ins()
        .jump(loop_blk, &[BlockArg::Value(zero), BlockArg::Value(len)]);

    fl.builder.switch_to_block(loop_blk);
    let (lo, hi) = {
        let ps = fl.builder.block_params(loop_blk);
        (ps[0], ps[1])
    };
    let has_more = fl.builder.ins().icmp(IntCC::UnsignedLessThan, lo, hi);
    fl.builder
        .ins()
        .brif(has_more, step_blk, &[], slow_blk, &[]);

    fl.builder.switch_to_block(step_blk);
    fl.builder.seal_block(step_blk);
    let sum = fl.builder.ins().iadd(lo, hi);
    let mid = fl.builder.ins().ushr_imm_s(sum, 1);
    let off = fl.builder.ins().imul_imm_s(mid, REC_FIELD_STRIDE);
    let entry_ptr = fl.builder.ins().iadd(rp, off);
    let key = fl.builder.ins().uload32(mf, entry_ptr, REC_PAYLOAD_OFF);
    let is_eq = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, key, i64::from(field_id));
    fl.builder.ins().brif(
        is_eq,
        found_blk,
        &[BlockArg::Value(entry_ptr)],
        miss_blk,
        &[],
    );

    fl.builder.switch_to_block(miss_blk);
    fl.builder.seal_block(miss_blk);
    let is_lt = fl
        .builder
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThan, key, i64::from(field_id));
    let mid_p1 = fl.builder.ins().iadd_imm_s(mid, 1);
    let next_lo = fl.builder.ins().select(is_lt, mid_p1, lo);
    let next_hi = fl.builder.ins().select(is_lt, hi, mid);
    fl.builder.ins().jump(
        loop_blk,
        &[BlockArg::Value(next_lo), BlockArg::Value(next_hi)],
    );
    fl.builder.seal_block(loop_blk);

    fl.builder.switch_to_block(found_blk);
    fl.builder.seal_block(found_blk);
    fl.builder.block_params(found_blk)[0]
}

/// Inline `O(log F)` `PrimOp::RecordGet` (and unique `rc == 1` `dismantle_take`)
/// fast path with cold C-ABI fallback for missing fields, atoms, or shared takes.
pub(crate) fn emit_record_get_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    field_id: u32,
    out_repr: ValRepr,
    dismantle_take: bool,
) -> SsaVal {
    let c0 = inputs.first().copied();
    let rec_val = c0.map_or(SsaVal::Unit, |v| fl.val(v));
    let (rt, rp) = box_to_word(&mut fl.builder, rec_val);
    if !in_hot_loop_or_small_module(fl)
        || c0.is_some_and(|v| fl.mctx.ct_rc_scopes.is_ct(fl.mctx.zir, v))
    {
        let (st, sp) = emit_record_get_slow_ump(fl, c0, (rt, rp), field_id, dismantle_take, true);
        return unbox_owned_word(fl, out_repr, st, sp);
    }
    let (slow_blk, merge_blk) = create_slow_merge(fl, ValRepr::BoxedWord);
    let len = guard_heap_tag_nonempty(
        fl,
        c0,
        (rt, rp),
        ObjTag::Record,
        (dismantle_take, true),
        slow_blk,
    );
    let entry_ptr = emit_record_bsearch(fl, rp, len, field_id, slow_blk);
    let mf = MachMemFlags::trusted();
    let vt = fl
        .builder
        .ins()
        .load(types::I64, mf, entry_ptr, REC_VAL_TAG_OFF);
    let vp = fl
        .builder
        .ins()
        .load(types::I64, mf, entry_ptr, REC_VAL_PAY_OFF);
    if dismantle_take {
        let unit_t = fl.builder.ins().iconst(types::I64, tag::UNIT as i64);
        let zero = fl.builder.ins().iconst(types::I64, 0);
        fl.builder
            .ins()
            .store(mf, unit_t, entry_ptr, REC_VAL_TAG_OFF);
        fl.builder.ins().store(mf, zero, entry_ptr, REC_VAL_PAY_OFF);
        fl.builder
            .ins()
            .jump(merge_blk, &[BlockArg::Value(vt), BlockArg::Value(vp)]);
    } else {
        emit_tuple_elem_inc_rc(fl, mf, vt, vp, merge_blk);
    }

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (st, sp) = emit_record_get_slow_ump(fl, c0, (rt, rp), field_id, dismantle_take, false);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(st), BlockArg::Value(sp)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let (mt, mp) = {
        let ps = fl.builder.block_params(merge_blk);
        (ps[0], ps[1])
    };
    unbox_owned_word(fl, out_repr, mt, mp)
}
/// Inline Perceus `rc == 1` `RecordWith` fast path with cold CoW fallback.
pub(crate) fn emit_record_with_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    field_id: u32,
    out_repr: ValRepr,
) -> SsaVal {
    let base_val = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let new_val = inputs.get(1).map_or(SsaVal::Unit, |&v| fl.val(v));
    let (bt, bp) = box_to_word(&mut fl.builder, base_val);
    let (vt, vp) = box_to_word(&mut fl.builder, new_val);
    if !in_hot_loop_or_small_module(fl)
        || inputs
            .first()
            .is_some_and(|&v| fl.mctx.ct_rc_scopes.is_ct(fl.mctx.zir, v))
    {
        let (st, sp) = emit_record_with_slow(fl, bt, bp, field_id, vt, vp);
        return unbox_owned_word(fl, out_repr, st, sp);
    }
    let (slow_blk, merge_blk) = create_slow_merge(fl, ValRepr::BoxedWord);
    let c0 = inputs.first().copied();
    let len = guard_heap_tag_nonempty(fl, c0, (bt, bp), ObjTag::Record, (true, false), slow_blk);
    let entry_ptr = emit_record_bsearch(fl, bp, len, field_id, slow_blk);
    let mf = MachMemFlags::trusted();
    let old_tag = fl
        .builder
        .ins()
        .load(types::I64, mf, entry_ptr, REC_VAL_TAG_OFF);
    let old_non_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::NotEqual, old_tag, tag::HEAP_PTR as i64);
    guard_step(&mut fl.builder, old_non_heap, slow_blk);
    fl.builder.ins().store(mf, vt, entry_ptr, REC_VAL_TAG_OFF);
    fl.builder.ins().store(mf, vp, entry_ptr, REC_VAL_PAY_OFF);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(bt), BlockArg::Value(bp)]);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (st, sp) = emit_record_with_slow(fl, bt, bp, field_id, vt, vp);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(st), BlockArg::Value(sp)]);
    finish_word_merge(fl, merge_blk, out_repr)
}

/// Precomputed `O(1)` constant-time RC and switch-scope index built once per module.
#[derive(Default)]
pub(crate) struct CtRcScopeIndex {
    all_ct: bool,
    switch_ct_regions: FastHashSet<RegionId>,
    range_ct_regions: FastHashSet<RegionId>,
}

impl CtRcScopeIndex {
    pub(crate) fn build(zir: &ZirModule) -> Self {
        let (all_ct, switch_ct_regions) = collect_cryptosafe_switch_regions(zir);
        if all_ct {
            return Self {
                all_ct: true,
                switch_ct_regions,
                range_ct_regions: FastHashSet::default(),
            };
        }
        let mut range_ct_regions = FastHashSet::default();
        for (rid, reg) in zir.regions.iter_enumerated() {
            if switch_ct_regions.contains(&rid) {
                continue;
            }
            let has_ct_range = reg.nodes.iter().any(|&nid| {
                matches!(
                    zir.nodes.get(nid).map(|n| n.kind),
                    Some(NodeKind::Prim(PrimOp::RangeContains))
                ) && zir
                    .node_inputs(nid)
                    .and_then(|ins| ins.first().copied())
                    .is_some_and(|sv| {
                        zed_zir::decode_test_interval_set_value(zir, sv).map_or_else(
                            || zed_zir::type_test_spec_bytes(zir, sv).is_none(),
                            |spec| spec.constant_time,
                        )
                    })
            });
            if has_ct_range {
                range_ct_regions.insert(rid);
            }
        }
        Self {
            all_ct: false,
            switch_ct_regions,
            range_ct_regions,
        }
    }

    #[inline]
    pub(crate) fn is_cryptosafe_switch(&self, rid: RegionId) -> bool {
        self.all_ct || self.switch_ct_regions.contains(&rid)
    }

    #[inline]
    pub(crate) fn is_ct(&self, zir: &ZirModule, vid: ValueId) -> bool {
        if self.all_ct {
            return true;
        }
        if self.switch_ct_regions.is_empty() && self.range_ct_regions.is_empty() {
            return false;
        }
        zir.values.get(vid).is_some_and(|v| {
            self.switch_ct_regions.contains(&v.region) || self.range_ct_regions.contains(&v.region)
        })
    }
}

/// Inline `SmallString`/`RopeLeaf` (`StrByteLen`) and `SmallBytes`/`BytesBuf`
/// (`BytesLen`) byte-length fast path with cold C-ABI fallback.
fn emit_inline_rc_step<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, vid: ValueId, is_inc: bool) {
    let sym = if is_inc {
        fl.mctx.share.rc_inc_sym(fl.mctx.zir, &fl.mctx.rt, vid)
    } else {
        fl.mctx.share.rc_dec_sym(fl.mctx.zir, &fl.mctx.rt, vid)
    };
    if fl.mctx.ct_rc_scopes.is_ct(fl.mctx.zir, vid) {
        let val = fl.val(vid);
        let (wt, wp) = box_to_word(&mut fl.builder, val);
        let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
        fl.builder.ins().call(callee, &[fl.ctx_val, wt, wp]);
        return;
    }
    if fl.mctx.share.is_atomic(fl.mctx.zir, vid) {
        let val = fl.val(vid);
        let (wt, wp) = box_to_word(&mut fl.builder, val);
        emit_heap_guarded_rc_call(fl, sym, wt, wp);
        return;
    }
    let SsaVal::Word(wt, wp) = fl.val(vid) else {
        return;
    };
    if !in_direct_loop_or_small_module(fl) {
        emit_heap_guarded_rc_call(fl, sym, wt, wp);
        return;
    }
    let done_blk = fl.builder.create_block();
    let check_blk = fl.builder.create_block();
    let fast_blk = fl.builder.create_block();
    let slow_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);

    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, wt, tag::HEAP_PTR as i64);
    let non_null = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, wp, 0);
    let live_ptr = fl.builder.ins().band(is_heap, non_null);
    fl.builder
        .ins()
        .brif(live_ptr, check_blk, &[], done_blk, &[]);

    fl.builder.switch_to_block(check_blk);
    fl.builder.seal_block(check_blk);
    let mf = MachMemFlags::trusted();
    let rc = fl.builder.ins().load(types::I64, mf, wp, FLAT_RC_OFF);
    let min_bias = if is_inc { -1 } else { -2 };
    let shifted = fl.builder.ins().iadd_imm_s(rc, min_bias);
    let is_fast =
        fl.builder
            .ins()
            .icmp_imm_u(IntCC::UnsignedLessThan, shifted, NON_ATOMIC_RC_LIMIT);
    fl.builder.ins().brif(is_fast, fast_blk, &[], slow_blk, &[]);

    fl.builder.switch_to_block(fast_blk);
    fl.builder.seal_block(fast_blk);
    let delta = if is_inc { 1 } else { -1 };
    let next_rc = fl.builder.ins().iadd_imm_s(rc, delta);
    fl.builder.ins().store(mf, next_rc, wp, FLAT_RC_OFF);
    fl.builder.ins().jump(done_blk, &[]);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    fl.builder.ins().call(callee, &[fl.ctx_val, wt, wp]);
    fl.builder.ins().jump(done_blk, &[]);

    fl.builder.switch_to_block(done_blk);
    fl.builder.seal_block(done_blk);
}

/// Emits an inline non-atomic `rc += 1` fast path for `RcOp::Dup`, eliding
/// statically scalar values completely and falling back coldly for atomic/immortal objects.
pub(crate) fn emit_inline_rc_inc<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, vid: ValueId) {
    emit_inline_rc_step(fl, vid, true);
}

/// Emits an inline non-atomic `rc -= 1` fast path for `RcOp::Drop` (`rc >= 2`),
/// eliding statically scalar values completely and calling `dec_rc` coldly on `rc == 1`/atomic.
pub(crate) fn emit_inline_rc_dec<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, vid: ValueId) {
    emit_inline_rc_step(fl, vid, false);
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_span::Span;
    use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, plan_module_rc};

    use crate::leaf_inline::{has_eligible_leaf_calls, inline_small_leaf_calls};
    use crate::{AtomTable, OptLevel, dump_module_clif};

    fn build_two_fn_rec_module(extra_consts: usize) -> zed_zir::ZirModule {
        let (sp, mut it, unk) = (Span::synthetic(), Interner::new(), EdgeFact::unknown());
        let (leaf, main, field) = (it.intern("leaf_inc"), it.intern("main"), it.intern("x"));
        let p_any = [ParamSpec {
            name: None,
            fact: EdgeFact::unknown(),
        }];
        let mut mb = ModuleBuilder::new();
        let (lf, lr, lps) = mb.begin_function(leaf, &p_any, true, sp).unwrap();
        let (_, one) = mb
            .emit_const(lr, ConstVal::Int(1.into()), unk.clone(), sp)
            .unwrap();
        let (_, sum) = mb
            .emit_prim(lr, PrimOp::Add, &[lps[0], one], unk.clone(), sp)
            .unwrap();
        mb.set_region_results(lr, &[sum]).unwrap();
        let (mf, mr, mps) = mb.begin_function(main, &p_any, true, sp).unwrap();
        mb.set_entry(mf);
        let (_, got) = mb
            .emit_prim(mr, PrimOp::RecordGet(field), &[mps[0]], unk.clone(), sp)
            .unwrap();
        let (_, res) = mb
            .emit_apply(
                mr,
                zed_zir::ApplyTarget::Direct(lf),
                &[got],
                std::slice::from_ref(&unk),
                sp,
            )
            .unwrap();
        for i in 0..extra_consts {
            let _ = mb.emit_const(mr, ConstVal::Int((i as i64).into()), unk.clone(), sp);
        }
        mb.set_region_results(mr, &[res[0]]).unwrap();
        mb.finish()
    }

    #[test]
    fn large_node_cap_gates_leaf_inline_and_inline_record_fast_path() {
        let mut small = build_two_fn_rec_module(0);
        assert!(has_eligible_leaf_calls(&small));
        assert_eq!(inline_small_leaf_calls(&mut small), 1);

        let mut large = build_two_fn_rec_module(super::LARGE_MODULE_NODE_CAP + 4);
        assert!(large.funcs.len() <= super::LARGE_MODULE_INLINE_CAP);
        assert!(large.nodes.len() > super::LARGE_MODULE_NODE_CAP);
        assert!(has_eligible_leaf_calls(&large));
        assert_eq!(inline_small_leaf_calls(&mut large), 1);

        let dump = |m: &zed_zir::ZirModule| {
            let rc = plan_module_rc(m).unwrap();
            dump_module_clif(m, &rc, AtomTable::default(), OptLevel::Speed, true).unwrap()
        };
        assert!(dump(&small).contains("ushr"));
        assert!(!dump(&large).contains("ushr"));
    }
}
