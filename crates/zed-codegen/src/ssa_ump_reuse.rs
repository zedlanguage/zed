//! Unified Memory Plan (`UMP-1B-WIRE2`) lowering helpers for the 6 unconditional
//! `rc == 1` Perceus C-ABI shims (`TryReuse`, `DismantleTake`, and `DropResidual`).
//!
//! Strictly fail-closed under `@cryptosafe`, atomic `SharePlan`, restitution guards,
//! and stack-excluded values; emits `zed_rt_assert_unique` when `ZED_RT_ASSERT_UNIQUE=1`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_hash::FastHashSet;
use zed_rt::tag;
use zed_zir::{ModuleRcPlan, RcOp, RegionId, StaticCard, StaticMemoryPlan, ValueId, ZirModule};

use crate::abi_map::SsaVal;
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_lower_ext::ssa_ump_elide::emit_ump_assert_unique_if_poison;

/// Precomputes dismantled aggregates provably unique (`rc == 1`, zero `Dup`) for `DropResidual`.
pub(crate) fn collect_unique_dismantled_aggs(
    _zir: &ZirModule,
    rc: &ModuleRcPlan,
    plan: &StaticMemoryPlan,
) -> FastHashSet<ValueId> {
    let mut dupped = FastHashSet::default();
    for (_, nops) in rc.node_ops.iter() {
        for &op in nops.pre.iter().chain(nops.post.iter()) {
            if let RcOp::Dup(v) = op {
                dupped.insert(v);
            }
        }
    }
    for (_, rops) in rc.regions.iter() {
        for &op in rops.entry_ops.iter().chain(rops.exit_ops.iter()) {
            if let RcOp::Dup(v) = op {
                dupped.insert(v);
            }
        }
    }
    let mut unique_aggs = FastHashSet::default();
    for (nid, nops) in rc.node_ops.iter() {
        if !plan.node_elision(nid).unconditional_dismantle {
            continue;
        }
        for &op in &nops.pre {
            if let RcOp::DismantleTake { agg, .. } = op
                && plan.card(agg) == StaticCard::Unique
                && !dupped.contains(&agg)
            {
                unique_aggs.insert(agg);
            }
        }
    }
    unique_aggs
}

fn is_ump_value_safe<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    rid: Option<RegionId>,
    vid: ValueId,
) -> bool {
    !fl.mctx
        .ext
        .ump
        .is_stack_excluded(fl.mctx.zir, &fl.mctx.ext.o15b.stack_uniq_vids, vid)
        && !fl.mctx.ct_rc_scopes.is_ct(fl.mctx.zir, vid)
        && !fl.mctx.share.is_atomic(fl.mctx.zir, vid)
        && !fl.mctx.ext.ump.arena.is_arena_elided(vid)
        && !rid.is_some_and(|r| {
            fl.restitute_mask.is_some()
                && fl
                    .mctx
                    .rc
                    .callee_restitute()
                    .guarded_drops
                    .contains_key(&(r, vid))
        })
}

/// Returns `true` iff the active node is certified for unconditional `rc == 1` `TryReuse`.
#[must_use]
pub(crate) fn can_elide_reuse<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, old_vid: ValueId) -> bool {
    let Some(nid) = fl.mctx.ext.ump.active_node else {
        return false;
    };
    let Some(plan) = fl.mctx.ext.ump.plan.as_ref() else {
        return false;
    };
    let rid = fl.mctx.zir.nodes.get(nid).map(|n| n.region);
    plan.node_elision(nid).unconditional_reuse && is_ump_value_safe(fl, rid, old_vid)
}

/// Returns `true` iff the active node is certified for unconditional `rc == 1` `DismantleTake`.
#[must_use]
pub(crate) fn can_elide_dismantle_take<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    agg_vid: Option<ValueId>,
) -> bool {
    let (Some(nid), Some(vid)) = (fl.mctx.ext.ump.active_node, agg_vid) else {
        return false;
    };
    let Some(plan) = fl.mctx.ext.ump.plan.as_ref() else {
        return false;
    };
    let rid = fl.mctx.zir.nodes.get(nid).map(|n| n.region);
    plan.node_elision(nid).unconditional_dismantle && is_ump_value_safe(fl, rid, vid)
}

/// Returns `true` iff `agg` is certified unique for unconditional `RcOp::DropResidual`.
#[must_use]
pub(crate) fn can_elide_drop_residual<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    agg_vid: ValueId,
) -> bool {
    fl.mctx.ext.ump.unique_dismantled_aggs.contains(&agg_vid)
        && is_ump_value_safe(fl, Some(rid), agg_vid)
}

fn select_reuse_sym<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    old_vid: ValueId,
    ot: Value,
    op: Value,
    unique_sym: ClifFuncId,
    dynamic_sym: ClifFuncId,
) -> ClifFuncId {
    if can_elide_reuse(fl, old_vid) {
        fl.mctx.ext.ump.stats.reuse_checks_elided += 1;
        emit_ump_assert_unique_if_poison(fl, ot, op);
        unique_sym
    } else {
        dynamic_sym
    }
}

/// Selects `tuple_reuse_unique` when certified unique, else dynamic `tuple_reuse`.
pub(crate) fn select_tuple_reuse_sym<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    old_vid: ValueId,
    ot: Value,
    op: Value,
) -> ClifFuncId {
    select_reuse_sym(
        fl,
        old_vid,
        ot,
        op,
        fl.mctx.rt.ump.tuple_reuse_unique,
        fl.mctx.rt.tuple_reuse,
    )
}

/// Selects `record_make_reuse_unique` when certified unique, else dynamic `record_make_reuse`.
pub(crate) fn select_record_make_reuse_sym<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    old_vid: ValueId,
    ot: Value,
    op: Value,
) -> ClifFuncId {
    select_reuse_sym(
        fl,
        old_vid,
        ot,
        op,
        fl.mctx.rt.ump.record_make_reuse_unique,
        fl.mctx.rt.record_make_reuse,
    )
}

/// Selects `atom_wrap_reuse_unique` when certified unique, else dynamic `atom_wrap_reuse`.
pub(crate) fn select_atom_wrap_reuse_sym<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    old_vid: ValueId,
    ot: Value,
    op: Value,
) -> ClifFuncId {
    select_reuse_sym(
        fl,
        old_vid,
        ot,
        op,
        fl.mctx.rt.ump.atom_wrap_reuse_unique,
        fl.mctx.rt.atom_wrap_reuse,
    )
}

/// Selects `tuple_take_unique` when certified unique, else dynamic `tuple_take`.
pub(crate) fn select_tuple_take_sym<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    tup_vid: Option<ValueId>,
    tt: Value,
    tp: Value,
) -> ClifFuncId {
    if can_elide_dismantle_take(fl, tup_vid) {
        fl.mctx.ext.ump.stats.dismantle_checks_elided += 1;
        emit_ump_assert_unique_if_poison(fl, tt, tp);
        fl.mctx.rt.ump.tuple_take_unique
    } else {
        fl.mctx.rt.tuple_take
    }
}

/// Emits slow-path `RecordGet` / `DismantleTake`, dispatching to `record_take_unique`
/// when `dismantle_take` and certified unique.
pub(crate) fn emit_record_get_slow_ump<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rec_vid: Option<ValueId>,
    (rt, rp): (Value, Value),
    field_id: u32,
    dismantle_take: bool,
    count_ump: bool,
) -> (Value, Value) {
    if dismantle_take && can_elide_dismantle_take(fl, rec_vid) {
        if count_ump {
            fl.mctx.ext.ump.stats.dismantle_checks_elided += 1;
            emit_ump_assert_unique_if_poison(fl, rt, rp);
        }
        let fid = fl.builder.ins().iconst(types::I32, i64::from(field_id));
        let atoms_ptr = fl.atoms_ptr_val();
        let callee = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.ump.record_take_unique, fl.builder.func);
        let call = fl
            .builder
            .ins()
            .call(callee, &[fl.ctx_val, atoms_ptr, rt, rp, fid]);
        let r = fl.builder.inst_results(call);
        return (r[0], r[1]);
    }
    crate::ssa_coll::emit_record_get_slow(fl, rt, rp, field_id, dismantle_take)
}

/// Translates `RcOp::DropResidual::remaining_mask` (flattened ownership-slot bitspace)
/// into the direct field-index bitmask expected by `zed_jit_drop_residual_unique_owned`.
fn direct_field_drop_mask(zir: &ZirModule, agg: ValueId, remaining_mask: u64) -> u64 {
    if remaining_mask == 0 {
        return 0;
    }
    let Some(layout) = zir
        .edge_fact(agg)
        .and_then(|fact| zed_zir::compute_ownership_layout(&fact.ty))
    else {
        return u64::MAX;
    };
    if layout.is_record || layout.fields.len() > 64 {
        return u64::MAX;
    }
    let mut direct = 0u64;
    for f in &layout.fields {
        if f.field_index < 64 && (remaining_mask & f.mask) != 0 {
            direct |= 1u64 << f.field_index;
        }
    }
    direct
}

/// Lowers `RcOp::DropResidual { agg, remaining_mask }` via `drop_residual_unique`
/// when `agg` is certified unique, else falls back to dynamic `emit_unconditional_dec_rc`.
pub(crate) fn emit_drop_residual_ump<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    agg: ValueId,
    remaining_mask: u64,
) {
    if can_elide_drop_residual(fl, rid, agg)
        && let SsaVal::Word(wt, wp) = fl.val(agg)
    {
        fl.mctx.ext.ump.stats.drop_residual_elided += 1;
        let body_blk = fl.builder.create_block();
        let done_blk = fl.builder.create_block();
        let is_heap = fl
            .builder
            .ins()
            .icmp_imm_s(IntCC::Equal, wt, tag::HEAP_PTR as i64);
        let non_null = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, wp, 0);
        let live = fl.builder.ins().band(is_heap, non_null);
        fl.builder.ins().brif(live, body_blk, &[], done_blk, &[]);
        fl.builder.switch_to_block(body_blk);
        fl.builder.seal_block(body_blk);
        emit_ump_assert_unique_if_poison(fl, wt, wp);
        let field_mask = direct_field_drop_mask(fl.mctx.zir, agg, remaining_mask);
        let mask_v = fl.builder.ins().iconst(types::I64, field_mask as i64);
        let callee = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.ump.drop_residual_unique, fl.builder.func);
        fl.builder.ins().call(callee, &[fl.ctx_val, wt, wp, mask_v]);
        fl.builder.ins().jump(done_blk, &[]);
        fl.builder.switch_to_block(done_blk);
        fl.builder.seal_block(done_blk);
        return;
    }
    crate::ssa_restitute::emit_unconditional_dec_rc(fl, agg);
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{
        ConstVal, EdgeFact, ModuleBuilder, PrimOp, ZirType, plan_module_rc, plan_static_memory,
    };

    #[test]
    fn collect_unique_dismantled_aggs_excludes_dupped_in_node_and_region() {
        let sp = Span::synthetic();
        let mut it = Interner::new();
        let mut mb = ModuleBuilder::new();
        let (mf, mr, _) = mb
            .begin_function(it.intern("f"), &[], true, sp)
            .expect("fn");
        mb.set_entry(mf);
        let af = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
        let tf = EdgeFact::typed(ZirType::Tuple(vec![
            ZirType::Array(Box::new(ZirType::Int)),
            ZirType::Array(Box::new(ZirType::Int)),
        ]));
        let (_, k1) = mb
            .emit_const(
                mr,
                ConstVal::Int(Int::from(1)),
                EdgeFact::typed(ZirType::Int),
                sp,
            )
            .expect("k");
        let (_, a1) = mb
            .emit_prim(mr, PrimOp::ArrayMake, &[k1], af.clone(), sp)
            .expect("a1");
        let (_, a2) = mb
            .emit_prim(mr, PrimOp::ArrayMake, &[k1], af.clone(), sp)
            .expect("a2");
        let (nt, t) = mb
            .emit_prim(mr, PrimOp::TupleMake, &[a1, a2], tf, sp)
            .expect("t");
        let (_, g) = mb
            .emit_prim(mr, PrimOp::TupleGet(0), &[t], af, sp)
            .expect("g");
        mb.set_region_results(mr, &[g]).expect("res");
        let m = mb.finish();
        let rc = plan_module_rc(&m).expect("rc");
        let plan = plan_static_memory(&m, &rc).expect("plan");
        assert!(collect_unique_dismantled_aggs(&m, &rc, &plan).contains(&t));

        let mut rc_nd = rc.clone();
        rc_nd
            .node_ops
            .get_mut(nt)
            .expect("nt")
            .post
            .push(RcOp::Dup(t));
        assert!(!collect_unique_dismantled_aggs(&m, &rc_nd, &plan).contains(&t));

        let mut rc_rg = rc;
        rc_rg
            .regions
            .get_mut(mr)
            .expect("mr")
            .exit_ops
            .push(RcOp::Dup(t));
        assert!(!collect_unique_dismantled_aggs(&m, &rc_rg, &plan).contains(&t));
    }

    #[test]
    fn direct_field_drop_mask_maps_flattened_slots_to_direct_field_indices() {
        let sp = Span::synthetic();
        let mut it = Interner::new();
        let (fa, fb) = (it.intern("a"), it.intern("b"));
        let mut mb = ModuleBuilder::new();
        let (mf, mr, _) = mb
            .begin_function(it.intern("f"), &[], true, sp)
            .expect("fn");
        mb.set_entry(mf);
        let arr_ty = ZirType::Array(Box::new(ZirType::Int));
        let nested_rec = ZirType::Record(vec![(fa, arr_ty.clone()), (fb, arr_ty.clone())]);
        let nested_tup = ZirType::Tuple(vec![nested_rec.clone(), arr_ty.clone()]);
        let lead_scalar_tup = ZirType::Tuple(vec![ZirType::Bool, arr_ty.clone()]);
        let (_, k) = mb
            .emit_const(mr, ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), sp)
            .expect("k");
        let (_, v_nested) = mb
            .emit_prim(
                mr,
                PrimOp::TupleMake,
                &[k, k],
                EdgeFact::typed(nested_tup),
                sp,
            )
            .expect("vn");
        let (_, v_scalar) = mb
            .emit_prim(
                mr,
                PrimOp::TupleMake,
                &[k, k],
                EdgeFact::typed(lead_scalar_tup),
                sp,
            )
            .expect("vs");
        let (_, v_rec) = mb
            .emit_prim(
                mr,
                PrimOp::RecordMake,
                &[k],
                EdgeFact::typed(nested_rec),
                sp,
            )
            .expect("vr");
        let (_, v_unk) = mb
            .emit_prim(mr, PrimOp::TupleMake, &[k], EdgeFact::unknown(), sp)
            .expect("vu");
        mb.set_region_results(mr, &[k]).expect("res");
        let m = mb.finish();

        // Zero flattened mask always maps to 0.
        assert_eq!(direct_field_drop_mask(&m, v_nested, 0), 0);
        // Nested record field 0 spans flattened bits 0..2; field 1 is flattened bit 2 (0b100 -> direct bit 1 = 0b10).
        assert_eq!(direct_field_drop_mask(&m, v_nested, 0b100), 0b10);
        assert_eq!(direct_field_drop_mask(&m, v_nested, 0b011), 0b01);
        // Leading scalar field 0 has 0 flattened bits; field 1 is flattened bit 0 (0b1 -> direct bit 1 = 0b10).
        assert_eq!(direct_field_drop_mask(&m, v_scalar, 0b1), 0b10);
        // Record & erased/unknown layouts fail closed to u64::MAX (all direct fields checked).
        assert_eq!(direct_field_drop_mask(&m, v_rec, 0b10), u64::MAX);
        assert_eq!(direct_field_drop_mask(&m, v_unk, 0b1), u64::MAX);
    }
}
