//! Read scanning and inner-loop lowering for 2D row-swapping `Theta` versioning
//! (`ssa_fast_loop_2d` inner-loop submodule).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{Block, InstBuilder, Value, types};
use cranelift_module::Module;
use zed_hash::{FastHashMap, FastHashSet};
use zed_rt::ObjTag;
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use super::MAX_2D_INNER_NODES;
use super::plan::{Fast2dPlan, OuterArrayRead};
use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_ctrl::ssa_theta_fast_loop::ssa_fast_loop_opt::{
    FastLoopOptPlan, append_fast_header_opt_params, emit_fast_entry_opt_args,
    enter_fast_header_opt, pack_ssa_block_args, plan_fast_loop_opt,
};
use crate::ssa_ctrl::ssa_theta_fast_loop::{match_iv_plus_const, record_param_aliases};
use crate::ssa_flat_licm::{FlatLicmCache, HoistedFlatArray};
use crate::ssa_lower::{FuncLowerCtx, lower_region};
use crate::ssa_lower_frame::push_child_regions;
use crate::ssa_o15b_push::FastPushGuard;
use crate::tail_lower::{append_merge_params, unpack_block_results};

#[derive(Clone, Copy)]
pub(super) struct ScanCtx<'a> {
    pub(super) zir: &'a ZirModule,
    pub(super) opt: &'a ModuleOptPlan,
    pub(super) licm: &'a FlatLicmCache,
}

impl<'a> ScanCtx<'a> {
    pub(super) fn from_fl<M: Module>(fl: &'a FuncLowerCtx<'_, '_, M>) -> Self {
        Self {
            zir: fl.mctx.zir,
            opt: fl.mctx.opt,
            licm: &fl.mctx.ext.active_frame_slots.flat_licm,
        }
    }
}

fn collect_outer_reads(m: FastHashMap<Value, (Value, i64)>) -> Vec<OuterArrayRead> {
    m.into_iter()
        .map(|(ptr, (eff_len, max_off))| OuterArrayRead {
            ptr,
            eff_len,
            max_off,
        })
        .collect()
}

pub(super) fn scan_outer_reads(
    sc: ScanCtx<'_>,
    pre_nodes: &[NodeId],
    outer_iv_pvid: ValueId,
    row_pvid: ValueId,
) -> Option<Vec<OuterArrayRead>> {
    let zir = sc.zir;
    let (mut aliases, mut by_ptr) = (FastHashMap::default(), FastHashMap::default());
    let (mut stack, mut pending) = (Vec::new(), pre_nodes.to_vec());
    loop {
        for nid in pending.drain(..) {
            match zir.nodes.get(nid).map(|n| n.kind) {
                Some(
                    NodeKind::Apply { .. } | NodeKind::PortCall { .. } | NodeKind::Theta { .. },
                ) => return None,
                Some(NodeKind::Prim(PrimOp::ArrayGet)) => {
                    record_2d_read(sc, nid, outer_iv_pvid, row_pvid, &aliases, &mut by_ptr)?;
                }
                Some(NodeKind::ElseHandle { body: eb, .. }) => {
                    let ins = zir.node_inputs(nid).unwrap_or(&[]);
                    record_param_aliases(zir, eb, ins, &mut aliases);
                    stack.push(eb);
                }
                Some(NodeKind::Gamma { branches }) => {
                    let ins = zir.node_inputs(nid).unwrap_or(&[]);
                    let fwd = ins.get(1..).unwrap_or(&[]);
                    for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                        record_param_aliases(zir, br, fwd, &mut aliases);
                        stack.push(br);
                    }
                }
                Some(kind) => push_child_regions(zir, kind, &mut stack),
                None => {}
            }
        }
        let Some(rid) = stack.pop() else {
            break;
        };
        pending.extend_from_slice(zir.regions.get(rid).map_or(&[][..], |r| &r.nodes));
    }
    Some(collect_outer_reads(by_ptr))
}

pub(crate) fn parse_array_get(
    zir: &ZirModule,
    nid: NodeId,
    iv_pvid: ValueId,
    aliases: &FastHashMap<ValueId, ValueId>,
) -> Option<(ValueId, ValueId, ValueId, i64)> {
    let (&[a, i], &[o]) = (
        zir.node_inputs(nid).unwrap_or(&[]),
        zir.node_outputs(nid).unwrap_or(&[]),
    ) else {
        return None;
    };
    Some((
        a,
        resolve_alias_2d(a, aliases),
        o,
        match_iv_plus_const(zir, i, iv_pvid, aliases)?,
    ))
}

fn record_ext_licm_read(
    sc: ScanCtx<'_>,
    arr_v: ValueId,
    root: ValueId,
    out_v: ValueId,
    off: i64,
    by_ptr: &mut FastHashMap<Value, (Value, i64)>,
) -> Option<()> {
    let out_repr = sc.opt.repr(out_v);
    let h = match sc.licm.lookup(arr_v, out_repr) {
        Some(h) => h,
        None => sc.licm.lookup(root, out_repr)?,
    };
    by_ptr
        .entry(h.ptr)
        .and_modify(|e| e.1 = e.1.max(off))
        .or_insert((h.eff_len, off));
    Some(())
}

fn record_2d_read(
    sc: ScanCtx<'_>,
    nid: NodeId,
    iv_pvid: ValueId,
    row_pvid: ValueId,
    aliases: &FastHashMap<ValueId, ValueId>,
    by_ptr: &mut FastHashMap<Value, (Value, i64)>,
) -> Option<()> {
    let (arr_v, root_arr, out_v, off) = parse_array_get(sc.zir, nid, iv_pvid, aliases)?;
    if root_arr == row_pvid {
        return None;
    }
    record_ext_licm_read(sc, arr_v, root_arr, out_v, off, by_ptr)
}

#[expect(clippy::too_many_arguments, reason = "inner node scan state")]
fn scan_inner_node(
    sc: ScanCtx<'_>,
    nid: NodeId,
    inner_iv_pvid: ValueId,
    row_pvid: ValueId,
    want_tag: ObjTag,
    aliases: &mut FastHashMap<ValueId, ValueId>,
    stack: &mut Vec<RegionId>,
    row_max_off: &mut Option<i64>,
    ext_by_ptr: &mut FastHashMap<Value, (Value, i64)>,
) -> Option<()> {
    let zir = sc.zir;
    match zir.nodes.get(nid).map(|n| n.kind) {
        Some(
            NodeKind::Theta { .. }
            | NodeKind::Apply { .. }
            | NodeKind::PortCall { .. }
            | NodeKind::ParBool { .. }
            | NodeKind::Prim(PrimOp::ArraySet),
        ) => return None,
        Some(kind @ NodeKind::Gamma { branches }) => {
            let ins = zir.node_inputs(nid).unwrap_or(&[]);
            let fwd = ins.get(1..).unwrap_or(&[]);
            for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                record_param_aliases(zir, br, fwd, aliases);
            }
            push_child_regions(zir, kind, stack);
        }
        Some(
            kind @ NodeKind::ElseHandle {
                body: eb,
                arms,
                default_arm,
            },
        ) => {
            let ins = zir.node_inputs(nid).unwrap_or(&[]);
            record_param_aliases(zir, eb, ins, aliases);
            for hr in zir
                .else_arms(arms)
                .unwrap_or(&[])
                .iter()
                .map(|a| a.handler)
                .chain(default_arm)
            {
                record_param_aliases(zir, hr, ins, aliases);
            }
            push_child_regions(zir, kind, stack);
        }
        Some(NodeKind::Prim(PrimOp::ArrayGet)) => {
            let (arr_v, root, out_v, off) = parse_array_get(zir, nid, inner_iv_pvid, aliases)?;
            if root == row_pvid {
                let out_ok = matches!(
                    (want_tag, sc.opt.repr(out_v)),
                    (ObjTag::FlatI64, ValRepr::UnboxedI64 | ValRepr::BoxedWord)
                        | (ObjTag::FlatF64, ValRepr::UnboxedF64 | ValRepr::BoxedWord)
                );
                if !out_ok {
                    return None;
                }
                *row_max_off = Some(row_max_off.map_or(off, |m| m.max(off)));
            } else {
                record_ext_licm_read(sc, arr_v, root, out_v, off, ext_by_ptr)?;
            }
        }
        _ => {}
    }
    Some(())
}

pub(super) fn scan_inner_reads(
    sc: ScanCtx<'_>,
    inner_body: RegionId,
    inner_iv_pvid: ValueId,
    row_pvid: ValueId,
    want_tag: ObjTag,
) -> Option<(i64, Vec<OuterArrayRead>)> {
    let (mut aliases, mut ext_by_ptr) = (FastHashMap::default(), FastHashMap::default());
    let (mut row_max_off, mut stack, mut count) = (None, vec![inner_body], 0usize);
    while let Some(rid) = stack.pop() {
        for &nid in sc.zir.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            count += 1;
            if count > MAX_2D_INNER_NODES {
                return None;
            }
            scan_inner_node(
                sc,
                nid,
                inner_iv_pvid,
                row_pvid,
                want_tag,
                &mut aliases,
                &mut stack,
                &mut row_max_off,
                &mut ext_by_ptr,
            )?;
        }
    }
    let rmax = row_max_off?;
    Some((rmax, collect_outer_reads(ext_by_ptr)))
}

pub(crate) fn resolve_alias_2d(mut v: ValueId, aliases: &FastHashMap<ValueId, ValueId>) -> ValueId {
    for _ in 0..8 {
        match aliases.get(&v) {
            Some(&n) if n != v => v = n,
            _ => break,
        }
    }
    v
}

fn install_inner_row_licm<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &Fast2dPlan,
    row_ptr: Value,
    need_cap: Value,
) -> Vec<(ValueId, Option<HoistedFlatArray>)> {
    let row_entry = HoistedFlatArray {
        ptr: row_ptr,
        eff_len: need_cap,
        want_tag: plan.want_tag,
    };
    collect_row_aliases(fl.mctx.zir, plan.inner_body, plan.row_pvid)
        .into_iter()
        .map(|vid| {
            (
                vid,
                fl.mctx
                    .ext
                    .active_frame_slots
                    .flat_licm
                    .insert_entry(vid, row_entry),
            )
        })
        .collect()
}

#[expect(clippy::too_many_arguments, reason = "2D inner loop body lowering")]
fn run_2d_inner_body<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &Fast2dPlan,
    (inner_hdr, inner_exit): (Block, Block),
    base_count: usize,
    opt_plan: &FastLoopOptPlan,
    (inner_params, carried_slots, carried_preprs): (&[ValueId], &[usize], &[ValRepr]),
    arrays: &[(Value, Value, i64)],
    (push_pvid, guard): (ValueId, FastPushGuard),
    licm_saved: Vec<(ValueId, Option<HoistedFlatArray>)>,
) -> Result<(), CodegenError> {
    fl.builder.switch_to_block(inner_hdr);
    let carried = unpack_block_results(&fl.builder, inner_hdr, carried_preprs)?;
    for (&slot, val) in carried_slots.iter().zip(carried) {
        fl.set_val(inner_params[slot], val);
    }
    let opt_scope = enter_fast_header_opt(fl, inner_hdr, base_count, opt_plan);
    let o15b = &mut fl.mctx.ext.o15b;
    let (prev_arrs, prev_pushes) = (
        std::mem::take(&mut o15b.fast_loop_arrs),
        std::mem::take(&mut o15b.fast_loop_pushes),
    );
    let prev_guard = o15b.fast_push_guards.insert(push_pvid, guard);
    o15b.fast_loop_arrs
        .extend(arrays.iter().map(|&(p, _, _)| p));
    o15b.fast_loop_pushes.insert(push_pvid);
    fl.mctx.ext.theta_depth += 1;
    let body_res = lower_region(fl, plan.inner_body);
    fl.mctx.ext.theta_depth -= 1;
    fl.mctx.ext.o15b.fast_loop_arrs = prev_arrs;
    fl.mctx.ext.o15b.fast_loop_pushes = prev_pushes;
    crate::ssa_ctrl::ssa_theta_fast_loop::ssa_fast_loop_stack::restore_opt_entry(
        &mut fl.mctx.ext.o15b.fast_push_guards,
        push_pvid,
        prev_guard,
    );
    let finish_res: Result<(), CodegenError> = (|| {
        let body_res = body_res?;
        let (&cond_val, next_carried) =
            crate::need(body_res.split_first(), "2d inner theta missing cond")?;
        let cond_b = crate::ssa_ctrl::ssa_theta_fast_loop::ssa_fast_loop_stack::expect_bool_cond(
            cond_val,
            "2d inner cond not bool",
        )?;
        let next_carried_sub: Vec<SsaVal> =
            carried_slots.iter().map(|&k| next_carried[k]).collect();
        let mut back_args = pack_ssa_block_args(fl, &next_carried_sub, carried_preprs);
        opt_scope.append_backedge_args(fl, &mut back_args);
        fl.builder
            .ins()
            .brif(cond_b, inner_hdr, &back_args, inner_exit, &[]);
        Ok(())
    })();
    opt_scope.restore(fl);
    let scope = crate::ssa_flat_licm::FlatLicmScope::from_saved(licm_saved);
    fl.mctx.ext.active_frame_slots.flat_licm.restore(scope);
    finish_res?;
    fl.builder.seal_block(inner_hdr);
    fl.builder.switch_to_block(inner_exit);
    fl.builder.seal_block(inner_exit);
    Ok(())
}

fn emit_2d_inner_entry<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    iv0: Value,
    opt_plan: &FastLoopOptPlan,
    (inner_params, inner_inits): (&[ValueId], &[SsaVal]),
    (carried_slots, carried_preprs, carried_inits): (&[usize], &[ValRepr], &[SsaVal]),
) -> (Block, Block, usize) {
    let (inner_hdr, inner_exit) = (fl.builder.create_block(), fl.builder.create_block());
    append_merge_params(&mut fl.builder, inner_hdr, carried_preprs);
    let base_count = fl.builder.block_params(inner_hdr).len();
    append_fast_header_opt_params(fl, inner_hdr, opt_plan);
    for (k, (&pvid, &iv)) in inner_params.iter().zip(inner_inits.iter()).enumerate() {
        if !carried_slots.contains(&k) {
            fl.set_val(pvid, iv);
        }
    }
    let mut args = pack_ssa_block_args(fl, carried_inits, carried_preprs);
    args.extend(emit_fast_entry_opt_args(fl, iv0, opt_plan));
    fl.builder.ins().jump(inner_hdr, &args);
    (inner_hdr, inner_exit, base_count)
}

pub(super) fn emit_2d_inner_fast_loop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &Fast2dPlan,
    row_ptr: Value,
    out_ptr: Value,
    heap_tag: Value,
    need_cap: Value,
) -> Result<(), CodegenError> {
    let (inner_params, inner_next_vids) = fl.mctx.zir.regions.get(plan.inner_body).map_or_else(
        || (Vec::new(), Vec::new()),
        |r| (r.params.clone(), r.results.get(1..).unwrap_or(&[]).to_vec()),
    );
    let inner_preprs: Vec<ValRepr> = inner_params.iter().map(|&p| fl.mctx.opt.repr(p)).collect();
    let mut inner_inits = fl.vals(&plan.inner_inputs);
    let iv0 = fl.builder.ins().iconst(types::I64, 0);
    inner_inits[plan.inner_push_slot] = SsaVal::Word(heap_tag, out_ptr);
    inner_inits[plan.inner_iv_idx] = SsaVal::I64(iv0);
    let (inner_iv_pvid, push_pvid) = (
        inner_params[plan.inner_iv_idx],
        inner_params[plan.inner_push_slot],
    );
    let licm_saved = install_inner_row_licm(fl, plan, row_ptr, need_cap);
    let fast_ok = fl.builder.ins().iconst(types::I8, 1);
    let base_off = fl
        .builder
        .ins()
        .iconst(types::I64, plan.seed_elems.len() as i64);
    let guard = FastPushGuard {
        fast_ok,
        base_off,
        iv_pvid: inner_iv_pvid,
        want_tag: plan.want_tag,
    };
    let pushes = vec![(plan.inner_push_slot, push_pvid, guard)];
    let mut arrays: Vec<_> = plan
        .inner_ext_reads
        .iter()
        .map(|r| (r.ptr, r.eff_len, r.max_off))
        .collect();
    arrays.push((row_ptr, need_cap, plan.inner_row_max_off));
    let mut opt_plan = plan_fast_loop_opt(
        fl,
        plan.inner_body,
        &inner_params,
        &inner_inits,
        inner_iv_pvid,
        &pushes,
        &arrays,
    );
    opt_plan.pinned_arr_ptrs.retain(|&p| p != row_ptr);
    opt_plan.pinned_pushes.retain(|&(pv, _, _)| pv != push_pvid);
    let carried_slots: Vec<usize> = (0..inner_params.len())
        .filter(|&k| {
            k != plan.inner_push_slot
                && !matches!(inner_inits[k], SsaVal::Unit)
                && inner_next_vids.get(k).copied() != Some(inner_params[k])
        })
        .collect();
    let (carried_preprs, carried_inits): (Vec<_>, Vec<_>) = carried_slots
        .iter()
        .map(|&k| (inner_preprs[k], inner_inits[k]))
        .unzip();
    let (inner_hdr, inner_exit, base_count) = emit_2d_inner_entry(
        fl,
        iv0,
        &opt_plan,
        (&inner_params, &inner_inits),
        (&carried_slots, &carried_preprs, &carried_inits),
    );
    let _ = (plan.inner_nid, &plan.inner_outputs);
    let slices = (&inner_params[..], &carried_slots[..], &carried_preprs[..]);
    run_2d_inner_body(
        fl,
        plan,
        (inner_hdr, inner_exit),
        base_count,
        &opt_plan,
        slices,
        &arrays,
        (push_pvid, guard),
        licm_saved,
    )
}

pub(crate) fn collect_row_aliases(
    zir: &ZirModule,
    inner_body: RegionId,
    row_pvid: ValueId,
) -> Vec<ValueId> {
    let (mut aliases, mut seen) = (FastHashMap::default(), FastHashSet::default());
    seen.insert(row_pvid);
    let (mut out, mut stack) = (vec![row_pvid], vec![inner_body]);
    while let Some(rid) = stack.pop() {
        for &nid in zir.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            match zir.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::ElseHandle { body: eb, .. }) => {
                    let ins = zir.node_inputs(nid).unwrap_or(&[]);
                    record_param_aliases(zir, eb, ins, &mut aliases);
                    stack.push(eb);
                }
                Some(NodeKind::Gamma { branches }) => {
                    let ins = zir.node_inputs(nid).unwrap_or(&[]);
                    let fwd = ins.get(1..).unwrap_or(&[]);
                    for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                        record_param_aliases(zir, br, fwd, &mut aliases);
                        stack.push(br);
                    }
                }
                _ => {}
            }
        }
    }
    out.extend(aliases.iter().filter_map(|(&k, &v)| {
        (resolve_alias_2d(v, &aliases) == row_pvid && seen.insert(k)).then_some(k)
    }));
    out
}

#[cfg(test)]
#[path = "ssa_fast_loop_2d_inner_tests.rs"]
mod tests;
