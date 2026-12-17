//! Wave O15-B general codegen optimizations (`0` `unsafe`):
//! 1. Self-tail-call loop-invariant `FlatVec` LICM (`hoist_self_tail_flat_headers`).
//! 2. Borrowed `TupleGet` RC elision for same-region read-only pattern inspection
//!    (`collect_borrowed_tuple_gets`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_frontend::FunctionBuilder;
use zed_hash::{FastHashMap, FastHashSet};
use zed_rt::{ObjTag, tag};
use zed_zir::{ModuleRcPlan, NodeKind, PrimOp, RcOp, RegionId, ValueId, ZirModule};

use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_flat_licm::{FlatLicmCache, FlatLicmScope, HoistedFlatArray};
use crate::ssa_flat_vec::{FLAT_LEN_OFF, FLAT_TAG_OFF};
use crate::ssa_lower::FuncValMap;

/// Per-function Wave O15-B lowering state (borrowed tuple-gets and fast-push guards).
#[derive(Default)]
pub(crate) struct O15bLowerState {
    pub(crate) borrowed_tuple_gets: FastHashSet<ValueId>,
    pub(crate) active_borrowed_tuple_get: bool,
    pub(crate) fast_push_guards: FastHashMap<ValueId, crate::ssa_o15b_push::FastPushGuard>,
    pub(crate) fast_loop_arrs: FastHashSet<Value>,
    pub(crate) fast_loop_pushes: FastHashSet<ValueId>,
    pub(crate) fast_loop_opt:
        crate::ssa_ctrl::ssa_theta_fast_loop::ssa_fast_loop_opt::FastLoopOptState,
    pub(crate) stack_uniq_vids: FastHashSet<ValueId>,
}

impl O15bLowerState {
    pub(crate) fn init_borrowed(&mut self, zir: &ZirModule, body: RegionId, rc: &ModuleRcPlan) {
        self.borrowed_tuple_gets = collect_borrowed_tuple_gets(zir, body, rc);
    }

    pub(crate) fn clear(&mut self) {
        self.borrowed_tuple_gets.clear();
        self.active_borrowed_tuple_get = false;
        self.fast_push_guards.clear();
        self.fast_loop_arrs.clear();
        self.fast_loop_pushes.clear();
        self.fast_loop_opt.clear();
        self.stack_uniq_vids.clear();
    }
}

/// Lowers `PrimOp::TupleGet(idx)` while setting `active_borrowed_tuple_get` when
/// Perceus proves the extracted child is read-only and never retained.
pub(crate) fn emit_tuple_get_borrowed<M: cranelift_module::Module>(
    fl: &mut crate::ssa_lower::FuncLowerCtx<'_, '_, M>,
    nid: zed_zir::NodeId,
    inputs: &[ValueId],
    idx: u32,
    out_repr: ValRepr,
    dismantle: bool,
) -> SsaVal {
    fl.mctx.ext.o15b.active_borrowed_tuple_get = fl
        .mctx
        .zir
        .node_outputs(nid)
        .and_then(|o| o.first())
        .is_some_and(|v| fl.mctx.ext.o15b.borrowed_tuple_gets.contains(v));
    let res = crate::ssa_niche_pair::emit_tuple_get_or_niched(fl, inputs, idx, out_repr, dismantle);
    fl.mctx.ext.o15b.active_borrowed_tuple_get = false;
    res
}

/// Hoists `is_heap && obj_tag == want_tag` + `eff_len` guards for loop-invariant
/// formal parameters of a self-tail-call loop before entering `header_blk`.
pub(crate) fn hoist_self_tail_flat_headers(
    builder: &mut FunctionBuilder<'_>,
    (zir, opt, body): (&ZirModule, &ModuleOptPlan, RegionId),
    (formal_params, carried_indices): (&[ValueId], &[usize]),
    val_map: &FuncValMap,
    flat_licm: &mut FlatLicmCache,
) -> FlatLicmScope {
    if !opt.enabled {
        return FlatLicmScope::empty();
    }
    let mut invariant: FastHashSet<ValueId> = FastHashSet::default();
    for (idx, &pvid) in formal_params.iter().enumerate() {
        if !carried_indices.contains(&idx) {
            invariant.insert(pvid);
        }
    }
    if invariant.is_empty() {
        return FlatLicmScope::empty();
    }
    let (wants, aliases) = collect_invariant_array_gets(zir, opt, body, &invariant);
    let mut saved = Vec::new();
    for (arr_vid, want_tag) in wants {
        let val = val_map.get(arr_vid).copied().unwrap_or(SsaVal::Unit);
        let (ct, cp) = box_to_word(builder, val);
        let eff_len = emit_preheader_eff_len(builder, ct, cp, want_tag);
        let entry = HoistedFlatArray {
            ptr: cp,
            eff_len,
            want_tag,
        };
        saved.push((arr_vid, flat_licm.insert_entry(arr_vid, entry)));
        for (&inner, &root) in &aliases {
            if root == arr_vid {
                saved.push((inner, flat_licm.insert_entry(inner, entry)));
            }
        }
    }
    FlatLicmScope::from_saved(saved)
}

fn collect_invariant_array_gets(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    body: RegionId,
    invariant: &FastHashSet<ValueId>,
) -> (FastHashMap<ValueId, ObjTag>, FastHashMap<ValueId, ValueId>) {
    let mut wants: FastHashMap<ValueId, ObjTag> = FastHashMap::default();
    let mut aliases: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    let mut stack = vec![body];
    while let Some(rid) = stack.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = zir.nodes.get(nid) else {
                continue;
            };
            let nins = zir.node_inputs(nid).unwrap_or(&[]);
            match node.kind {
                NodeKind::Prim(PrimOp::ArrayGet) => {
                    if let Some(&arr) = nins.first()
                        && let Some(&out) = zir.node_outputs(nid).and_then(|s| s.first())
                    {
                        let root = aliases.get(&arr).copied().unwrap_or(arr);
                        if invariant.contains(&root) {
                            let want = crate::ssa_flat_licm::expected_flat_tag(zir, opt, out, root);
                            if let Some(wt) = want {
                                wants.entry(root).or_insert(wt);
                            }
                        }
                    }
                }
                NodeKind::Gamma { branches } => {
                    let fwd = nins.get(1..).unwrap_or(&[]);
                    for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                        bind_inv_aliases(zir, br, fwd, invariant, &mut aliases);
                        stack.push(br);
                    }
                }
                NodeKind::ElseHandle {
                    body: eb,
                    arms,
                    default_arm,
                } => {
                    bind_inv_aliases(zir, eb, nins, invariant, &mut aliases);
                    stack.push(eb);
                    for arm in zir.else_arms(arms).unwrap_or(&[]) {
                        stack.push(arm.handler);
                    }
                    if let Some(dr) = default_arm {
                        stack.push(dr);
                    }
                }
                _ => crate::ssa_lower_frame::push_child_regions(zir, node.kind, &mut stack),
            }
        }
    }
    (wants, aliases)
}

fn bind_inv_aliases(
    zir: &ZirModule,
    rid: RegionId,
    fwd: &[ValueId],
    invariant: &FastHashSet<ValueId>,
    aliases: &mut FastHashMap<ValueId, ValueId>,
) {
    if let Some(reg) = zir.regions.get(rid) {
        for (&p, &iv) in reg.params.iter().zip(fwd) {
            let root = aliases.get(&iv).copied().unwrap_or(iv);
            if invariant.contains(&root) {
                aliases.insert(p, root);
            }
        }
    }
}

fn emit_preheader_eff_len(
    builder: &mut FunctionBuilder<'_>,
    ct: Value,
    cp: Value,
    want_tag: ObjTag,
) -> Value {
    let zero = builder.ins().iconst(types::I64, 0);
    let is_heap = builder
        .ins()
        .icmp_imm_s(IntCC::Equal, ct, tag::HEAP_PTR as i64);
    let chk_blk = builder.create_block();
    let done_blk = builder.create_block();
    builder.append_block_param(done_blk, types::I64);
    builder
        .ins()
        .brif(is_heap, chk_blk, &[], done_blk, &[BlockArg::Value(zero)]);

    builder.switch_to_block(chk_blk);
    builder.seal_block(chk_blk);
    let mf = MachMemFlags::trusted();
    let obj_tag = builder.ins().uload8(types::I64, mf, cp, FLAT_TAG_OFF);
    let is_want = builder
        .ins()
        .icmp_imm_s(IntCC::Equal, obj_tag, want_tag as i64);
    let len = builder.ins().uload32(mf, cp, FLAT_LEN_OFF);
    let eff = builder.ins().select(is_want, len, zero);
    builder.ins().jump(done_blk, &[BlockArg::Value(eff)]);

    builder.switch_to_block(done_blk);
    builder.seal_block(done_blk);
    builder.block_params(done_blk)[0]
}

/// Identifies `PrimOp::TupleGet` outputs that are only inspected by pure
/// read-only tag/atom/length predicates in the same region and dropped by
/// Perceus (`RcOp::Drop`) in the same region with zero `RcOp::Dup` ops.
#[must_use]
pub(crate) fn collect_borrowed_tuple_gets(
    zir: &ZirModule,
    body: RegionId,
    rc_plan: &ModuleRcPlan,
) -> FastHashSet<ValueId> {
    let regions = collect_body_regions(zir, body);
    let (inc_vals, dec_region, dec_count) = collect_region_rc_stats(&regions, rc_plan);
    let candidates =
        collect_tuple_get_candidates(zir, rc_plan, &regions, &inc_vals, &dec_region, &dec_count);
    if candidates.is_empty() {
        return FastHashSet::default();
    }
    let mut bad: FastHashSet<ValueId> = FastHashSet::default();
    for &rid in &regions {
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        for &r in &reg.results {
            if candidates.contains_key(&r) {
                bad.insert(r);
            }
        }
        for &nid in &reg.nodes {
            let Some(node) = zir.nodes.get(nid) else {
                continue;
            };
            let pure_pred = matches!(
                node.kind,
                NodeKind::Prim(PrimOp::AtomIs(_) | PrimOp::IsAnyAtom)
            );
            for &inp in zir.node_inputs(nid).unwrap_or(&[]) {
                if let Some(&(def_rid, _)) = candidates.get(&inp)
                    && (!pure_pred || def_rid != rid)
                {
                    bad.insert(inp);
                }
            }
        }
    }
    candidates
        .into_iter()
        .filter(|(v, (_, tup))| !bad.contains(v) && !tup_dropped_in_node(rc_plan, &regions, *tup))
        .map(|(v, _)| v)
        .collect()
}

fn collect_region_rc_stats(
    regions: &[RegionId],
    rc_plan: &ModuleRcPlan,
) -> (
    FastHashSet<ValueId>,
    FastHashMap<ValueId, RegionId>,
    FastHashMap<ValueId, usize>,
) {
    let mut inc_vals = FastHashSet::default();
    let mut dec_region = FastHashMap::default();
    let mut dec_count = FastHashMap::default();
    for &rid in regions {
        let Some(rp) = rc_plan.region(rid) else {
            continue;
        };
        record_rc_ops(
            &rp.entry_ops,
            rid,
            &mut inc_vals,
            &mut dec_region,
            &mut dec_count,
        );
        record_rc_ops(
            &rp.exit_ops,
            rid,
            &mut inc_vals,
            &mut dec_region,
            &mut dec_count,
        );
        for &nid in &rp.node_order {
            if let Some(nops) = rc_plan.node(nid) {
                record_rc_ops(
                    &nops.pre,
                    rid,
                    &mut inc_vals,
                    &mut dec_region,
                    &mut dec_count,
                );
                record_rc_ops(
                    &nops.post,
                    rid,
                    &mut inc_vals,
                    &mut dec_region,
                    &mut dec_count,
                );
            }
        }
    }
    (inc_vals, dec_region, dec_count)
}

fn collect_body_regions(zir: &ZirModule, body: RegionId) -> Vec<RegionId> {
    let mut regions = Vec::new();
    let mut stack = vec![body];
    while let Some(rid) = stack.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        regions.push(rid);
        for &nid in &reg.nodes {
            if let Some(node) = zir.nodes.get(nid) {
                crate::ssa_lower_frame::push_child_regions(zir, node.kind, &mut stack);
            }
        }
    }
    regions
}

fn is_safe_borrowed_tuple_subject(ty: &zed_zir::ZirType, idx: usize) -> bool {
    match ty {
        zed_zir::ZirType::Tuple(elems) => idx < elems.len(),
        zed_zir::ZirType::Union(arms) => {
            !arms.is_empty()
                && arms.iter().all(|a| match a {
                    zed_zir::ZirType::Atom(_) => true,
                    zed_zir::ZirType::Tuple(elems) => idx < elems.len(),
                    _ => false,
                })
        }
        _ => false,
    }
}

fn tup_dropped_in_node(rc_plan: &ModuleRcPlan, regions: &[RegionId], tup: ValueId) -> bool {
    regions.iter().any(|&rid| {
        rc_plan.region(rid).is_some_and(|rp| {
            rp.node_order.iter().any(|&nid| {
                rc_plan.node(nid).is_some_and(|nops| {
                    nops.pre.iter().chain(&nops.post).any(|op| match op {
                        RcOp::Drop(v)
                        | RcOp::TryReuse { from: v, .. }
                        | RcOp::DropResidual { agg: v, .. } => *v == tup,
                        _ => false,
                    })
                })
            })
        })
    })
}

fn collect_tuple_get_candidates(
    zir: &ZirModule,
    rc_plan: &ModuleRcPlan,
    regions: &[RegionId],
    inc_vals: &FastHashSet<ValueId>,
    dec_region: &FastHashMap<ValueId, RegionId>,
    dec_count: &FastHashMap<ValueId, usize>,
) -> FastHashMap<ValueId, (RegionId, ValueId)> {
    let mut candidates: FastHashMap<ValueId, (RegionId, ValueId)> = FastHashMap::default();
    for &rid in regions {
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            if let Some(node) = zir.nodes.get(nid)
                && let NodeKind::Prim(PrimOp::TupleGet(idx)) = node.kind
                && let Some(&tup) = zir.node_inputs(nid).and_then(|s| s.first())
                && zir
                    .edge_fact(tup)
                    .is_some_and(|f| is_safe_borrowed_tuple_subject(&f.ty, idx as usize))
                && !rc_plan.node(nid).is_some_and(|nops| {
                    nops.pre
                        .iter()
                        .chain(&nops.post)
                        .any(|op| matches!(op, RcOp::DismantleTake { .. }))
                })
                && let Some(&out) = zir.node_outputs(nid).and_then(|s| s.first())
                && !inc_vals.contains(&out)
                && dec_count.get(&out).copied() == Some(1)
                && dec_region.get(&out).copied() == Some(rid)
            {
                candidates.insert(out, (rid, tup));
            }
        }
    }
    candidates
}

fn record_rc_ops(
    ops: &[RcOp],
    rid: RegionId,
    inc_vals: &mut FastHashSet<ValueId>,
    dec_region: &mut FastHashMap<ValueId, RegionId>,
    dec_count: &mut FastHashMap<ValueId, usize>,
) {
    for op in ops {
        match *op {
            RcOp::Dup(v) | RcOp::TryReuse { from: v, .. } | RcOp::DropResidual { agg: v, .. } => {
                inc_vals.insert(v);
            }
            RcOp::Drop(v) => {
                dec_region.insert(v, rid);
                *dec_count.entry(v).or_insert(0) += 1;
            }
            RcOp::Restitute { .. } | RcOp::DismantleTake { .. } => {}
        }
    }
}

/// Returns `true` iff `reprs` is a single boxed word plus zero or more trailing zero-register
/// `UnboxedUnit` phantom state tokens.
pub(crate) fn is_single_boxed_word_return(reprs: &[ValRepr]) -> bool {
    matches!(
        reprs.first(),
        Some(ValRepr::BoxedWord | ValRepr::NichedPtr(_))
    ) && reprs[1..].iter().all(|&r| r == ValRepr::UnboxedUnit)
}

pub(crate) const fn is_compound_node(kind: zed_zir::NodeKind) -> bool {
    use zed_zir::NodeKind as K;
    matches!(
        kind,
        K::Gamma { .. }
            | K::Theta { .. }
            | K::ElseHandle { .. }
            | K::ParBool { .. }
            | K::ParFork { .. }
            | K::DagSchedule { .. }
    )
}

pub(crate) fn maybe_inline_leaf_calls(
    allow: bool,
    zir: &ZirModule,
    active_zir: &mut Option<ZirModule>,
    active_rc: &mut Option<zed_zir::ModuleRcPlan>,
) -> Result<(), crate::CodegenError> {
    if allow && crate::leaf_inline::has_eligible_leaf_calls(active_zir.as_ref().unwrap_or(zir)) {
        let mut inlined = active_zir.take().unwrap_or_else(|| zir.clone());
        if crate::leaf_inline::inline_small_leaf_calls(&mut inlined) > 0 {
            let rc = crate::tail_call::tree_shake_cg::plan_apply_verify_rc(&mut inlined)?;
            *active_zir = Some(inlined);
            *active_rc = Some(rc);
        }
    }
    Ok(())
}
