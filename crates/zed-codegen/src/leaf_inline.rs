//! General small leaf-function ZIR inliner (`Wave O15`, `0` `unsafe`).
//! Inlines leaf helpers during `prepare_module_for_codegen` using a two-phase,
//! loop-depth-prioritized hotness budget with a deterministic module-wide ZIR
//! node expansion cap so large multi-file apps stay under the 1 MB ELF budget.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    AliasClass, ApplyTarget, FuncId, IdSpan, NodeId, NodeKind, PrimOp, RegionId, RegionKind,
    ValueId, ZirModule,
};

#[path = "leaf_inline_restitute.rs"]
mod leaf_inline_restitute;

use self::leaf_inline_restitute::{
    apply_subst_in_regions, breaks_call_restitution_with_subst, clone_node_into,
    collect_region_gamma_guard_sources, empty_region, resolve_subst,
};

const MAX_HOT_LOOP_LEAF_NODES: usize = 40;
const MAX_COLD_LEAF_NODES: usize = 24;
const TINY_LEAF_NODES: usize = 6;
const LARGE_CALLER_NODE_CAP: usize = 256;
const LARGE_MODULE_NODE_CAP: usize = 2048;
const MAX_INLINE_REGIONS: usize = 8;
const MAX_INLINE_NODES_PER_CALLER: usize = 256;
const LARGE_MODULE_CALLER_BUDGET: usize = 64;
const MAX_MODULE_EXPANDED_NODES: usize = 3072;
const LARGE_MODULE_EXPANDED_NODES: usize = 256;
const MAX_INLINES_PER_MODULE: usize = 512;

struct InlineSiteCtx<'a> {
    caller_fid: FuncId,
    rid: RegionId,
    site_cap: usize,
    eligible: &'a FastHashMap<FuncId, usize>,
}

struct InlineBudgets {
    caller: usize,
    module: usize,
    inlined: usize,
}

/// Returns `true` when `zir` contains at least one eligible direct leaf call
/// within its call site's loop-depth-aware node cap.
#[must_use]
pub(crate) fn has_eligible_leaf_calls(zir: &ZirModule) -> bool {
    let eligible = collect_eligible_leaves(zir);
    if eligible.is_empty() {
        return false;
    }
    let large_mod = zir.nodes.len() > LARGE_MODULE_NODE_CAP;
    zir.funcs.iter_enumerated().any(|(_, fdef)| {
        let (regs, caller_nodes) = collect_func_regions_with_depth(zir, fdef.body);
        regs.into_iter().any(|(rid, depth)| {
            let cap = call_site_node_cap(depth, caller_nodes, large_mod);
            zir.regions.get(rid).is_some_and(|reg| {
                reg.nodes.iter().any(|&nid| {
                    matches!(
                        zir.nodes.get(nid).map(|n| n.kind),
                        Some(NodeKind::Apply { target: ApplyTarget::Direct(f) })
                            if eligible.get(&f).is_some_and(|&c| c <= cap)
                    )
                })
            })
        })
    })
}

/// Inlines eligible leaf calls in place across `zir`, prioritizing deepest
/// `Theta`-loop call sites globally before cold call sites under a bounded
/// module-wide ZIR node expansion budget.
pub(crate) fn inline_small_leaf_calls(zir: &mut ZirModule) -> usize {
    let eligible = collect_eligible_leaves(zir);
    if eligible.is_empty() {
        return 0;
    }
    let large_mod = zir.nodes.len() > LARGE_MODULE_NODE_CAP;
    let caller_cap = if large_mod {
        LARGE_MODULE_CALLER_BUDGET
    } else {
        MAX_INLINE_NODES_PER_CALLER
    };
    let mut mod_budget = if large_mod {
        LARGE_MODULE_EXPANDED_NODES
    } else {
        MAX_MODULE_EXPANDED_NODES
    };
    let mut callers: Vec<(FuncId, RegionId, u32, usize)> = zir
        .funcs
        .iter_enumerated()
        .map(|(f, d)| {
            let max_d = collect_func_regions_with_depth(zir, d.body)
                .0
                .into_iter()
                .map(|(_, l)| l)
                .max()
                .unwrap_or(0);
            (f, d.body, max_d, caller_cap)
        })
        .collect();
    callers.sort_by_key(|c| std::cmp::Reverse(c.2));
    let mut total_inlined = 0usize;
    for hot_only in [true, false] {
        for &mut (caller_fid, body_rid, max_d, ref mut caller_rem) in &mut callers {
            if total_inlined >= MAX_INLINES_PER_MODULE || mod_budget == 0 {
                break;
            }
            if (hot_only && max_d == 0) || *caller_rem == 0 {
                continue;
            }
            let mut b = InlineBudgets {
                caller: *caller_rem,
                module: mod_budget,
                inlined: total_inlined,
            };
            inline_caller_pass(
                zir, caller_fid, body_rid, hot_only, large_mod, &eligible, &mut b,
            );
            (*caller_rem, mod_budget, total_inlined) = (b.caller, b.module, b.inlined);
        }
    }
    if total_inlined > 0 {
        zir.ddg_ranks.clear();
        zir.edge_facts
            .iter_mut()
            .for_each(|f| f.alias = AliasClass::Unknown);
    }
    total_inlined
}

fn inline_caller_pass(
    zir: &mut ZirModule,
    caller_fid: FuncId,
    body_rid: RegionId,
    hot_only: bool,
    large_mod: bool,
    eligible: &FastHashMap<FuncId, usize>,
    b: &mut InlineBudgets,
) {
    let mut subst = FastHashMap::default();
    let (mut regs, caller_nodes) = collect_func_regions_with_depth(zir, body_rid);
    regs.sort_by_key(|&(_, d)| std::cmp::Reverse(d));
    for (rid, depth) in regs {
        if (depth > 0) != hot_only
            || b.inlined >= MAX_INLINES_PER_MODULE
            || b.caller == 0
            || b.module == 0
        {
            continue;
        }
        let site = InlineSiteCtx {
            caller_fid,
            rid,
            site_cap: call_site_node_cap(depth, caller_nodes, large_mod),
            eligible,
        };
        inline_region_calls(zir, &site, b, &mut subst);
    }
    if !subst.is_empty() {
        let rids: Vec<RegionId> = collect_func_regions_with_depth(zir, body_rid)
            .0
            .into_iter()
            .map(|(r, _)| r)
            .collect();
        apply_subst_in_regions(zir, &rids, &subst);
    }
}

const fn call_site_node_cap(depth: u32, caller_nodes: usize, large_mod: bool) -> usize {
    if depth > 0 {
        MAX_HOT_LOOP_LEAF_NODES
    } else if large_mod || caller_nodes > LARGE_CALLER_NODE_CAP {
        TINY_LEAF_NODES
    } else {
        MAX_COLD_LEAF_NODES
    }
}

fn collect_eligible_leaves(zir: &ZirModule) -> FastHashMap<FuncId, usize> {
    if !zir.keypaths.is_empty() || !zir.remaps.is_empty() {
        return FastHashMap::default();
    }
    let mut blocked: FastHashSet<FuncId> = zir
        .memoized_funcs
        .iter()
        .chain(&zir.cryptosafe_funcs)
        .copied()
        .collect();
    blocked.extend(zir.intrinsics.iter().map(|t| t.func));
    blocked.extend(zir.foreign_imports.iter().map(|f| f.func));
    blocked.extend(zir.c_exports.iter().map(|e| e.func));
    blocked.extend(zir.linalg_tags.iter().map(|t| t.func));
    blocked.extend(zir.ad_sites.iter().map(|a| a.func));
    blocked.extend(
        zir.tier_variants
            .iter()
            .flat_map(|t| [t.base_func, t.variant_func]),
    );
    zir.funcs
        .iter_enumerated()
        .filter(|(fid, _)| !blocked.contains(fid))
        .filter_map(|(fid, fdef)| Some((fid, measure_leaf_body(zir, fdef.body)?)))
        .collect()
}

fn measure_leaf_body(zir: &ZirModule, root: RegionId) -> Option<usize> {
    if zir.regions.get(root)?.params.len() >= 64 {
        return None;
    }
    let (mut stack, mut regs, mut nodes) = (vec![root], 0usize, 0usize);
    while let Some(rid) = stack.pop() {
        let reg = zir.regions.get(rid)?;
        regs += 1;
        if regs > MAX_INLINE_REGIONS {
            return None;
        }
        for &nid in &reg.nodes {
            nodes += 1;
            if nodes > MAX_HOT_LOOP_LEAF_NODES {
                return None;
            }
            match zir.nodes.get(nid)?.kind {
                NodeKind::Const(_) => {}
                NodeKind::Prim(op) if is_inlineable_prim(op) => {}
                NodeKind::Gamma { branches } => {
                    stack.extend_from_slice(zir.gamma_branches(branches)?)
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    stack.extend(zir.else_arms(arms)?.iter().map(|a| a.handler));
                    stack.extend(default_arm);
                }
                _ => return None,
            }
        }
    }
    Some(nodes)
}

const fn is_inlineable_prim(op: PrimOp) -> bool {
    use PrimOp as P;
    !matches!(
        op,
        P::RtCompile
            | P::StoreOp
            | P::ParFold
            | P::DbspApply
            | P::BoxAllocZeroed
            | P::WriteHoleSlot
            | P::GrammarParse
            | P::GrammarSerialize
            | P::GrammarParseRecover
            | P::TupleMake
            | P::RecordMake
    )
}

fn collect_func_regions_with_depth(
    zir: &ZirModule,
    root: RegionId,
) -> (Vec<(RegionId, u32)>, usize) {
    let (mut stack, mut visited) = (vec![(root, 0u32)], vec![false; zir.regions.len()]);
    let (mut out, mut total, mut kids) = (Vec::new(), 0usize, Vec::new());
    while let Some((rid, depth)) = stack.pop() {
        if visited.get(rid.index()).copied().unwrap_or(true) {
            continue;
        }
        visited[rid.index()] = true;
        if let Some(reg) = zir.regions.get(rid) {
            total += reg.nodes.len();
            out.push((rid, depth));
            for &nid in &reg.nodes {
                if let Some(node) = zir.nodes.get(nid)
                    && !matches!(node.kind, NodeKind::ParBool { .. })
                {
                    let next = depth
                        .saturating_add(u32::from(matches!(node.kind, NodeKind::Theta { .. })));
                    kids.clear();
                    crate::ssa_lower_frame::push_child_regions(zir, node.kind, &mut kids);
                    stack.extend(kids.drain(..).map(|c| (c, next)));
                }
            }
        }
    }
    (out, total)
}

fn inline_region_calls(
    zir: &mut ZirModule,
    site: &InlineSiteCtx<'_>,
    b: &mut InlineBudgets,
    subst: &mut FastHashMap<ValueId, ValueId>,
) {
    let old_nodes = zir
        .regions
        .get(site.rid)
        .map_or_else(Vec::new, |r| r.nodes.clone());
    let gamma_srcs = collect_region_gamma_guard_sources(zir, site.rid, &old_nodes);
    let (mut new_nodes, mut count) = (Vec::with_capacity(old_nodes.len()), 0usize);
    for nid in old_nodes {
        let Some(callee) = match_eligible_call(zir, site, nid, &gamma_srcs, subst).filter(|c| {
            let cost = site.eligible[c];
            b.inlined < MAX_INLINES_PER_MODULE && cost <= b.caller && cost <= b.module
        }) else {
            new_nodes.push(nid);
            continue;
        };
        let charge = site.eligible[&callee].max(1);
        new_nodes.extend(splice_leaf_call(zir, site.rid, nid, callee, subst));
        new_nodes.push(nid);
        b.caller = b.caller.saturating_sub(charge);
        b.module = b.module.saturating_sub(charge);
        b.inlined += 1;
        count += 1;
    }
    if count > 0
        && let Some(reg) = zir.regions.get_mut(site.rid)
    {
        reg.nodes = new_nodes;
    }
}

fn match_eligible_call(
    zir: &ZirModule,
    site: &InlineSiteCtx<'_>,
    nid: NodeId,
    gamma_srcs: &FastHashSet<NodeId>,
    subst: &FastHashMap<ValueId, ValueId>,
) -> Option<FuncId> {
    let node = zir.nodes.get(nid)?;
    let NodeKind::Apply {
        target: ApplyTarget::Direct(callee),
    } = node.kind
    else {
        return None;
    };
    let &cost = site.eligible.get(&callee)?;
    if callee == site.caller_fid || cost > site.site_cap {
        return None;
    }
    let body = zir.funcs.get(callee)?.body;
    let reg = zir.regions.get(body)?;
    let bad = reg.params.len() != node.inputs.len()
        || reg.results.len() != 1
        || node.outputs.len() != 1
        || breaks_boundary_repr(zir, nid, reg, subst)
        || breaks_call_restitution_with_subst(zir, site.rid, nid, body, gamma_srcs, subst);
    (!bad).then_some(callee)
}

fn val_repr(zir: &ZirModule, v: ValueId) -> zed_zir::ValueRepr {
    zir.edge_fact(v)
        .map_or(zed_zir::ValueRepr::Mixed, zed_zir::EdgeFact::value_repr)
}

fn narrows_repr(old: zed_zir::ValueRepr, new: zed_zir::ValueRepr) -> bool {
    new != zed_zir::ValueRepr::Mixed && new != old
}

fn breaks_boundary_repr(
    zir: &ZirModule,
    nid: NodeId,
    reg: &zed_zir::Region,
    subst: &FastHashMap<ValueId, ValueId>,
) -> bool {
    let (Some(ins), Some(outs)) = (zir.node_inputs(nid), zir.node_outputs(nid)) else {
        return true;
    };
    if reg
        .params
        .iter()
        .zip(ins)
        .any(|(&p, &a)| narrows_repr(val_repr(zir, p), val_repr(zir, resolve_subst(subst, a))))
    {
        return true;
    }
    reg.results.iter().zip(outs).any(|(&cr, &co)| {
        let src = reg
            .params
            .iter()
            .position(|&p| p == cr)
            .map_or(cr, |i| resolve_subst(subst, ins[i]));
        narrows_repr(val_repr(zir, co), val_repr(zir, src))
    })
}

fn splice_leaf_call(
    zir: &mut ZirModule,
    caller_rid: RegionId,
    call_nid: NodeId,
    callee_fid: FuncId,
    subst: &mut FastHashMap<ValueId, ValueId>,
) -> Vec<NodeId> {
    let ins = zir.node_inputs(call_nid).unwrap_or(&[]).to_vec();
    let outs = zir.node_outputs(call_nid).unwrap_or(&[]).to_vec();
    let callee_rid = zir.funcs.get(callee_fid).map_or(caller_rid, |f| f.body);
    let reg = zir
        .regions
        .get(callee_rid)
        .cloned()
        .unwrap_or_else(|| empty_region(RegionKind::Function));
    let mut vmap: FastHashMap<ValueId, ValueId> = reg
        .params
        .iter()
        .zip(&ins)
        .map(|(&p, &a)| (p, resolve_subst(subst, a)))
        .collect();
    let spliced: Vec<NodeId> = reg
        .nodes
        .into_iter()
        .map(|n| clone_node_into(zir, n, caller_rid, &mut vmap))
        .collect();
    for (&co, &cr) in outs.iter().zip(&reg.results) {
        subst.insert(co, vmap.get(&cr).copied().unwrap_or(cr));
    }
    let unit_cid = zir.consts.push(zed_zir::ConstVal::Unit);
    if let Some(n) = zir.nodes.get_mut(call_nid) {
        (n.kind, n.inputs) = (NodeKind::Const(unit_cid), IdSpan::EMPTY);
    }
    if let Some(f) = outs.first().and_then(|v| zir.edge_facts.get_mut(v.index())) {
        (f.ty, f.domain, f.alias) = (zed_zir::ZirType::Unit, None, AliasClass::Unknown);
    }
    spliced
}

pub(crate) use crate::ssa_o15b_fast::maybe_inline_leaf_calls;

#[cfg(test)]
#[path = "leaf_inline_repr_tests.rs"]
mod repr_tests;
