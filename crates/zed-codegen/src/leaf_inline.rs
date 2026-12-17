//! General small leaf-function ZIR inliner (`Wave O15`, `0` `unsafe`).
//! Inlines leaf helpers during `prepare_module_for_codegen` using a per-caller,
//! loop-depth-aware hotness budget rather than a flat module-wide cliff.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    AliasClass, ApplyTarget, ElseArm, FuncId, IdSpan, Node, NodeId, NodeKind, PrimOp, Region,
    RegionId, RegionKind, ValueDef, ValueId, ValueOrigin, ZirModule,
};

#[path = "leaf_inline_restitute.rs"]
mod leaf_inline_restitute;

use self::leaf_inline_restitute::{
    apply_subst_in_regions, breaks_call_restitution_with_subst, collect_region_gamma_guard_sources,
    resolve_subst,
};

const MAX_HOT_LOOP_LEAF_NODES: usize = 40;
const MAX_COLD_LEAF_NODES: usize = 24;
const LARGE_CALLER_NODE_CAP: usize = 256;
const LARGE_CALLER_COLD_LEAF_CAP: usize = 10;
const MAX_INLINE_REGIONS: usize = 8;
const MAX_INLINE_NODES_PER_CALLER: usize = 256;
const MAX_INLINES_PER_MODULE: usize = 512;

struct InlineSiteCtx<'a> {
    caller_fid: FuncId,
    rid: RegionId,
    site_cap: usize,
    eligible: &'a FastHashMap<FuncId, usize>,
}

/// Returns `true` when `zir` contains at least one eligible direct leaf call
/// within its call site's loop-depth-aware node cap.
#[must_use]
pub(crate) fn has_eligible_leaf_calls(zir: &ZirModule) -> bool {
    let eligible = collect_eligible_leaves(zir);
    if eligible.is_empty() {
        return false;
    }
    zir.funcs.iter_enumerated().any(|(_, fdef)| {
        let (regs, caller_nodes) = collect_func_regions_with_depth(zir, fdef.body);
        regs.into_iter().any(|(rid, depth)| {
            let cap = call_site_node_cap(depth, caller_nodes);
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

/// Inlines eligible leaf calls in place across `zir`, prioritizing call sites
/// nested inside `Theta` loops regardless of cold function count elsewhere.
pub(crate) fn inline_small_leaf_calls(zir: &mut ZirModule) -> usize {
    let eligible = collect_eligible_leaves(zir);
    if eligible.is_empty() {
        return 0;
    }
    let mut callers: Vec<(FuncId, RegionId, bool)> = zir
        .funcs
        .iter_enumerated()
        .map(|(f, d)| {
            let has_loop = collect_func_regions_with_depth(zir, d.body)
                .0
                .iter()
                .any(|&(_, l)| l > 0);
            (f, d.body, has_loop)
        })
        .collect();
    callers.sort_by_key(|c| !c.2);

    let mut total_inlined = 0usize;
    for (caller_fid, body_rid, _) in callers {
        if total_inlined >= MAX_INLINES_PER_MODULE {
            break;
        }
        let mut budget = MAX_INLINE_NODES_PER_CALLER;
        let mut subst = FastHashMap::default();
        let (mut regs, caller_nodes) = collect_func_regions_with_depth(zir, body_rid);
        regs.sort_by_key(|&(_, d)| std::cmp::Reverse(d));
        for (rid, depth) in regs {
            if total_inlined >= MAX_INLINES_PER_MODULE || budget == 0 {
                break;
            }
            let site = InlineSiteCtx {
                caller_fid,
                rid,
                site_cap: call_site_node_cap(depth, caller_nodes),
                eligible: &eligible,
            };
            inline_region_calls(zir, &site, &mut budget, &mut total_inlined, &mut subst);
        }
        if !subst.is_empty() {
            let (all, _) = collect_func_regions_with_depth(zir, body_rid);
            let rids: Vec<RegionId> = all.into_iter().map(|(r, _)| r).collect();
            apply_subst_in_regions(zir, &rids, &subst);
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

const fn call_site_node_cap(depth: u32, caller_nodes: usize) -> usize {
    match (depth > 0, caller_nodes > LARGE_CALLER_NODE_CAP) {
        (true, _) => MAX_HOT_LOOP_LEAF_NODES,
        (false, true) => LARGE_CALLER_COLD_LEAF_CAP,
        (false, false) => MAX_COLD_LEAF_NODES,
    }
}

fn collect_eligible_leaves(zir: &ZirModule) -> FastHashMap<FuncId, usize> {
    if !zir.keypaths.is_empty() || !zir.remaps.is_empty() {
        return FastHashMap::default();
    }
    let mut blocked: FastHashSet<FuncId> = FastHashSet::default();
    blocked.extend(
        zir.memoized_funcs
            .iter()
            .chain(&zir.cryptosafe_funcs)
            .copied(),
    );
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
    let mut stack = vec![root];
    let (mut regs, mut nodes) = (0usize, 0usize);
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
    let mut stack = vec![(root, 0u32)];
    let mut visited = vec![false; zir.regions.len()];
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
    budget: &mut usize,
    total_inlined: &mut usize,
    subst: &mut FastHashMap<ValueId, ValueId>,
) {
    let old_nodes = zir
        .regions
        .get(site.rid)
        .map_or_else(Vec::new, |r| r.nodes.clone());
    let gamma_srcs = collect_region_gamma_guard_sources(zir, site.rid, &old_nodes);
    let mut new_nodes = Vec::with_capacity(old_nodes.len());
    let mut count = 0usize;
    for nid in old_nodes {
        let Some(callee) = match_eligible_call(zir, site, nid, &gamma_srcs, subst)
            .filter(|c| *total_inlined < MAX_INLINES_PER_MODULE && site.eligible[c] <= *budget)
        else {
            new_nodes.push(nid);
            continue;
        };
        let cost = site.eligible[&callee];
        new_nodes.extend(splice_leaf_call(zir, site.rid, nid, callee, subst));
        new_nodes.push(nid);
        *budget = budget.saturating_sub(cost.max(1));
        *total_inlined += 1;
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
    if reg.params.len() != node.inputs.len()
        || reg.results.len() != 1
        || node.outputs.len() != 1
        || breaks_call_restitution_with_subst(zir, site.rid, nid, body, gamma_srcs, subst)
    {
        return None;
    }
    Some(callee)
}

fn empty_region(kind: RegionKind) -> Region {
    Region {
        kind,
        params: vec![],
        nodes: vec![],
        results: vec![],
    }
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

fn clone_region(
    zir: &mut ZirModule,
    old_rid: RegionId,
    vmap: &mut FastHashMap<ValueId, ValueId>,
) -> RegionId {
    let old = zir.regions.get(old_rid).cloned().unwrap_or_else(|| Region {
        kind: RegionKind::GammaBranch,
        params: vec![],
        nodes: vec![],
        results: vec![],
    });
    let new_rid = zir.regions.push(empty_region(old.kind));
    let mut new_params = Vec::with_capacity(old.params.len());
    for (i, p) in old.params.into_iter().enumerate() {
        let orig = ValueOrigin::RegionParam {
            region: new_rid,
            index: i as u32,
        };
        new_params.push(clone_val(zir, vmap, p, new_rid, orig));
    }
    let new_nodes = old
        .nodes
        .into_iter()
        .map(|n| clone_node_into(zir, n, new_rid, vmap))
        .collect();
    let new_res = old
        .results
        .into_iter()
        .map(|v| vmap.get(&v).copied().unwrap_or(v))
        .collect();
    if let Some(r) = zir.regions.get_mut(new_rid) {
        (r.params, r.nodes, r.results) = (new_params, new_nodes, new_res);
    }
    new_rid
}

fn clone_node_kind(
    zir: &mut ZirModule,
    kind: NodeKind,
    vmap: &mut FastHashMap<ValueId, ValueId>,
) -> NodeKind {
    match kind {
        NodeKind::Gamma { branches } => {
            let old = zir.gamma_branches(branches).unwrap_or(&[]).to_vec();
            let new_brs: Vec<RegionId> = old
                .into_iter()
                .map(|b| clone_region(zir, b, vmap))
                .collect();
            let (s, l) = (zir.region_pool.len() as u32, new_brs.len() as u32);
            zir.region_pool.extend(new_brs);
            NodeKind::Gamma {
                branches: IdSpan::new(s, l),
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let new_body = clone_region(zir, body, vmap);
            let old = zir.else_arms(arms).unwrap_or(&[]).to_vec();
            let new_arms: Vec<ElseArm> = old
                .into_iter()
                .map(|a| ElseArm {
                    atom: a.atom,
                    handler: clone_region(zir, a.handler, vmap),
                })
                .collect();
            let new_def = default_arm.map(|d| clone_region(zir, d, vmap));
            let (s, l) = (zir.else_arm_pool.len() as u32, new_arms.len() as u32);
            zir.else_arm_pool.extend(new_arms);
            NodeKind::ElseHandle {
                body: new_body,
                arms: IdSpan::new(s, l),
                default_arm: new_def,
            }
        }
        other => other,
    }
}

fn clone_node_into(
    zir: &mut ZirModule,
    old_nid: NodeId,
    target_rid: RegionId,
    vmap: &mut FastHashMap<ValueId, ValueId>,
) -> NodeId {
    let old_kind = zir
        .nodes
        .get(old_nid)
        .map_or(NodeKind::Prim(PrimOp::Not), |n| n.kind);
    let old_span = zir
        .node_spans
        .get(old_nid.index())
        .copied()
        .unwrap_or_else(zed_span::Span::synthetic);
    let ins = zir.node_inputs(old_nid).unwrap_or(&[]).to_vec();
    let outs = zir.node_outputs(old_nid).unwrap_or(&[]).to_vec();
    let new_kind = clone_node_kind(zir, old_kind, vmap);
    let (is, il) = (zir.value_pool.len() as u32, ins.len() as u32);
    zir.value_pool
        .extend(ins.into_iter().map(|v| vmap.get(&v).copied().unwrap_or(v)));
    let nid = zir.nodes.push(Node {
        region: target_rid,
        kind: new_kind,
        inputs: IdSpan::new(is, il),
        outputs: IdSpan::EMPTY,
    });
    zir.node_spans.push(old_span);
    let (os, ol) = (zir.value_pool.len() as u32, outs.len() as u32);
    for (i, ov) in outs.into_iter().enumerate() {
        let orig = ValueOrigin::NodeOutput {
            node: nid,
            index: i as u32,
        };
        let nv = clone_val(zir, vmap, ov, target_rid, orig);
        zir.value_pool.push(nv);
    }
    if let Some(n) = zir.nodes.get_mut(nid) {
        n.outputs = IdSpan::new(os, ol);
    }
    nid
}

fn clone_val(
    zir: &mut ZirModule,
    vmap: &mut FastHashMap<ValueId, ValueId>,
    old: ValueId,
    region: RegionId,
    origin: ValueOrigin,
) -> ValueId {
    let name = zir.values.get(old).and_then(|d| d.name);
    let mut fact = zir.edge_facts.get(old.index()).cloned().unwrap_or_default();
    fact.alias = AliasClass::Unknown;
    let nv = zir.values.push(ValueDef {
        region,
        origin,
        name,
    });
    zir.edge_facts.push(fact);
    vmap.insert(old, nv);
    nv
}

pub(crate) use crate::ssa_o15b_fast::maybe_inline_leaf_calls;
