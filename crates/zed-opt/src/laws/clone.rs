//! Iterative RVSDG region inliner and deep region-tree cloner backing
//! control-flow rewrites (Laws 8, 12, 13, 17, 18).

use zed_ds::Id;
use zed_hash::{FxHashMap, FxHashSet};
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    AliasClass, EdgeFact, ElseArm, IdSpan, NodeId, NodeKind, RegionId, RegionKind, ValueId,
    ZirModule,
};

use super::index::{ModuleIndex, RewriteBatch};

/// Fallback empty source span when a synthetic node carries no source location.
pub(crate) const EMPTY_SPAN: Span = Span::new(FileId(0), BytePos(0), BytePos(0));

type CloneWork = (RegionId, RegionId, FxHashMap<ValueId, ValueId>);

struct CloneCtx<'a> {
    batch: &'a mut RewriteBatch,
    module: &'a mut ZirModule,
    idx: &'a ModuleIndex,
    worklist: Vec<CloneWork>,
    region_map: FxHashMap<RegionId, RegionId>,
}

impl CloneCtx<'_> {
    fn map_or_resolve(&self, val_map: &FxHashMap<ValueId, ValueId>, v: ValueId) -> ValueId {
        val_map
            .get(&v)
            .copied()
            .unwrap_or_else(|| self.batch.resolve(v))
    }

    fn remap_fact(&self, v: ValueId) -> EdgeFact {
        let mut fact = self.module.edge_fact(v).cloned().unwrap_or_default();
        if let AliasClass::Region(old_r) = fact.alias
            && let Some(&new_r) = self.region_map.get(&old_r)
        {
            fact.alias = AliasClass::Region(new_r);
        }
        fact
    }

    fn drain(&mut self) {
        while let Some((s_rid, d_rid, mut vmap)) = self.worklist.pop() {
            let s_nodes = self
                .module
                .regions
                .get(s_rid)
                .map(|r| r.nodes.clone())
                .unwrap_or_default();
            for s_nid in s_nodes {
                self.clone_node(s_nid, d_rid, None, &mut vmap);
            }
            let s_results = self
                .module
                .regions
                .get(s_rid)
                .map(|r| r.results.clone())
                .unwrap_or_default();
            let d_results: Vec<ValueId> = s_results
                .into_iter()
                .map(|v| self.map_or_resolve(&vmap, v))
                .collect();
            set_region_results(self.module, d_rid, d_results);
        }
    }

    fn clone_node(
        &mut self,
        src_nid: NodeId,
        dst_region: RegionId,
        anchor: Option<NodeId>,
        val_map: &mut FxHashMap<ValueId, ValueId>,
    ) {
        let Some(src_node) = self.module.nodes.get(src_nid).copied() else {
            return;
        };
        if matches!(src_node.kind, NodeKind::Return) {
            return;
        }
        let span = node_span(self.module, src_nid);
        let inputs: Vec<ValueId> = self
            .module
            .node_inputs(src_nid)
            .unwrap_or(&[])
            .iter()
            .map(|&v| self.map_or_resolve(val_map, v))
            .collect();
        let old_outs = self.module.node_outputs(src_nid).unwrap_or(&[]).to_vec();
        let out_facts: Vec<EdgeFact> = old_outs.iter().map(|&v| self.remap_fact(v)).collect();
        let new_kind = self.prepare_cloned_kind(src_node.kind, val_map);
        let (new_nid, new_outs) = self.batch.emit_node(
            self.module,
            dst_region,
            anchor,
            new_kind,
            &inputs,
            &out_facts,
            span,
        );
        for (&old_v, &new_v) in old_outs.iter().zip(new_outs.iter()) {
            val_map.insert(old_v, new_v);
        }
        if let Some(info) = self.idx.remap_of(self.module, src_nid).cloned() {
            let mut cloned = info;
            cloned.node = new_nid;
            self.module.remaps.push(cloned);
        }
    }

    fn prepare_cloned_kind(
        &mut self,
        kind: NodeKind,
        val_map: &FxHashMap<ValueId, ValueId>,
    ) -> NodeKind {
        match kind {
            NodeKind::Lambda {
                body,
                param_count,
                result_count,
            } => {
                let new_body = self.queue_child_clone(body, RegionKind::Lambda, val_map);
                NodeKind::Lambda {
                    body: new_body,
                    param_count,
                    result_count,
                }
            }
            NodeKind::Theta { body } => NodeKind::Theta {
                body: self.queue_child_clone(body, RegionKind::ThetaBody, val_map),
            },
            NodeKind::Gamma { branches } => {
                let old_brs = self.module.gamma_branches(branches).unwrap_or(&[]).to_vec();
                let start = u32::try_from(self.module.region_pool.len()).unwrap_or(u32::MAX);
                for br in old_brs {
                    let nbr = self.queue_child_clone(br, RegionKind::GammaBranch, val_map);
                    self.module.region_pool.push(nbr);
                }
                let len = u32::try_from(self.module.region_pool.len())
                    .unwrap_or(0)
                    .saturating_sub(start);
                NodeKind::Gamma {
                    branches: IdSpan::new(start, len),
                }
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => self.clone_else_handle_kind(body, arms, default_arm, val_map),
            other => other,
        }
    }

    fn clone_else_handle_kind(
        &mut self,
        body: RegionId,
        arms: IdSpan,
        default_arm: Option<RegionId>,
        val_map: &FxHashMap<ValueId, ValueId>,
    ) -> NodeKind {
        let new_body = self.queue_child_clone(body, RegionKind::ElseBody, val_map);
        let old_arms = self.module.else_arms(arms).unwrap_or(&[]).to_vec();
        let start = u32::try_from(self.module.else_arm_pool.len()).unwrap_or(u32::MAX);
        for arm in old_arms {
            let nh = self.queue_child_clone(arm.handler, RegionKind::ElseHandler, val_map);
            self.module.else_arm_pool.push(ElseArm {
                atom: arm.atom,
                handler: nh,
            });
        }
        let len = u32::try_from(self.module.else_arm_pool.len())
            .unwrap_or(0)
            .saturating_sub(start);
        let new_def =
            default_arm.map(|h| self.queue_child_clone(h, RegionKind::ElseHandler, val_map));
        NodeKind::ElseHandle {
            body: new_body,
            arms: IdSpan::new(start, len),
            default_arm: new_def,
        }
    }

    fn queue_child_clone(
        &mut self,
        src_rid: RegionId,
        kind: RegionKind,
        outer_map: &FxHashMap<ValueId, ValueId>,
    ) -> RegionId {
        let new_rid = RegionId(u32::try_from(self.module.regions.len()).unwrap_or(u32::MAX));
        self.region_map.insert(src_rid, new_rid);
        let old_params = self
            .module
            .regions
            .get(src_rid)
            .map(|r| r.params.clone())
            .unwrap_or_default();
        let param_facts: Vec<EdgeFact> = old_params.iter().map(|&v| self.remap_fact(v)).collect();
        let (created_rid, new_params) = self.batch.create_region(self.module, kind, &param_facts);
        let mut child_map = outer_map.clone();
        for (&op, &np) in old_params.iter().zip(new_params.iter()) {
            child_map.insert(op, np);
        }
        self.worklist.push((src_rid, created_rid, child_map));
        created_rid
    }
}

/// Iteratively clones all non-`Return` nodes (and nested child regions) of
/// `src_region` into `dst_region` before `anchor`, mapping `src_region.params`
/// to `arg_vals`, and returns the mapped result values.
pub(crate) fn inline_region_into(
    batch: &mut RewriteBatch,
    module: &mut ZirModule,
    idx: &ModuleIndex,
    src_region: RegionId,
    dst_region: RegionId,
    anchor: Option<NodeId>,
    arg_vals: &[ValueId],
) -> Vec<ValueId> {
    let mut region_map = FxHashMap::default();
    region_map.insert(src_region, dst_region);
    let mut ctx = CloneCtx {
        batch,
        module,
        idx,
        worklist: Vec::new(),
        region_map,
    };
    let mut val_map: FxHashMap<ValueId, ValueId> = FxHashMap::default();
    let src_params = ctx
        .module
        .regions
        .get(src_region)
        .map(|r| r.params.clone())
        .unwrap_or_default();
    for (&p, &arg) in src_params.iter().zip(arg_vals.iter()) {
        val_map.insert(p, ctx.batch.resolve(arg));
    }
    let src_nodes = ctx
        .module
        .regions
        .get(src_region)
        .map(|r| r.nodes.clone())
        .unwrap_or_default();
    for src_nid in src_nodes {
        if let Some(NodeKind::LoadParam { index }) = ctx.module.nodes.get(src_nid).map(|n| n.kind)
            && let Some(&arg) = arg_vals.get(index as usize)
            && let Some(&old_out) = ctx.module.node_outputs(src_nid).and_then(|o| o.first())
        {
            val_map.insert(old_out, ctx.batch.resolve(arg));
            continue;
        }
        ctx.clone_node(src_nid, dst_region, anchor, &mut val_map);
    }
    ctx.drain();
    let src_results = ctx
        .module
        .regions
        .get(src_region)
        .map(|r| r.results.clone())
        .unwrap_or_default();
    src_results
        .into_iter()
        .map(|v| ctx.map_or_resolve(&val_map, v))
        .collect()
}

/// Iteratively clones a filtered subset of nodes from `src_region` into
/// `dst_region` (skipping any node in `skip_nodes`), seeding value mappings with
/// `arg_vals` (mapped to `src_region.params` and `LoadParam`) plus `extra_map`,
/// and returns mapped values for `query_vals`.
#[expect(
    clippy::too_many_arguments,
    reason = "filtered region inliner needs batch, module, index, regions, anchor, param args, extra mappings, skip list, and query values"
)]
pub(crate) fn inline_region_filtered(
    batch: &mut RewriteBatch,
    module: &mut ZirModule,
    idx: &ModuleIndex,
    src_region: RegionId,
    dst_region: RegionId,
    anchor: Option<NodeId>,
    arg_vals: &[ValueId],
    extra_map: &[(ValueId, ValueId)],
    skip_nodes: &[NodeId],
    query_vals: &[ValueId],
) -> Vec<ValueId> {
    let mut val_map = FxHashMap::default();
    inline_region_filtered_with_map(
        batch,
        module,
        idx,
        src_region,
        dst_region,
        anchor,
        arg_vals,
        extra_map,
        skip_nodes,
        &mut val_map,
    );
    query_vals
        .iter()
        .map(|&v| val_map.get(&v).copied().unwrap_or_else(|| batch.resolve(v)))
        .collect()
}

/// Like [`inline_region_filtered`], but threads a caller-owned `val_map` across
/// chained child-region inlinings (e.g., `ThetaBody` -> `FilterMap` `keep_branch`
/// or `FlatMap` `inner_body`) so intermediates defined in the outer region stay
/// mapped inside the inner region.
#[expect(
    clippy::too_many_arguments,
    reason = "map-threading filtered inliner extends caller val_map across chained regions"
)]
pub(crate) fn inline_region_filtered_with_map(
    batch: &mut RewriteBatch,
    module: &mut ZirModule,
    idx: &ModuleIndex,
    src_region: RegionId,
    dst_region: RegionId,
    anchor: Option<NodeId>,
    arg_vals: &[ValueId],
    extra_map: &[(ValueId, ValueId)],
    skip_nodes: &[NodeId],
    val_map: &mut FxHashMap<ValueId, ValueId>,
) {
    let mut region_map = FxHashMap::default();
    region_map.insert(src_region, dst_region);
    let mut ctx = CloneCtx {
        batch,
        module,
        idx,
        worklist: Vec::new(),
        region_map,
    };
    let src_params = ctx
        .module
        .regions
        .get(src_region)
        .map(|r| r.params.clone())
        .unwrap_or_default();
    for (&p, &arg) in src_params.iter().zip(arg_vals.iter()) {
        val_map.insert(p, ctx.batch.resolve(arg));
    }
    for &(old_v, new_v) in extra_map {
        val_map.insert(old_v, ctx.batch.resolve(new_v));
    }
    let src_nodes = ctx
        .module
        .regions
        .get(src_region)
        .map(|r| r.nodes.clone())
        .unwrap_or_default();
    for src_nid in src_nodes {
        if skip_nodes.contains(&src_nid) {
            continue;
        }
        if let Some(NodeKind::LoadParam { index }) = ctx.module.nodes.get(src_nid).map(|n| n.kind)
            && let Some(&arg) = arg_vals.get(index as usize)
            && let Some(&old_out) = ctx.module.node_outputs(src_nid).and_then(|o| o.first())
        {
            val_map.insert(old_out, ctx.batch.resolve(arg));
            continue;
        }
        ctx.clone_node(src_nid, dst_region, anchor, val_map);
    }
    ctx.drain();
}

/// Iteratively deep-clones `src_region` into a fresh region of `new_kind`.
pub(crate) fn clone_region_tree(
    batch: &mut RewriteBatch,
    module: &mut ZirModule,
    idx: &ModuleIndex,
    src_region: RegionId,
    new_kind: RegionKind,
    outer_map: &FxHashMap<ValueId, ValueId>,
) -> RegionId {
    let mut ctx = CloneCtx {
        batch,
        module,
        idx,
        worklist: Vec::new(),
        region_map: FxHashMap::default(),
    };
    let new_rid = ctx.queue_child_clone(src_region, new_kind, outer_map);
    ctx.drain();
    new_rid
}

/// Returns the source span of `nid` (or `EMPTY_SPAN` if out of bounds).
pub(crate) fn node_span(module: &ZirModule, nid: NodeId) -> Span {
    module
        .node_spans
        .get(nid.index())
        .copied()
        .unwrap_or(EMPTY_SPAN)
}

pub(crate) fn set_region_results(module: &mut ZirModule, rid: RegionId, results: Vec<ValueId>) {
    if let Some(reg) = module.regions.get_mut(rid) {
        reg.results = results;
    }
}

/// Iteratively checks whether `root` or any nested child region references any
/// value in `needles` as a node input or region result (`O(|subtree|)`).
pub(crate) fn region_tree_uses_any_set(
    module: &ZirModule,
    root: RegionId,
    needles: &FxHashSet<ValueId>,
) -> bool {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        if reg.results.iter().any(|v| needles.contains(v)) {
            return true;
        }
        for &nid in &reg.nodes {
            if module
                .node_inputs(nid)
                .unwrap_or(&[])
                .iter()
                .any(|v| needles.contains(v))
            {
                return true;
            }
            if let Some(node) = module.nodes.get(nid) {
                match node.kind {
                    NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => stack.push(body),
                    NodeKind::Gamma { branches } => {
                        stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                    }
                    NodeKind::ElseHandle {
                        body,
                        arms,
                        default_arm,
                    } => {
                        stack.push(body);
                        stack.extend(
                            module
                                .else_arms(arms)
                                .unwrap_or(&[])
                                .iter()
                                .map(|a| a.handler),
                        );
                        stack.extend(default_arm);
                    }
                    _ => {}
                }
            }
        }
    }
    false
}

/// Returns `true` iff `pred` is a 2-arg `(k, v) -> bool` lambda whose value
/// parameter (`params[1]`) is completely unused in its region tree.
pub(crate) fn is_key_only_binary_pred(
    module: &ZirModule,
    idx: &ModuleIndex,
    pred: ValueId,
) -> bool {
    let Some(NodeKind::Lambda {
        body,
        param_count: 2,
        result_count: 1,
    }) = idx
        .producer(pred)
        .and_then(|p| module.nodes.get(p))
        .map(|n| n.kind)
    else {
        return false;
    };
    module.regions.get(body).is_some_and(|reg| {
        let mut val_param = FxHashSet::default();
        if let Some(&p1) = reg.params.get(1) {
            val_param.insert(p1);
        }
        reg.params.len() >= 2
            && reg.results.len() == 1
            && !region_tree_uses_any_set(module, body, &val_param)
            && !reg.nodes.iter().any(|&nid| {
                matches!(
                    module.nodes.get(nid).map(|n| n.kind),
                    Some(NodeKind::LoadParam { index: 1 })
                )
            })
    })
}
