//! Strictly iterative RVSDG region inliner and lambda evaluator for fusion replay.

use zed_hash::FxHashMap;
use zed_span::Span;
use zed_zir::{
    AliasClass, EdgeFact, ElseArm, IdSpan, NodeId, NodeKind, RegionId, RegionKind, ValueId,
    ZirModule,
};

use super::index::{
    EditBatch, VerifyIndex, gamma_brs, node_ins, node_outs, node_span, set_region_results,
};

type CloneWork = (RegionId, RegionId, FxHashMap<ValueId, ValueId>);

struct CloneCtx<'a> {
    batch: &'a mut EditBatch,
    module: &'a mut ZirModule,
    idx: &'a VerifyIndex,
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
                self.clone_node(s_nid, d_rid, &mut vmap);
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
        val_map: &mut FxHashMap<ValueId, ValueId>,
    ) {
        let Some(src_node) = self.module.nodes.get(src_nid).copied() else {
            return;
        };
        if matches!(src_node.kind, NodeKind::Return) {
            return;
        }
        let span = node_span(self.module, src_nid);
        let inputs: Vec<ValueId> = node_ins(self.module, src_nid)
            .iter()
            .map(|&v| self.map_or_resolve(val_map, v))
            .collect();
        let old_outs = node_outs(self.module, src_nid).to_vec();
        let out_facts: Vec<EdgeFact> = old_outs.iter().map(|&v| self.remap_fact(v)).collect();
        let new_kind = self.prepare_cloned_kind(src_node.kind, val_map);
        let (new_nid, new_outs) = self.batch.emit_node(
            self.module,
            dst_region,
            None,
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
            } => NodeKind::Lambda {
                body: self.queue_child_clone(body, RegionKind::Lambda, val_map),
                param_count,
                result_count,
            },
            NodeKind::Theta { body } => NodeKind::Theta {
                body: self.queue_child_clone(body, RegionKind::ThetaBody, val_map),
            },
            NodeKind::Gamma { branches }
            | NodeKind::ParBool { branches, .. }
            | NodeKind::ParFork { branches, .. }
            | NodeKind::DagSchedule {
                chunks: branches, ..
            } => {
                let rkind = match kind {
                    NodeKind::ParBool { .. } => RegionKind::ParBoolBranch,
                    NodeKind::ParFork { .. } => RegionKind::ParForkBranch,
                    NodeKind::DagSchedule { .. } => RegionKind::DagChunk,
                    _ => RegionKind::GammaBranch,
                };
                let old_brs = gamma_brs(self.module, branches).to_vec();
                let start = u32::try_from(self.module.region_pool.len()).unwrap_or(u32::MAX);
                for br in old_brs {
                    let nbr = self.queue_child_clone(br, rkind, val_map);
                    self.module.region_pool.push(nbr);
                }
                let len = u32::try_from(self.module.region_pool.len())
                    .unwrap_or(0)
                    .saturating_sub(start);
                let span = IdSpan::new(start, len);
                match kind {
                    NodeKind::ParBool { op, full_scan, .. } => NodeKind::ParBool {
                        op,
                        full_scan,
                        branches: span,
                    },
                    NodeKind::ParFork {
                        join_mode,
                        fork_mode,
                        spec_arm_mask,
                        ..
                    } => NodeKind::ParFork {
                        join_mode,
                        fork_mode,
                        spec_arm_mask,
                        branches: span,
                    },
                    NodeKind::DagSchedule {
                        fork_mode,
                        schedule_idx,
                        ..
                    } => NodeKind::DagSchedule {
                        fork_mode,
                        schedule_idx,
                        chunks: span,
                    },
                    _ => NodeKind::Gamma { branches: span },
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

/// Iteratively clones a filtered subset of `src_region` into `dst_region`,
/// threading caller-owned `val_map` across nested regions.
#[expect(
    clippy::too_many_arguments,
    reason = "filtered region inliner threads batch, module, index, regions, args, extra map, skip list, and val_map"
)]
pub(crate) fn inline_region_filtered_with_map(
    batch: &mut EditBatch,
    module: &mut ZirModule,
    idx: &VerifyIndex,
    src_region: RegionId,
    dst_region: RegionId,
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
            && let Some(&old_out) = node_outs(ctx.module, src_nid).first()
        {
            val_map.insert(old_out, ctx.batch.resolve(arg));
            continue;
        }
        ctx.clone_node(src_nid, dst_region, val_map);
    }
    ctx.drain();
}

/// Iteratively clones a filtered subset of `src_region` into `dst_region` and
/// returns mapped values for `query_vals`.
#[expect(
    clippy::too_many_arguments,
    reason = "filtered region inliner needs batch, module, index, regions, args, extra map, skip list, and query values"
)]
pub(crate) fn inline_region_filtered(
    batch: &mut EditBatch,
    module: &mut ZirModule,
    idx: &VerifyIndex,
    src_region: RegionId,
    dst_region: RegionId,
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
        arg_vals,
        extra_map,
        skip_nodes,
        &mut val_map,
    );
    query_vals
        .iter()
        .map(|&v| lookup_mapped(&val_map, batch, v))
        .collect()
}

pub(crate) fn lookup_mapped(
    val_map: &FxHashMap<ValueId, ValueId>,
    batch: &EditBatch,
    v: ValueId,
) -> ValueId {
    match val_map.get(&v) {
        Some(&mv) => mv,
        None => batch.resolve(v),
    }
}

/// Evaluates a verified `Lambda` value `lam_val` on `args` inside `dst_region`,
/// inlining its body with explicit captures.
#[expect(
    clippy::too_many_arguments,
    reason = "lambda evaluator needs module, batch, index, destination region, callee, args, output fact, and span"
)]
pub(crate) fn eval_lambda_in_region(
    module: &mut ZirModule,
    batch: &mut EditBatch,
    idx: &VerifyIndex,
    dst_region: RegionId,
    lam_val: ValueId,
    args: &[ValueId],
    _out_fact: EdgeFact,
    _span: Span,
) -> ValueId {
    let resolved = batch.resolve(lam_val);
    if let Some(prod) = idx.producer(resolved)
        && let Some(NodeKind::Lambda {
            body,
            param_count,
            result_count: 1,
        }) = module.nodes.get(prod).map(|n| n.kind)
        && param_count as usize == args.len()
    {
        let captures = node_ins(module, prod).to_vec();
        let mut all_args = Vec::with_capacity(args.len() + captures.len());
        all_args.extend(args.iter().map(|&v| batch.resolve(v)));
        all_args.extend(captures.into_iter().map(|v| batch.resolve(v)));
        let src_results = module
            .regions
            .get(body)
            .map(|r| r.results.clone())
            .unwrap_or_default();
        let mapped = inline_region_filtered(
            batch,
            module,
            idx,
            body,
            dst_region,
            &all_args,
            &[],
            &[],
            &src_results,
        );
        if let Some(&v) = mapped.first() {
            return v;
        }
    }
    resolved
}
