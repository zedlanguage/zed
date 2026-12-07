//! Strictly iterative `O(V + E)` RVSDG function cloner with stage-time
//! `TargetHasIntrinsic` constant folding and dead-`Gamma` branch pruning
//! (`R9-04b/target-intrinsics-rust`, `design/05-04 §5b.5`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_span::Span;
use zed_zir::{
    ConstVal, CpuTierSpec, EdgeFact, FuncDef, FuncId, IdSpan, Node, NodeId, NodeKind, PrimOp,
    Region, RegionId, ValueDef, ValueId, ValueOrigin, ZirError, ZirModule,
};

use super::clone_kind::{
    SideTableIndex, cap_u32, child_regions_of, clone_side_tables, eval_const_bool_prim, push_cap,
    push_const_bool, rebuild_kind_with_children,
};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct CloneSpecStats {
    pub(super) pruned_queries: usize,
    pub(super) pruned_gammas: usize,
}

struct CloneCtx<'a> {
    module: &'a mut ZirModule,
    side_idx: &'a mut SideTableIndex,
    tier: &'a CpuTierSpec,
    val_map: FastHashMap<ValueId, ValueId>,
    cloned_vals: Vec<(ValueId, ValueId)>,
    cloned_nodes: Vec<(NodeId, NodeId)>,
    region_map: FastHashMap<RegionId, RegionId>,
    cbools: FastHashMap<ValueId, bool>,
    stats: CloneSpecStats,
    first_err: Option<ZirError>,
}

impl<'a> CloneCtx<'a> {
    fn new(
        module: &'a mut ZirModule,
        side_idx: &'a mut SideTableIndex,
        tier: &'a CpuTierSpec,
    ) -> Self {
        Self {
            module,
            side_idx,
            tier,
            val_map: FastHashMap::default(),
            cloned_vals: Vec::new(),
            cloned_nodes: Vec::new(),
            region_map: FastHashMap::default(),
            cbools: FastHashMap::default(),
            stats: CloneSpecStats::default(),
            first_err: None,
        }
    }

    fn latch<T>(&mut self, res: Result<T, ZirError>, fallback: T) -> T {
        match res {
            Ok(v) => v,
            Err(e) => {
                if self.first_err.is_none() {
                    self.first_err = Some(e);
                }
                fallback
            }
        }
    }

    fn map_val(&self, v: ValueId) -> ValueId {
        self.val_map.get(&v).copied().unwrap_or(v)
    }

    fn alloc_val(
        &mut self,
        region: RegionId,
        origin: ValueOrigin,
        name: Option<SymId>,
        fact: EdgeFact,
    ) -> ValueId {
        let res = push_cap(
            &mut self.module.values,
            ValueDef {
                region,
                origin,
                name,
            },
            "values",
        );
        let vid = self.latch(res, ValueId(0));
        self.module.edge_facts.push(fact);
        vid
    }

    fn emit_node(
        &mut self,
        orig_nid: Option<NodeId>,
        dst_rid: RegionId,
        kind: NodeKind,
        mapped_ins: &[ValueId],
        orig_outs: &[ValueId],
        span: Span,
    ) {
        let in_start = self.latch(cap_u32(self.module.value_pool.len(), "value_pool"), 0);
        self.module.value_pool.extend_from_slice(mapped_ins);
        let in_len = self.latch(cap_u32(mapped_ins.len(), "value_pool"), 0);
        let in_span = IdSpan::new(in_start, in_len);
        let out_start = self.latch(cap_u32(self.module.value_pool.len(), "value_pool"), 0);
        let next_nid = NodeId(self.latch(cap_u32(self.module.nodes.len(), "nodes"), 0));
        for (i, &orig_out) in orig_outs.iter().enumerate() {
            let name = self.module.values.get(orig_out).and_then(|v| v.name);
            let fact = self
                .module
                .edge_fact(orig_out)
                .cloned()
                .unwrap_or_else(EdgeFact::unknown);
            let idx = self.latch(cap_u32(i, "values"), 0);
            let origin = ValueOrigin::NodeOutput {
                node: next_nid,
                index: idx,
            };
            let new_out = self.alloc_val(dst_rid, origin, name, fact);
            self.module.value_pool.push(new_out);
            self.val_map.insert(orig_out, new_out);
            self.cloned_vals.push((orig_out, new_out));
        }
        let out_len = self.latch(cap_u32(orig_outs.len(), "value_pool"), 0);
        let out_span = IdSpan::new(out_start, out_len);
        let res = push_cap(
            &mut self.module.nodes,
            Node {
                region: dst_rid,
                kind,
                inputs: in_span,
                outputs: out_span,
            },
            "nodes",
        );
        let nid = self.latch(res, NodeId(0));
        self.module.node_spans.push(span);
        if let Some(reg) = self.module.regions.get_mut(dst_rid) {
            reg.nodes.push(nid);
        }
        if let Some(src_nid) = orig_nid {
            self.cloned_nodes.push((src_nid, nid));
        }
    }

    fn record_const_bools(&mut self, orig_outs: &[ValueId], b: bool) {
        for &o in orig_outs {
            if let Some(&no) = self.val_map.get(&o) {
                self.cbools.insert(no, b);
            }
        }
    }

    fn emit_const_bool_node(
        &mut self,
        dst_rid: RegionId,
        b: bool,
        orig_outs: &[ValueId],
        span: Span,
    ) {
        let res = push_const_bool(self.module, self.side_idx, b);
        let cid = self.latch(res, zed_zir::ConstId(0));
        self.emit_node(None, dst_rid, NodeKind::Const(cid), &[], orig_outs, span);
        self.record_const_bools(orig_outs, b);
    }
}

enum CloneFrame {
    Step {
        src_rid: RegionId,
        dst_rid: RegionId,
        nodes: Vec<NodeId>,
        idx: usize,
        inline_outs: Option<Vec<ValueId>>,
    },
    FinishCompound {
        orig_nid: NodeId,
        dst_rid: RegionId,
        orig_kind: NodeKind,
        new_children: Vec<RegionId>,
        mapped_ins: Vec<ValueId>,
        orig_outs: Vec<ValueId>,
        span: Span,
    },
}

fn spawn_region(ctx: &mut CloneCtx<'_>, src_rid: RegionId) -> (RegionId, CloneFrame) {
    let src_reg = ctx.module.regions.get(src_rid).cloned().unwrap_or(Region {
        kind: zed_zir::RegionKind::Function,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let res = push_cap(
        &mut ctx.module.regions,
        Region {
            kind: src_reg.kind,
            params: Vec::with_capacity(src_reg.params.len()),
            nodes: Vec::with_capacity(src_reg.nodes.len()),
            results: Vec::new(),
        },
        "regions",
    );
    let dst_rid = ctx.latch(res, RegionId(0));
    ctx.region_map.insert(src_rid, dst_rid);
    let mut new_params = Vec::with_capacity(src_reg.params.len());
    for (i, &orig_p) in src_reg.params.iter().enumerate() {
        let name = ctx.module.values.get(orig_p).and_then(|v| v.name);
        let fact = ctx
            .module
            .edge_fact(orig_p)
            .cloned()
            .unwrap_or_else(EdgeFact::unknown);
        let idx = ctx.latch(cap_u32(i, "values"), 0);
        let origin = ValueOrigin::RegionParam {
            region: dst_rid,
            index: idx,
        };
        let np = ctx.alloc_val(dst_rid, origin, name, fact);
        ctx.val_map.insert(orig_p, np);
        ctx.cloned_vals.push((orig_p, np));
        new_params.push(np);
    }
    if let Some(reg) = ctx.module.regions.get_mut(dst_rid) {
        reg.params = new_params;
    }
    let fr = CloneFrame::Step {
        src_rid,
        dst_rid,
        nodes: src_reg.nodes,
        idx: 0,
        inline_outs: None,
    };
    (dst_rid, fr)
}

fn try_prune_const_gamma(
    ctx: &mut CloneCtx<'_>,
    dst_rid: RegionId,
    branches: IdSpan,
    mapped_ins: &[ValueId],
    orig_outs: Vec<ValueId>,
    stack: &mut Vec<CloneFrame>,
) -> bool {
    let brs = ctx.module.gamma_branches(branches).unwrap_or(&[]).to_vec();
    let (Some(&pred_v), true) = (mapped_ins.first(), brs.len() == 2) else {
        return false;
    };
    let Some(&b) = ctx.cbools.get(&pred_v) else {
        return false;
    };
    let live_rid = brs[usize::from(b)];
    let Some(live_reg) = ctx.module.regions.get(live_rid).cloned() else {
        return false;
    };
    for (&orig_p, &arg_v) in live_reg.params.iter().zip(mapped_ins.iter().skip(1)) {
        ctx.val_map.insert(orig_p, arg_v);
    }
    ctx.stats.pruned_gammas += 1;
    stack.push(CloneFrame::Step {
        src_rid: live_rid,
        dst_rid,
        nodes: live_reg.nodes,
        idx: 0,
        inline_outs: Some(orig_outs),
    });
    true
}

fn step_node(ctx: &mut CloneCtx<'_>, dst_rid: RegionId, nid: NodeId, stack: &mut Vec<CloneFrame>) {
    let Some(node) = ctx.module.nodes.get(nid).copied() else {
        return;
    };
    let span = ctx.module.node_span(nid).unwrap_or_else(Span::synthetic);
    let orig_ins = ctx.module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let orig_outs = ctx.module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let mapped_ins: Vec<ValueId> = orig_ins.iter().map(|&v| ctx.map_val(v)).collect();

    if let NodeKind::Prim(PrimOp::TargetHasIntrinsic(id)) = node.kind {
        let b = ctx.tier.supports_intrinsic(id);
        ctx.emit_const_bool_node(dst_rid, b, &orig_outs, span);
        ctx.stats.pruned_queries += 1;
        return;
    }
    if let NodeKind::Prim(op) = node.kind
        && let Some(b) = eval_const_bool_prim(ctx.module, op, &mapped_ins, &ctx.cbools)
    {
        ctx.emit_const_bool_node(dst_rid, b, &orig_outs, span);
        return;
    }
    if let NodeKind::Gamma { branches } = node.kind
        && try_prune_const_gamma(
            ctx,
            dst_rid,
            branches,
            &mapped_ins,
            orig_outs.clone(),
            stack,
        )
    {
        return;
    }
    let children = child_regions_of(ctx.module, node.kind);
    if !children.is_empty() {
        let mut new_children = Vec::with_capacity(children.len());
        let mut frames = Vec::with_capacity(children.len());
        for ch in children {
            let (nc, fr) = spawn_region(ctx, ch);
            new_children.push(nc);
            frames.push(fr);
        }
        stack.push(CloneFrame::FinishCompound {
            orig_nid: nid,
            dst_rid,
            orig_kind: node.kind,
            new_children,
            mapped_ins,
            orig_outs,
            span,
        });
        stack.extend(frames.into_iter().rev());
        return;
    }
    ctx.emit_node(Some(nid), dst_rid, node.kind, &mapped_ins, &orig_outs, span);
    if let NodeKind::Const(cid) = node.kind
        && let Some(ConstVal::Bool(b)) = ctx.module.const_val(cid).cloned()
    {
        ctx.record_const_bools(&orig_outs, b);
    }
}

fn clone_region_tree(ctx: &mut CloneCtx<'_>, src_root: RegionId) -> RegionId {
    let (dst_root, root_frame) = spawn_region(ctx, src_root);
    let mut stack = vec![root_frame];
    while let Some(frame) = stack.pop() {
        match frame {
            CloneFrame::Step {
                src_rid,
                dst_rid,
                nodes,
                idx,
                inline_outs,
            } if idx >= nodes.len() => {
                let src_res = ctx
                    .module
                    .regions
                    .get(src_rid)
                    .map_or_else(Vec::new, |r| r.results.clone());
                let mapped: Vec<ValueId> = src_res.iter().map(|&v| ctx.map_val(v)).collect();
                if let Some(g_outs) = inline_outs {
                    for (&go, &mv) in g_outs.iter().zip(mapped.iter()) {
                        ctx.val_map.insert(go, mv);
                        ctx.cloned_vals.push((go, mv));
                        if let Some(&cb) = ctx.cbools.get(&mv) {
                            ctx.cbools.insert(go, cb);
                        }
                    }
                } else if let Some(reg) = ctx.module.regions.get_mut(dst_rid) {
                    reg.results = mapped;
                }
            }
            CloneFrame::Step {
                src_rid,
                dst_rid,
                nodes,
                idx,
                inline_outs,
            } => {
                let nid = nodes[idx];
                stack.push(CloneFrame::Step {
                    src_rid,
                    dst_rid,
                    nodes,
                    idx: idx + 1,
                    inline_outs,
                });
                step_node(ctx, dst_rid, nid, &mut stack);
            }
            CloneFrame::FinishCompound {
                orig_nid,
                dst_rid,
                orig_kind,
                new_children,
                mapped_ins,
                orig_outs,
                span,
            } => {
                let kind = rebuild_kind_with_children(ctx.module, orig_kind, &new_children);
                ctx.emit_node(Some(orig_nid), dst_rid, kind, &mapped_ins, &orig_outs, span);
            }
        }
    }
    dst_root
}

fn clone_func_body(
    module: &mut ZirModule,
    side_idx: &mut SideTableIndex,
    body: RegionId,
    tier: &CpuTierSpec,
) -> Result<(RegionId, CloneSpecStats), ZirError> {
    let mut ctx = CloneCtx::new(module, side_idx, tier);
    let new_body = clone_region_tree(&mut ctx, body);
    if let Some(err) = ctx.first_err {
        return Err(err);
    }
    clone_side_tables(
        ctx.module,
        ctx.side_idx,
        &ctx.cloned_nodes,
        &ctx.region_map,
        &ctx.cloned_vals,
        &ctx.val_map,
    )?;
    Ok((new_body, ctx.stats))
}

fn require_func(module: &ZirModule, fid: FuncId) -> Result<FuncDef, ZirError> {
    module
        .funcs
        .get(fid)
        .copied()
        .ok_or(ZirError::FuncOutOfBounds {
            func: fid,
            count: module.funcs.len(),
        })
}

pub(super) fn clone_func_for_tier(
    module: &mut ZirModule,
    side_idx: &mut SideTableIndex,
    base_fid: FuncId,
    new_name: SymId,
    exported: bool,
    tier: &CpuTierSpec,
) -> Result<(FuncId, CloneSpecStats), ZirError> {
    let base = require_func(module, base_fid)?;
    let (new_body, stats) = clone_func_body(module, side_idx, base.body, tier)?;
    let fdef = FuncDef {
        name: new_name,
        body: new_body,
        exported,
        span: base.span,
    };
    Ok((push_cap(&mut module.funcs, fdef, "funcs")?, stats))
}

pub(super) fn specialize_func_body_in_place(
    module: &mut ZirModule,
    side_idx: &mut SideTableIndex,
    fid: FuncId,
    tier: &CpuTierSpec,
) -> Result<CloneSpecStats, ZirError> {
    let old_body = require_func(module, fid)?.body;
    let (new_body, stats) = clone_func_body(module, side_idx, old_body, tier)?;
    if let Some(f) = module.funcs.get_mut(fid) {
        f.body = new_body;
    }
    Ok(stats)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn clone_ctx_latches_first_error_and_handles_oob_gracefully() {
        let mut m = zed_zir::ModuleBuilder::new().finish();
        let mut sidx = SideTableIndex::build(&m);
        let tier = CpuTierSpec::baseline(zed_zir::TargetArch::X86_64);
        let mut ctx = CloneCtx::new(&mut m, &mut sidx, &tier);
        assert_eq!(ctx.latch(Ok(7usize), 0), 7);
        let _ = ctx.latch(Err(ZirError::CapacityOverflow { what: "a" }), 9usize);
        let _ = ctx.latch(Err(ZirError::CapacityOverflow { what: "b" }), 11usize);
        assert!(matches!(
            ctx.first_err,
            Some(ZirError::CapacityOverflow { what: "a" })
        ));
        let mut st = Vec::new();
        step_node(&mut ctx, RegionId(0), NodeId(99), &mut st);
        assert!(!try_prune_const_gamma(
            &mut ctx,
            RegionId(0),
            IdSpan::EMPTY,
            &[],
            vec![],
            &mut st
        ));
        assert!(require_func(&zed_zir::ModuleBuilder::new().finish(), FuncId(99)).is_err());
    }
}
