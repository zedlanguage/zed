//! `O(V + E)` RVSDG structural index and edit batch for independent fusion replay.

use zed_ds::Id;
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    ConstId, ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind, NodeRemapInfo, PrimOp, Region,
    RegionId, RegionKind, ValueDef, ValueId, ValueOrigin, ZirModule,
};

use super::purity_cache::VerifyPurityCache;

/// Fallback empty source span when a synthetic node carries no location.
pub(crate) const EMPTY_SPAN: Span = Span::new(FileId(0), BytePos(0), BytePos(0));

/// Read-only `O(V + E)` structural index built once over a validated [`ZirModule`].
pub(crate) struct VerifyIndex {
    pub(crate) value_producer: Vec<Option<NodeId>>,
    pub(crate) use_counts: Vec<u32>,
    pub(crate) remap_by_node: Vec<Option<usize>>,
    pub(crate) value_const: Vec<Option<ConstId>>,
    pub(crate) region_parent: Vec<Option<RegionId>>,
    pub(crate) node_pos: Vec<usize>,
    pub(crate) purity: VerifyPurityCache,
}

impl VerifyIndex {
    /// Builds a complete index in a single `O(V + E)` pass.
    pub(crate) fn build(module: &ZirModule) -> Self {
        let v_len = module.values.len();
        let mut value_producer = vec![None; v_len];
        let mut value_const = vec![None; v_len];
        for (vid, vdef) in module.values.iter_enumerated() {
            if let ValueOrigin::NodeOutput { node, .. } = vdef.origin {
                value_producer[vid.index()] = Some(node);
                if let Some(NodeKind::Const(cid)) = module.nodes.get(node).map(|n| n.kind) {
                    value_const[vid.index()] = Some(cid);
                }
            }
        }
        let mut use_counts = vec![0u32; v_len];
        let mut region_parent = vec![None; module.regions.len()];
        let mut node_pos = vec![0usize; module.nodes.len()];
        for (rid, reg) in module.regions.iter_enumerated() {
            for (pos, &nid) in reg.nodes.iter().enumerate() {
                node_pos[nid.index()] = pos;
                if let Some(node) = module.nodes.get(nid) {
                    record_child_parents(module, rid, node.kind, &mut region_parent);
                }
                for &inp in node_ins(module, nid) {
                    inc_use(&mut use_counts, inp);
                }
            }
            for &res in &reg.results {
                inc_use(&mut use_counts, res);
            }
        }
        count_keypath_uses(module, &mut use_counts);
        let mut remap_by_node = vec![None; module.nodes.len()];
        for (idx, info) in module.remaps.iter().enumerate() {
            remap_by_node[info.node.index()] = Some(idx);
        }
        let mut out = Self {
            value_producer,
            use_counts,
            remap_by_node,
            value_const,
            region_parent,
            node_pos,
            purity: VerifyPurityCache::empty(),
        };
        out.purity = VerifyPurityCache::build(module, &out);
        out
    }

    pub(crate) fn producer(&self, vid: ValueId) -> Option<NodeId> {
        self.value_producer.get(vid.index()).copied().flatten()
    }

    pub(crate) fn const_of<'a>(&self, module: &'a ZirModule, vid: ValueId) -> Option<&'a ConstVal> {
        let cid = self.value_const.get(vid.index()).copied().flatten()?;
        module.const_val(cid)
    }

    pub(crate) fn remap_of<'a>(
        &self,
        module: &'a ZirModule,
        nid: NodeId,
    ) -> Option<&'a NodeRemapInfo> {
        let idx = self.remap_by_node.get(nid.index()).copied().flatten()?;
        module.remaps.get(idx)
    }

    pub(crate) fn use_count(&self, vid: ValueId) -> u32 {
        self.use_counts.get(vid.index()).copied().unwrap_or(0)
    }

    pub(crate) fn is_single_use(&self, vid: ValueId) -> bool {
        self.use_count(vid) <= 1
    }

    pub(crate) fn is_in_region_subtree(&self, root: RegionId, target: RegionId) -> bool {
        let mut cur = Some(target);
        while let Some(rid) = cur {
            if rid == root {
                return true;
            }
            cur = self.region_parent.get(rid.index()).copied().flatten();
        }
        false
    }
}

fn inc_use(counts: &mut [u32], vid: ValueId) {
    if let Some(slot) = counts.get_mut(vid.index()) {
        *slot = slot.saturating_add(1);
    }
}

fn count_keypath_uses(module: &ZirModule, counts: &mut [u32]) {
    for kp in &module.keypaths {
        if let Some(src) = kp.source {
            inc_use(counts, src);
        }
        for step in kp.keypath.as_slice() {
            if let Some(dep) = step.dynamic_value() {
                inc_use(counts, dep);
            }
        }
    }
}

fn record_child_parents(
    module: &ZirModule,
    parent: RegionId,
    kind: NodeKind,
    region_parent: &mut [Option<RegionId>],
) {
    let mut children = Vec::new();
    collect_kind_children(module, kind, &mut children);
    for child in children {
        if let Some(slot) = region_parent.get_mut(child.index()) {
            *slot = Some(parent);
        }
    }
}

pub(crate) fn node_ins(module: &ZirModule, nid: NodeId) -> &[ValueId] {
    module.node_inputs(nid).unwrap_or(&[])
}

pub(crate) fn node_outs(module: &ZirModule, nid: NodeId) -> &[ValueId] {
    module.node_outputs(nid).unwrap_or(&[])
}

pub(crate) fn gamma_brs(module: &ZirModule, branches: IdSpan) -> &[RegionId] {
    module.gamma_branches(branches).unwrap_or(&[])
}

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

pub(crate) fn collect_child_regions(module: &ZirModule, nid: NodeId, out: &mut Vec<RegionId>) {
    if let Some(node) = module.nodes.get(nid) {
        collect_kind_children(module, node.kind, out);
    }
}

pub(crate) fn collect_kind_children(module: &ZirModule, kind: NodeKind, out: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => out.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            out.extend_from_slice(gamma_brs(module, branches));
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            out.push(body);
            out.extend(
                module
                    .else_arms(arms)
                    .unwrap_or(&[])
                    .iter()
                    .map(|a| a.handler),
            );
            out.extend(default_arm);
        }
        _ => {}
    }
}

/// Accumulated arena edits applied during one fusion replay step.
pub(crate) struct EditBatch {
    pub(crate) subst: Vec<Option<ValueId>>,
    pub(crate) dead_nodes: Vec<bool>,
    pub(crate) insert_before: Vec<(RegionId, NodeId, NodeId)>,
}

impl EditBatch {
    pub(crate) fn new(module: &ZirModule) -> Self {
        Self {
            subst: vec![None; module.values.len()],
            dead_nodes: vec![false; module.nodes.len()],
            insert_before: Vec::new(),
        }
    }

    pub(crate) fn is_dead(&self, nid: NodeId) -> bool {
        self.dead_nodes.get(nid.index()).copied().unwrap_or(false)
    }

    pub(crate) fn mark_dead(&mut self, nid: NodeId) {
        if let Some(slot) = self.dead_nodes.get_mut(nid.index()) {
            *slot = true;
        }
    }

    pub(crate) fn substitute(&mut self, old_vid: ValueId, new_vid: ValueId) {
        if old_vid != new_vid
            && let Some(slot) = self.subst.get_mut(old_vid.index())
        {
            *slot = Some(new_vid);
        }
    }

    pub(crate) fn resolve(&self, mut vid: ValueId) -> ValueId {
        let mut hops = 0usize;
        while let Some(next) = self.subst.get(vid.index()).copied().flatten() {
            if next == vid || hops > self.subst.len() {
                break;
            }
            vid = next;
            hops += 1;
        }
        vid
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "flat-arena RVSDG node emission needs region, anchor, kind, inputs, facts, and span"
    )]
    pub(crate) fn emit_node(
        &mut self,
        module: &mut ZirModule,
        region: RegionId,
        anchor: Option<NodeId>,
        kind: NodeKind,
        inputs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> (NodeId, Vec<ValueId>) {
        let in_start = u32::try_from(module.value_pool.len()).unwrap_or(u32::MAX);
        module.value_pool.extend_from_slice(inputs);
        let in_span = IdSpan::new(in_start, u32::try_from(inputs.len()).unwrap_or(0));

        let nid = NodeId(u32::try_from(module.nodes.len()).unwrap_or(u32::MAX));
        let out_start = u32::try_from(module.value_pool.len()).unwrap_or(u32::MAX);
        let mut outs = Vec::with_capacity(out_facts.len());
        for (i, fact) in out_facts.iter().enumerate() {
            let vid = module.values.push(ValueDef {
                region,
                origin: ValueOrigin::NodeOutput {
                    node: nid,
                    index: u32::try_from(i).unwrap_or(0),
                },
                name: None,
            });
            module.edge_facts.push(fact.clone());
            module.value_pool.push(vid);
            outs.push(vid);
        }
        let out_span = IdSpan::new(out_start, u32::try_from(outs.len()).unwrap_or(0));
        let pushed_nid = module.nodes.push(Node {
            kind,
            inputs: in_span,
            outputs: out_span,
            region,
        });
        module.node_spans.push(span);
        if self.dead_nodes.len() <= pushed_nid.index() {
            self.dead_nodes.resize(pushed_nid.index() + 1, false);
        }
        if self.subst.len() < module.values.len() {
            self.subst.resize(module.values.len(), None);
        }
        if let Some(anc) = anchor {
            self.insert_before.push((region, anc, pushed_nid));
        } else if let Some(reg) = module.regions.get_mut(region) {
            reg.nodes.push(pushed_nid);
        }
        (pushed_nid, outs)
    }

    pub(crate) fn emit_const(
        &mut self,
        module: &mut ZirModule,
        region: RegionId,
        anchor: Option<NodeId>,
        val: ConstVal,
        fact: EdgeFact,
        span: Span,
    ) -> (NodeId, ValueId) {
        let cid = module.consts.push(val);
        let (nid, outs) = self.emit_node(
            module,
            region,
            anchor,
            NodeKind::Const(cid),
            &[],
            &[fact],
            span,
        );
        (nid, outs[0])
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "single-output primitive emission mirrors ZIR builder signature"
    )]
    pub(crate) fn emit_prim(
        &mut self,
        module: &mut ZirModule,
        region: RegionId,
        anchor: Option<NodeId>,
        op: PrimOp,
        inputs: &[ValueId],
        fact: EdgeFact,
        span: Span,
    ) -> (NodeId, ValueId) {
        let (nid, outs) = self.emit_node(
            module,
            region,
            anchor,
            NodeKind::Prim(op),
            inputs,
            &[fact],
            span,
        );
        (nid, outs[0])
    }

    pub(crate) fn create_region(
        &mut self,
        module: &mut ZirModule,
        kind: RegionKind,
        param_facts: &[EdgeFact],
    ) -> (RegionId, Vec<ValueId>) {
        let rid = RegionId(u32::try_from(module.regions.len()).unwrap_or(u32::MAX));
        let mut params = Vec::with_capacity(param_facts.len());
        for (i, fact) in param_facts.iter().enumerate() {
            let vid = module.values.push(ValueDef {
                region: rid,
                origin: ValueOrigin::RegionParam {
                    region: rid,
                    index: u32::try_from(i).unwrap_or(0),
                },
                name: None,
            });
            module.edge_facts.push(fact.clone());
            params.push(vid);
        }
        let pushed_rid = module.regions.push(Region {
            kind,
            params: params.clone(),
            nodes: Vec::new(),
            results: Vec::new(),
        });
        if self.subst.len() < module.values.len() {
            self.subst.resize(module.values.len(), None);
        }
        (pushed_rid, params)
    }
}
