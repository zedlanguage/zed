//! `O(V + E)` RVSDG structural index and matched-site-gated replay accumulator.

use zed_ds::Id;
use zed_hash::{FxHashMap, FxHashSet};
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    AliasClass, ApplyTarget, ConstId, ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind,
    NodeRemapInfo, PrimOp, Region, RegionId, RegionKind, ValueDef, ValueId, ValueKeyPath,
    ValueOrigin, ZirModule, ZirType,
};

use crate::LinearProblem;

use super::purity_cache::{ReplayPurityCache, for_each_child_region};

/// Fallback empty source span when a synthetic node carries no source location.
pub(crate) const EMPTY_SPAN: Span = Span::new(FileId(0), BytePos(0), BytePos(0));

/// Placement target for emitting a new RVSDG node during replay.
#[derive(Clone, Copy)]
pub(crate) struct EmitSite {
    pub(crate) region: RegionId,
    pub(crate) anchor: Option<NodeId>,
    pub(crate) span: Span,
}

impl EmitSite {
    pub(crate) const fn before(region: RegionId, anchor: NodeId, span: Span) -> Self {
        Self {
            region,
            anchor: Some(anchor),
            span,
        }
    }

    pub(crate) const fn append(region: RegionId, span: Span) -> Self {
        Self {
            region,
            anchor: None,
            span,
        }
    }
}

/// Read-only `O(V + E)` structural index built once over `before` per step.
pub(crate) struct ReplayIndex {
    pub(crate) value_producer: Vec<Option<NodeId>>,
    pub(crate) use_counts: Vec<u32>,
    pub(crate) remap_by_node: Vec<Option<usize>>,
    pub(crate) keypath_by_value: Vec<Option<usize>>,
    pub(crate) value_const: Vec<Option<ConstId>>,
    pub(crate) region_parent: Vec<Option<RegionId>>,
    pub(crate) purity: ReplayPurityCache,
}

impl ReplayIndex {
    /// Builds a complete structural index in strictly `O(V + E)` iterative time.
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
        for (rid, reg) in module.regions.iter_enumerated() {
            for &nid in &reg.nodes {
                for_each_child_region(module, nid, |child| {
                    if let Some(slot) = region_parent.get_mut(child.index()) {
                        *slot = Some(rid);
                    }
                });
                let kind = module.nodes.get(nid).map(|n| n.kind);
                if matches!(kind, Some(NodeKind::Return)) {
                    continue;
                }
                if let Some(NodeKind::LoadParam { index }) = kind
                    && let Some(&param_vid) = reg.params.get(index as usize)
                {
                    inc_use(&mut use_counts, param_vid);
                }
                for &inp in module.node_inputs(nid).unwrap_or(&[]) {
                    inc_use(&mut use_counts, inp);
                }
            }
            for &res in &reg.results {
                inc_use(&mut use_counts, res);
            }
        }
        let keypath_by_value = index_keypaths(module, &mut use_counts);
        let mut remap_by_node = vec![None; module.nodes.len()];
        for (idx, info) in module.remaps.iter().enumerate() {
            if let Some(slot) = remap_by_node.get_mut(info.node.index()) {
                *slot = Some(idx);
            }
        }
        let mut out = Self {
            value_producer,
            use_counts,
            remap_by_node,
            keypath_by_value,
            value_const,
            region_parent,
            purity: ReplayPurityCache::empty(),
        };
        out.purity = ReplayPurityCache::build(module, &out);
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

    pub(crate) fn keypath_of<'a>(
        &self,
        module: &'a ZirModule,
        vid: ValueId,
    ) -> Option<&'a ValueKeyPath> {
        let idx = self.keypath_by_value.get(vid.index()).copied().flatten()?;
        module.keypaths.get(idx)
    }

    pub(crate) fn is_single_use(&self, vid: ValueId) -> bool {
        self.use_count(vid) <= 1
    }

    pub(crate) fn use_count(&self, vid: ValueId) -> u32 {
        self.use_counts.get(vid.index()).copied().unwrap_or(0)
    }
}

fn inc_use(counts: &mut [u32], vid: ValueId) {
    if let Some(slot) = counts.get_mut(vid.index()) {
        *slot = slot.saturating_add(1);
    }
}

fn index_keypaths(module: &ZirModule, counts: &mut [u32]) -> Vec<Option<usize>> {
    let mut by_val = vec![None; module.values.len()];
    for (idx, kp) in module.keypaths.iter().enumerate() {
        if let Some(slot) = by_val.get_mut(kp.value.index())
            && slot.is_none()
        {
            *slot = Some(idx);
        }
        if let Some(src) = kp.source {
            inc_use(counts, src);
        }
        for step in kp.keypath.as_slice() {
            if let Some(dep) = step.dynamic_value() {
                inc_use(counts, dep);
            }
        }
    }
    by_val
}

/// Sparse `O(|matched|)` single-step replay edit accumulator strictly gated by `step.matched`.
pub(crate) struct ReplayBatch {
    pub(crate) subst: FxHashMap<ValueId, ValueId>,
    pub(crate) subst_order: Vec<(ValueId, ValueId)>,
    pub(crate) dead_nodes: FxHashSet<NodeId>,
    pub(crate) dead_order: Vec<NodeId>,
    pub(crate) insert_before: Vec<(RegionId, NodeId, NodeId)>,
    pub(crate) emitted_nodes: Vec<NodeId>,
    pub(crate) created_regions: Vec<RegionId>,
    pub(crate) matched_compact: Vec<u32>,
    pub(crate) matched_nodes: Vec<NodeId>,
    pub(crate) matched_ranks: Vec<usize>,
    pub(crate) allowed_matched: FxHashSet<NodeId>,
    pub(crate) covered_matched: FxHashSet<NodeId>,
    pub(crate) required_linear: Vec<LinearProblem>,
    pub(crate) orig_remaps_len: usize,
    pub(crate) alias_downgraded: bool,
}

impl ReplayBatch {
    pub(crate) fn new(
        module: &ZirModule,
        matched_compact: Vec<u32>,
        matched_nodes: Vec<NodeId>,
        matched_ranks: Vec<usize>,
    ) -> Self {
        let mut allowed_matched = FxHashSet::default();
        allowed_matched.reserve(matched_nodes.len());
        for &nid in &matched_nodes {
            allowed_matched.insert(nid);
        }
        Self {
            subst: FxHashMap::default(),
            subst_order: Vec::new(),
            dead_nodes: FxHashSet::default(),
            dead_order: Vec::new(),
            insert_before: Vec::new(),
            emitted_nodes: Vec::new(),
            created_regions: Vec::new(),
            matched_compact,
            matched_nodes,
            matched_ranks,
            allowed_matched,
            covered_matched: FxHashSet::default(),
            required_linear: Vec::new(),
            orig_remaps_len: module.remaps.len(),
            alias_downgraded: false,
        }
    }

    pub(crate) fn is_dead(&self, nid: NodeId) -> bool {
        self.dead_nodes.contains(&nid)
    }

    pub(crate) fn is_allowed(&self, nid: NodeId) -> bool {
        self.allowed_matched.contains(&nid)
    }

    pub(crate) fn can_fire_one(&self, nid: NodeId) -> bool {
        !self.is_dead(nid) && self.is_allowed(nid)
    }

    pub(crate) fn can_fire_pair(&self, primary: NodeId, partner: NodeId) -> bool {
        self.can_fire_one(primary) && self.can_fire_one(partner)
    }

    pub(crate) fn mark_dead(&mut self, nid: NodeId) {
        if self.dead_nodes.insert(nid) {
            self.dead_order.push(nid);
        }
    }

    pub(crate) fn downgrade_unique(&mut self, module: &mut ZirModule, vid: ValueId) {
        if let Some(fact) = module.edge_facts.get_mut(vid.index())
            && matches!(fact.alias, AliasClass::Unique)
        {
            fact.alias = AliasClass::Shared;
            self.alias_downgraded = true;
        }
    }

    pub(crate) fn mark_covered(&mut self, nid: NodeId) {
        self.covered_matched.insert(nid);
    }

    pub(crate) fn mark_covered_pair(&mut self, primary: NodeId, partner: NodeId) {
        self.mark_covered(primary);
        self.mark_covered(partner);
    }

    pub(crate) fn require_linear(&mut self, problem: LinearProblem) {
        self.required_linear.push(problem);
    }

    pub(crate) fn first_uncovered(&self) -> Option<u32> {
        self.matched_compact
            .iter()
            .zip(self.matched_nodes.iter())
            .find_map(|(&compact, &phys)| {
                (!self.covered_matched.contains(&phys)).then_some(compact)
            })
    }

    pub(crate) fn substitute(&mut self, old_vid: ValueId, new_vid: ValueId) {
        if old_vid != new_vid {
            if self.subst.insert(old_vid, new_vid).is_none() {
                self.subst_order.push((old_vid, new_vid));
            } else if let Some(slot) = self.subst_order.iter_mut().find(|(k, _)| *k == old_vid) {
                slot.1 = new_vid;
            }
        }
    }

    pub(crate) fn resolve(&self, mut vid: ValueId) -> ValueId {
        let limit = self.subst.len();
        let mut hops = 0usize;
        while let Some(&next) = self.subst.get(&vid) {
            if next == vid || hops > limit {
                break;
            }
            vid = next;
            hops += 1;
        }
        vid
    }

    pub(crate) fn emit_node(
        &mut self,
        module: &mut ZirModule,
        site: EmitSite,
        kind: NodeKind,
        inputs: &[ValueId],
        out_facts: &[EdgeFact],
    ) -> (NodeId, Vec<ValueId>) {
        let in_start = u32::try_from(module.value_pool.len()).unwrap_or(u32::MAX);
        module.value_pool.extend_from_slice(inputs);
        let in_span = IdSpan::new(in_start, u32::try_from(inputs.len()).unwrap_or(0));

        let nid = NodeId(u32::try_from(module.nodes.len()).unwrap_or(u32::MAX));
        let out_start = u32::try_from(module.value_pool.len()).unwrap_or(u32::MAX);
        let mut outs = Vec::with_capacity(out_facts.len());
        for (i, fact) in out_facts.iter().enumerate() {
            let vid = module.values.push(ValueDef {
                region: site.region,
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
            region: site.region,
        });
        module.node_spans.push(site.span);
        self.emitted_nodes.push(pushed_nid);
        if let Some(anc) = site.anchor {
            self.insert_before.push((site.region, anc, pushed_nid));
        } else if let Some(reg) = module.regions.get_mut(site.region) {
            reg.nodes.push(pushed_nid);
        }
        (pushed_nid, outs)
    }

    pub(crate) fn emit_const(
        &mut self,
        module: &mut ZirModule,
        site: EmitSite,
        val: ConstVal,
        fact: EdgeFact,
    ) -> (NodeId, ValueId) {
        let cid = module.consts.push(val);
        let (nid, outs) = self.emit_node(module, site, NodeKind::Const(cid), &[], &[fact]);
        (nid, outs[0])
    }

    pub(crate) fn emit_prim(
        &mut self,
        module: &mut ZirModule,
        site: EmitSite,
        op: PrimOp,
        inputs: &[ValueId],
        fact: EdgeFact,
    ) -> (NodeId, ValueId) {
        let (nid, outs) = self.emit_node(module, site, NodeKind::Prim(op), inputs, &[fact]);
        (nid, outs[0])
    }

    pub(crate) fn emit_apply_indirect(
        &mut self,
        module: &mut ZirModule,
        site: EmitSite,
        callee_and_args: &[ValueId],
        out_fact: EdgeFact,
    ) -> (NodeId, ValueId) {
        let (nid, outs) = self.emit_node(
            module,
            site,
            NodeKind::Apply {
                target: ApplyTarget::Indirect,
            },
            callee_and_args,
            &[out_fact],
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
        self.created_regions.push(pushed_rid);
        (pushed_rid, params)
    }

    pub(crate) fn emit_lambda(
        &mut self,
        module: &mut ZirModule,
        site: EmitSite,
        body: RegionId,
        captures: &[ValueId],
        sig: (Vec<ZirType>, Vec<ZirType>),
    ) -> (NodeId, ValueId) {
        let (param_tys, result_tys) = sig;
        let param_count = u32::try_from(param_tys.len()).unwrap_or(0);
        let result_count = u32::try_from(result_tys.len()).unwrap_or(0);
        let fact = EdgeFact::typed(ZirType::Function {
            params: param_tys,
            results: result_tys,
        });
        let (nid, outs) = self.emit_node(
            module,
            site,
            NodeKind::Lambda {
                body,
                param_count,
                result_count,
            },
            captures,
            &[fact],
        );
        (nid, outs[0])
    }
}

pub(crate) fn collect_prim_nodes(
    module: &ZirModule,
    batch: &ReplayBatch,
    op: PrimOp,
) -> Vec<(RegionId, NodeId)> {
    let mut out = Vec::new();
    for &nid in &batch.matched_nodes {
        if let Some(node) = module.nodes.get(nid)
            && node.kind == NodeKind::Prim(op)
        {
            out.push((node.region, nid));
        }
    }
    out
}

pub(crate) fn collect_theta_nodes(
    module: &ZirModule,
    batch: &ReplayBatch,
) -> Vec<(RegionId, NodeId, RegionId)> {
    let mut out = Vec::new();
    for &nid in &batch.matched_nodes {
        if let Some(node) = module.nodes.get(nid)
            && let NodeKind::Theta { body } = node.kind
        {
            out.push((node.region, nid, body));
        }
    }
    out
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
