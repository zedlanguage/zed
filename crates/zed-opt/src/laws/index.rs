//! `O(V + E)` RVSDG analysis index and rewrite batch accumulator.

use zed_ds::Id;
use zed_span::Span;
use zed_verify::{AlgebraLawId, LinearWitness};
use zed_zir::{
    AliasClass, ApplyTarget, ConstId, ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind,
    NodeRemapInfo, PrimOp, Region, RegionId, RegionKind, ValueDef, ValueId, ValueKeyPath,
    ValueOrigin, ZirModule, ZirType,
};

pub(crate) use super::purity_cache::op_mask;
use super::purity_cache::{PurityCache, classify_node_mask, for_each_child_region};
use super::{LawWitness, LawWitnessDetail};

/// Read-only `O(V + E)` structural index built once before each rewrite sweep.
pub(crate) struct ModuleIndex {
    pub(crate) value_producer: Vec<Option<NodeId>>,
    pub(crate) use_counts: Vec<u32>,
    pub(crate) remap_by_node: Vec<Option<usize>>,
    pub(crate) keypath_by_value: Vec<Option<usize>>,
    pub(crate) value_const: Vec<Option<ConstId>>,
    pub(crate) region_parent: Vec<Option<RegionId>>,
    pub(crate) op_mask: u64,
    pub(crate) purity: PurityCache,
}

impl ModuleIndex {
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
        let mut op_mask = 0u64;
        let mut region_parent = vec![None; module.regions.len()];
        for (rid, reg) in module.regions.iter_enumerated() {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    op_mask |= classify_node_mask(module, node.kind);
                    for_each_child_region(module, nid, |child| {
                        if let Some(slot) = region_parent.get_mut(child.index()) {
                            *slot = Some(rid);
                        }
                    });
                    if matches!(node.kind, NodeKind::Return) {
                        continue;
                    }
                    if let NodeKind::LoadParam { index } = node.kind
                        && let Some(&param_vid) = reg.params.get(index as usize)
                    {
                        inc_use(&mut use_counts, param_vid);
                    }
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
            op_mask,
            purity: PurityCache::empty(),
        };
        out.purity = PurityCache::build(module, &out);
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
        self.use_counts.get(vid.index()).copied().unwrap_or(0) <= 1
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

/// Accumulated edits produced during a single `O(V + E)` law sweep.
pub(crate) struct RewriteBatch {
    pub(crate) subst: Vec<Option<ValueId>>,
    pub(crate) dead_nodes: Vec<bool>,
    pub(crate) insert_before: Vec<(RegionId, NodeId, NodeId)>,
    pub(crate) matched: Vec<u32>,
    pub(crate) witnesses: Vec<LawWitness>,
    pub(crate) side_witness: Option<LinearWitness>,
    pub(crate) deferred_linear: bool,
    pub(crate) remaining_budget: usize,
    pub(crate) budget_hit: bool,
    pub(crate) orig_node_count: usize,
}

impl RewriteBatch {
    pub(crate) fn new(module: &ZirModule, remaining_budget: usize) -> Self {
        Self {
            subst: vec![None; module.values.len()],
            dead_nodes: vec![false; module.nodes.len()],
            insert_before: Vec::new(),
            matched: Vec::new(),
            witnesses: Vec::new(),
            side_witness: None,
            deferred_linear: false,
            remaining_budget,
            budget_hit: false,
            orig_node_count: module.nodes.len(),
        }
    }

    /// Returns `true` iff `lw` agrees with this batch's single step-level linear
    /// witness (setting `deferred_linear` when a distinct obligation must be
    /// emitted as a separate step so every step obligation is 100% discharged).
    pub(crate) fn can_accept_linear(&mut self, lw: &LinearWitness) -> bool {
        match &self.side_witness {
            None => true,
            Some(existing) if existing.problem == lw.problem => true,
            Some(_) => {
                self.deferred_linear = true;
                false
            }
        }
    }

    pub(crate) const fn has_budget(&self) -> bool {
        self.remaining_budget > 0
    }

    pub(crate) fn can_visit(&mut self, nid: NodeId) -> bool {
        if self.remaining_budget == 0 {
            self.budget_hit = true;
            return false;
        }
        !self.is_dead(nid)
    }

    pub(crate) fn is_dead(&self, nid: NodeId) -> bool {
        self.dead_nodes.get(nid.index()).copied().unwrap_or(false)
    }

    pub(crate) fn mark_dead(&mut self, nid: NodeId) {
        if let Some(slot) = self.dead_nodes.get_mut(nid.index()) {
            *slot = true;
        }
    }

    pub(crate) fn downgrade_unique(&mut self, module: &mut ZirModule, vid: ValueId) {
        if let Some(fact) = module.edge_facts.get_mut(vid.index())
            && matches!(fact.alias, AliasClass::Unique)
        {
            fact.alias = AliasClass::Shared;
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

    pub(crate) fn record_fire(
        &mut self,
        nid: NodeId,
        law: AlgebraLawId,
        detail: LawWitnessDetail,
        linear: Option<LinearWitness>,
    ) {
        self.remaining_budget = self.remaining_budget.saturating_sub(1);
        if nid.index() < self.orig_node_count {
            self.matched.push(nid.0);
        }
        if self.side_witness.is_none()
            && let Some(ref lw) = linear
        {
            self.side_witness = Some(lw.clone());
        }
        self.witnesses.push(LawWitness {
            law,
            detail,
            linear,
        });
    }

    pub(crate) fn add_matched(&mut self, nid: NodeId) {
        if nid.index() < self.orig_node_count {
            self.matched.push(nid.0);
        }
    }

    pub(crate) fn insert_before(&mut self, region: RegionId, anchor: NodeId, new_nid: NodeId) {
        self.insert_before.push((region, anchor, new_nid));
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
            self.insert_before(region, anc, pushed_nid);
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
        let (_, outs) = self.emit_node(
            module,
            region,
            anchor,
            NodeKind::Const(cid),
            &[],
            &[fact],
            span,
        );
        (self.last_nid(module), outs[0])
    }

    fn last_nid(&self, module: &ZirModule) -> NodeId {
        NodeId(u32::try_from(module.nodes.len().saturating_sub(1)).unwrap_or(0))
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

    pub(crate) fn emit_apply_indirect(
        &mut self,
        module: &mut ZirModule,
        region: RegionId,
        anchor: Option<NodeId>,
        callee_and_args: &[ValueId],
        out_fact: EdgeFact,
        span: Span,
    ) -> (NodeId, ValueId) {
        let kind = NodeKind::Apply {
            target: ApplyTarget::Indirect,
        };
        let (nid, outs) = self.emit_node(
            module,
            region,
            anchor,
            kind,
            callee_and_args,
            &[out_fact],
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

    #[expect(
        clippy::too_many_arguments,
        reason = "lambda emission attaches typed Function EdgeFact and arity counts"
    )]
    pub(crate) fn emit_lambda(
        &mut self,
        module: &mut ZirModule,
        region: RegionId,
        anchor: Option<NodeId>,
        body: RegionId,
        captures: &[ValueId],
        param_tys: Vec<ZirType>,
        result_tys: Vec<ZirType>,
        span: Span,
    ) -> (NodeId, ValueId) {
        let param_count = u32::try_from(param_tys.len()).unwrap_or(0);
        let result_count = u32::try_from(result_tys.len()).unwrap_or(0);
        let fact = EdgeFact::typed(ZirType::Function {
            params: param_tys,
            results: result_tys,
        });
        let (nid, outs) = self.emit_node(
            module,
            region,
            anchor,
            NodeKind::Lambda {
                body,
                param_count,
                result_count,
            },
            captures,
            &[fact],
            span,
        );
        (nid, outs[0])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;
    use zed_zir::{ModuleBuilder, ParamSpec};

    #[test]
    fn load_param_increments_param_use_count() -> Result<(), zed_zir::ZirError> {
        let (mut i, mut b) = (Interner::new(), ModuleBuilder::new());
        let (sp, f) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
        let (fid, r, ps) =
            b.begin_function(i.intern("lp"), &[ParamSpec::new(f.clone())], true, sp)?;
        b.set_entry(fid);
        let (_, lp) = b.emit_load_param(r, 0, f.clone(), sp)?;
        let (_, s) = b.emit_prim(r, PrimOp::Add, &[ps[0], lp], f, sp)?;
        b.set_region_results(r, &[s])?;
        let idx = ModuleIndex::build(&b.finish());
        assert_eq!(idx.use_counts[ps[0].index()], 2);
        assert!(!idx.is_single_use(ps[0]));
        Ok(())
    }
}
