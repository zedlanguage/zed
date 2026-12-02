//! `O(V + E)` RVSDG analysis index and rewrite batch accumulator.

use zed_ds::Id;
use zed_span::Span;
use zed_verify::{AlgebraLawId, LinearWitness};
use zed_zir::{
    ApplyTarget, ConstId, ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind, NodeRemapInfo,
    PrimOp, Region, RegionId, RegionKind, ValueDef, ValueId, ValueOrigin, ZirModule, ZirType,
};

use super::{LawWitness, LawWitnessDetail};

/// Operation presence bitmask constants for `O(1)` law fast-skipping.
pub(crate) mod op_mask {
    pub(crate) const REINDEX: u64 = 1 << 0;
    pub(crate) const DISCARD: u64 = 1 << 1;
    pub(crate) const GROUP: u64 = 1 << 2;
    pub(crate) const PREFIX_SCAN: u64 = 1 << 3;
    pub(crate) const THETA: u64 = 1 << 4;
    pub(crate) const GAMMA: u64 = 1 << 5;
    pub(crate) const ELSE_HANDLE: u64 = 1 << 6;
    pub(crate) const PORT_CALL: u64 = 1 << 7;
    pub(crate) const LOOKUP: u64 = 1 << 8;
    pub(crate) const COLL_LEN: u64 = 1 << 9;
    pub(crate) const UNION: u64 = 1 << 10;
    pub(crate) const JOIN: u64 = 1 << 11;
    pub(crate) const SEQ_SORT: u64 = 1 << 12;
    pub(crate) const ATOM: u64 = 1 << 13;
}

/// Read-only `O(V + E)` structural index built once before each rewrite sweep.
pub(crate) struct ModuleIndex {
    pub(crate) value_producer: Vec<Option<NodeId>>,
    pub(crate) use_counts: Vec<u32>,
    pub(crate) remap_by_node: Vec<Option<usize>>,
    pub(crate) value_const: Vec<Option<ConstId>>,
    pub(crate) region_parent: Vec<Option<RegionId>>,
    pub(crate) op_mask: u64,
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
                    record_child_parents(module, rid, node.kind, &mut region_parent);
                }
                for &inp in module.node_inputs(nid).unwrap_or(&[]) {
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
            if let Some(slot) = remap_by_node.get_mut(info.node.index()) {
                *slot = Some(idx);
            }
        }
        Self {
            value_producer,
            use_counts,
            remap_by_node,
            value_const,
            region_parent,
            op_mask,
        }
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

    pub(crate) fn is_single_use(&self, vid: ValueId) -> bool {
        self.use_counts.get(vid.index()).copied().unwrap_or(0) <= 1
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

fn classify_node_mask(module: &ZirModule, kind: NodeKind) -> u64 {
    use op_mask as m;
    match kind {
        NodeKind::Const(cid) => {
            if matches!(module.const_val(cid), Some(ConstVal::Atom(_))) {
                m::ATOM
            } else {
                0
            }
        }
        NodeKind::Theta { .. } => m::THETA,
        NodeKind::Gamma { .. } => m::GAMMA,
        NodeKind::ElseHandle { .. } => m::ELSE_HANDLE,
        NodeKind::PortCall { .. } => m::PORT_CALL,
        NodeKind::Prim(op) => match op {
            PrimOp::Reindex => m::REINDEX,
            PrimOp::Discard => m::DISCARD,
            PrimOp::Group => m::GROUP,
            PrimOp::PrefixScan => m::PREFIX_SCAN,
            PrimOp::MapGet | PrimOp::ArrayGet | PrimOp::RangeGet => m::LOOKUP,
            PrimOp::ArrayLen | PrimOp::MapLen | PrimOp::SetLen | PrimOp::RangeLen => m::COLL_LEN,
            PrimOp::ArrayConcat | PrimOp::SeqConcat | PrimOp::SetUnion => m::UNION,
            PrimOp::Join3 | PrimOp::JoinDiff | PrimOp::JoinNWay => m::JOIN,
            PrimOp::SeqSort => m::SEQ_SORT,
            PrimOp::AtomWrap(_) => m::ATOM,
            _ => 0,
        },
        _ => 0,
    }
}

fn record_child_parents(
    module: &ZirModule,
    parent: RegionId,
    kind: NodeKind,
    region_parent: &mut [Option<RegionId>],
) {
    let mut set = |child: RegionId| {
        if let Some(slot) = region_parent.get_mut(child.index()) {
            *slot = Some(parent);
        }
    };
    match kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => set(body),
        NodeKind::Gamma { branches } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                set(br);
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            set(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                set(arm.handler);
            }
            if let Some(def) = default_arm {
                set(def);
            }
        }
        _ => {}
    }
}

/// Accumulated edits produced during a single `O(V + E)` law sweep.
pub(crate) struct RewriteBatch {
    pub(crate) subst: Vec<Option<ValueId>>,
    pub(crate) dead_nodes: Vec<bool>,
    pub(crate) insert_before: Vec<(RegionId, NodeId, NodeId)>,
    pub(crate) matched: Vec<u32>,
    pub(crate) witnesses: Vec<LawWitness>,
    pub(crate) side_witness: Option<LinearWitness>,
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
            remaining_budget,
            budget_hit: false,
            orig_node_count: module.nodes.len(),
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

    pub(crate) fn emit_apply_indirect(
        &mut self,
        module: &mut ZirModule,
        region: RegionId,
        anchor: Option<NodeId>,
        callee_and_args: &[ValueId],
        out_fact: EdgeFact,
        span: Span,
    ) -> (NodeId, ValueId) {
        let (nid, outs) = self.emit_node(
            module,
            region,
            anchor,
            NodeKind::Apply {
                target: ApplyTarget::Indirect,
            },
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
