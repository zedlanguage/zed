//! Monotone `O(V + E)` closure value-flow, escape detection, and saturated
//! tail-call classification over a validated [`ZirModule`].

use zed_ds::{BitSet, DenseMap, Id};

use crate::contify::{ContifySkipReason, LambdaInfo, TailCallSite, rid_idx};
use crate::contify_hierarchy::{
    RegionHierarchy, build_region_hierarchy, classify_calls, discover_lambdas,
    for_each_dynamic_patch_val,
};
use crate::error::ZirError;
use crate::ir::{
    ApplyTarget, NodeId, NodeKind, RegionId, RegionKind, ValueId, ValueOrigin, ZirModule,
};
use crate::rc_liveness::{ModuleLiveness, analyze_liveness};
use crate::validate::for_each_child_region;

/// Monotone lattice tracking whether an SSA [`ValueId`] flows from one known local `Lambda`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ValFlow {
    /// No value has flowed in yet.
    None,
    /// Every observed flow is this exact local `Lambda` index.
    Lambda(u32),
    /// Multiple lambdas or a non-lambda value flows here.
    Many,
}

impl ValFlow {
    fn merge(self, other: Self) -> Self {
        match (self, other) {
            (Self::None, x) | (x, Self::None) => x,
            (Self::Lambda(a), Self::Lambda(b)) if a == b => Self::Lambda(a),
            _ => Self::Many,
        }
    }
}

/// Complete output of Stage 1 (region hierarchy, liveness, closure flow, and tail calls).
pub(crate) struct FlowAnalysis {
    pub(crate) hierarchy: RegionHierarchy,
    pub(crate) liveness: ModuleLiveness,
    pub(crate) lambdas: Vec<LambdaInfo>,
    pub(crate) lambda_by_node: DenseMap<NodeId, u32>,
    pub(crate) val_flow: Vec<ValFlow>,
    pub(crate) skip_reason: Vec<Option<ContifySkipReason>>,
    pub(crate) tail_calls: Vec<TailCallSite>,
}

/// Runs Stage 1 discovery, liveness, region hierarchy + LCA, and monotone `O(V + E)` flow analysis.
pub(crate) fn analyze_flow(module: &ZirModule) -> Result<FlowAnalysis, ZirError> {
    let (lambdas, lambda_by_node) = discover_lambdas(module)?;
    let liveness = analyze_liveness(module)?;
    let hierarchy = build_region_hierarchy(module, &lambda_by_node, &liveness)?;
    if lambdas.is_empty() {
        return Ok(FlowAnalysis {
            hierarchy,
            liveness,
            lambdas,
            lambda_by_node,
            val_flow: Vec::new(),
            skip_reason: Vec::new(),
            tail_calls: Vec::new(),
        });
    }
    let uses = build_value_uses(module);
    let mut state = FlowState::new(module, &lambdas, &uses);
    state.solve(module, &lambdas, &lambda_by_node, &uses);
    let (val_flow, esc) = (state.val_flow, state.escaped);
    let (skip_reason, tail_calls) = classify_calls(module, &hierarchy, &lambdas, &val_flow, &esc);
    Ok(FlowAnalysis {
        hierarchy,
        liveness,
        lambdas,
        lambda_by_node,
        val_flow,
        skip_reason,
        tail_calls,
    })
}

#[derive(Clone, Copy)]
enum ValUse {
    NodeInput { node: NodeId, slot: u32 },
    RegionResult { region: RegionId, slot: u32 },
}

struct UseGraph {
    offsets: Vec<u32>,
    uses: Vec<ValUse>,
    has_parent: BitSet,
    load_params: Vec<Vec<(ValueId, u32)>>,
}

impl UseGraph {
    fn uses_of(&self, v: ValueId) -> &[ValUse] {
        let i = v.index();
        let s = self.offsets[i] as usize;
        let e = self.offsets[i + 1] as usize;
        &self.uses[s..e]
    }
}

fn build_value_uses(module: &ZirModule) -> UseGraph {
    let v_count = module.values.len();
    let mut counts = vec![0u32; v_count];
    let mut has_parent = BitSet::with_capacity(module.regions.len());
    let mut load_params = vec![Vec::new(); module.regions.len()];

    for (rid, region) in module.regions.iter_enumerated() {
        for &nid in &region.nodes {
            for &inp in module.node_inputs(nid).unwrap_or(&[]) {
                counts[inp.index()] = counts[inp.index()].saturating_add(1);
            }
            if let Some(node) = module.nodes.get(nid) {
                if let NodeKind::LoadParam { index } = node.kind
                    && let Some(&out) = module.node_outputs(nid).and_then(|o| o.first())
                {
                    load_params[rid_idx(rid)].push((out, index));
                }
                let _ = for_each_child_region(module, node.kind, |child, _| {
                    has_parent.insert(rid_idx(child));
                    Ok(())
                });
            }
        }
        for &res in &region.results {
            counts[res.index()] = counts[res.index()].saturating_add(1);
        }
    }

    let mut offsets = vec![0u32; v_count + 1];
    for i in 0..v_count {
        offsets[i + 1] = offsets[i].saturating_add(counts[i]);
    }
    let mut cursor = offsets[..v_count].to_vec();
    let dummy_use = ValUse::NodeInput {
        node: NodeId(0),
        slot: 0,
    };
    let mut uses = vec![dummy_use; offsets[v_count] as usize];

    for (rid, region) in module.regions.iter_enumerated() {
        for &nid in &region.nodes {
            for (slot, &inp) in module.node_inputs(nid).unwrap_or(&[]).iter().enumerate() {
                let pos = cursor[inp.index()] as usize;
                cursor[inp.index()] += 1;
                uses[pos] = ValUse::NodeInput {
                    node: nid,
                    slot: u32::try_from(slot).unwrap_or(u32::MAX),
                };
            }
        }
        for (r_slot, &res) in region.results.iter().enumerate() {
            let pos = cursor[res.index()] as usize;
            cursor[res.index()] += 1;
            uses[pos] = ValUse::RegionResult {
                region: rid,
                slot: u32::try_from(r_slot).unwrap_or(u32::MAX),
            };
        }
    }

    UseGraph {
        offsets,
        uses,
        has_parent,
        load_params,
    }
}

struct FlowState {
    val_flow: Vec<ValFlow>,
    escaped: Vec<bool>,
    worklist: Vec<ValueId>,
    in_queue: BitSet,
    escape_queue: Vec<u32>,
}

impl FlowState {
    fn new(module: &ZirModule, lambdas: &[LambdaInfo], uses: &UseGraph) -> Self {
        let mut st = Self {
            val_flow: vec![ValFlow::None; module.values.len()],
            escaped: vec![false; lambdas.len()],
            worklist: Vec::new(),
            in_queue: BitSet::with_capacity(module.values.len()),
            escape_queue: Vec::new(),
        };
        for lam in lambdas {
            st.set_flow(lam.output_val, ValFlow::Lambda(lam.idx));
        }
        for (rid, region) in module.regions.iter_enumerated() {
            let seeds_all = !uses.has_parent.contains(rid_idx(rid))
                || matches!(
                    region.kind,
                    RegionKind::ParBoolBranch | RegionKind::ParForkBranch | RegionKind::DagChunk
                );
            if seeds_all {
                for &p in &region.params {
                    st.set_flow(p, ValFlow::Many);
                }
            } else if region.kind == RegionKind::ElseHandler
                && let Some(&caught) = region.params.first()
            {
                st.set_flow(caught, ValFlow::Many);
            }
        }
        for (nid, node) in module.nodes.iter_enumerated() {
            if !matches!(
                node.kind,
                NodeKind::Lambda { .. } | NodeKind::LoadParam { .. }
            ) {
                for &out in module.node_outputs(nid).unwrap_or(&[]) {
                    st.set_flow(out, ValFlow::Many);
                }
            }
        }
        for_each_dynamic_patch_val(module, |v| {
            if let Some(&fl) = st.val_flow.get(v.index()) {
                st.escape_if_lambda(fl);
            }
        });
        st
    }

    fn set_flow(&mut self, vid: ValueId, incoming: ValFlow) {
        let prev = self.val_flow[vid.index()];
        let next = prev.merge(incoming);
        if next == ValFlow::Many {
            if let ValFlow::Lambda(a) = prev {
                self.mark_escaped(a);
            }
            if let ValFlow::Lambda(b) = incoming {
                self.mark_escaped(b);
            }
        }
        if next == prev {
            return;
        }
        self.val_flow[vid.index()] = next;
        if self.in_queue.insert(vid.index()) {
            self.worklist.push(vid);
        }
    }

    fn mark_escaped(&mut self, lam_idx: u32) {
        if !self.escaped[lam_idx as usize] {
            self.escaped[lam_idx as usize] = true;
            self.escape_queue.push(lam_idx);
        }
    }

    fn solve(
        &mut self,
        module: &ZirModule,
        lambdas: &[LambdaInfo],
        lambda_by_node: &DenseMap<NodeId, u32>,
        uses: &UseGraph,
    ) {
        while !self.worklist.is_empty() || !self.escape_queue.is_empty() {
            while let Some(lam_idx) = self.escape_queue.pop() {
                self.propagate_escape(module, &lambdas[lam_idx as usize]);
            }
            while let Some(vid) = self.worklist.pop() {
                self.in_queue.remove(vid.index());
                let cur = self.val_flow[vid.index()];
                self.propagate_value(module, lambdas, lambda_by_node, uses, vid, cur);
            }
        }
    }

    fn propagate_escape(&mut self, module: &ZirModule, lam: &LambdaInfo) {
        if let Some(body) = module.regions.get(lam.body) {
            for &p in body.params.iter().take(lam.param_count as usize) {
                self.set_flow(p, ValFlow::Many);
            }
        }
        for &cap in module.node_inputs(lam.node).unwrap_or(&[]) {
            if let ValFlow::Lambda(c_idx) = self.val_flow[cap.index()] {
                self.mark_escaped(c_idx);
            }
        }
    }

    fn propagate_value(
        &mut self,
        module: &ZirModule,
        lambdas: &[LambdaInfo],
        lambda_by_node: &DenseMap<NodeId, u32>,
        uses: &UseGraph,
        vid: ValueId,
        cur: ValFlow,
    ) {
        if let Some(def) = module.values.get(vid)
            && let ValueOrigin::RegionParam { region, index } = def.origin
        {
            for &(out_vid, lp_idx) in &uses.load_params[rid_idx(region)] {
                if lp_idx == index {
                    self.set_flow(out_vid, cur);
                }
            }
        }
        for &u in uses.uses_of(vid) {
            match u {
                ValUse::RegionResult { region, slot } => {
                    if let ValFlow::Lambda(idx) = cur {
                        self.mark_escaped(idx);
                    }
                    if slot >= 1
                        && let Some(reg) = module.regions.get(region)
                        && reg.kind == RegionKind::ThetaBody
                        && let Some(&p) = reg.params.get(slot as usize - 1)
                    {
                        self.set_flow(p, cur);
                    }
                }
                ValUse::NodeInput { node, slot } => {
                    self.propagate_node_input(module, lambdas, lambda_by_node, (node, slot), cur);
                }
            }
        }
    }

    fn propagate_node_input(
        &mut self,
        module: &ZirModule,
        lambdas: &[LambdaInfo],
        lambda_by_node: &DenseMap<NodeId, u32>,
        (node_id, raw_slot): (NodeId, u32),
        cur: ValFlow,
    ) {
        let slot = raw_slot as usize;
        let Some(node) = module.nodes.get(node_id) else {
            return;
        };
        match node.kind {
            NodeKind::Lambda {
                body, param_count, ..
            } => {
                if let Some(&p) = module
                    .regions
                    .get(body)
                    .and_then(|r| r.params.get(param_count as usize + slot))
                {
                    self.set_flow(p, cur);
                }
                if let Some(&parent_lam) = lambda_by_node.get(node_id)
                    && self.escaped[parent_lam as usize]
                    && let ValFlow::Lambda(c_idx) = cur
                {
                    self.mark_escaped(c_idx);
                }
            }
            NodeKind::Gamma { branches } => {
                if slot == 0 {
                    self.escape_if_lambda(cur);
                } else {
                    for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                        if let Some(&p) =
                            module.regions.get(br).and_then(|r| r.params.get(slot - 1))
                        {
                            self.set_flow(p, cur);
                        }
                    }
                }
            }
            NodeKind::Theta { body } => {
                if let Some(&p) = module.regions.get(body).and_then(|r| r.params.get(slot)) {
                    self.set_flow(p, cur);
                }
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => self.propagate_else_input(module, body, arms, default_arm, slot, cur),
            NodeKind::Apply {
                target: ApplyTarget::Indirect,
            } => self.propagate_indirect_apply(module, lambdas, node_id, slot, cur),
            NodeKind::Const(_)
            | NodeKind::Prim(_)
            | NodeKind::ParBool { .. }
            | NodeKind::ParFork { .. }
            | NodeKind::DagSchedule { .. }
            | NodeKind::Apply {
                target: ApplyTarget::Direct(_),
            }
            | NodeKind::PortCall { .. }
            | NodeKind::LoadParam { .. }
            | NodeKind::Return => self.escape_if_lambda(cur),
        }
    }

    fn propagate_else_input(
        &mut self,
        module: &ZirModule,
        body: crate::RegionId,
        arms: crate::IdSpan,
        default_arm: Option<crate::RegionId>,
        slot: usize,
        cur: ValFlow,
    ) {
        if let Some(&p) = module.regions.get(body).and_then(|r| r.params.get(slot)) {
            self.set_flow(p, cur);
        }
        for arm in module.else_arms(arms).unwrap_or(&[]) {
            if let Some(&p) = module
                .regions
                .get(arm.handler)
                .and_then(|r| r.params.get(slot + 1))
            {
                self.set_flow(p, cur);
            }
        }
        if let Some(def) = default_arm
            && let Some(&p) = module.regions.get(def).and_then(|r| r.params.get(slot + 1))
        {
            self.set_flow(p, cur);
        }
    }

    fn escape_if_lambda(&mut self, cur: ValFlow) {
        if let ValFlow::Lambda(idx) = cur {
            self.mark_escaped(idx);
        }
    }

    fn propagate_indirect_apply(
        &mut self,
        module: &ZirModule,
        lambdas: &[LambdaInfo],
        node_id: NodeId,
        slot: usize,
        cur: ValFlow,
    ) {
        let inputs = module.node_inputs(node_id).unwrap_or(&[]);
        let Some(&callee_vid) = inputs.first() else {
            return;
        };
        let callee_flow = self.val_flow[callee_vid.index()];
        if slot == 0 {
            self.propagate_apply_callee(module, lambdas, inputs, callee_flow);
            return;
        }
        match callee_flow {
            ValFlow::Lambda(t_idx) => {
                let target = &lambdas[t_idx as usize];
                if inputs.len().saturating_sub(1) == target.param_count as usize
                    && let Some(&p) = module
                        .regions
                        .get(target.body)
                        .and_then(|r| r.params.get(slot - 1))
                {
                    self.set_flow(p, cur);
                } else {
                    self.escape_if_lambda(cur);
                }
            }
            ValFlow::Many => self.escape_if_lambda(cur),
            ValFlow::None => {}
        }
    }

    fn propagate_apply_callee(
        &mut self,
        module: &ZirModule,
        lambdas: &[LambdaInfo],
        inputs: &[ValueId],
        callee_flow: ValFlow,
    ) {
        match callee_flow {
            ValFlow::Lambda(t_idx) => {
                let target = &lambdas[t_idx as usize];
                if inputs.len().saturating_sub(1) != target.param_count as usize {
                    self.mark_escaped(t_idx);
                    for &arg in &inputs[1..] {
                        self.escape_if_lambda(self.val_flow[arg.index()]);
                    }
                    return;
                }
                if let Some(body) = module.regions.get(target.body) {
                    for (k, &arg) in inputs[1..].iter().enumerate() {
                        if let Some(&p) = body.params.get(k) {
                            self.set_flow(p, self.val_flow[arg.index()]);
                        }
                    }
                }
            }
            ValFlow::Many => {
                for &arg in &inputs[1..] {
                    self.escape_if_lambda(self.val_flow[arg.index()]);
                }
            }
            ValFlow::None => {}
        }
    }
}
