//! Interprocedural and intra-region Perceus borrow inference in `O(V + E)`.
//!
//! Reference: A. Reinking, N. Xie, L. de Moura, and D. Leijen, "Perceus:
//! Garbage Free Reference Counting with Reuse", PLDI 2021,
//! DOI: `10.1145/3453483.3454032` (checked 2026-11-29): Section 2.4.
//!
//! Infers [`OwnershipMode::Borrowed`] vs [`OwnershipMode::Owned`] for every
//! top-level function parameter, nested region parameter, and node operand slot
//! via a single monotone reverse-dependency propagation over a flat CSR graph
//! (`zed_ds::DiGraph`), avoiding quadratic per-call rescans.

use zed_ds::{BitSet, DenseMap, DiGraphBuilder, Id, NodeId as DsNodeId};

use crate::error::ZirError;
use crate::facts::EdgeFact;
use crate::ir::{
    ApplyTarget, FuncId, IdSpan, NodeId, NodeKind, PortOp, RegionId, ValueId, ValueOrigin,
    ZirModule,
};
use crate::prim_meta::prim_consumes_slot;
use crate::rc_liveness::{LastUseSite, ModuleLiveness, analyze_liveness};
use crate::rc_plan::OwnershipMode;

/// Inferred Perceus ownership modes for every function, region, and node slot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BorrowPlan {
    /// Inferred parameter ownership modes per top-level [`FuncId`].
    pub func_param_modes: DenseMap<FuncId, Vec<OwnershipMode>>,
    /// Inferred parameter ownership modes per [`RegionId`].
    pub region_param_modes: DenseMap<RegionId, Vec<OwnershipMode>>,
    /// Inferred operand ownership modes per [`NodeId`], aligned 1-to-1 with `node_inputs`.
    pub node_input_modes: DenseMap<NodeId, Vec<OwnershipMode>>,
}

impl BorrowPlan {
    /// Returns inferred parameter modes for `func`.
    #[must_use]
    pub fn func_params(&self, func: FuncId) -> &[OwnershipMode] {
        self.func_param_modes.get(func).map_or(&[], Vec::as_slice)
    }
    /// Returns inferred parameter modes for `region`.
    #[must_use]
    pub fn region_params(&self, region: RegionId) -> &[OwnershipMode] {
        self.region_param_modes
            .get(region)
            .map_or(&[], Vec::as_slice)
    }
    /// Returns inferred input operand modes for `node`.
    #[must_use]
    pub fn node_inputs(&self, node: NodeId) -> &[OwnershipMode] {
        self.node_input_modes.get(node).map_or(&[], Vec::as_slice)
    }
}

/// Returns `true` when `value` carries a heap or mixed representation requiring RC.
#[inline]
pub(crate) fn value_needs_rc(module: &ZirModule, value: ValueId) -> bool {
    module.edge_fact(value).is_some_and(EdgeFact::needs_rc)
}

/// Infers Perceus [`OwnershipMode`] assignments across all functions, regions,
/// and nodes in `module` in `O(V + E)` time.
pub fn infer_borrows(module: &ZirModule) -> Result<BorrowPlan, ZirError> {
    let liveness = analyze_liveness(module)?;
    infer_borrows_with_liveness(module, &liveness)
}

/// Infers Perceus [`OwnershipMode`] assignments reusing a precomputed [`ModuleLiveness`].
pub(crate) fn infer_borrows_with_liveness(
    module: &ZirModule,
    liveness: &ModuleLiveness,
) -> Result<BorrowPlan, ZirError> {
    let mut ctx = BorrowCtx::new(module, liveness);
    ctx.collect_all()?;
    ctx.propagate();
    Ok(materialize_borrow_plan(module, &ctx.must_own))
}

struct BorrowCtx<'a> {
    module: &'a ZirModule,
    liveness: &'a ModuleLiveness,
    root_ctrl_node: DenseMap<RegionId, Option<NodeId>>,
    fixed_borrowed: BitSet,
    must_own: BitSet,
    stack: Vec<ValueId>,
    gb: DiGraphBuilder,
    siblings: Vec<ValueId>,
}

impl<'a> BorrowCtx<'a> {
    fn new(module: &'a ZirModule, liveness: &'a ModuleLiveness) -> Self {
        let v_count = module.values.len();
        Self {
            module,
            liveness,
            root_ctrl_node: compute_root_ctrl_nodes(module, liveness),
            fixed_borrowed: collect_fixed_borrowed(module),
            must_own: BitSet::with_capacity(v_count),
            stack: Vec::new(),
            gb: DiGraphBuilder::with_nodes(v_count),
            siblings: Vec::new(),
        }
    }

    fn is_local_candidate(&self, rid: RegionId, vid: ValueId) -> bool {
        if self.fixed_borrowed.contains(vid.index()) {
            return false;
        }
        let Some(def) = self.module.values.get(vid) else {
            return false;
        };
        if !matches!(def.origin, ValueOrigin::RegionParam { .. }) {
            return false;
        }
        if def.region == rid {
            return true;
        }
        // Outer formal parameter reaching `rid` solely through `Gamma`/`ElseBody`
        // whose last use in its defining region is the enclosing control node.
        let Some(top_n) = self.root_ctrl_node.get(rid).copied().flatten() else {
            return false;
        };
        self.module
            .nodes
            .get(top_n)
            .is_some_and(|n| n.region == def.region)
            && matches!(
                self.liveness.last_use(vid),
                LastUseSite::Node { node, .. } if node == top_n
            )
            && !self
                .module
                .node_inputs(top_n)
                .is_some_and(|ins| ins.contains(&vid))
    }

    fn seed(&mut self, vid: ValueId) {
        if !self.fixed_borrowed.contains(vid.index()) && self.must_own.insert(vid.index()) {
            self.stack.push(vid);
        }
    }

    fn seed_local_inputs(&mut self, rid: RegionId, inputs: &[ValueId]) {
        for &inp in inputs {
            if self.is_local_candidate(rid, inp) {
                self.seed(inp);
            }
        }
    }

    fn wire_siblings(&mut self, outer_input: Option<ValueId>) {
        let (mut first, mut prev): (Option<ValueId>, Option<ValueId>) = (None, None);
        for &s in &self.siblings {
            if self.fixed_borrowed.contains(s.index()) {
                continue;
            }
            first = first.or(Some(s));
            if let Some(p) = prev {
                self.gb.add_edge(DsNodeId(p.0), DsNodeId(s.0));
            }
            prev = Some(s);
        }
        if let (Some(f), Some(last)) = (first, prev) {
            if f != last {
                self.gb.add_edge(DsNodeId(last.0), DsNodeId(f.0));
            }
            if let Some(inp) = outer_input {
                self.gb.add_edge(DsNodeId(f.0), DsNodeId(inp.0));
            }
        }
    }

    fn collect_all(&mut self) -> Result<(), ZirError> {
        for (rid, region) in self.module.regions.iter_enumerated() {
            let allow_outer_res = region.kind != crate::ir::RegionKind::ElseBody;
            for &res in &region.results {
                let local_res = self.module.values.get(res).is_some_and(|d| d.region == rid);
                if (local_res || allow_outer_res) && self.is_local_candidate(rid, res) {
                    self.seed(res);
                }
            }
            for &nid in &region.nodes {
                self.collect_node(rid, nid)?;
            }
        }
        Ok(())
    }

    fn collect_node(&mut self, rid: RegionId, nid: NodeId) -> Result<(), ZirError> {
        let node = self
            .module
            .nodes
            .get(nid)
            .ok_or(ZirError::NodeOutOfBounds {
                node: nid,
                count: self.module.nodes.len(),
            })?;
        let inputs = self.module.node_inputs(nid).unwrap_or(&[]);

        match node.kind {
            NodeKind::Prim(op) => {
                for (slot, &inp) in inputs.iter().enumerate() {
                    if prim_consumes_slot(op, slot) && self.is_local_candidate(rid, inp) {
                        self.seed(inp);
                    }
                }
            }
            NodeKind::Lambda {
                body, param_count, ..
            } => {
                if let Some(body_reg) = self.module.regions.get(body) {
                    for &p in body_reg.params.iter().take(param_count as usize) {
                        self.seed(p);
                    }
                }
                self.seed_local_inputs(rid, inputs);
            }
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            } => self.collect_direct_apply(rid, fid, inputs),
            NodeKind::Apply {
                target: ApplyTarget::Indirect,
            }
            | NodeKind::PortCall {
                op: PortOp::Push | PortOp::Sync,
                ..
            } => self.seed_local_inputs(rid, inputs.get(1..).unwrap_or(&[])),
            NodeKind::Gamma { branches } => self.collect_gamma(rid, branches, inputs),
            NodeKind::Theta { body } => {
                if let Some(body_reg) = self.module.regions.get(body) {
                    for &p in &body_reg.params {
                        self.seed(p);
                    }
                }
                self.seed_local_inputs(rid, inputs);
            }
            NodeKind::ElseHandle {
                arms, default_arm, ..
            } => self.collect_else(arms, default_arm),
            NodeKind::LoadParam { index } => {
                if let Some(&param_vid) = self
                    .module
                    .regions
                    .get(rid)
                    .and_then(|r| r.params.get(index as usize))
                {
                    self.seed(param_vid);
                }
            }
            NodeKind::Const(_)
            | NodeKind::ParBool { .. }
            | NodeKind::ParFork { .. }
            | NodeKind::DagSchedule { .. }
            | NodeKind::PortCall {
                op: PortOp::Read, ..
            }
            | NodeKind::Return => {}
        }
        Ok(())
    }

    fn collect_direct_apply(&mut self, rid: RegionId, fid: FuncId, inputs: &[ValueId]) {
        if let Some(func) = self.module.funcs.get(fid)
            && let Some(callee) = self.module.regions.get(func.body)
        {
            for (&inp, &param) in inputs.iter().zip(callee.params.iter()) {
                if !self.fixed_borrowed.contains(param.index()) && self.is_local_candidate(rid, inp)
                {
                    self.gb.add_edge(DsNodeId(param.0), DsNodeId(inp.0));
                }
            }
        }
    }

    fn collect_gamma(&mut self, rid: RegionId, branches: IdSpan, inputs: &[ValueId]) {
        let br_ids = self.module.gamma_branches(branches).unwrap_or(&[]);
        for (slot, &fwd) in inputs.iter().skip(1).enumerate() {
            self.siblings.clear();
            self.siblings.extend(
                br_ids
                    .iter()
                    .filter_map(|&br_id| self.module.regions.get(br_id)?.params.get(slot).copied()),
            );
            let outer = self.is_local_candidate(rid, fwd).then_some(fwd);
            self.wire_siblings(outer);
        }
    }

    fn collect_else(&mut self, arms: IdSpan, default_arm: Option<RegionId>) {
        // Forwarded ElseHandle params are fixed Borrowed; only caught failure atoms
        // (`params[0]`) start Owned.
        let handlers: Vec<RegionId> = self
            .module
            .else_arms(arms)
            .unwrap_or(&[])
            .iter()
            .map(|a| a.handler)
            .chain(default_arm)
            .collect();
        for rid in handlers {
            if let Some(&atom_p) = self.module.regions.get(rid).and_then(|r| r.params.first()) {
                self.seed(atom_p);
            }
        }
    }

    fn propagate(&mut self) {
        let dep_graph = std::mem::replace(&mut self.gb, DiGraphBuilder::with_nodes(0)).build();
        while let Some(u) = self.stack.pop() {
            for &v in dep_graph.successors(DsNodeId(u.0)) {
                let v_idx = v.index();
                if !self.fixed_borrowed.contains(v_idx) && self.must_own.insert(v_idx) {
                    self.stack.push(ValueId(v.0));
                }
            }
        }
    }
}

fn compute_root_ctrl_nodes(
    module: &ZirModule,
    liveness: &ModuleLiveness,
) -> DenseMap<RegionId, Option<NodeId>> {
    let mut map = DenseMap::with_capacity(module.regions.len());
    for (rid, _) in module.regions.iter_enumerated() {
        map.insert(rid, None);
    }
    for &rid in liveness.region_postorder.iter().rev() {
        let cur = map.get(rid).copied().flatten();
        for &nid in module.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            match module.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::Gamma { branches }) => {
                    let root_n = cur.or(Some(nid));
                    for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                        map.insert(br, root_n);
                    }
                }
                Some(NodeKind::ElseHandle { body, .. }) => {
                    map.insert(body, cur.or(Some(nid)));
                }
                _ => {}
            }
        }
    }
    map
}

fn collect_fixed_borrowed(module: &ZirModule) -> BitSet {
    let mut fixed = BitSet::with_capacity(module.values.len());
    for (vid, _) in module.values.iter_enumerated() {
        if !value_needs_rc(module, vid) {
            fixed.insert(vid.index());
        }
    }
    let mut fix_params = |rid: RegionId, skip: usize| {
        if let Some(reg) = module.regions.get(rid) {
            for &p in reg.params.iter().skip(skip) {
                fixed.insert(p.index());
            }
        }
    };
    for (_, node) in module.nodes.iter_enumerated() {
        match node.kind {
            NodeKind::Lambda {
                body, param_count, ..
            } => fix_params(body, param_count as usize),
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                fix_params(body, 0);
                for hr in module
                    .else_arms(arms)
                    .unwrap_or(&[])
                    .iter()
                    .map(|a| a.handler)
                    .chain(default_arm)
                {
                    fix_params(hr, 1);
                }
            }
            NodeKind::ParBool { branches, .. }
            | NodeKind::ParFork { branches, .. }
            | NodeKind::DagSchedule {
                chunks: branches, ..
            } => {
                for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                    fix_params(br, 0);
                }
            }
            _ => {}
        }
    }
    fixed
}

fn materialize_borrow_plan(module: &ZirModule, must_own: &BitSet) -> BorrowPlan {
    let mut region_param_modes = DenseMap::with_capacity(module.regions.len());
    for (rid, r) in module.regions.iter_enumerated() {
        let modes = r
            .params
            .iter()
            .map(|&p| mode_of(must_own.contains(p.index())))
            .collect();
        region_param_modes.insert(rid, modes);
    }
    let mut func_param_modes = DenseMap::with_capacity(module.funcs.len());
    for (fid, f) in module.funcs.iter_enumerated() {
        func_param_modes.insert(
            fid,
            region_param_modes.get(f.body).cloned().unwrap_or_default(),
        );
    }
    let mut node_input_modes = DenseMap::with_capacity(module.nodes.len());
    for (nid, node) in module.nodes.iter_enumerated() {
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        node_input_modes.insert(
            nid,
            compute_node_input_modes(module, node.kind, ins, &region_param_modes),
        );
    }
    BorrowPlan {
        func_param_modes,
        region_param_modes,
        node_input_modes,
    }
}

fn compute_node_input_modes(
    module: &ZirModule,
    kind: NodeKind,
    inputs: &[ValueId],
    region_param_modes: &DenseMap<RegionId, Vec<OwnershipMode>>,
) -> Vec<OwnershipMode> {
    let reg_mode = |rid: RegionId, slot: usize| -> Option<OwnershipMode> {
        region_param_modes
            .get(rid)
            .and_then(|m| m.get(slot))
            .copied()
    };
    inputs
        .iter()
        .enumerate()
        .map(|(slot, &inp)| {
            if !value_needs_rc(module, inp) {
                return OwnershipMode::Borrowed;
            }
            match kind {
                NodeKind::Prim(op) => mode_of(prim_consumes_slot(op, slot)),
                NodeKind::Lambda { .. } => OwnershipMode::Owned,
                NodeKind::Apply {
                    target: ApplyTarget::Direct(fid),
                } => module
                    .funcs
                    .get(fid)
                    .and_then(|f| reg_mode(f.body, slot))
                    .unwrap_or(OwnershipMode::Owned),
                NodeKind::Apply {
                    target: ApplyTarget::Indirect,
                }
                | NodeKind::PortCall {
                    op: PortOp::Push | PortOp::Sync,
                    ..
                } => mode_of(slot > 0),
                NodeKind::Gamma { branches } => {
                    let any_owned = slot > 0
                        && module
                            .gamma_branches(branches)
                            .unwrap_or(&[])
                            .iter()
                            .any(|&br| reg_mode(br, slot - 1) == Some(OwnershipMode::Owned));
                    mode_of(any_owned)
                }
                NodeKind::Theta { body } => reg_mode(body, slot).unwrap_or(OwnershipMode::Owned),
                NodeKind::Const(_)
                | NodeKind::ParBool { .. }
                | NodeKind::ParFork { .. }
                | NodeKind::DagSchedule { .. }
                | NodeKind::ElseHandle { .. }
                | NodeKind::PortCall {
                    op: PortOp::Read, ..
                }
                | NodeKind::LoadParam { .. }
                | NodeKind::Return => OwnershipMode::Borrowed,
            }
        })
        .collect()
}

#[inline]
const fn mode_of(owned: bool) -> OwnershipMode {
    if owned {
        OwnershipMode::Owned
    } else {
        OwnershipMode::Borrowed
    }
}
