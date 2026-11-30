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
    ApplyTarget, FuncId, IdSpan, NodeId, NodeKind, PortOp, PrimOp, RegionId, ValueId, ValueOrigin,
    ZirModule,
};
use crate::rc_liveness::ModuleLiveness;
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

/// Returns `true` when `op` stores its operands into a newly allocated heap object.
#[inline]
pub(crate) const fn prim_consumes_operands(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::TupleMake
            | PrimOp::ArrayMake
            | PrimOp::AtomWrap(_)
            | PrimOp::RecordMake
            | PrimOp::RecordWith(_)
    )
}

/// Infers Perceus [`OwnershipMode`] assignments across all functions, regions,
/// and nodes in `module` in `O(V + E)` time.
pub fn infer_borrows(
    module: &ZirModule,
    _liveness: &ModuleLiveness,
) -> Result<BorrowPlan, ZirError> {
    let mut ctx = BorrowCtx::new(module);
    ctx.collect_all()?;
    ctx.propagate();
    Ok(materialize_borrow_plan(module, &ctx.must_own))
}

struct BorrowCtx<'a> {
    module: &'a ZirModule,
    fixed_borrowed: BitSet,
    must_own: BitSet,
    stack: Vec<ValueId>,
    gb: DiGraphBuilder,
    siblings: Vec<ValueId>,
}

impl<'a> BorrowCtx<'a> {
    fn new(module: &'a ZirModule) -> Self {
        let v_count = module.values.len();
        Self {
            module,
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
        matches!(
            self.module.values.get(vid),
            Some(def) if def.region == rid && matches!(def.origin, ValueOrigin::RegionParam { .. })
        )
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
        let mut first: Option<ValueId> = None;
        let mut prev: Option<ValueId> = None;
        for &s in &self.siblings {
            if self.fixed_borrowed.contains(s.index()) {
                continue;
            }
            if first.is_none() {
                first = Some(s);
            }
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
            for &res in &region.results {
                if self.is_local_candidate(rid, res) {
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
            NodeKind::Prim(op) if prim_consumes_operands(op) => self.seed_local_inputs(rid, inputs),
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
            | NodeKind::Prim(_)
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
            for &br_id in br_ids {
                if let Some(&p) = self
                    .module
                    .regions
                    .get(br_id)
                    .and_then(|r| r.params.get(slot))
                {
                    self.siblings.push(p);
                }
            }
            let outer = self.is_local_candidate(rid, fwd).then_some(fwd);
            self.wire_siblings(outer);
        }
    }

    fn collect_else(&mut self, arms: IdSpan, default_arm: Option<RegionId>) {
        // Forwarded ElseHandle params are fixed Borrowed because `body` may raise
        // mid-execution into a handler receiving the exact same forwarded inputs;
        // only each handler's caught failure atom (`params[0]`) is Owned.
        let arm_slice = self.module.else_arms(arms).unwrap_or(&[]);
        for arm in arm_slice {
            if let Some(&atom_p) = self
                .module
                .regions
                .get(arm.handler)
                .and_then(|r| r.params.first())
            {
                self.seed(atom_p);
            }
        }
        if let Some(def_rid) = default_arm
            && let Some(&atom_p) = self
                .module
                .regions
                .get(def_rid)
                .and_then(|r| r.params.first())
        {
            self.seed(atom_p);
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

fn collect_fixed_borrowed(module: &ZirModule) -> BitSet {
    let mut fixed = BitSet::with_capacity(module.values.len());
    for (vid, _) in module.values.iter_enumerated() {
        if !value_needs_rc(module, vid) {
            fixed.insert(vid.index());
        }
    }
    for (_, node) in module.nodes.iter_enumerated() {
        match node.kind {
            NodeKind::Lambda {
                body, param_count, ..
            } => {
                if let Some(reg) = module.regions.get(body) {
                    for &cap_param in reg.params.iter().skip(param_count as usize) {
                        fixed.insert(cap_param.index());
                    }
                }
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                if let Some(reg) = module.regions.get(body) {
                    for &p in &reg.params {
                        fixed.insert(p.index());
                    }
                }
                for arm in module.else_arms(arms).unwrap_or(&[]) {
                    if let Some(reg) = module.regions.get(arm.handler) {
                        for &p in reg.params.iter().skip(1) {
                            fixed.insert(p.index());
                        }
                    }
                }
                if let Some(def_rid) = default_arm
                    && let Some(reg) = module.regions.get(def_rid)
                {
                    for &p in reg.params.iter().skip(1) {
                        fixed.insert(p.index());
                    }
                }
            }
            _ => {}
        }
    }
    fixed
}

fn materialize_borrow_plan(module: &ZirModule, must_own: &BitSet) -> BorrowPlan {
    let mut region_param_modes: DenseMap<RegionId, Vec<OwnershipMode>> =
        DenseMap::with_capacity(module.regions.len());
    for (rid, region) in module.regions.iter_enumerated() {
        let modes = region
            .params
            .iter()
            .map(|&p| mode_of(must_own.contains(p.index())))
            .collect();
        region_param_modes.insert(rid, modes);
    }

    let mut func_param_modes: DenseMap<FuncId, Vec<OwnershipMode>> =
        DenseMap::with_capacity(module.funcs.len());
    for (fid, func) in module.funcs.iter_enumerated() {
        let modes = region_param_modes
            .get(func.body)
            .cloned()
            .unwrap_or_default();
        func_param_modes.insert(fid, modes);
    }

    let mut node_input_modes: DenseMap<NodeId, Vec<OwnershipMode>> =
        DenseMap::with_capacity(module.nodes.len());
    for (nid, node) in module.nodes.iter_enumerated() {
        let inputs = module.node_inputs(nid).unwrap_or(&[]);
        let modes = compute_node_input_modes(module, node.kind, inputs, &region_param_modes);
        node_input_modes.insert(nid, modes);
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
    inputs
        .iter()
        .enumerate()
        .map(|(slot, &inp)| {
            if !value_needs_rc(module, inp) {
                return OwnershipMode::Borrowed;
            }
            match kind {
                NodeKind::Prim(op) => mode_of(prim_consumes_operands(op)),
                NodeKind::Lambda { .. } => OwnershipMode::Owned,
                NodeKind::Apply {
                    target: ApplyTarget::Direct(fid),
                } => module
                    .funcs
                    .get(fid)
                    .and_then(|f| region_param_modes.get(f.body))
                    .and_then(|m| m.get(slot))
                    .copied()
                    .unwrap_or(OwnershipMode::Owned),
                NodeKind::Apply {
                    target: ApplyTarget::Indirect,
                }
                | NodeKind::PortCall {
                    op: PortOp::Push | PortOp::Sync,
                    ..
                } => mode_of(slot > 0),
                NodeKind::Gamma { branches } => {
                    if slot == 0 {
                        OwnershipMode::Borrowed
                    } else {
                        let any_owned =
                            module
                                .gamma_branches(branches)
                                .unwrap_or(&[])
                                .iter()
                                .any(|&br| {
                                    region_param_modes
                                        .get(br)
                                        .and_then(|m| m.get(slot - 1))
                                        .copied()
                                        == Some(OwnershipMode::Owned)
                                });
                        mode_of(any_owned)
                    }
                }
                NodeKind::Theta { body } => region_param_modes
                    .get(body)
                    .and_then(|m| m.get(slot))
                    .copied()
                    .unwrap_or(OwnershipMode::Owned),
                NodeKind::Const(_)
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
