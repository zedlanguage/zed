//! `O(V + E)` interprocedural bottom-up SCC + monotone CSR worklist share analysis.
//!
//! Constructs a flat CSR constraint graph (`zed_ds::DiGraph`) over all [`ValueId`]s
//! in a validated [`ZirModule`], seeds all parallel/channel/closure roots, solves
//! the exact least fixpoint in one linear traversal (each vertex flips
//! `Local -> MaybeShared` at most once — zero arbitrary iteration caps), and
//! materializes per-function summaries in bottom-up Tarjan SCC order.

use zed_ds::{DenseMap, DiGraphBuilder, Id, NodeId as DsNodeId};

use crate::ir::{
    ApplyTarget, FuncId, NodeId, NodeKind, PortOp, PrimOp, RegionId, ValueId, ZirModule,
};
use crate::share::{FuncShareSummary, ShareError, ShareMode, SharePlan, ShareRoots};
use crate::share_graph::{RegionShareMeta, build_region_share_meta, crosses_parallel_boundary};
use crate::share_lift::LambdaLift;
use crate::share_prim::{prim_slot_aliases, value_may_hold_payload_atom};
use crate::share_promote::collect_required_promote_sites;
use crate::validate::validate_module;

/// Runs `O(V + E)` static thread-escape and share-point analysis over `module`.
pub fn analyze_share(module: &ZirModule, roots: &ShareRoots) -> Result<SharePlan, ShareError> {
    validate_module(module)?;
    roots.validate(module)?;

    let meta = build_region_share_meta(module, roots);
    let mut solver = ShareSolver::new(module, roots, &meta);
    solver.seed_roots();
    solver.collect_constraints();
    let modes = solver.solve_monotone();
    Ok(materialize_plan(module, roots, &meta, &modes))
}

struct ShareSolver<'a> {
    module: &'a ZirModule,
    roots: &'a ShareRoots,
    meta: &'a RegionShareMeta,
    lift: LambdaLift,
    value_count: usize,
    gb: DiGraphBuilder,
    modes: Vec<ShareMode>,
    worklist: Vec<usize>,
}

impl<'a> ShareSolver<'a> {
    fn new(module: &'a ZirModule, roots: &'a ShareRoots, meta: &'a RegionShareMeta) -> Self {
        let value_count = module.values.len();
        let lift = LambdaLift::build(meta, value_count);
        let total_nodes = lift.total_nodes;
        let mut gb = DiGraphBuilder::with_nodes(total_nodes);
        for &(src, dst) in &lift.edges {
            gb.add_edge(DsNodeId(src), DsNodeId(dst));
        }
        Self {
            module,
            roots,
            meta,
            lift,
            value_count,
            gb,
            modes: vec![ShareMode::Local; total_nodes],
            worklist: Vec::new(),
        }
    }

    #[inline]
    fn seed(&mut self, v: ValueId) {
        let idx = v.index();
        if idx < self.modes.len() && self.modes[idx].is_local() {
            self.modes[idx] = ShareMode::MaybeShared;
            self.worklist.push(idx);
        }
    }

    #[inline]
    fn link_dir(&mut self, from: ValueId, to: ValueId) {
        if from != to && from.index() < self.modes.len() && to.index() < self.modes.len() {
            self.gb.add_edge(DsNodeId(from.0), DsNodeId(to.0));
        }
    }

    #[inline]
    fn link_bi(&mut self, a: ValueId, b: ValueId) {
        self.link_dir(a, b);
        self.link_dir(b, a);
    }

    fn seed_roots(&mut self) {
        for &v in &self.roots.shared_values {
            self.seed(v);
        }
        for (fid, func) in self.module.funcs.iter_enumerated() {
            if self
                .meta
                .func_is_parallel_entry
                .get(fid.index())
                .copied()
                .unwrap_or(false)
            {
                self.seed_region_boundary(func.body);
            }
        }
        for &rid in &self.roots.parallel_regions {
            self.seed_region_boundary(rid);
        }
        for &nid in &self.roots.parallel_nodes {
            for &v in self.module.node_inputs(nid).unwrap_or(&[]) {
                self.seed(v);
            }
            for &v in self.module.node_outputs(nid).unwrap_or(&[]) {
                self.seed(v);
            }
        }
    }

    fn seed_region_boundary(&mut self, rid: RegionId) {
        if let Some(region) = self.module.regions.get(rid) {
            for &p in &region.params {
                self.seed(p);
            }
            for &r in &region.results {
                self.seed(r);
            }
        }
    }

    fn collect_constraints(&mut self) {
        for (nid, node) in self.module.nodes.iter_enumerated() {
            let rid = node.region;
            let inputs = self.module.node_inputs(nid).unwrap_or(&[]);
            let outputs = self.module.node_outputs(nid).unwrap_or(&[]);
            if !matches!(node.kind, NodeKind::Return) {
                for &inp in inputs {
                    self.wire_outer_ref(rid, inp);
                }
            }
            self.wire_node(nid, rid, node.kind, inputs, outputs);
        }
        for (rid, region) in self.module.regions.iter_enumerated() {
            for &res in &region.results {
                self.wire_outer_ref(rid, res);
            }
        }
    }

    fn wire_outer_ref(&mut self, rid: RegionId, val: ValueId) {
        if crosses_parallel_boundary(self.module, self.meta, rid, val) {
            self.seed(val);
        }
        if let Some((lam_idx, delta)) = self.meta.crossed_lambda_span(self.module, rid, val) {
            let dst = DsNodeId(val.0);
            let gb = &mut self.gb;
            self.lift.for_each_source(self.meta, lam_idx, delta, |src| {
                if src != val.0 {
                    gb.add_edge(DsNodeId(src), dst);
                }
            });
        }
    }

    fn wire_node(
        &mut self,
        nid: NodeId,
        rid: RegionId,
        kind: NodeKind,
        inputs: &[ValueId],
        outputs: &[ValueId],
    ) {
        match kind {
            NodeKind::Prim(op) => self.wire_prim(rid, op, inputs, outputs),
            NodeKind::LoadParam { index } => {
                if let Some(&param) = self
                    .module
                    .regions
                    .get(rid)
                    .and_then(|r| r.params.get(index as usize))
                    && let Some(&out) = outputs.first()
                {
                    self.link_bi(param, out);
                }
            }
            NodeKind::Lambda {
                body, param_count, ..
            } => self.wire_lambda(body, param_count as usize, inputs, outputs),
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            } => self.wire_direct_apply(fid, inputs, outputs),
            NodeKind::Apply {
                target: ApplyTarget::Indirect,
            } => self.wire_indirect_apply(inputs, outputs),
            NodeKind::Gamma { branches } => self.wire_gamma(branches, inputs, outputs),
            NodeKind::Theta { body } => self.wire_theta(body, inputs, outputs),
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => self.wire_else_handle(nid, rid, body, arms, default_arm, inputs, outputs),
            NodeKind::PortCall { op, .. } => self.wire_port_call(op, inputs, outputs),
            NodeKind::Const(_) | NodeKind::Return => {}
        }
    }

    fn wire_prim(&mut self, rid: RegionId, op: PrimOp, inputs: &[ValueId], outputs: &[ValueId]) {
        for &out in outputs.iter().take(1) {
            for (slot, &inp) in inputs.iter().enumerate() {
                if prim_slot_aliases(self.module, op, inputs, out, slot) {
                    self.link_bi(inp, out);
                }
            }
            if matches!(op, PrimOp::AtomWrap(_))
                && let Some(eh_nid) = self.meta.enclosing_else.get(rid.index()).copied().flatten()
                && let Some(hub) = else_catch_hub(self.module, eh_nid)
            {
                self.link_bi(out, hub);
            }
        }
    }

    fn wire_lambda(
        &mut self,
        body: RegionId,
        param_count: usize,
        inputs: &[ValueId],
        outputs: &[ValueId],
    ) {
        if let (Some(&lam_val), Some(breg)) = (outputs.first(), self.module.regions.get(body)) {
            if self.roots.parallel_regions.contains(&body) {
                self.seed(lam_val);
            }
            for &fp in breg.params.iter().take(param_count) {
                self.link_bi(lam_val, fp);
            }
            for (j, &cap) in inputs.iter().enumerate() {
                self.link_dir(lam_val, cap);
                for &cap_param in breg.params.iter().skip(param_count + j).take(1) {
                    self.link_bi(cap, cap_param);
                }
            }
            for &res in &breg.results {
                self.link_bi(lam_val, res);
            }
        }
    }

    fn wire_direct_apply(&mut self, fid: FuncId, inputs: &[ValueId], outputs: &[ValueId]) {
        if let Some(fbody) = self
            .module
            .funcs
            .get(fid)
            .and_then(|f| self.module.regions.get(f.body))
        {
            for (&arg, &param) in inputs.iter().zip(&fbody.params) {
                self.link_bi(arg, param);
            }
            for (&out, &res) in outputs.iter().zip(&fbody.results) {
                self.link_bi(out, res);
            }
        }
    }

    fn wire_indirect_apply(&mut self, inputs: &[ValueId], outputs: &[ValueId]) {
        for &callee in inputs.iter().take(1) {
            for &arg in inputs.iter().skip(1) {
                self.link_bi(callee, arg);
            }
            for &out in outputs {
                self.link_bi(callee, out);
            }
        }
    }

    fn wire_gamma(&mut self, branches: crate::ir::IdSpan, inputs: &[ValueId], outputs: &[ValueId]) {
        if let Some(&sel) = inputs.first()
            && value_may_hold_payload_atom(self.module, sel)
        {
            for &out in outputs {
                self.link_bi(sel, out);
            }
        }
        let fwd = inputs.get(1..).unwrap_or(&[]);
        for &br in self.module.gamma_branches(branches).unwrap_or(&[]) {
            if let Some(breg) = self.module.regions.get(br) {
                for (&f_val, &bp) in fwd.iter().zip(&breg.params) {
                    self.link_bi(f_val, bp);
                }
                for (&out, &bres) in outputs.iter().zip(&breg.results) {
                    self.link_bi(out, bres);
                }
            }
        }
    }

    fn wire_theta(&mut self, body: RegionId, inputs: &[ValueId], outputs: &[ValueId]) {
        if let Some(breg) = self.module.regions.get(body) {
            if let Some(&cond) = breg.results.first()
                && value_may_hold_payload_atom(self.module, cond)
            {
                for &out in outputs {
                    self.link_bi(cond, out);
                }
            }
            let nexts = breg.results.get(1..).unwrap_or(&[]);
            for ((&init, &param), (&next, &out)) in inputs
                .iter()
                .zip(&breg.params)
                .zip(nexts.iter().zip(outputs))
            {
                self.link_bi(init, param);
                self.link_bi(param, next);
                self.link_bi(next, out);
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "ElseHandle wiring needs node, region, body, arms, default arm, inputs, and outputs"
    )]
    fn wire_else_handle(
        &mut self,
        nid: NodeId,
        rid: RegionId,
        body: RegionId,
        arms: crate::ir::IdSpan,
        default_arm: Option<RegionId>,
        inputs: &[ValueId],
        outputs: &[ValueId],
    ) {
        if let Some(breg) = self.module.regions.get(body) {
            for (&inp, &bp) in inputs.iter().zip(&breg.params) {
                self.link_bi(inp, bp);
            }
            for (&out, &bres) in outputs.iter().zip(&breg.results) {
                self.link_bi(out, bres);
            }
        }
        let hub = else_catch_hub(self.module, nid);
        let par_catch =
            self.roots.parallel_nodes.contains(&nid) || self.roots.parallel_regions.contains(&body);
        if let Some(h0) = hub {
            if par_catch {
                self.seed(h0);
            }
            if default_arm.is_none()
                && let Some(outer_eh) = self.meta.enclosing_else.get(rid.index()).copied().flatten()
                && let Some(outer_hub) = else_catch_hub(self.module, outer_eh)
            {
                self.link_bi(h0, outer_hub);
            }
            if let Some(breg) = self.module.regions.get(body) {
                for &bres in &breg.results {
                    self.link_bi(bres, h0);
                }
            }
        }
        for handler in else_handler_regions(self.module, arms, default_arm) {
            if let Some(hreg) = self.module.regions.get(handler) {
                if let (Some(h0), Some(&catch_param)) = (hub, hreg.params.first()) {
                    self.link_bi(h0, catch_param);
                }
                for (&inp, &hp) in inputs.iter().zip(hreg.params.iter().skip(1)) {
                    self.link_bi(inp, hp);
                }
                for (&out, &hres) in outputs.iter().zip(&hreg.results) {
                    self.link_bi(out, hres);
                }
            }
        }
    }

    fn wire_port_call(&mut self, op: PortOp, inputs: &[ValueId], outputs: &[ValueId]) {
        if !self.roots.ports_share_values {
            return;
        }
        match op {
            PortOp::Read => {
                if let Some(&val) = outputs.first() {
                    self.seed(val);
                }
            }
            PortOp::Push => {
                if let Some(&val) = inputs.get(1) {
                    self.seed(val);
                }
            }
            PortOp::Sync => {
                for &v in inputs.iter().skip(1) {
                    self.seed(v);
                }
                for &v in outputs.iter().skip(1) {
                    self.seed(v);
                }
            }
        }
    }

    fn solve_monotone(mut self) -> Vec<ShareMode> {
        let graph = self.gb.build();
        while let Some(u) = self.worklist.pop() {
            for &succ in graph.successors(DsNodeId(u32::try_from(u).unwrap_or(u32::MAX))) {
                let s_idx = succ.index();
                if self.modes[s_idx].is_local() {
                    self.modes[s_idx] = ShareMode::MaybeShared;
                    self.worklist.push(s_idx);
                }
            }
        }
        self.modes.truncate(self.value_count);
        self.modes
    }
}

/// Returns the canonical representative catch-parameter `ValueId` for `ElseHandle` `eh_nid`.
pub(crate) fn else_catch_hub(module: &ZirModule, eh_nid: NodeId) -> Option<ValueId> {
    let NodeKind::ElseHandle {
        arms, default_arm, ..
    } = module.nodes.get(eh_nid)?.kind
    else {
        return None;
    };
    let first_handler = module
        .else_arms(arms)
        .and_then(|s| s.first().map(|a| a.handler))
        .or(default_arm)?;
    module.regions.get(first_handler)?.params.first().copied()
}

/// Returns all handler regions (explicit arms + optional default) of an `ElseHandle`.
pub(crate) fn else_handler_regions(
    module: &ZirModule,
    arms: crate::ir::IdSpan,
    default_arm: Option<RegionId>,
) -> Vec<RegionId> {
    let arm_slice = module.else_arms(arms).unwrap_or(&[]);
    let mut out = Vec::with_capacity(arm_slice.len() + usize::from(default_arm.is_some()));
    for arm in arm_slice {
        out.push(arm.handler);
    }
    if let Some(def) = default_arm {
        out.push(def);
    }
    out
}

fn materialize_plan(
    module: &ZirModule,
    roots: &ShareRoots,
    meta: &RegionShareMeta,
    modes: &[ShareMode],
) -> SharePlan {
    let mut value_modes = DenseMap::with_capacity(module.values.len());
    for (idx, &mode) in modes.iter().enumerate() {
        value_modes.insert(ValueId(u32::try_from(idx).unwrap_or(u32::MAX)), mode);
    }

    let mut func_summaries = DenseMap::with_capacity(module.funcs.len());
    // Materialize function summaries in deterministic bottom-up Tarjan SCC order.
    for comp in &meta.call_scc_order {
        for &fid in comp {
            if let Some(func) = module.funcs.get(fid)
                && let Some(breg) = module.regions.get(func.body)
            {
                let param_modes = breg.params.iter().map(|v| modes[v.index()]).collect();
                let result_modes = breg.results.iter().map(|v| modes[v.index()]).collect();
                let summary = FuncShareSummary {
                    param_modes,
                    result_modes,
                    may_run_in_parallel: meta.func_parallel[fid.index()],
                    call_scc: meta.func_scc[fid.index()],
                };
                func_summaries.insert(fid, summary);
            }
        }
    }

    let mut region_parallel = DenseMap::with_capacity(module.regions.len());
    for (idx, &par) in meta.region_parallel.iter().enumerate() {
        region_parallel.insert(RegionId(u32::try_from(idx).unwrap_or(u32::MAX)), par);
    }

    let promote_to_atomic = collect_required_promote_sites(module, roots, meta, modes);
    let mut plan = SharePlan {
        value_modes,
        func_summaries,
        region_parallel,
        promote_to_atomic,
        digest: zed_hash::Digest::ZERO,
    };
    plan.digest = plan.compute_digest();
    plan
}
