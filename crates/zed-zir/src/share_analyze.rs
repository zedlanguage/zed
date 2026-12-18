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
use crate::par_fork_io::{try_for_each_par_boundary_val, try_for_each_par_or_dag_io_edge};
use crate::rc_borrow::value_needs_rc;
use crate::share::{FuncShareSummary, PromoteSite, ShareError, ShareMode, SharePlan, ShareRoots};
use crate::share_graph::{RegionShareMeta, build_region_share_meta, crosses_parallel_boundary};
use crate::share_lift::{emit_lambda_nesting_edges, has_any_sharing_seed};
use crate::share_prim::{prim_slot_aliases, value_may_hold_payload_atom};
use crate::share_promote::collect_required_promote_sites;
use crate::validate::validate_module;

/// Runs `O(V + E)` static thread-escape and share-point analysis over `module`.
pub fn analyze_share(module: &ZirModule, roots: &ShareRoots) -> Result<SharePlan, ShareError> {
    validate_module(module)?;
    roots.validate(module)?;

    let meta = build_region_share_meta(module, roots);
    if !has_any_sharing_seed(module, roots, &meta) {
        let modes = vec![ShareMode::Local; module.values.len()];
        return Ok(materialize_plan(module, &meta, &modes, Vec::new()));
    }
    let mut solver = ShareSolver::new(module, roots, &meta);
    solver.seed_roots();
    solver.collect_constraints();
    let modes = solver.solve_monotone();
    let promotes = collect_required_promote_sites(module, roots, &meta, &modes);
    Ok(materialize_plan(module, &meta, &modes, promotes))
}

struct ShareSolver<'a> {
    module: &'a ZirModule,
    roots: &'a ShareRoots,
    meta: &'a RegionShareMeta,
    gb: DiGraphBuilder,
    modes: Vec<ShareMode>,
    worklist: Vec<usize>,
}

impl<'a> ShareSolver<'a> {
    fn new(module: &'a ZirModule, roots: &'a ShareRoots, meta: &'a RegionShareMeta) -> Self {
        let value_count = module.values.len();
        let mut gb = DiGraphBuilder::with_nodes(value_count);
        emit_lambda_nesting_edges(meta, &mut gb);
        Self {
            module,
            roots,
            meta,
            gb,
            modes: vec![ShareMode::Local; value_count],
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
            if self.meta.func_is_parallel_entry.get(fid.index()) == Some(&true) {
                self.seed_region_boundary(func.body);
            }
        }
        for &rid in &self.roots.parallel_regions {
            self.seed_region_boundary(rid);
        }
        for &nid in &self.roots.parallel_nodes {
            let ins = self.module.node_inputs(nid).unwrap_or(&[]);
            let outs = self.module.node_outputs(nid).unwrap_or(&[]);
            for &v in ins.iter().chain(outs) {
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
        if let Some((lam_idx, _delta)) = self.meta.crossed_lambda_span(self.module, rid, val)
            && let Some(lam_val) = self
                .meta
                .lambdas
                .get(lam_idx as usize)
                .and_then(|info| info.val)
        {
            self.link_dir(lam_val, val);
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
            NodeKind::ParBool {
                full_scan,
                branches,
                ..
            } => {
                if !full_scan {
                    for &v in inputs.iter().chain(outputs) {
                        self.seed(v);
                    }
                }
                self.wire_branch_io(branches, inputs, outputs);
            }
            NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. } => {
                let _ =
                    try_for_each_par_boundary_val(self.module, kind, inputs, outputs, |v, _| {
                        self.seed(v);
                        Ok::<(), ()>(())
                    });
                let _ =
                    try_for_each_par_or_dag_io_edge(self.module, kind, inputs, outputs, |a, b| {
                        self.link_bi(a, b);
                        Ok::<(), ()>(())
                    });
            }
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
            for &v in breg.params.iter().take(param_count).chain(&breg.results) {
                if value_needs_rc(self.module, v) {
                    self.link_bi(lam_val, v);
                }
            }
            for (j, &cap) in inputs.iter().enumerate() {
                if value_needs_rc(self.module, cap) {
                    self.link_dir(lam_val, cap);
                }
                for &cap_param in breg.params.iter().skip(param_count + j).take(1) {
                    self.link_bi(cap, cap_param);
                }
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
            for &v in inputs.iter().skip(1).chain(outputs) {
                if value_needs_rc(self.module, v) {
                    self.link_bi(callee, v);
                }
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
        self.wire_branch_io(branches, inputs.get(1..).unwrap_or(&[]), outputs);
    }

    fn wire_branch_io(
        &mut self,
        branches: crate::ir::IdSpan,
        fwd: &[ValueId],
        outputs: &[ValueId],
    ) {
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
            PortOp::Read => outputs.first().into_iter().for_each(|&v| self.seed(v)),
            PortOp::Push => inputs.get(1).into_iter().for_each(|&v| self.seed(v)),
            PortOp::Sync => inputs
                .iter()
                .skip(1)
                .chain(outputs.iter().skip(1))
                .for_each(|&v| self.seed(v)),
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
    module
        .else_arms(arms)
        .unwrap_or(&[])
        .iter()
        .map(|a| a.handler)
        .chain(default_arm)
        .collect()
}

fn materialize_plan(
    module: &ZirModule,
    meta: &RegionShareMeta,
    modes: &[ShareMode],
    promote_to_atomic: Vec<PromoteSite>,
) -> SharePlan {
    let mut value_modes = DenseMap::with_capacity(module.values.len());
    for (idx, &m) in modes.iter().enumerate() {
        value_modes.insert(ValueId(idx as u32), m);
    }
    let mut func_summaries = DenseMap::with_capacity(module.funcs.len());
    for &fid in meta.call_scc_order.iter().flatten() {
        if let Some(breg) = module
            .funcs
            .get(fid)
            .and_then(|f| module.regions.get(f.body))
        {
            func_summaries.insert(
                fid,
                FuncShareSummary {
                    param_modes: breg.params.iter().map(|v| modes[v.index()]).collect(),
                    result_modes: breg.results.iter().map(|v| modes[v.index()]).collect(),
                    may_run_in_parallel: meta.func_parallel[fid.index()],
                    call_scc: meta.func_scc[fid.index()],
                },
            );
        }
    }
    let mut region_parallel = DenseMap::with_capacity(module.regions.len());
    for (idx, &par) in meta.region_parallel.iter().enumerate() {
        region_parallel.insert(RegionId(idx as u32), par);
    }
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
