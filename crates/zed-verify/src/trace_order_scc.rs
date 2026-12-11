#![forbid(unsafe_code)]

//! `O(V + E)` direct SSA operand / RVSDG region-boundary rank enforcement and
//! unified `FuncId ∪ Lambda` Tarjan call-graph SCC completeness verification for
//! [`crate::trace_order::verify_trace_order_cert`].

use zed_ds::{DenseMap, DiGraphBuilder, Id, NodeId as DsNodeId, tarjan_scc};
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ApplyTarget, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, VersionRank,
    ZirModule,
};

use crate::trace_order::{TraceOrderError, check_version_rank_order};

/// Result of scanning the unified `FuncId ∪ Lambda` module call graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SccCompleteness {
    /// `true` iff any reachable `ApplyTarget::Indirect` or higher-order primitive
    /// closure operand failed to resolve to a static [`NodeKind::Lambda`].
    pub(crate) has_unresolved_indirect: bool,
}

/// Rejects any ranked node output whose direct inputs, `LoadParam` source, or
/// child region results are unranked or fail to strictly precede the output rank,
/// and enforces strict parent-input-to-child-param rank ordering (`O(V + E)`).
pub(crate) fn verify_operand_rank_order(
    module: &ZirModule,
    rank_by_val: &DenseMap<ValueId, VersionRank>,
) -> Result<(), TraceOrderError> {
    for (nid, node) in module.nodes.iter_enumerated() {
        verify_child_param_order(module, nid, node.kind, rank_by_val)?;
        let Some(first_out) = module
            .node_outputs(nid)
            .into_iter()
            .flatten()
            .copied()
            .find(|&o| rank_by_val.get(o).is_some())
        else {
            continue;
        };
        let mut latest_in = max_direct_input_rank(module, nid, node.kind, first_out, rank_by_val)?;
        latest_in = max_child_region_result(module, node.kind, first_out, rank_by_val, latest_in)?;
        let Some((in_rank, upstream)) = latest_in else {
            continue;
        };
        for &out in module.node_outputs(nid).into_iter().flatten() {
            if let Some(&out_rank) = rank_by_val.get(out)
                && !check_version_rank_order(in_rank, out_rank)
            {
                return Err(TraceOrderError::NonIncreasingVersionRank {
                    value: out,
                    upstream,
                });
            }
        }
    }
    Ok(())
}

fn absorb_ranked(
    rank_by_val: &DenseMap<ValueId, VersionRank>,
    consumer: ValueId,
    src: ValueId,
    acc: &mut Option<(VersionRank, ValueId)>,
) -> Result<(), TraceOrderError> {
    let Some(&r) = rank_by_val.get(src) else {
        return Err(TraceOrderError::UnrankedSource {
            value: consumer,
            source_value: src,
        });
    };
    let cand = (r, src);
    *acc = Some(acc.map_or(cand, |cur| if cand > cur { cand } else { cur }));
    Ok(())
}

fn max_direct_input_rank(
    module: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    first_out: ValueId,
    rank_by_val: &DenseMap<ValueId, VersionRank>,
) -> Result<Option<(VersionRank, ValueId)>, TraceOrderError> {
    let mut latest = None;
    for &v in module.node_inputs(nid).into_iter().flatten() {
        absorb_ranked(rank_by_val, first_out, v, &mut latest)?;
    }
    if let NodeKind::LoadParam { index } = kind
        && let Some(def) = module.values.get(first_out)
        && let Some(&param) = module
            .regions
            .get(def.region)
            .and_then(|r| r.params.get(index as usize))
    {
        absorb_ranked(rank_by_val, first_out, param, &mut latest)?;
    }
    Ok(latest)
}

fn check_region_param_slice(
    module: &ZirModule,
    rid: RegionId,
    inp_slice: &[ValueId],
    off: usize,
    rank_by_val: &DenseMap<ValueId, VersionRank>,
) -> Result<(), TraceOrderError> {
    let params = module.regions.get(rid).map_or(&[][..], |r| &r.params);
    for (&inp, &param) in inp_slice.iter().zip(params.iter().skip(off)) {
        let Some(&pr) = rank_by_val.get(param) else {
            continue;
        };
        let Some(&ir) = rank_by_val.get(inp) else {
            return Err(TraceOrderError::UnrankedSource {
                value: param,
                source_value: inp,
            });
        };
        if !check_version_rank_order(ir, pr) {
            return Err(TraceOrderError::NonIncreasingVersionRank {
                value: param,
                upstream: inp,
            });
        }
    }
    Ok(())
}

fn child_regions_with_offsets(module: &ZirModule, kind: NodeKind) -> Vec<(RegionId, usize, bool)> {
    let mut out = Vec::new();
    match kind {
        NodeKind::Gamma { branches } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                out.push((br, 0, false));
            }
        }
        NodeKind::Theta { body } => out.push((body, 0, true)),
        NodeKind::Lambda {
            body, param_count, ..
        } => out.push((body, param_count as usize, false)),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            out.push((body, 0, false));
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                out.push((arm.handler, 1, false));
            }
            if let Some(d) = default_arm {
                out.push((d, 1, false));
            }
        }
        _ => {}
    }
    out
}

fn verify_child_param_order(
    module: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    rank_by_val: &DenseMap<ValueId, VersionRank>,
) -> Result<(), TraceOrderError> {
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    let fwd = if matches!(kind, NodeKind::Gamma { .. }) {
        inputs.get(1..).unwrap_or(&[])
    } else {
        inputs
    };
    for (rid, off, _) in child_regions_with_offsets(module, kind) {
        check_region_param_slice(module, rid, fwd, off, rank_by_val)?;
    }
    Ok(())
}

fn max_child_region_result(
    module: &ZirModule,
    kind: NodeKind,
    first_out: ValueId,
    rank_by_val: &DenseMap<ValueId, VersionRank>,
    mut acc: Option<(VersionRank, ValueId)>,
) -> Result<Option<(VersionRank, ValueId)>, TraceOrderError> {
    if matches!(kind, NodeKind::Lambda { .. }) {
        return Ok(acc);
    }
    for (rid, _, _) in child_regions_with_offsets(module, kind) {
        for &rv in module.regions.get(rid).map_or(&[][..], |r| &r.results) {
            absorb_ranked(rank_by_val, first_out, rv, &mut acc)?;
        }
    }
    Ok(acc)
}

struct LambdaMeta {
    body: RegionId,
    owner: FuncId,
    param_count: u32,
}

struct LambdaWalk<'a> {
    module: &'a ZirModule,
    func_count: usize,
    metas: Vec<LambdaMeta>,
    val_to_lambda: DenseMap<ValueId, usize>,
    val_to_call_param: DenseMap<ValueId, ValueId>,
    invoked_call_params: FastHashSet<ValueId>,
    work: Vec<(RegionId, FuncId)>,
}

impl<'a> LambdaWalk<'a> {
    fn run(module: &'a ZirModule) -> Self {
        let mut w = Self {
            module,
            func_count: module.funcs.len(),
            metas: Vec::new(),
            val_to_lambda: DenseMap::new(),
            val_to_call_param: DenseMap::new(),
            invoked_call_params: FastHashSet::default(),
            work: Vec::new(),
        };
        for (fid, func) in module.funcs.iter_enumerated() {
            w.work.push((func.body, fid));
            while let Some((rid, owner)) = w.work.pop() {
                for &nid in module.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
                    if let Some(node) = module.nodes.get(nid) {
                        w.visit_node(nid, rid, node.kind, owner);
                    }
                }
            }
        }
        w
    }

    fn copy_maps(&mut self, from: ValueId, to: ValueId) {
        if let Some(&lv) = self.val_to_lambda.get(from) {
            self.val_to_lambda.insert(to, lv);
        }
        if let Some(&cp) = self.val_to_call_param.get(from) {
            self.val_to_call_param.insert(to, cp);
        }
    }

    fn fwd(&mut self, rid: RegionId, owner: FuncId, ins: &[ValueId], off: usize, inv_theta: bool) {
        if let Some(reg) = self.module.regions.get(rid) {
            for (j, (&inp, &param)) in ins.iter().zip(reg.params.iter().skip(off)).enumerate() {
                if !inv_theta || reg.results.get(1 + j) == Some(&param) {
                    self.copy_maps(inp, param);
                }
            }
        }
        self.work.push((rid, owner));
    }

    fn register_lambda(&mut self, nid: NodeId, body: RegionId, param_count: u32, owner: FuncId) {
        let vertex = self.func_count + self.metas.len();
        self.metas.push(LambdaMeta {
            body,
            owner,
            param_count,
        });
        if let Some(&out) = self.module.node_outputs(nid).and_then(|o| o.first()) {
            self.val_to_lambda.insert(out, vertex);
        }
        if let Some(lreg) = self.module.regions.get(body) {
            for &p in lreg.params.iter().take(param_count as usize) {
                self.val_to_call_param.insert(p, p);
            }
        }
        let inputs = self.module.node_inputs(nid).unwrap_or(&[]);
        self.fwd(body, owner, inputs, param_count as usize, false);
    }

    fn visit_node(&mut self, nid: NodeId, rid: RegionId, kind: NodeKind, owner: FuncId) {
        let ins = self.module.node_inputs(nid).unwrap_or(&[]);
        match kind {
            NodeKind::Lambda {
                body, param_count, ..
            } => self.register_lambda(nid, body, param_count, owner),
            NodeKind::LoadParam { index } => {
                if let Some(&p) = self
                    .module
                    .regions
                    .get(rid)
                    .and_then(|r| r.params.get(index as usize))
                    && let Some(&out) = self.module.node_outputs(nid).and_then(|o| o.first())
                {
                    self.copy_maps(p, out);
                }
            }
            NodeKind::Apply {
                target: ApplyTarget::Indirect,
            } => {
                if let Some(&cp) = ins.first().and_then(|&v| self.val_to_call_param.get(v)) {
                    self.invoked_call_params.insert(cp);
                }
            }
            NodeKind::Prim(op) => {
                for &v in higher_order_closure_args(op, ins) {
                    if let Some(&cp) = self.val_to_call_param.get(v) {
                        self.invoked_call_params.insert(cp);
                    }
                }
            }
            NodeKind::Gamma { .. } | NodeKind::Theta { .. } | NodeKind::ElseHandle { .. } => {
                let fwd = if matches!(kind, NodeKind::Gamma { .. }) {
                    ins.get(1..).unwrap_or(&[])
                } else {
                    ins
                };
                for (child_rid, off, inv_theta) in child_regions_with_offsets(self.module, kind) {
                    self.fwd(child_rid, owner, fwd, off, inv_theta);
                }
            }
            _ => {}
        }
    }
}

fn higher_order_closure_args(op: PrimOp, inputs: &[ValueId]) -> &[ValueId] {
    match op {
        PrimOp::Reindex => inputs.get(1..).unwrap_or(&[]),
        PrimOp::Group | PrimOp::Discard | PrimOp::SeqChunkBy => inputs.get(1..2).unwrap_or(&[]),
        PrimOp::PrefixScan | PrimOp::SeqSort => inputs.get(2..3).unwrap_or(&[]),
        PrimOp::SeqSliceByKey => inputs.get(4..5).unwrap_or(&[]),
        PrimOp::Join3 => inputs.get(3..).unwrap_or(&[]),
        _ => &[],
    }
}

fn is_const_value(module: &ZirModule, vid: ValueId) -> bool {
    matches!(
        module.values.get(vid).map(|d| d.origin),
        Some(ValueOrigin::NodeOutput { node, .. })
            if matches!(module.nodes.get(node).map(|n| n.kind), Some(NodeKind::Const(_)))
    )
}

struct CallGraphScan<'a> {
    lidx: &'a LambdaWalk<'a>,
    gb: DiGraphBuilder,
    has_self_edge: Vec<bool>,
    has_unresolved_indirect: bool,
    work: Vec<RegionId>,
}

impl<'a> CallGraphScan<'a> {
    fn add_call(&mut self, src: usize, dst: usize) {
        self.gb.add_edge(DsNodeId(src as u32), DsNodeId(dst as u32));
        if dst == src {
            self.has_self_edge[src] = true;
        }
    }

    fn scan_region(&mut self, src: usize, root: RegionId) {
        let module = self.lidx.module;
        self.work.clear();
        self.work.push(root);
        while let Some(rid) = self.work.pop() {
            for &nid in module.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
                let Some(node) = module.nodes.get(nid) else {
                    continue;
                };
                match node.kind {
                    NodeKind::Apply {
                        target: ApplyTarget::Direct(c),
                    } if c.index() < self.lidx.func_count => self.add_call(src, c.index()),
                    NodeKind::Apply {
                        target: ApplyTarget::Indirect,
                    } => self.scan_indirect_apply(src, nid),
                    NodeKind::Prim(op) => self.scan_ho_prim(src, nid, op),
                    NodeKind::Gamma { branches } => {
                        self.work
                            .extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                    }
                    NodeKind::Theta { body } => self.work.push(body),
                    NodeKind::ElseHandle {
                        body,
                        arms,
                        default_arm,
                    } => {
                        self.work.push(body);
                        self.work.extend(
                            module
                                .else_arms(arms)
                                .unwrap_or(&[])
                                .iter()
                                .map(|a| a.handler),
                        );
                        self.work.extend(default_arm);
                    }
                    // Nested Lambdas are scanned as their own call-graph vertices.
                    _ => {}
                }
            }
        }
    }

    fn scan_indirect_apply(&mut self, src: usize, nid: NodeId) {
        let ins = self.lidx.module.node_inputs(nid).unwrap_or(&[]);
        let Some(&lam_v) = ins.first().and_then(|&v| self.lidx.val_to_lambda.get(v)) else {
            self.has_unresolved_indirect = true;
            return;
        };
        self.add_call(src, lam_v);
        let meta = &self.lidx.metas[lam_v - self.lidx.func_count];
        let Some(lreg) = self.lidx.module.regions.get(meta.body) else {
            return;
        };
        for (j, &arg_v) in ins
            .iter()
            .skip(1)
            .take(meta.param_count as usize)
            .enumerate()
        {
            let self_arg = self.lidx.val_to_lambda.get(arg_v).copied() == Some(lam_v);
            if self_arg
                && lreg
                    .params
                    .get(j)
                    .is_some_and(|p| self.lidx.invoked_call_params.contains(p))
            {
                self.add_call(lam_v, lam_v);
            }
        }
    }

    fn scan_ho_prim(&mut self, src: usize, nid: NodeId, op: PrimOp) {
        let ins = self.lidx.module.node_inputs(nid).unwrap_or(&[]);
        if op == PrimOp::CollPatch {
            self.has_unresolved_indirect |= zed_zir::coll_patch_may_update(self.lidx.module, ins);
            return;
        }
        for &fn_v in higher_order_closure_args(op, ins) {
            if !is_const_value(self.lidx.module, fn_v) {
                if let Some(&lam_v) = self.lidx.val_to_lambda.get(fn_v) {
                    self.add_call(src, lam_v);
                } else {
                    self.has_unresolved_indirect = true;
                }
            }
        }
    }
}

/// Scans every function and [`NodeKind::Lambda`] body in `O(V + E)`, builds the
/// unified `FuncId ∪ Lambda` call graph, rejects uncertified recursive SCCs, and
/// reports unresolved indirect calls (capping grade below `Grade::Proved`).
pub(crate) fn verify_recursive_scc_completeness(
    module: &ZirModule,
    scc_members: &FastHashMap<u32, FastHashSet<FuncId>>,
) -> Result<SccCompleteness, TraceOrderError> {
    let func_count = module.funcs.len();
    if func_count == 0 {
        return Ok(SccCompleteness {
            has_unresolved_indirect: false,
        });
    }
    let lidx = LambdaWalk::run(module);
    let total = func_count + lidx.metas.len();
    let mut scan = CallGraphScan {
        lidx: &lidx,
        gb: DiGraphBuilder::with_nodes(total),
        has_self_edge: vec![false; total],
        has_unresolved_indirect: false,
        work: Vec::new(),
    };
    for (fid, func) in module.funcs.iter_enumerated() {
        scan.scan_region(fid.index(), func.body);
    }
    for (lam_i, meta) in lidx.metas.iter().enumerate() {
        scan.scan_region(func_count + lam_i, meta.body);
    }
    let mut by_func: FastHashMap<FuncId, Vec<&FastHashSet<FuncId>>> = FastHashMap::default();
    for members in scc_members.values() {
        for &fid in members {
            by_func.entry(fid).or_default().push(members);
        }
    }
    for comp in &tarjan_scc(&scan.gb.build()).components {
        if comp.len() == 1 && !scan.has_self_edge[comp[0].index()] {
            continue;
        }
        let covered = comp.iter().all(|n| n.index() < func_count)
            && by_func.get(&FuncId(comp[0].0)).is_some_and(|ms| {
                ms.iter()
                    .any(|m| comp.iter().all(|n| m.contains(&FuncId(n.0))))
            });
        if !covered {
            let rep = comp.iter().find(|n| n.index() < func_count).map_or_else(
                || lidx.metas[comp[0].index() - func_count].owner,
                |n| FuncId(n.0),
            );
            return Err(TraceOrderError::UncertifiedRecursiveScc { func: rep });
        }
    }
    Ok(SccCompleteness {
        has_unresolved_indirect: scan.has_unresolved_indirect,
    })
}
