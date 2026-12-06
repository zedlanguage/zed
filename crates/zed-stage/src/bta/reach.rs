//! Strictly iterative `O(V + E)` RVSDG binding-time reachability, region-tree
//! Euler tour, call-graph purity/taint SCC summaries, and Tarjan-SCC monotone
//! fixpoint solver (`design/05-02 §3.1, §3.7`).

#![forbid(unsafe_code)]

use std::mem::size_of;

use zed_ds::{BitSet, DiGraph, DiGraphBuilder, Id, NodeId as DsNodeId, tarjan_scc};
use zed_zir::{
    ApplyTarget, FuncId, NodeId, NodeKind, PortOp, PrimOp, Purity, RegionId, RegionKind, ValueId,
    ZirModule,
};

use crate::bta::hints::{derive_node_bta, validate_hint_ceiling};
use crate::bta::reach_wire::ValueWireState;
use crate::bta::{BtaConfig, BtaError, BtaSeeds, FuncBtaSummary, NodeBta, ValueBta};
use crate::residual_topo::push_child_regions;
use crate::{BindingTime, StageError};

pub(crate) struct ReachOutput {
    pub(crate) values: Vec<ValueBta>,
    pub(crate) nodes: Vec<NodeBta>,
    pub(crate) funcs: Vec<FuncBtaSummary>,
    pub(crate) static_hint_guards: Vec<NodeId>,
    pub(crate) work_used: u64,
    pub(crate) mem_used: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RegionSubtreeSummary {
    pub(crate) is_pure: bool,
    pub(crate) effects: ValueBta,
}

impl RegionSubtreeSummary {
    pub(crate) const PURE: Self = Self {
        is_pure: true,
        effects: ValueBta::STATIC,
    };
    pub(crate) const IMPURE_DYNAMIC: Self = Self {
        is_pure: false,
        effects: ValueBta::DYNAMIC,
    };

    #[inline]
    pub(crate) const fn merge(self, other: Self) -> Self {
        let is_pure = self.is_pure && other.is_pure;
        let eff = self.effects.join(other.effects);
        let effects = if is_pure {
            eff
        } else {
            eff.join(ValueBta::DYNAMIC)
        };
        Self {
            is_pure,
            effects: effects.normalized(),
        }
    }
}

pub(crate) struct RegionTreeMeta {
    pub(crate) owner_func: Vec<FuncId>,
    tin: Vec<u32>,
    tout: Vec<u32>,
    pub(crate) enclosing_lambda: Vec<Option<(RegionId, ValueId)>>,
    post_order: Vec<(RegionId, Option<RegionId>)>,
    pub(crate) subtree_summary: Vec<RegionSubtreeSummary>,
}

impl RegionTreeMeta {
    #[inline]
    pub(crate) fn is_inside(&self, child: RegionId, ancestor: RegionId) -> bool {
        let (ci, ai) = (child.index(), ancestor.index());
        ci < self.tin.len()
            && ai < self.tin.len()
            && self.tin[ci] >= self.tin[ai]
            && self.tout[ci] <= self.tout[ai]
    }

    #[inline]
    pub(crate) fn region_summary(&self, rid: RegionId) -> RegionSubtreeSummary {
        self.subtree_summary
            .get(rid.index())
            .copied()
            .unwrap_or(RegionSubtreeSummary::IMPURE_DYNAMIC)
    }

    #[inline]
    pub(crate) fn region_is_pure(&self, rid: RegionId) -> bool {
        self.region_summary(rid).is_pure
    }
}

enum DfsFrame {
    Enter(
        RegionId,
        Option<RegionId>,
        FuncId,
        Option<(RegionId, ValueId)>,
    ),
    Exit(RegionId, Option<RegionId>),
}

pub(crate) fn solve_binding_times(
    module: &ZirModule,
    seeds: &BtaSeeds,
    config: BtaConfig,
) -> Result<ReachOutput, BtaError> {
    let v_count = module.values.len();
    let n_count = module.nodes.len();
    let base_mem = v_count
        .saturating_mul(size_of::<ValueBta>() + size_of::<u32>() * 2 + 2)
        .saturating_add(n_count.saturating_mul(size_of::<NodeBta>()));
    if base_mem > config.limits.mem_limit_bytes {
        return Err(StageError::MemoryLimitExceeded {
            limit: config.limits.mem_limit_bytes,
        }
        .into());
    }

    let mut work_used = 0u64;
    let mut mem_used = base_mem;
    let mut rmeta = build_region_tree_meta(module);
    let funcs = compute_func_summaries(module, &rmeta, seeds);
    finalize_region_subtree_summaries(module, &funcs, seeds, &mut rmeta);

    let mut wire = ValueWireState::new(module, &rmeta, &funcs, seeds, config);
    wire.seed_regions_and_values();
    wire.wire_all_nodes(&mut work_used, &mut mem_used)?;

    let (dep_graph, wire_data) = wire.finish();
    let (values, closure_sums, static_hint_guards) = solve_value_sccs(
        module,
        &dep_graph,
        &wire_data,
        &mut work_used,
        config.limits.work_limit,
    )?;
    let nodes = derive_node_bta(module, &rmeta, &values, &closure_sums, &funcs, seeds);
    validate_hint_ceiling(module, &rmeta, &values, seeds, config)?;

    Ok(ReachOutput {
        values,
        nodes,
        funcs,
        static_hint_guards,
        work_used,
        mem_used,
    })
}

fn build_region_tree_meta(module: &ZirModule) -> RegionTreeMeta {
    let r_count = module.regions.len();
    let mut meta = RegionTreeMeta {
        owner_func: vec![FuncId(u32::MAX); r_count],
        tin: vec![0u32; r_count],
        tout: vec![0u32; r_count],
        enclosing_lambda: vec![None; r_count],
        post_order: Vec::with_capacity(r_count),
        subtree_summary: vec![RegionSubtreeSummary::PURE; r_count],
    };
    let mut visited = BitSet::with_capacity(r_count);
    let mut stack: Vec<DfsFrame> = Vec::new();
    let mut timer = 0u32;

    for (fid, func) in module.funcs.iter_enumerated() {
        let bi = func.body.index();
        if bi < r_count && !visited.contains(bi) {
            stack.push(DfsFrame::Enter(func.body, None, fid, None));
            drain_region_dfs(module, &mut stack, &mut visited, &mut meta, &mut timer);
        }
    }
    for (rid, _) in module.regions.iter_enumerated() {
        if !visited.contains(rid.index()) {
            stack.push(DfsFrame::Enter(rid, None, FuncId(u32::MAX), None));
            drain_region_dfs(module, &mut stack, &mut visited, &mut meta, &mut timer);
        }
    }
    meta
}

fn drain_region_dfs(
    module: &ZirModule,
    stack: &mut Vec<DfsFrame>,
    visited: &mut BitSet,
    meta: &mut RegionTreeMeta,
    timer: &mut u32,
) {
    let mut kids: Vec<RegionId> = Vec::new();
    while let Some(frame) = stack.pop() {
        match frame {
            DfsFrame::Enter(rid, parent, fid, enc_lam) => {
                let ri = rid.index();
                if ri >= meta.tin.len() || !visited.insert(ri) {
                    continue;
                }
                meta.owner_func[ri] = fid;
                meta.enclosing_lambda[ri] = enc_lam;
                *timer = timer.saturating_add(1);
                meta.tin[ri] = *timer;
                stack.push(DfsFrame::Exit(rid, parent));
                let Some(reg) = module.regions.get(rid) else {
                    continue;
                };
                for &nid in reg.nodes.iter().rev() {
                    let Some(node) = module.nodes.get(nid) else {
                        continue;
                    };
                    if let NodeKind::Lambda { body, .. } = node.kind
                        && let Some(&lam_val) = module.node_outputs(nid).and_then(|o| o.first())
                    {
                        stack.push(DfsFrame::Enter(body, Some(rid), fid, Some((body, lam_val))));
                    } else {
                        kids.clear();
                        push_child_regions(module, node.kind, &mut kids);
                        for &c in kids.iter().rev() {
                            stack.push(DfsFrame::Enter(c, Some(rid), fid, enc_lam));
                        }
                    }
                }
            }
            DfsFrame::Exit(rid, parent) => {
                *timer = timer.saturating_add(1);
                meta.tout[rid.index()] = *timer;
                meta.post_order.push((rid, parent));
            }
        }
    }
}

fn compute_func_summaries(
    module: &ZirModule,
    rmeta: &RegionTreeMeta,
    seeds: &BtaSeeds,
) -> Vec<FuncBtaSummary> {
    let f_count = module.funcs.len();
    let mut local = vec![
        FuncBtaSummary {
            is_pure_static_callable: true,
            ..FuncBtaSummary::default()
        };
        f_count
    ];
    for (fid_idx, summary) in local.iter_mut().enumerate() {
        let fid = FuncId(u32::try_from(fid_idx).unwrap_or(u32::MAX));
        summary.is_pure_static_callable &= !seeds.impure_funcs.contains(&fid);
        summary.introduces_secret |= seeds.cryptosafe_funcs.contains(&fid);
    }
    let mut cg = DiGraphBuilder::with_nodes(f_count);
    for (nid, node) in module.nodes.iter_enumerated() {
        let fid = rmeta
            .owner_func
            .get(node.region.index())
            .copied()
            .unwrap_or(FuncId(u32::MAX));
        let fi = fid.index();
        if fi < f_count && rmeta.enclosing_lambda[node.region.index()].is_none() {
            record_func_node_summary(module, nid, node.kind, fid, seeds, &mut local[fi], &mut cg);
        }
    }
    solve_func_sccs(&cg.build(), local)
}

fn is_pinned_read(kind: NodeKind, seeds: &BtaSeeds) -> bool {
    matches!(kind, NodeKind::PortCall { port, op: PortOp::Read } if seeds.pinned_ports.contains(&port))
}

fn record_func_node_summary(
    module: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    fid: FuncId,
    seeds: &BtaSeeds,
    s: &mut FuncBtaSummary,
    cg: &mut DiGraphBuilder,
) {
    s.introduces_hint |= seeds.hint_nodes.contains(&nid) || seeds.proof_nodes.contains(&nid);
    if let Some(&lvl) = seeds.stage_lifts.get(&nid) {
        s.min_stage = s.min_stage.join(lvl);
    }
    let pinned_read = is_pinned_read(kind, seeds);
    for &ov in module.node_outputs(nid).unwrap_or(&[]) {
        s.introduces_untrusted |= seeds.untrusted_values.contains(&ov);
        s.introduces_secret |= seeds.secret_values.contains(&ov);
        s.introduces_hint |= seeds.hint_values.contains(&ov) || seeds.proof_values.contains(&ov);
        if !pinned_read
            && module
                .edge_fact(ov)
                .is_some_and(|ef| ef.purity == Purity::Impure)
        {
            s.is_pure_static_callable = false;
        }
    }
    match kind {
        NodeKind::PortCall { .. } if !pinned_read => s.is_pure_static_callable = false,
        NodeKind::Prim(PrimOp::BoxAllocZeroed | PrimOp::WriteHoleSlot)
        | NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => s.is_pure_static_callable = false,
        NodeKind::Apply {
            target: ApplyTarget::Direct(c),
        } if c.index() < module.funcs.len() => {
            cg.add_edge(DsNodeId(fid.0), DsNodeId(c.0));
        }
        _ => {}
    }
}

fn solve_func_sccs(call_graph: &DiGraph, mut settled: Vec<FuncBtaSummary>) -> Vec<FuncBtaSummary> {
    let sccs = tarjan_scc(call_graph);
    for comp in &sccs.components {
        let is_rec = comp.len() > 1
            || comp
                .first()
                .is_some_and(|&u| call_graph.successors(u).contains(&u));
        let mut acc = FuncBtaSummary {
            is_pure_static_callable: true,
            is_recursive: is_rec,
            ..FuncBtaSummary::default()
        };
        for &u in comp {
            acc = merge_func_summary(acc, settled[u.index()]);
            for &callee in call_graph.successors(u) {
                acc = merge_func_summary(acc, settled[callee.index()]);
            }
        }
        acc.is_recursive = is_rec;
        for &u in comp {
            settled[u.index()] = acc;
        }
    }
    settled
}

const fn merge_func_summary(a: FuncBtaSummary, b: FuncBtaSummary) -> FuncBtaSummary {
    FuncBtaSummary {
        is_pure_static_callable: a.is_pure_static_callable && b.is_pure_static_callable,
        is_recursive: a.is_recursive || b.is_recursive,
        introduces_untrusted: a.introduces_untrusted || b.introduces_untrusted,
        introduces_secret: a.introduces_secret || b.introduces_secret,
        introduces_hint: a.introduces_hint || b.introduces_hint,
        min_stage: a.min_stage.join(b.min_stage),
    }
}

fn finalize_region_subtree_summaries(
    module: &ZirModule,
    funcs: &[FuncBtaSummary],
    seeds: &BtaSeeds,
    rmeta: &mut RegionTreeMeta,
) {
    for &(rid, parent) in &rmeta.post_order {
        let local = region_local_summary(module, rid, funcs, seeds);
        rmeta.subtree_summary[rid.index()] = rmeta.subtree_summary[rid.index()].merge(local);
        let is_lambda = module
            .regions
            .get(rid)
            .is_some_and(|r| r.kind == RegionKind::Lambda);
        if !is_lambda && let Some(p) = parent {
            rmeta.subtree_summary[p.index()] =
                rmeta.subtree_summary[p.index()].merge(rmeta.subtree_summary[rid.index()]);
        }
    }
}

fn region_local_summary(
    module: &ZirModule,
    rid: RegionId,
    funcs: &[FuncBtaSummary],
    seeds: &BtaSeeds,
) -> RegionSubtreeSummary {
    let Some(reg) = module.regions.get(rid) else {
        return RegionSubtreeSummary::PURE;
    };
    let mut sum = RegionSubtreeSummary::PURE;
    for &nid in &reg.nodes {
        let Some(node) = module.nodes.get(nid) else {
            continue;
        };
        let pinned_read = is_pinned_read(node.kind, seeds);
        let mut eff = ValueBta::STATIC;
        eff.is_hint = seeds.hint_nodes.contains(&nid);
        eff.is_proof = seeds.proof_nodes.contains(&nid);
        if let Some(&lvl) = seeds.stage_lifts.get(&nid) {
            eff.stage = eff.stage.join(lvl);
        }
        let mut pure = true;
        match node.kind {
            NodeKind::PortCall { .. } if !pinned_read => pure = false,
            NodeKind::Prim(PrimOp::BoxAllocZeroed | PrimOp::WriteHoleSlot)
            | NodeKind::Apply {
                target: ApplyTarget::Indirect,
            } => pure = false,
            NodeKind::Apply {
                target: ApplyTarget::Direct(callee),
            } => {
                let f = funcs.get(callee.index()).copied().unwrap_or_default();
                pure &= f.is_pure_static_callable;
                eff.is_untrusted |= f.introduces_untrusted;
                eff.is_secret |= f.introduces_secret;
                eff.is_hint |= f.introduces_hint;
                eff.stage = eff.stage.join(f.min_stage);
            }
            _ => {}
        }
        for &ov in module.node_outputs(nid).unwrap_or(&[]) {
            eff.is_untrusted |= seeds.untrusted_values.contains(&ov);
            eff.is_secret |= seeds.secret_values.contains(&ov);
            eff.is_hint |= seeds.hint_values.contains(&ov);
            eff.is_proof |= seeds.proof_values.contains(&ov);
            pure &= pinned_read
                || !module
                    .edge_fact(ov)
                    .is_some_and(|ef| ef.purity == Purity::Impure);
        }
        sum = sum.merge(RegionSubtreeSummary {
            is_pure: pure,
            effects: eff.normalized(),
        });
    }
    sum
}

type ValueSccResult = (Vec<ValueBta>, Vec<RegionSubtreeSummary>, Vec<NodeId>);

fn solve_value_sccs(
    module: &ZirModule,
    dep_graph: &DiGraph,
    wire: &crate::bta::reach_wire::WireData,
    work: &mut u64,
    work_limit: u64,
) -> Result<ValueSccResult, BtaError> {
    let v_count = module.values.len();
    let sccs = tarjan_scc(dep_graph);
    let mut vals = vec![ValueBta::STATIC; v_count];
    let mut csums = vec![RegionSubtreeSummary::PURE; v_count];

    for (cid_usize, comp) in sccs.components.iter().enumerate() {
        let cid = u32::try_from(cid_usize).unwrap_or(u32::MAX);
        let mut acc = ValueBta::STATIC;
        let mut acc_csum = RegionSubtreeSummary::PURE;
        for &u in comp {
            let ui = u.index();
            *work = work.saturating_add(1);
            if *work > work_limit {
                return Err(StageError::WorkLimitExceeded { limit: work_limit }.into());
            }
            acc = acc.join(wire.val_seeds[ui]);
            acc_csum = acc_csum.merge(wire.closure_seed[ui]);
            for &prod in dep_graph.successors(u) {
                let pi = prod.index();
                if sccs.component_of[pi] != cid {
                    let mut contrib = vals[pi];
                    if wire.gamma_ctrl_scrutinee[ui] == prod.0
                        && matches!(contrib.bt, BindingTime::Static)
                    {
                        contrib.is_hint = false;
                        contrib.is_proof = false;
                    }
                    acc = acc.join(contrib);
                    acc_csum = acc_csum.merge(csums[pi]);
                }
            }
        }
        for &u in comp {
            let callee_raw = wire.indirect_apply_callee[u.index()];
            if callee_raw != u32::MAX {
                let ci = callee_raw as usize;
                let callee_csum = if sccs.component_of[ci] == cid {
                    acc_csum
                } else {
                    csums[ci]
                };
                acc = acc.join(callee_csum.effects);
                if !callee_csum.is_pure {
                    acc = acc.join(ValueBta::DYNAMIC);
                }
            }
        }
        acc = acc.normalized();
        for &u in comp {
            vals[u.index()] = acc;
            csums[u.index()] = acc_csum;
        }
    }

    let mut static_hint_guards = Vec::new();
    for (nid, node) in module.nodes.iter_enumerated() {
        if matches!(node.kind, NodeKind::Gamma { .. })
            && let Some(&s) = module.node_inputs(nid).and_then(|ins| ins.first())
            && vals.get(s.index()).is_some_and(|sb| {
                matches!(sb.bt, BindingTime::Static) && (sb.is_hint || sb.is_proof)
            })
        {
            static_hint_guards.push(nid);
        }
    }
    Ok((vals, csums, static_hint_guards))
}
