//! Independent Layer-0/1 RVSDG region-tree and undirected value-flow graph builder
//! backing [`crate::memory_plan_arena_check`].

#![forbid(unsafe_code)]

use zed_ds::{BitSet, Id};
use zed_zir::{
    ModuleRcPlan, NodeKind, RcOp, RegionId, RegionKind, ValueId, ValueOrigin, ZirModule,
    is_arena_fresh_alloc, prim_links_heap_values,
};

#[derive(Clone, Copy)]
struct CheckFrame {
    rid: RegionId,
    exiting: bool,
    depth: u32,
    crypto: bool,
    par: bool,
    theta: Option<RegionId>,
}

pub(crate) struct VerifyRegionIndex {
    pub(crate) depth: Vec<u32>,
    tin: Vec<u32>,
    tout: Vec<u32>,
    pub(crate) in_crypto: Vec<bool>,
    pub(crate) in_par: Vec<bool>,
    pub(crate) nearest_theta: Vec<Option<RegionId>>,
}

impl VerifyRegionIndex {
    pub(crate) fn build(module: &ZirModule) -> Self {
        let nr = module.regions.len();
        let mut crypto_funcs = BitSet::with_capacity(module.funcs.len());
        for &fid in &module.cryptosafe_funcs {
            if fid.index() < module.funcs.len() {
                crypto_funcs.insert(fid.index());
            }
        }
        let mut idx = Self {
            depth: vec![0; nr],
            tin: vec![0; nr],
            tout: vec![0; nr],
            in_crypto: vec![false; nr],
            in_par: vec![false; nr],
            nearest_theta: vec![None; nr],
        };
        let mut timer = 0u32;
        let mut stack: Vec<CheckFrame> = module
            .funcs
            .iter_enumerated()
            .map(|(fid, fdef)| CheckFrame {
                rid: fdef.body,
                exiting: false,
                depth: 0,
                crypto: crypto_funcs.contains(fid.index()),
                par: false,
                theta: None,
            })
            .collect();
        while let Some(f) = stack.pop() {
            let ri = f.rid.index();
            if ri >= nr {
                continue;
            }
            if f.exiting {
                idx.tout[ri] = timer;
                continue;
            }
            timer = timer.saturating_add(1);
            idx.tin[ri] = timer;
            idx.depth[ri] = f.depth;
            let Some(reg) = module.regions.get(f.rid) else {
                continue;
            };
            let par = f.par
                || matches!(
                    reg.kind,
                    RegionKind::ParBoolBranch | RegionKind::ParForkBranch | RegionKind::DagChunk
                );
            let theta = if reg.kind == RegionKind::ThetaBody {
                Some(f.rid)
            } else {
                f.theta
            };
            idx.in_crypto[ri] = f.crypto;
            idx.in_par[ri] = par;
            idx.nearest_theta[ri] = theta;
            stack.push(CheckFrame {
                exiting: true,
                par,
                theta,
                ..f
            });
            push_children(
                module,
                CheckFrame {
                    depth: f.depth + 1,
                    par,
                    theta,
                    ..f
                },
                &mut stack,
            );
        }
        idx
    }

    #[inline]
    pub(crate) fn is_ancestor(&self, anc: RegionId, desc: RegionId) -> bool {
        let (ai, di) = (anc.index(), desc.index());
        ai < self.tin.len()
            && di < self.tin.len()
            && self.tin[ai] > 0
            && self.tin[ai] <= self.tin[di]
            && self.tout[di] <= self.tout[ai]
    }
}

fn push_children(module: &ZirModule, base: CheckFrame, stack: &mut Vec<CheckFrame>) {
    let Some(reg) = module.regions.get(base.rid) else {
        return;
    };
    for &nid in reg.nodes.iter().rev() {
        let Some(node) = module.nodes.get(nid) else {
            continue;
        };
        match node.kind {
            NodeKind::Lambda { body, .. } => stack.push(CheckFrame { rid: body, ..base }),
            NodeKind::Gamma { branches } => {
                for &br in module.gamma_branches(branches).unwrap_or(&[]).iter().rev() {
                    stack.push(CheckFrame { rid: br, ..base });
                }
            }
            NodeKind::Theta { body } => stack.push(CheckFrame { rid: body, ..base }),
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                if let Some(dr) = default_arm {
                    stack.push(CheckFrame { rid: dr, ..base });
                }
                for arm in module.else_arms(arms).unwrap_or(&[]).iter().rev() {
                    stack.push(CheckFrame {
                        rid: arm.handler,
                        ..base
                    });
                }
                stack.push(CheckFrame { rid: body, ..base });
            }
            NodeKind::ParBool { branches, .. }
            | NodeKind::ParFork { branches, .. }
            | NodeKind::DagSchedule {
                chunks: branches, ..
            } => {
                for &br in module.gamma_branches(branches).unwrap_or(&[]).iter().rev() {
                    stack.push(CheckFrame {
                        rid: br,
                        par: true,
                        ..base
                    });
                }
            }
            _ => {}
        }
    }
}

pub(crate) struct VerifyFlowGraph {
    pub(crate) adj: Vec<Vec<usize>>,
    pub(crate) hard_escape: Vec<bool>,
    pub(crate) val_res_regions: Vec<Vec<RegionId>>,
    pub(crate) val_use_regions: Vec<Vec<RegionId>>,
}

impl VerifyFlowGraph {
    pub(crate) fn build(
        module: &ZirModule,
        rc_plan: &ModuleRcPlan,
        ridx: &VerifyRegionIndex,
        is_rc: &[bool],
    ) -> Self {
        let nv = module.values.len();
        let mut adj = vec![Vec::new(); nv];
        let mut hard_escape = vec![false; nv];
        let mut val_res_regions = vec![Vec::new(); nv];
        let mut val_use_regions = vec![Vec::new(); nv];

        mark_non_fresh_origins(module, ridx, is_rc, &mut hard_escape);
        for (rid, reg) in module.regions.iter_enumerated() {
            let ri = rid.index();
            let blocked = ri >= ridx.in_crypto.len() || ridx.in_crypto[ri] || ridx.in_par[ri];
            for &rv in &reg.results {
                if is_rc[rv.index()] {
                    val_res_regions[rv.index()].push(rid);
                    if reg.kind == RegionKind::Function {
                        hard_escape[rv.index()] = true;
                    }
                }
            }
            for &nid in &reg.nodes {
                let Some(node) = module.nodes.get(nid) else {
                    continue;
                };
                let ins = module.node_inputs(nid).unwrap_or(&[]);
                let outs = module.node_outputs(nid).unwrap_or(&[]);
                for &iv in ins {
                    if !is_rc[iv.index()] {
                        continue;
                    }
                    val_use_regions[iv.index()].push(rid);
                    if blocked {
                        hard_escape[iv.index()] = true;
                    }
                }
                add_node_adj(
                    module,
                    node.kind,
                    ins,
                    outs,
                    is_rc,
                    &mut adj,
                    &mut hard_escape,
                );
                if let Some(nops) = rc_plan.node(nid) {
                    for &op in &nops.pre {
                        if let RcOp::TryReuse { from, target_node } = op
                            && let Some(&ov) =
                                module.node_outputs(target_node).and_then(|o| o.first())
                            && is_rc[from.index()]
                            && is_rc[ov.index()]
                        {
                            add_edge(&mut adj, from.index(), ov.index());
                        }
                    }
                }
            }
        }
        Self {
            adj,
            hard_escape,
            val_res_regions,
            val_use_regions,
        }
    }
}

fn mark_non_fresh_origins(
    module: &ZirModule,
    ridx: &VerifyRegionIndex,
    is_rc: &[bool],
    hard_escape: &mut [bool],
) {
    for (vid, vdef) in module.values.iter_enumerated() {
        let idx = vid.index();
        if !is_rc[idx] {
            continue;
        }
        let ri = vdef.region.index();
        if ri >= ridx.in_crypto.len() || ridx.in_crypto[ri] || ridx.in_par[ri] {
            hard_escape[idx] = true;
        } else if !is_arena_fresh_alloc(module, vid) {
            hard_escape[idx] = match vdef.origin {
                ValueOrigin::RegionParam { region, .. } => module
                    .regions
                    .get(region)
                    .is_none_or(|r| r.kind == RegionKind::Function),
                ValueOrigin::NodeOutput { node, .. } => matches!(
                    module.nodes.get(node).map(|n| n.kind),
                    None | Some(
                        NodeKind::Const(_)
                            | NodeKind::Apply { .. }
                            | NodeKind::PortCall { .. }
                            | NodeKind::ParBool { .. }
                            | NodeKind::ParFork { .. }
                            | NodeKind::DagSchedule { .. }
                            | NodeKind::Return
                    )
                ),
            };
        }
    }
}

#[inline]
fn add_edge(adj: &mut [Vec<usize>], a: usize, b: usize) {
    if a != b {
        adj[a].push(b);
        adj[b].push(a);
    }
}

fn add_pair_edges(adj: &mut [Vec<usize>], is_rc: &[bool], a: &[ValueId], b: &[ValueId]) {
    for (&va, &vb) in a.iter().zip(b.iter()) {
        if is_rc[va.index()] && is_rc[vb.index()] {
            add_edge(adj, va.index(), vb.index());
        }
    }
}

fn add_node_adj(
    module: &ZirModule,
    kind: NodeKind,
    ins: &[ValueId],
    outs: &[ValueId],
    is_rc: &[bool],
    adj: &mut [Vec<usize>],
    hard_escape: &mut [bool],
) {
    match kind {
        NodeKind::Apply { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::Return
        | NodeKind::ParBool { .. }
        | NodeKind::ParFork { .. }
        | NodeKind::DagSchedule { .. } => {
            for &iv in ins {
                if is_rc[iv.index()] {
                    hard_escape[iv.index()] = true;
                }
            }
        }
        NodeKind::Prim(op) if prim_links_heap_values(op) => {
            for &ov in outs {
                if is_rc[ov.index()] {
                    for &iv in ins {
                        if is_rc[iv.index()] {
                            add_edge(adj, iv.index(), ov.index());
                        }
                    }
                }
            }
        }
        NodeKind::Lambda { body, .. } => {
            if let Some(&lo) = outs.first()
                && is_rc[lo.index()]
            {
                for &iv in ins {
                    if is_rc[iv.index()] {
                        add_edge(adj, iv.index(), lo.index());
                    }
                }
                if let Some(reg) = module.regions.get(body) {
                    for &rv in &reg.results {
                        if is_rc[rv.index()] {
                            add_edge(adj, rv.index(), lo.index());
                        }
                    }
                }
            }
        }
        NodeKind::Gamma { branches } => {
            let fwd = if ins.len() > 1 { &ins[1..] } else { &[] };
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                if let Some(reg) = module.regions.get(br) {
                    add_pair_edges(adj, is_rc, fwd, &reg.params);
                    add_pair_edges(adj, is_rc, &reg.results, outs);
                }
            }
        }
        NodeKind::Theta { body } => {
            if let Some(reg) = module.regions.get(body) {
                let tail = if reg.results.len() > 1 {
                    &reg.results[1..]
                } else {
                    &[]
                };
                add_pair_edges(adj, is_rc, ins, &reg.params);
                add_pair_edges(adj, is_rc, tail, &reg.params);
                add_pair_edges(adj, is_rc, tail, outs);
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            if let Some(reg) = module.regions.get(body) {
                add_pair_edges(adj, is_rc, ins, &reg.params);
                add_pair_edges(adj, is_rc, &reg.results, outs);
            }
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                if let Some(hreg) = module.regions.get(arm.handler) {
                    add_pair_edges(adj, is_rc, &hreg.results, outs);
                }
            }
            if let Some(dr) = default_arm
                && let Some(dreg) = module.regions.get(dr)
            {
                add_pair_edges(adj, is_rc, &dreg.results, outs);
            }
        }
        NodeKind::LoadParam { .. } | NodeKind::Const(_) | NodeKind::Prim(_) => {}
    }
}
