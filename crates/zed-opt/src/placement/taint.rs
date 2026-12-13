//! Strictly iterative `O(V + E)` monotone `#secret` boolean lattice taint
//! propagation over all ZIR node operands, structured child regions, and
//! `ddg_ranks` edges (`design/05-05 §3.1`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{ApplyTarget, Node, NodeId, NodeKind, RegionId, ValueId, ZirModule};

use super::model::PlacementConfig;

#[inline]
fn push_checked(edges: &mut Vec<(usize, usize)>, u: usize, v: usize, limit: usize) {
    if u < limit && v < limit {
        edges.push((u, v));
    }
}

fn push_standard_node_edges(
    inputs: &[ValueId],
    outputs: &[ValueId],
    node_v: usize,
    total: usize,
    edges: &mut Vec<(usize, usize)>,
) {
    for &inp in inputs {
        push_checked(edges, inp.index(), node_v, total);
    }
    for &out in outputs {
        push_checked(edges, node_v, out.index(), total);
    }
}

fn push_gamma_branch_edges(
    module: &ZirModule,
    br_id: RegionId,
    node_v: usize,
    inputs: &[ValueId],
    outputs: &[ValueId],
    total: usize,
    edges: &mut Vec<(usize, usize)>,
) {
    if let Some(reg) = module.regions.get(br_id) {
        let num_vals = total.saturating_sub(module.nodes.len());
        for &inner_nid in &reg.nodes {
            push_checked(edges, node_v, num_vals + inner_nid.index(), total);
        }
        for &p in &reg.params {
            push_checked(edges, node_v, p.index(), total);
        }
        for (&inp, &p) in inputs.iter().skip(1).zip(reg.params.iter()) {
            push_checked(edges, inp.index(), p.index(), total);
        }
        for (&res, &out) in reg.results.iter().zip(outputs.iter()) {
            push_checked(edges, res.index(), out.index(), total);
        }
    }
}

fn push_theta_edges(
    module: &ZirModule,
    body_id: RegionId,
    node_v: usize,
    inputs: &[ValueId],
    outputs: &[ValueId],
    total: usize,
    edges: &mut Vec<(usize, usize)>,
) {
    if let Some(reg) = module.regions.get(body_id) {
        let num_vals = total.saturating_sub(module.nodes.len());
        for &inner_nid in &reg.nodes {
            push_checked(edges, node_v, num_vals + inner_nid.index(), total);
        }
        for (&inp, &p) in inputs.iter().zip(reg.params.iter()) {
            push_checked(edges, inp.index(), p.index(), total);
        }
        for &cond in reg.results.iter().take(1) {
            push_checked(edges, cond.index(), node_v, total);
        }
        for &p in &reg.params {
            push_checked(edges, node_v, p.index(), total);
        }
        for &out in outputs {
            push_checked(edges, node_v, out.index(), total);
        }
        for (&res, &p) in reg.results.iter().skip(1).zip(reg.params.iter()) {
            push_checked(edges, res.index(), p.index(), total);
        }
        for (&res, &out) in reg.results.iter().skip(1).zip(outputs.iter()) {
            push_checked(edges, res.index(), out.index(), total);
        }
    }
}

fn push_else_handler_edges(
    module: &ZirModule,
    reg_id: RegionId,
    node_v: usize,
    total: usize,
    edges: &mut Vec<(usize, usize)>,
) {
    if let Some(reg) = module.regions.get(reg_id) {
        let num_vals = total.saturating_sub(module.nodes.len());
        for &inner_nid in &reg.nodes {
            push_checked(edges, node_v, num_vals + inner_nid.index(), total);
        }
        for &p in &reg.params {
            push_checked(edges, node_v, p.index(), total);
        }
        for &res in &reg.results {
            push_checked(edges, res.index(), node_v, total);
        }
    }
}

fn push_region_io_edges(
    module: &ZirModule,
    reg_id: RegionId,
    node_v: usize,
    inputs: &[ValueId],
    total: usize,
    edges: &mut Vec<(usize, usize)>,
) {
    if let Some(reg) = module.regions.get(reg_id) {
        for (&inp, &p) in inputs.iter().zip(reg.params.iter()) {
            push_checked(edges, inp.index(), p.index(), total);
        }
        for &res in &reg.results {
            push_checked(edges, res.index(), node_v, total);
        }
    }
}

fn push_direct_apply_edges(
    module: &ZirModule,
    fid: zed_zir::FuncId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    total: usize,
    edges: &mut Vec<(usize, usize)>,
) {
    if let Some(body) = module
        .funcs
        .get(fid)
        .and_then(|f| module.regions.get(f.body))
    {
        for (&arg, &param) in inputs.iter().zip(body.params.iter()) {
            push_checked(edges, arg.index(), param.index(), total);
        }
        for (&res, &out) in body.results.iter().zip(outputs.iter()) {
            push_checked(edges, res.index(), out.index(), total);
        }
    }
}

fn push_val_node_edges(
    module: &ZirModule,
    nid: NodeId,
    node: &Node,
    num_vals: usize,
    edges: &mut Vec<(usize, usize)>,
) {
    let total = num_vals + module.nodes.len();
    let node_v = num_vals + nid.index();
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    let outputs = module.node_outputs(nid).unwrap_or(&[]);
    match node.kind {
        NodeKind::LoadParam { index } => {
            push_standard_node_edges(inputs, outputs, node_v, total, edges);
            if let Some(&param) = module
                .regions
                .get(node.region)
                .and_then(|r| r.params.get(index as usize))
            {
                push_checked(edges, param.index(), node_v, total);
            }
        }
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => {
            push_standard_node_edges(inputs, outputs, node_v, total, edges);
            push_direct_apply_edges(module, fid, inputs, outputs, total, edges);
        }
        NodeKind::Lambda { body, .. } => {
            push_standard_node_edges(inputs, outputs, node_v, total, edges);
            push_else_handler_edges(module, body, node_v, total, edges);
        }
        NodeKind::Gamma { branches } => {
            for &pred in inputs.iter().take(1) {
                push_checked(edges, pred.index(), node_v, total);
            }
            for &out in outputs {
                push_checked(edges, node_v, out.index(), total);
            }
            for &br_id in module.gamma_branches(branches).unwrap_or(&[]) {
                push_gamma_branch_edges(module, br_id, node_v, inputs, outputs, total, edges);
            }
        }
        NodeKind::Theta { body } => {
            push_theta_edges(module, body, node_v, inputs, outputs, total, edges);
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            push_standard_node_edges(inputs, outputs, node_v, total, edges);
            push_region_io_edges(module, body, node_v, inputs, total, edges);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                push_else_handler_edges(module, arm.handler, node_v, total, edges);
            }
            if let Some(def_reg) = default_arm {
                push_else_handler_edges(module, def_reg, node_v, total, edges);
            }
        }
        NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            push_standard_node_edges(inputs, outputs, node_v, total, edges);
            for &br_id in module.gamma_branches(branches).unwrap_or(&[]) {
                push_region_io_edges(module, br_id, node_v, inputs, total, edges);
            }
        }
        _ => push_standard_node_edges(inputs, outputs, node_v, total, edges),
    }
}

fn solve_taint_bfs(total: usize, edges: &[(usize, usize)], seeds: &[usize]) -> Vec<bool> {
    let mut out_deg = vec![0usize; total];
    for &(u, _) in edges {
        out_deg[u] += 1;
    }
    let mut offsets = Vec::with_capacity(total + 1);
    let mut acc = 0usize;
    offsets.push(0);
    for &d in &out_deg {
        acc += d;
        offsets.push(acc);
    }
    let mut cursor = offsets[..total].to_vec();
    let mut succs = vec![0usize; acc];
    for &(u, v) in edges {
        succs[cursor[u]] = v;
        cursor[u] += 1;
    }

    let mut tainted = vec![false; total];
    let mut queue = Vec::with_capacity(seeds.len());
    for &s in seeds {
        if s < total && !tainted[s] {
            tainted[s] = true;
            queue.push(s);
        }
    }
    let mut head = 0usize;
    while head < queue.len() {
        let u = queue[head];
        head += 1;
        for &v in &succs[offsets[u]..offsets[u + 1]] {
            if !tainted[v] {
                tainted[v] = true;
                queue.push(v);
            }
        }
    }
    tainted
}

fn seed_subtree_values(
    module: &ZirModule,
    roots: &[RegionId],
    num_vals: usize,
    seeds: &mut Vec<usize>,
) {
    let mut stack: Vec<RegionId> = roots.to_vec();
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        seeds.extend(
            reg.params
                .iter()
                .map(|p| p.index())
                .filter(|&i| i < num_vals),
        );
        for &nid in &reg.nodes {
            seeds.push(num_vals + nid.index());
            seeds.extend(
                module
                    .node_outputs(nid)
                    .unwrap_or(&[])
                    .iter()
                    .map(|o| o.index())
                    .filter(|&i| i < num_vals),
            );
            if let Some(node) = module.nodes.get(nid) {
                match node.kind {
                    NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => stack.push(body),
                    NodeKind::Gamma { branches }
                    | NodeKind::ParBool { branches, .. }
                    | NodeKind::ParFork { branches, .. }
                    | NodeKind::DagSchedule {
                        chunks: branches, ..
                    } => {
                        stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                    }
                    NodeKind::ElseHandle {
                        body,
                        arms,
                        default_arm,
                    } => {
                        stack.push(body);
                        stack.extend(
                            module
                                .else_arms(arms)
                                .unwrap_or(&[])
                                .iter()
                                .map(|a| a.handler),
                        );
                        stack.extend(default_arm);
                    }
                    _ => {}
                }
            }
        }
    }
}

/// Computes the exact least fixed point of the monotone `#secret` boolean
/// taint lattice across ALL ZIR node operands, structured child regions, and
/// `ddg_ranks` edges in strictly iterative `O(V + E)` time.
pub(super) fn propagate_secret_taint(module: &ZirModule, config: &PlacementConfig) -> Vec<bool> {
    let n_ranks = module.ddg_ranks.len();
    let has_crypto_pf = module.par_fork_plans.iter().any(|p| p.cryptosafe);
    if config.cryptosafe_mode || !module.cryptosafe_funcs.is_empty() {
        return vec![true; n_ranks];
    }
    let has_full_scan_pb = module.nodes.iter_enumerated().any(|(_, n)| {
        matches!(
            n.kind,
            NodeKind::ParBool {
                full_scan: true,
                ..
            }
        )
    });
    if config.secret_values.is_empty() && !has_full_scan_pb && !has_crypto_pf {
        return vec![false; n_ranks];
    }

    let num_vals = module.values.len();
    let total = num_vals + module.nodes.len();
    let mut edges: Vec<(usize, usize)> = Vec::with_capacity(num_vals * 2 + n_ranks);
    for (nid, node) in module.nodes.iter_enumerated() {
        push_val_node_edges(module, nid, node, num_vals, &mut edges);
    }
    for r in &module.ddg_ranks {
        if let Some(src) = r.source
            && src.index() < num_vals
            && r.value.index() < num_vals
        {
            edges.push((src.index(), r.value.index()));
        }
    }

    let mut seeds = Vec::new();
    for &sv in &config.secret_values {
        if sv.index() < num_vals {
            seeds.push(sv.index());
        }
    }
    for pf in &module.par_fork_plans {
        if pf.cryptosafe && pf.node.index() < module.nodes.len() {
            seeds.push(num_vals + pf.node.index());
            if let Some(Node {
                kind: NodeKind::ParFork { branches, .. },
                ..
            }) = module.nodes.get(pf.node)
            {
                let brs = module.par_fork_branches(*branches).unwrap_or(&[]);
                seed_subtree_values(module, brs, num_vals, &mut seeds);
            }
        }
    }
    for (nid, node) in module.nodes.iter_enumerated() {
        if let NodeKind::ParBool {
            full_scan: true,
            branches,
            ..
        } = node.kind
        {
            seeds.push(num_vals + nid.index());
            let brs = module.par_bool_branches(branches).unwrap_or(&[]);
            seed_subtree_values(module, brs, num_vals, &mut seeds);
        }
    }

    let tainted = solve_taint_bfs(total, &edges, &seeds);
    module
        .ddg_ranks
        .iter()
        .map(|r| {
            config.secret_values.contains(&r.value)
                || (r.value.index() < num_vals && tainted[r.value.index()])
        })
        .collect()
}
