//! Single-pass `O(V + E)` value-flow taint BFS and hole-parameter loop-back
//! provenance verification backing [`super`] (`R4-R4-U1`).

use std::collections::VecDeque;

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{ConstVal, NodeId, NodeKind, Region, RegionId, ValueId, ValueOrigin, ZirModule};

use super::{bad, const_val_of, is_unit_const};
use crate::CodegenError;

struct ThetaFlowGraph {
    edges: FastHashMap<ValueId, Vec<ValueId>>,
    gamma_param_in: FastHashMap<ValueId, ValueId>,
}

/// Computes all `ValueId`s in `theta_body` that depend on any `Theta` carried
/// parameter capable of holding a `BoxAllocZeroed` cell, in strictly `O(V + E)`
/// time across `Gamma`, `ElseHandle`, nested `Theta`, and nested `Lambda` nodes,
/// and verifies that every continuing loop-back value of a `Unit`-initialized
/// hole parameter traces strictly to a hole parameter, `Unit`, or `box_nid`.
pub(super) fn analyze_theta_carried_cells(
    zir: &ZirModule,
    theta_body: RegionId,
    tb_reg: &Region,
    hole_params: &FastHashSet<u32>,
    box_nid: NodeId,
) -> Result<FastHashSet<ValueId>, CodegenError> {
    let flow = build_theta_flow_graph(zir, theta_body);
    validate_hole_param_loopbacks(zir, tb_reg, hole_params, box_nid, &flow.gamma_param_in)?;

    let mut back_edges: FastHashMap<ValueId, Vec<ValueId>> = FastHashMap::default();
    for (&pv, &rv) in tb_reg.params.iter().zip(tb_reg.results.iter().skip(1)) {
        back_edges.entry(rv).or_default().push(pv);
    }

    // Pass 1 (O(V + E) single BFS with loop-back edges): find every carried
    // param reachable from `hole_params` or `box_nid`.
    let mut seeds = Vec::with_capacity(hole_params.len() + 1);
    for &p in hole_params {
        seeds.extend(tb_reg.params.get(p as usize).copied());
    }
    seeds.extend(zir.node_outputs(box_nid).unwrap_or(&[]).iter().copied());
    let reach = bfs_taint(&flow.edges, Some(&back_edges), &seeds);

    // Pass 2 (O(V + E) single BFS without loop-back edges or `box_nid`): mark
    // every value in the current iteration derived from any carried cell param.
    let mut carried_seeds = Vec::new();
    for (p, &pv) in tb_reg.params.iter().enumerate() {
        if hole_params.contains(&(p as u32)) || reach.contains(&pv) {
            carried_seeds.push(pv);
        }
    }
    Ok(bfs_taint(&flow.edges, None, &carried_seeds))
}

fn bfs_taint(
    edges: &FastHashMap<ValueId, Vec<ValueId>>,
    back_edges: Option<&FastHashMap<ValueId, Vec<ValueId>>>,
    seeds: &[ValueId],
) -> FastHashSet<ValueId> {
    let mut visited = FastHashSet::default();
    let mut queue = VecDeque::with_capacity(seeds.len());
    for &v in seeds {
        if visited.insert(v) {
            queue.push_back(v);
        }
    }
    while let Some(v) = queue.pop_front() {
        for &dst in edges.get(&v).map_or(&[][..], Vec::as_slice) {
            if visited.insert(dst) {
                queue.push_back(dst);
            }
        }
        if let Some(be) = back_edges {
            for &dst in be.get(&v).map_or(&[][..], Vec::as_slice) {
                if visited.insert(dst) {
                    queue.push_back(dst);
                }
            }
        }
    }
    visited
}

fn build_theta_flow_graph(zir: &ZirModule, theta_body: RegionId) -> ThetaFlowGraph {
    let mut flow = ThetaFlowGraph {
        edges: FastHashMap::default(),
        gamma_param_in: FastHashMap::default(),
    };
    let mut work = vec![theta_body];
    while let Some(rid) = work.pop() {
        let (params, nodes) = zir
            .regions
            .get(rid)
            .map_or((&[][..], &[][..]), |r| (&r.params, &r.nodes));
        for (nid, node) in nodes
            .iter()
            .copied()
            .filter_map(|nid| zir.nodes.get(nid).map(|n| (nid, n)))
        {
            add_node_flow_edges(zir, params, nid, node.kind, &mut flow, &mut work);
        }
    }
    flow
}

fn add_node_flow_edges(
    zir: &ZirModule,
    params: &[ValueId],
    nid: NodeId,
    kind: NodeKind,
    flow: &mut ThetaFlowGraph,
    work: &mut Vec<RegionId>,
) {
    let ins = zir.node_inputs(nid).unwrap_or(&[]);
    let outs = zir.node_outputs(nid).unwrap_or(&[]);
    match kind {
        NodeKind::LoadParam { index } => {
            for (&pv, &out) in params
                .get(index as usize)
                .iter()
                .copied()
                .zip(outs.first().iter().copied())
            {
                flow.edges.entry(pv).or_default().push(out);
            }
        }
        NodeKind::Gamma { branches } => {
            for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                wire_gamma_branch(zir, br, ins, outs, flow, work);
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            wire_child_region(zir, body, ins, outs, &mut flow.edges, work);
            let body_res = zir.regions.get(body).map_or(&[][..], |r| &r.results);
            for arm in zir.else_arms(arms).unwrap_or(&[]) {
                wire_else_handler(zir, arm.handler, body_res, ins, outs, &mut flow.edges, work);
            }
            if let Some(def_r) = default_arm {
                wire_else_handler(zir, def_r, body_res, ins, outs, &mut flow.edges, work);
            }
        }
        NodeKind::Theta { body } => {
            let (bparams, bres) = zir
                .regions
                .get(body)
                .map_or((&[][..], &[][..]), |r| (&r.params, &r.results));
            for (&bp, &iv) in bparams.iter().zip(ins) {
                flow.edges.entry(iv).or_default().push(bp);
            }
            for (&bp, &rv) in bparams.iter().zip(bres.iter().skip(1)) {
                flow.edges.entry(rv).or_default().push(bp);
            }
            for (&rv, &ov) in bres.iter().skip(1).zip(outs) {
                flow.edges.entry(rv).or_default().push(ov);
            }
            work.push(body);
        }
        NodeKind::Lambda { body, .. } => {
            for &iv in ins {
                flow.edges
                    .entry(iv)
                    .or_default()
                    .extend(outs.iter().copied());
            }
            wire_child_region(zir, body, &[], outs, &mut flow.edges, work);
        }
        _ => {
            for &iv in ins {
                flow.edges
                    .entry(iv)
                    .or_default()
                    .extend(outs.iter().copied());
            }
        }
    }
}

fn wire_gamma_branch(
    zir: &ZirModule,
    br: RegionId,
    ins: &[ValueId],
    outs: &[ValueId],
    flow: &mut ThetaFlowGraph,
    work: &mut Vec<RegionId>,
) {
    let (bparams, bres) = zir
        .regions
        .get(br)
        .map_or((&[][..], &[][..]), |r| (&r.params, &r.results));
    for (&bp, &fwd) in bparams.iter().zip(ins.iter().skip(1)) {
        flow.edges.entry(fwd).or_default().push(bp);
        flow.gamma_param_in.insert(bp, fwd);
    }
    for (&rv, &ov) in bres.iter().zip(outs) {
        flow.edges.entry(rv).or_default().push(ov);
    }
    work.push(br);
}

fn wire_child_region(
    zir: &ZirModule,
    cr: RegionId,
    ins: &[ValueId],
    outs: &[ValueId],
    edges: &mut FastHashMap<ValueId, Vec<ValueId>>,
    work: &mut Vec<RegionId>,
) {
    let (cparams, cres) = zir
        .regions
        .get(cr)
        .map_or((&[][..], &[][..]), |r| (&r.params, &r.results));
    for (&cp, &iv) in cparams.iter().zip(ins) {
        edges.entry(iv).or_default().push(cp);
    }
    for (&rv, &ov) in cres.iter().zip(outs) {
        edges.entry(rv).or_default().push(ov);
    }
    work.push(cr);
}

fn wire_else_handler(
    zir: &ZirModule,
    hr: RegionId,
    body_res: &[ValueId],
    ins: &[ValueId],
    outs: &[ValueId],
    edges: &mut FastHashMap<ValueId, Vec<ValueId>>,
    work: &mut Vec<RegionId>,
) {
    // Handler params are `[caught atom, forwarded inputs...]`: forwarded input `i`
    // binds `params[1 + i]`, and the caught body result binds `params[0]`.
    wire_child_region(zir, hr, &[], outs, edges, work);
    let hparams = zir.regions.get(hr).map_or(&[][..], |r| &r.params);
    if let Some((&err_param, fwd_params)) = hparams.split_first() {
        for &rv in body_res {
            edges.entry(rv).or_default().push(err_param);
        }
        for (&hp, &iv) in fwd_params.iter().zip(ins) {
            edges.entry(iv).or_default().push(hp);
        }
    }
}

fn validate_hole_param_loopbacks(
    zir: &ZirModule,
    tb_reg: &Region,
    hole_params: &FastHashSet<u32>,
    box_nid: NodeId,
    gamma_param_in: &FastHashMap<ValueId, ValueId>,
) -> Result<(), CodegenError> {
    let hole_vids: FastHashSet<ValueId> = hole_params
        .iter()
        .filter_map(|&p| tb_reg.params.get(p as usize).copied())
        .collect();
    let box_outs: FastHashSet<ValueId> = zir
        .node_outputs(box_nid)
        .unwrap_or(&[])
        .iter()
        .copied()
        .collect();
    let root_cont = tb_reg.results.first().copied();
    let mut visited: FastHashSet<(ValueId, bool)> = FastHashSet::default();
    let mut work: Vec<(ValueId, Option<ValueId>)> = Vec::new();
    for &p in hole_params {
        if let Some(&rv) = tb_reg.results.get(1 + p as usize) {
            work.push((rv, root_cont));
        }
    }
    while let Some((val, cont)) = work.pop() {
        let tracks_cont = matches_own_gamma_cont(zir, val, cont);
        if (tracks_cont && visited.contains(&(val, false))) || !visited.insert((val, tracks_cont)) {
            continue;
        }
        if is_unit_const(zir, val) || hole_vids.contains(&val) || box_outs.contains(&val) {
            continue;
        }
        if let Some(&fwd) = gamma_param_in.get(&val) {
            work.push((fwd, None));
            continue;
        }
        trace_hole_node_origin(zir, val, cont, &mut work)?;
    }
    Ok(())
}

fn matches_own_gamma_cont(zir: &ZirModule, val: ValueId, cont: Option<ValueId>) -> bool {
    let Some(cont_vid) = cont else {
        return false;
    };
    let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(val).map(|v| v.origin) else {
        return false;
    };
    matches!(
        zir.nodes.get(node).map(|n| n.kind),
        Some(NodeKind::Gamma { .. })
    ) && zir.node_outputs(node).and_then(|o| o.first().copied()) == Some(cont_vid)
}

fn trace_hole_node_origin(
    zir: &ZirModule,
    val: ValueId,
    cont: Option<ValueId>,
    work: &mut Vec<(ValueId, Option<ValueId>)>,
) -> Result<(), CodegenError> {
    const MSG: &str = "TRMC hole parameter loop-back must trace only to a hole parameter, Unit, or BoxAllocZeroed";
    let Some(ValueOrigin::NodeOutput { node, index }) = zir.values.get(val).map(|v| v.origin)
    else {
        return Err(bad(MSG));
    };
    match zir.nodes.get(node).map(|n| (n.region, n.kind)) {
        Some((rid, NodeKind::LoadParam { index: pidx })) => {
            let pv = crate::need(
                zir.regions
                    .get(rid)
                    .and_then(|r| r.params.get(pidx as usize)),
                MSG,
            )?;
            work.push((*pv, cont));
            Ok(())
        }
        Some((_, NodeKind::Gamma { branches })) => {
            let g_outs = zir.node_outputs(node).unwrap_or(&[]);
            let tracks_cont = cont.is_some() && g_outs.first().copied() == cont;
            for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                let bres = zir.regions.get(br).map_or(&[][..], |r| &r.results);
                if tracks_cont && bres.first().is_some_and(|&c| is_false_const(zir, c)) {
                    continue;
                }
                let rv = crate::need(bres.get(index as usize), MSG)?;
                let next_cont = tracks_cont.then(|| bres.first().copied()).flatten();
                work.push((*rv, next_cont));
            }
            Ok(())
        }
        _ => Err(bad(MSG)),
    }
}

fn is_false_const(zir: &ZirModule, vid: ValueId) -> bool {
    matches!(const_val_of(zir, vid), Some(ConstVal::Bool(false)))
}
