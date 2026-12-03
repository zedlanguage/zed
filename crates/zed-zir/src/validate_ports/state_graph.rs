//! Iterative `O(V + E)` state-ness propagation graph, region post-order, and
//! `LoadParam` canonicalization helpers for [`super::validate_port_linearity`].

use zed_ds::Id;

use crate::facts::ZirType;
use crate::ir::{ApplyTarget, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::validate::for_each_child_region;

fn add_child_state_edges(
    m: &ZirModule,
    child: RegionId,
    fwd: &[ValueId],
    outs: &[ValueId],
    cfg: (usize, usize, bool),
    adj: &mut [Vec<ValueId>],
) {
    let (p_off, r_off, back) = cfg;
    let creg = &m.regions.as_slice()[child.index()];
    for (i, &fv) in fwd.iter().enumerate() {
        if let Some(&pv) = creg.params.get(p_off + i) {
            adj[fv.index()].push(pv);
            if m.edge_fact(fv).is_some_and(|f| f.ty == ZirType::Unknown) {
                adj[pv.index()].push(fv);
            }
        }
    }
    for (j, &rv) in creg.results.get(r_off..).unwrap_or(&[]).iter().enumerate() {
        let rv_unknown = m.edge_fact(rv).is_some_and(|f| f.ty == ZirType::Unknown);
        if let Some(&ov) = outs.get(j) {
            adj[rv.index()].push(ov);
            if rv_unknown {
                adj[ov.index()].push(rv);
            }
        }
        if back && let Some(&pv) = creg.params.get(j) {
            adj[rv.index()].push(pv);
            if rv_unknown {
                adj[pv.index()].push(rv);
            }
        }
    }
}

pub(super) fn propagate_region_states(m: &ZirModule, state: &mut [bool]) {
    let mut adj = vec![Vec::new(); m.values.len()];
    for (_, reg) in m.regions.iter_enumerated() {
        for &nid in &reg.nodes {
            let ins = m.node_inputs(nid).unwrap_or(&[]);
            let outs = m.node_outputs(nid).unwrap_or(&[]);
            match m.nodes.as_slice()[nid.index()].kind {
                NodeKind::LoadParam { index } => {
                    if let (Some(&pv), Some(&out)) = (reg.params.get(index as usize), outs.first())
                    {
                        adj[pv.index()].push(out);
                        adj[out.index()].push(pv);
                    }
                }
                NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } => {
                    let body = m.funcs.as_slice()[callee.index()].body;
                    add_child_state_edges(m, body, ins, outs, (0, 0, false), &mut adj);
                }
                NodeKind::Gamma { branches } => {
                    for &br in m.gamma_branches(branches).unwrap_or(&[]) {
                        add_child_state_edges(m, br, &ins[1..], outs, (0, 0, false), &mut adj);
                    }
                }
                NodeKind::Theta { body } => {
                    add_child_state_edges(m, body, ins, outs, (0, 1, true), &mut adj);
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    add_child_state_edges(m, body, ins, outs, (0, 0, false), &mut adj);
                    let arms = m.else_arms(arms).unwrap_or(&[]);
                    for hr in arms.iter().map(|a| a.handler).chain(default_arm) {
                        add_child_state_edges(m, hr, ins, outs, (1, 0, false), &mut adj);
                    }
                }
                NodeKind::Lambda {
                    body, param_count, ..
                } => {
                    let off = param_count as usize;
                    add_child_state_edges(m, body, ins, &[], (off, 0, false), &mut adj);
                }
                _ => {}
            }
        }
    }
    let mut work: Vec<ValueId> = state
        .iter()
        .enumerate()
        .filter_map(|(i, &s)| s.then_some(ValueId(u32::try_from(i).unwrap_or(u32::MAX))))
        .collect();
    while let Some(u) = work.pop() {
        for &v in &adj[u.index()] {
            if !state[v.index()] {
                state[v.index()] = true;
                work.push(v);
            }
        }
    }
}

pub(super) fn compute_region_postorder(
    module: &ZirModule,
    root_regions: &[RegionId],
) -> Vec<RegionId> {
    let mut post = Vec::with_capacity(module.regions.len());
    let mut stack: Vec<(RegionId, bool)> = root_regions.iter().rev().map(|&r| (r, false)).collect();
    while let Some((rid, expanded)) = stack.pop() {
        if expanded {
            post.push(rid);
            continue;
        }
        stack.push((rid, true));
        let start = stack.len();
        for &nid in &module.regions.as_slice()[rid.index()].nodes {
            let kind = module.nodes.as_slice()[nid.index()].kind;
            let _ = for_each_child_region(module, kind, |child, _| {
                stack.push((child, false));
                Ok(())
            });
        }
        stack[start..].reverse();
    }
    post
}

pub(super) fn canon_val(module: &ZirModule, vid: ValueId) -> ValueId {
    if let Some(vdef) = module.values.get(vid)
        && let ValueOrigin::NodeOutput { node, .. } = vdef.origin
        && let Some(n) = module.nodes.get(node)
        && let NodeKind::LoadParam { index } = n.kind
        && let Some(&pv) = module
            .regions
            .get(n.region)
            .and_then(|r| r.params.get(index as usize))
    {
        return pv;
    }
    vid
}
