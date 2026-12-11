//! Strictly `O(V + E + R)` DDG-rank preservation and monotone closure pruning
//! across RVSDG compaction (`super::compact`).
//!
//! Ensures every surviving entry in `out.ddg_ranks` satisfies all invariants
//! enforced by `zed_zir::validate_module`: valid `source` link, matching
//! `Tier2VersionedRead` epoch, strict `VersionRank` monotonicity along source
//! links, child region parameter bindings, direct node inputs, `LoadParam`
//! region parameters, and child region results.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{
    DdgEdgeRank, ForkMode, NodeId, NodeKind, RegionId, ValueDdgRank, ValueId, ZirModule,
};

use super::purity_cache::for_each_child_region;

/// Remaps `module.ddg_ranks` into `out` and transitively prunes any entry
/// whose source, operand, child-parameter, or child-result rank invariant was
/// invalidated by rewrite substitutions or synthesized unranked nodes.
pub(super) fn preserve_ddg_ranks(
    module: &ZirModule,
    value_map: &[Option<ValueId>],
    map_live: &impl Fn(ValueId) -> Option<ValueId>,
    out: &mut ZirModule,
) {
    if module.ddg_ranks.is_empty() {
        return;
    }
    let n_vals = out.values.len();
    let mut by_val: Vec<Option<ValueDdgRank>> = vec![None; n_vals];
    let mut order: Vec<(ValueId, ValueDdgRank)> = Vec::with_capacity(module.ddg_ranks.len());
    for rank in &module.ddg_ranks {
        let Some(new_val) = value_map.get(rank.value.index()).copied().flatten() else {
            continue;
        };
        if new_val.index() >= n_vals || by_val[new_val.index()].is_some() {
            continue;
        }
        let new_src = match rank.source {
            Some(s) => match map_live(s) {
                Some(ns) if ns != new_val && ns.index() < n_vals => Some(ns),
                _ => continue,
            },
            None => None,
        };
        let remapped = ValueDdgRank::new(new_val, new_src, rank.edge_rank, rank.version_rank);
        by_val[new_val.index()] = Some(remapped);
        order.push((new_val, remapped));
    }

    let mut dependents: Vec<Vec<ValueId>> = vec![Vec::new(); n_vals];
    let mut queue: Vec<ValueId> = Vec::new();
    collect_source_constraints(&order, &mut by_val, &mut dependents, &mut queue);
    collect_node_constraints(out, &mut by_val, &mut dependents, &mut queue);

    while let Some(dropped) = queue.pop() {
        for &dep in &dependents[dropped.index()] {
            if by_val[dep.index()].take().is_some() {
                queue.push(dep);
            }
        }
    }

    for (v, _) in order {
        if let Some(rank) = by_val[v.index()] {
            out.ddg_ranks.push(rank);
        }
    }
}

fn drop_val(v: ValueId, by_val: &mut [Option<ValueDdgRank>], queue: &mut Vec<ValueId>) {
    if by_val[v.index()].take().is_some() {
        queue.push(v);
    }
}

fn require_precedes(
    pred: ValueId,
    succ: ValueId,
    by_val: &mut [Option<ValueDdgRank>],
    dependents: &mut [Vec<ValueId>],
    queue: &mut Vec<ValueId>,
) {
    let Some(sr) = by_val[succ.index()] else {
        return;
    };
    let ok =
        by_val[pred.index()].is_some_and(|pr| pr.version_rank.strictly_precedes(sr.version_rank));
    if ok {
        dependents[pred.index()].push(succ);
    } else {
        drop_val(succ, by_val, queue);
    }
}

fn collect_source_constraints(
    order: &[(ValueId, ValueDdgRank)],
    by_val: &mut [Option<ValueDdgRank>],
    dependents: &mut [Vec<ValueId>],
    queue: &mut Vec<ValueId>,
) {
    for &(v, entry) in order {
        let Some(src) = entry.source else {
            continue;
        };
        let ok = by_val[src.index()].is_some_and(|sr| {
            let epoch_ok = match entry.edge_rank {
                DdgEdgeRank::Tier2VersionedRead { ver_epoch } => sr.version_rank.epoch == ver_epoch,
                _ => true,
            };
            epoch_ok && sr.version_rank.strictly_precedes(entry.version_rank)
        });
        if ok {
            dependents[src.index()].push(v);
        } else {
            drop_val(v, by_val, queue);
        }
    }
}

fn collect_node_constraints(
    out: &ZirModule,
    by_val: &mut [Option<ValueDdgRank>],
    dependents: &mut [Vec<ValueId>],
    queue: &mut Vec<ValueId>,
) {
    for (nid, node) in out.nodes.iter_enumerated() {
        collect_child_param_edges(out, nid, node.kind, by_val, dependents, queue);
        let outputs = out.node_outputs(nid).unwrap_or(&[]);
        if !outputs.iter().any(|&o| by_val[o.index()].is_some()) {
            continue;
        }
        for &inp in out.node_inputs(nid).unwrap_or(&[]) {
            for &o in outputs {
                require_precedes(inp, o, by_val, dependents, queue);
            }
        }
        if let NodeKind::LoadParam { index } = node.kind
            && let Some(&first_out) = outputs.first()
            && let Some(&param) = out
                .values
                .get(first_out)
                .and_then(|d| out.regions.get(d.region))
                .and_then(|r| r.params.get(index as usize))
        {
            for &o in outputs {
                require_precedes(param, o, by_val, dependents, queue);
            }
        }
        if !matches!(node.kind, NodeKind::Lambda { .. }) {
            for_each_child_region(out, nid, |rid| {
                if let Some(reg) = out.regions.get(rid) {
                    for &rv in &reg.results {
                        for &o in outputs {
                            require_precedes(rv, o, by_val, dependents, queue);
                        }
                    }
                }
            });
        }
    }
}

fn collect_child_param_edges(
    out: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    by_val: &mut [Option<ValueDdgRank>],
    dependents: &mut [Vec<ValueId>],
    queue: &mut Vec<ValueId>,
) {
    let inputs = out.node_inputs(nid).unwrap_or(&[]);
    let mut bind_slice = |rid: RegionId, inp_slice: &[ValueId], param_off: usize| {
        let params = out.regions.get(rid).map_or(&[][..], |r| &r.params);
        for (&inp, &param) in inp_slice.iter().zip(params.iter().skip(param_off)) {
            require_precedes(inp, param, by_val, dependents, queue);
        }
    };
    match kind {
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. } => {
            let strip_pred = matches!(
                kind,
                NodeKind::Gamma { .. }
                    | NodeKind::ParFork {
                        fork_mode: ForkMode::Guarded,
                        ..
                    }
            );
            let fwd = if strip_pred {
                inputs.get(1..).unwrap_or(&[])
            } else {
                inputs
            };
            for &br in out.gamma_branches(branches).unwrap_or(&[]) {
                bind_slice(br, fwd, 0);
            }
        }
        NodeKind::Theta { body } => bind_slice(body, inputs, 0),
        NodeKind::Lambda {
            body, param_count, ..
        } => bind_slice(body, inputs, param_count as usize),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            bind_slice(body, inputs, 0);
            for arm in out.else_arms(arms).unwrap_or(&[]) {
                bind_slice(arm.handler, inputs, 1);
            }
            if let Some(def_r) = default_arm {
                bind_slice(def_r, inputs, 1);
            }
        }
        _ => {}
    }
}
