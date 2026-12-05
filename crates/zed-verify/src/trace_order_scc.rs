#![forbid(unsafe_code)]

//! `O(V + E)` direct SSA operand / RVSDG region-boundary rank enforcement and
//! Tarjan recursive call-graph SCC completeness verification for
//! [`crate::trace_order::verify_trace_order_cert`].

use zed_ds::{DenseMap, DiGraphBuilder, Id, NodeId as DsNodeId, tarjan_scc};
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{ApplyTarget, FuncId, NodeKind, RegionId, ValueId, VersionRank, ZirModule};

use crate::trace_order::{TraceOrderError, check_version_rank_order};

/// Rejects any ranked node output that fails to strictly follow every ranked
/// direct input OR ranked nested region result of its defining node (`O(V + E)`).
pub(crate) fn verify_operand_rank_order(
    module: &ZirModule,
    rank_by_val: &DenseMap<ValueId, VersionRank>,
) -> Result<(), TraceOrderError> {
    for (nid, node) in module.nodes.iter_enumerated() {
        let mut latest_in = module
            .node_inputs(nid)
            .into_iter()
            .flatten()
            .filter_map(|&v| rank_by_val.get(v).map(|&r| (r, v)))
            .max();
        latest_in = max_child_region_result(module, node.kind, rank_by_val, latest_in);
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
        verify_child_param_order(module, nid, node.kind, rank_by_val)?;
    }
    Ok(())
}

fn verify_child_param_order(
    module: &ZirModule,
    nid: zed_zir::NodeId,
    kind: NodeKind,
    rank_by_val: &DenseMap<ValueId, VersionRank>,
) -> Result<(), TraceOrderError> {
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    let check_slice =
        |rid: RegionId, inp_slice: &[ValueId], param_off: usize| -> Result<(), TraceOrderError> {
            let params = module.regions.get(rid).map_or(&[][..], |r| &r.params);
            for (&inp, &param) in inp_slice.iter().zip(params.iter().skip(param_off)) {
                if let (Some(&ir), Some(&pr)) = (rank_by_val.get(inp), rank_by_val.get(param))
                    && !check_version_rank_order(ir, pr)
                {
                    return Err(TraceOrderError::NonIncreasingVersionRank {
                        value: param,
                        upstream: inp,
                    });
                }
            }
            Ok(())
        };
    match kind {
        NodeKind::Gamma { branches } => {
            let fwd = inputs.get(1..).unwrap_or(&[]);
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                check_slice(br, fwd, 0)?;
            }
        }
        NodeKind::Theta { body } => check_slice(body, inputs, 0)?,
        NodeKind::Lambda {
            body, param_count, ..
        } => check_slice(body, inputs, param_count as usize)?,
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            check_slice(body, inputs, 0)?;
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                check_slice(arm.handler, inputs, 1)?;
            }
            if let Some(def_r) = default_arm {
                check_slice(def_r, inputs, 1)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn max_child_region_result(
    module: &ZirModule,
    kind: NodeKind,
    rank_by_val: &DenseMap<ValueId, VersionRank>,
    mut acc: Option<(VersionRank, ValueId)>,
) -> Option<(VersionRank, ValueId)> {
    let mut absorb = |rid: RegionId| {
        let results = module.regions.get(rid).map_or(&[][..], |r| &r.results);
        for &rv in results {
            if let Some(&r) = rank_by_val.get(rv) {
                let cand = (r, rv);
                acc = Some(acc.map_or(cand, |cur| if cand > cur { cand } else { cur }));
            }
        }
    };
    match kind {
        NodeKind::Gamma { branches } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                absorb(br);
            }
        }
        NodeKind::Theta { body } => absorb(body),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            absorb(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                absorb(arm.handler);
            }
            if let Some(def_r) = default_arm {
                absorb(def_r);
            }
        }
        _ => {}
    }
    acc
}

/// Scans EVERY function in `module.funcs` (including all nested `Gamma`, `Theta`,
/// `ElseHandle`, and `Lambda` regions iteratively in `O(V + E)`), computes exact
/// call-graph SCCs via [`zed_ds::tarjan_scc`], and fails closed if any non-trivial
/// recursive SCC lacks a covering verified [`crate::TerminationCert`].
pub(crate) fn verify_recursive_scc_completeness(
    module: &ZirModule,
    scc_members: &FastHashMap<u32, FastHashSet<FuncId>>,
) -> Result<(), TraceOrderError> {
    let func_count = module.funcs.len();
    if func_count == 0 {
        return Ok(());
    }
    let mut gb = DiGraphBuilder::with_nodes(func_count);
    let mut has_self_edge = vec![false; func_count];
    let mut work: Vec<RegionId> = Vec::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        let src = fid.index();
        work.clear();
        work.push(func.body);
        while let Some(rid) = work.pop() {
            let nodes = module.regions.get(rid).map_or(&[][..], |r| &r.nodes);
            for node in nodes.iter().filter_map(|&nid| module.nodes.get(nid)) {
                match node.kind {
                    NodeKind::Apply {
                        target: ApplyTarget::Direct(callee),
                    } if callee.index() < func_count => {
                        let dst = callee.index();
                        gb.add_edge(DsNodeId(src as u32), DsNodeId(dst as u32));
                        if dst == src {
                            has_self_edge[src] = true;
                        }
                    }
                    NodeKind::Gamma { branches } => {
                        work.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                    }
                    NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => {
                        work.push(body);
                    }
                    NodeKind::ElseHandle {
                        body,
                        arms,
                        default_arm,
                    } => {
                        work.push(body);
                        for arm in module.else_arms(arms).unwrap_or(&[]) {
                            work.push(arm.handler);
                        }
                        if let Some(def_r) = default_arm {
                            work.push(def_r);
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    let scc_res = tarjan_scc(&gb.build());
    for comp in &scc_res.components {
        let is_recursive = comp.len() > 1 || (comp.len() == 1 && has_self_edge[comp[0].index()]);
        if !is_recursive {
            continue;
        }
        let covered = scc_members
            .values()
            .any(|members| comp.iter().all(|n| members.contains(&FuncId(n.0))));
        if !covered {
            let rep = FuncId(comp[0].0);
            return Err(TraceOrderError::UncertifiedRecursiveScc { func: rep });
        }
    }
    Ok(())
}
