//! Shared IO-edge iterators, boundary-sharing helpers, and `O(V + E)` DAG
//! acyclicity / transitive-reduction verification for [`NodeKind::ParFork`]
//! and [`NodeKind::DagSchedule`] (`R7-02b/par-fork-plan`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;

use crate::ddg_rank::VersionRank;
use crate::error::ZirError;
use crate::ir::{IdSpan, NodeKind, ValueId, ZirModule};
use crate::par_fork::{DagChunkEdge, DagInputSource, DagSchedulePlan, ForkMode, JoinMode};

/// Maximum coarsened chunk count supported by `O(V + E)` word-packed transitive-reduction
/// bitset verification (`4 * 64 = 256` chunks).
pub const MAX_TRANSITIVE_REDUCE_CHUNKS: usize = 256;

/// Returns forwarded outer inputs (stripping leading `Bool` predicate on `Gamma`
/// or `ForkMode::Guarded` `ParFork`/`DagSchedule`).
#[must_use]
pub(crate) fn par_node_fwd_inputs(kind: NodeKind, inputs: &[ValueId]) -> &[ValueId] {
    let strip_pred = matches!(
        kind,
        NodeKind::Gamma { .. }
            | NodeKind::ParFork {
                fork_mode: ForkMode::Guarded,
                ..
            }
            | NodeKind::DagSchedule {
                fork_mode: ForkMode::Guarded,
                ..
            }
    );
    if strip_pred {
        inputs.get(1..).unwrap_or(&[])
    } else {
        inputs
    }
}

/// Visits every directed `(src, dst, is_output_edge)` value-transfer edge of a
/// [`NodeKind::ParFork`] node, stopping early if `f` returns `false`.
fn visit_par_fork_directed(
    module: &ZirModule,
    join_mode: JoinMode,
    fork_mode: ForkMode,
    branches: IdSpan,
    inputs: &[ValueId],
    outputs: &[ValueId],
    f: &mut dyn FnMut(ValueId, ValueId, bool) -> bool,
) -> bool {
    let fwd = if matches!(fork_mode, ForkMode::Guarded) {
        inputs.get(1..).unwrap_or(&[])
    } else {
        inputs
    };
    for (br_idx, &br) in module
        .par_fork_branches(branches)
        .unwrap_or(&[])
        .iter()
        .enumerate()
    {
        let Some(breg) = module.regions.get(br) else {
            continue;
        };
        for (&inp, &bp) in fwd.iter().zip(&breg.params) {
            if !f(inp, bp, false) {
                return false;
            }
        }
        let target_out = match join_mode {
            JoinMode::All => outputs.get(br_idx).copied(),
            JoinMode::CancelOnFalse | JoinMode::CancelOnTrue => outputs.first().copied(),
            JoinMode::SpeculativeSelect => {
                crate::par_fork_validate::spec_select_target_out(module, br_idx, breg, outputs)
            }
        };
        if let (Some(&bres), Some(out)) = (breg.results.first(), target_out)
            && !f(bres, out, true)
        {
            return false;
        }
    }
    true
}

/// Visits every directed `(src, dst, is_output_edge)` value-transfer edge of a
/// [`NodeKind::DagSchedule`] node, stopping early if `f` returns `false`.
fn visit_dag_schedule_directed(
    module: &ZirModule,
    fork_mode: ForkMode,
    schedule_idx: u32,
    inputs: &[ValueId],
    outputs: &[ValueId],
    f: &mut dyn FnMut(ValueId, ValueId, bool) -> bool,
) -> bool {
    let Some(plan) = module.dag_schedule_plan(schedule_idx) else {
        return true;
    };
    let outer = if matches!(fork_mode, ForkMode::Guarded) {
        inputs.get(1..).unwrap_or(&[])
    } else {
        inputs
    };
    for meta in &plan.chunks {
        let Some(creg) = module.regions.get(meta.region) else {
            continue;
        };
        for (&src, &param) in meta.input_sources.iter().zip(&creg.params) {
            let src_val = match src {
                DagInputSource::OuterInput(slot) => outer.get(slot as usize).copied(),
                DagInputSource::ChunkOutput { chunk, result_idx } => plan
                    .chunks
                    .get(chunk as usize)
                    .and_then(|c| module.regions.get(c.region))
                    .and_then(|r| r.results.get(result_idx as usize))
                    .copied(),
            };
            if let Some(sv) = src_val
                && !f(sv, param, false)
            {
                return false;
            }
        }
    }
    for (&out, &(chunk, ridx)) in outputs.iter().zip(&plan.output_sources) {
        if let Some(&res) = plan
            .chunks
            .get(chunk as usize)
            .and_then(|c| module.regions.get(c.region))
            .and_then(|r| r.results.get(ridx as usize))
            && !f(res, out, true)
        {
            return false;
        }
    }
    true
}

fn visit_par_or_dag_directed_edge(
    module: &ZirModule,
    kind: NodeKind,
    inputs: &[ValueId],
    outputs: &[ValueId],
    f: &mut dyn FnMut(ValueId, ValueId, bool) -> bool,
) -> bool {
    match kind {
        NodeKind::ParFork {
            join_mode,
            fork_mode,
            branches,
            ..
        } => visit_par_fork_directed(module, join_mode, fork_mode, branches, inputs, outputs, f),
        NodeKind::DagSchedule {
            fork_mode,
            schedule_idx,
            ..
        } => visit_dag_schedule_directed(module, fork_mode, schedule_idx, inputs, outputs, f),
        _ => true,
    }
}

/// Visits every directed `(src, dst, is_output_edge)` value-transfer edge of a
/// [`NodeKind::ParFork`] or [`NodeKind::DagSchedule`] node.
pub(crate) fn try_for_each_par_or_dag_directed_edge<E>(
    module: &ZirModule,
    kind: NodeKind,
    inputs: &[ValueId],
    outputs: &[ValueId],
    mut f: impl FnMut(ValueId, ValueId, bool) -> Result<(), E>,
) -> Result<(), E> {
    let mut err: Option<E> = None;
    let _ =
        visit_par_or_dag_directed_edge(module, kind, inputs, outputs, &mut |src, dst, is_out| {
            if let Err(e) = f(src, dst, is_out) {
                err = Some(e);
                false
            } else {
                true
            }
        });
    err.map_or(Ok(()), Err)
}

/// Unified IO-edge visitor for [`NodeKind::ParFork`] and [`NodeKind::DagSchedule`].
pub(crate) fn try_for_each_par_or_dag_io_edge<E>(
    module: &ZirModule,
    kind: NodeKind,
    inputs: &[ValueId],
    outputs: &[ValueId],
    mut f: impl FnMut(ValueId, ValueId) -> Result<(), E>,
) -> Result<(), E> {
    try_for_each_par_or_dag_directed_edge(module, kind, inputs, outputs, |src, dst, is_out| {
        if is_out { f(dst, src) } else { f(src, dst) }
    })
}

/// Visits every directed `(producer, consumer)` dataflow and control-dependency
/// edge of a [`NodeKind::ParFork`] or [`NodeKind::DagSchedule`] node (forwarded
/// outer inputs, inter-chunk dependencies, guard/condition control edges, and
/// node outputs).
pub fn for_each_par_node_dataflow_edge(
    module: &ZirModule,
    kind: NodeKind,
    inputs: &[ValueId],
    outputs: &[ValueId],
    mut f: impl FnMut(ValueId, ValueId),
) {
    for_each_par_node_dataflow_edge_dyn(module, kind, inputs, outputs, &mut f);
}

fn for_each_par_node_dataflow_edge_dyn(
    module: &ZirModule,
    kind: NodeKind,
    inputs: &[ValueId],
    outputs: &[ValueId],
    f: &mut dyn FnMut(ValueId, ValueId),
) {
    let _ = visit_par_or_dag_directed_edge(module, kind, inputs, outputs, &mut |src, dst, _| {
        f(src, dst);
        true
    });
    let guarded = matches!(
        kind,
        NodeKind::ParFork {
            fork_mode: ForkMode::Guarded,
            ..
        } | NodeKind::DagSchedule {
            fork_mode: ForkMode::Guarded,
            ..
        }
    );
    if guarded && let Some(&g) = inputs.first() {
        for &ov in outputs {
            f(g, ov);
        }
    }
    if let NodeKind::ParFork {
        join_mode: JoinMode::SpeculativeSelect,
        branches,
        ..
    } = kind
        && let Some(&cond_br) = module.par_fork_branches(branches).and_then(|b| b.first())
        && let Some(&cond_res) = module.regions.get(cond_br).and_then(|r| r.results.first())
    {
        for &ov in outputs {
            f(cond_res, ov);
        }
    }
}

fn visit_par_boundary_val(
    module: &ZirModule,
    kind: NodeKind,
    inputs: &[ValueId],
    outputs: &[ValueId],
    f: &mut dyn FnMut(ValueId, &'static str) -> bool,
) -> bool {
    let is_par = matches!(
        kind,
        NodeKind::ParFork {
            fork_mode: ForkMode::Always | ForkMode::Guarded,
            ..
        } | NodeKind::DagSchedule {
            fork_mode: ForkMode::Always | ForkMode::Guarded,
            ..
        }
    );
    if !is_par {
        return true;
    }
    for &inp in par_node_fwd_inputs(kind, inputs) {
        if !f(inp, "parallel fork captured input") {
            return false;
        }
    }
    for &out in outputs {
        if !f(out, "parallel fork output") {
            return false;
        }
    }
    if let NodeKind::DagSchedule { chunks, .. } = kind {
        for &ch in module.dag_schedule_chunks(chunks).unwrap_or(&[]) {
            if let Some(reg) = module.regions.get(ch) {
                for &v in reg.params.iter().chain(&reg.results) {
                    if !f(v, "DagSchedule inter-chunk value") {
                        return false;
                    }
                }
            }
        }
    }
    true
}

/// Visits every boundary value that MUST be `MaybeShared` when a `ParFork` or
/// `DagSchedule` runs in parallel (`ForkMode::Always | ForkMode::Guarded`).
pub(crate) fn try_for_each_par_boundary_val<E>(
    module: &ZirModule,
    kind: NodeKind,
    inputs: &[ValueId],
    outputs: &[ValueId],
    mut f: impl FnMut(ValueId, &'static str) -> Result<(), E>,
) -> Result<(), E> {
    let mut err: Option<E> = None;
    let _ = visit_par_boundary_val(module, kind, inputs, outputs, &mut |v, label| {
        if let Err(e) = f(v, label) {
            err = Some(e);
            false
        } else {
            true
        }
    });
    err.map_or(Ok(()), Err)
}

/// Validates strict acyclicity via Kahn topological sort and strict transitive
/// reduction in `O(V + E)` using fixed 256-bit ancestor bitsets (`[u64; 4]`).
pub fn validate_dag_acyclic_and_transitive_reduced(
    index: usize,
    n: usize,
    edges: &[DagChunkEdge],
) -> Result<Vec<[u64; 4]>, ZirError> {
    if n > MAX_TRANSITIVE_REDUCE_CHUNKS {
        return Err(plan_err(
            "dag_schedule",
            index,
            "chunk count exceeds MAX_TRANSITIVE_REDUCE_CHUNKS",
        ));
    }
    let (adj, preds, mut indeg) = build_dag_adj(index, n, edges)?;
    let topo = kahn_topo_sort(index, n, &adj, &mut indeg)?;
    // `reach[v]` = strict ancestors of `v`; `indir[v]` = ancestors reachable via >= 2 hops.
    let mut reach = vec![[0u64; 4]; n];
    let mut indir = vec![[0u64; 4]; n];
    for &v in &topo {
        for &u in &preds[v] {
            let ru = reach[u];
            bitset_or(&mut indir[v], &ru);
            bitset_set(&mut reach[v], u);
            bitset_or(&mut reach[v], &ru);
        }
        for &u in &preds[v] {
            if bitset_has(&indir[v], u) {
                return Err(plan_err(
                    "dag_schedule",
                    index,
                    "DagSchedule edges are not transitive-reduced (redundant edge)",
                ));
            }
        }
    }
    Ok(reach)
}

type DagAdj = (Vec<Vec<usize>>, Vec<Vec<usize>>, Vec<usize>);

fn build_dag_adj(index: usize, n: usize, edges: &[DagChunkEdge]) -> Result<DagAdj, ZirError> {
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut indeg = vec![0usize; n];
    for &e in edges {
        let (u, v) = (e.from_chunk as usize, e.to_chunk as usize);
        if u >= n || v >= n || u == v {
            return Err(plan_err(
                "dag_schedule",
                index,
                "edge endpoint out of bounds or self-loop",
            ));
        }
        adj[u].push(v);
        preds[v].push(u);
        indeg[v] += 1;
    }
    for list in &mut adj {
        list.sort_unstable();
        if list.windows(2).any(|w| w[0] == w[1]) {
            return Err(plan_err(
                "dag_schedule",
                index,
                "duplicate edge in schedule",
            ));
        }
    }
    Ok((adj, preds, indeg))
}

fn kahn_topo_sort(
    index: usize,
    n: usize,
    adj: &[Vec<usize>],
    indeg: &mut [usize],
) -> Result<Vec<usize>, ZirError> {
    let mut queue: Vec<usize> = (0..n).filter(|&i| indeg[i] == 0).collect();
    let mut topo = Vec::with_capacity(n);
    let mut head = 0usize;
    while head < queue.len() {
        let u = queue[head];
        head += 1;
        topo.push(u);
        for &v in &adj[u] {
            indeg[v] -= 1;
            if indeg[v] == 0 {
                queue.push(v);
            }
        }
    }
    if topo.len() != n {
        return Err(plan_err(
            "dag_schedule",
            index,
            "cycle in DagSchedule edges",
        ));
    }
    Ok(topo)
}

/// Verifies every inter-chunk data edge preserves strict `VersionRank` monotonicity.
pub(crate) fn check_dag_version_rank_order(
    module: &ZirModule,
    plan: &DagSchedulePlan,
    rank_by_val: &DenseMap<ValueId, VersionRank>,
) -> Result<(), ZirError> {
    if rank_by_val.is_empty() {
        return Ok(());
    }
    let outer = crate::par_fork_validate::dag_outer_inputs(module, plan.node);
    for meta in &plan.chunks {
        let Some(dst_reg) = module.regions.get(meta.region) else {
            continue;
        };
        for (&src, &dst_param) in meta.input_sources.iter().zip(&dst_reg.params) {
            let Some(&dr) = rank_by_val.get(dst_param) else {
                continue;
            };
            let src_val = match src {
                DagInputSource::ChunkOutput { chunk, result_idx } => {
                    let Some(sc) = plan.chunks.get(chunk as usize) else {
                        return Err(plan_err(
                            "dag_schedule",
                            chunk as usize,
                            "DagSchedule chunk input references out-of-bounds chunk index",
                        ));
                    };
                    module
                        .regions
                        .get(sc.region)
                        .and_then(|r| r.results.get(result_idx as usize))
                        .copied()
                }
                DagInputSource::OuterInput(oi) => outer.get(oi as usize).copied(),
            };
            let Some(src_val) = src_val else { continue };
            let reason = match rank_by_val.get(src_val) {
                Some(&sr) if !sr.strictly_precedes(dr) => {
                    Some("DagSchedule chunk input version_rank must exceed producer rank")
                }
                None if matches!(src, DagInputSource::ChunkOutput { .. }) => {
                    Some("ranked DagSchedule chunk input requires ranked producer output")
                }
                _ => None,
            };
            if let Some(reason) = reason {
                return Err(ZirError::InvalidDdgRank {
                    value: dst_param,
                    reason,
                });
            }
        }
    }
    Ok(())
}

#[inline]
pub(crate) fn bitset_set(bs: &mut [u64; 4], idx: usize) {
    bs[idx >> 6] |= 1u64 << (idx & 63);
}

#[inline]
pub(crate) fn bitset_has(bs: &[u64; 4], idx: usize) -> bool {
    (bs[idx >> 6] & (1u64 << (idx & 63))) != 0
}

#[inline]
fn bitset_or(dst: &mut [u64; 4], src: &[u64; 4]) {
    for (d, s) in dst.iter_mut().zip(src) {
        *d |= *s;
    }
}

pub(crate) fn plan_err(kind: &'static str, index: usize, detail: &str) -> ZirError {
    ZirError::InvalidAttachedPlan {
        kind,
        index,
        detail: detail.to_owned(),
    }
}
