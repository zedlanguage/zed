//! Strictly iterative `O(V + E)` ZIR-to-[`RpcGraph`] bridge with recursive
//! capability/serializability inspection, full RVSDG child-region/call dataflow
//! wiring (`Gamma`, `ParBool`, `Theta`, `Lambda`, `ElseHandle`, `LoadParam`,
//! `Apply::Direct`), and transitive forward secret propagation.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_zir::{
    ApplyTarget, Node, NodeId, NodeKind, RegionId, ValueId, ZirModule, ZirType,
    collect_branch_outer_captures,
};

use super::model::{AuthorityPin, RpcCutError, RpcEdge, RpcGraph, RpcNodeId};

struct BridgeCtx<'a> {
    module: &'a ZirModule,
    kp_by_val: &'a FastHashMap<ValueId, String>,
    secret_values: &'a FastHashSet<ValueId>,
    crypto_par_forks: &'a FastHashSet<NodeId>,
}

fn zir_type_contains_state(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::State(_) => return true,
            ZirType::Array(inner) | ZirType::Set(inner) | ZirType::Range(inner) => {
                stack.push(inner);
            }
            ZirType::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            ZirType::Tuple(elems) | ZirType::Union(elems) => stack.extend(elems.iter()),
            ZirType::Record(fields) => stack.extend(fields.iter().map(|(_, t)| t)),
            ZirType::Function { params, results } => {
                stack.extend(params.iter());
                stack.extend(results.iter());
            }
            _ => {}
        }
    }
    false
}

fn zir_type_is_serializable(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::State(_) | ZirType::Function { .. } | ZirType::Unknown => return false,
            ZirType::Array(inner) | ZirType::Set(inner) | ZirType::Range(inner) => {
                stack.push(inner);
            }
            ZirType::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            ZirType::Tuple(elems) | ZirType::Union(elems) => stack.extend(elems.iter()),
            ZirType::Record(fields) => stack.extend(fields.iter().map(|(_, t)| t)),
            _ => {}
        }
    }
    true
}

fn zir_type_wire_info(ty: &ZirType) -> (&'static str, u64, bool) {
    if !zir_type_is_serializable(ty) {
        return ("opaque", 1, false);
    }
    match ty {
        ZirType::Unit | ZirType::Bool => ("scalar1", 1, true),
        ZirType::F32 | ZirType::Atom(_) => ("scalar4", 4, true),
        ZirType::Int | ZirType::F64 => ("scalar8", 8, true),
        ZirType::Rat | ZirType::Range(_) => ("pair16", 16, true),
        ZirType::Tuple(_) | ZirType::Union(_) => ("sum24", 24, true),
        ZirType::Str | ZirType::Record(_) => ("struct32", 32, true),
        ZirType::Bytes | ZirType::Array(_) | ZirType::Set(_) => ("seq64", 64, true),
        ZirType::Map(_, _) => ("map128", 128, true),
        ZirType::State(_) | ZirType::Function { .. } | ZirType::Unknown => ("opaque", 1, false),
    }
}

fn push_zir_edge(
    graph: &mut RpcGraph,
    ctx: &BridgeCtx<'_>,
    src: ValueId,
    dst: ValueId,
    force_secret: bool,
) {
    if src == dst {
        return;
    }
    let (schema, cost, serializable) = ctx
        .module
        .edge_fact(src)
        .map_or(("unknown", 1, false), |f| zir_type_wire_info(&f.ty));
    let is_secret = force_secret || ctx.secret_values.contains(&src);
    let base_kp = ctx
        .kp_by_val
        .get(&src)
        .cloned()
        .unwrap_or_else(|| format!("{src}"));
    graph.add_edge(RpcEdge {
        src: RpcNodeId(src.0),
        dst: RpcNodeId(dst.0),
        keypath: format!("{base_kp}->{dst}"),
        schema_tag: schema.to_owned(),
        wire_cost: cost,
        grammar_serializable: serializable,
        secret_payload: is_secret,
    });
}

fn mark_values_secret(graph: &mut RpcGraph, values: &[ValueId]) {
    for &v in values {
        if let Some(nd) = graph.nodes.get_mut(v.0 as usize) {
            nd.secret = true;
        }
    }
}

fn wire_inputs_to_region_params(
    graph: &mut RpcGraph,
    ctx: &BridgeCtx<'_>,
    inputs: &[ValueId],
    child_region: RegionId,
    param_offset: usize,
    force_secret: bool,
) {
    let Some(reg) = ctx.module.regions.get(child_region) else {
        return;
    };
    for (i, &inp) in inputs.iter().enumerate() {
        if let Some(&pv) = reg.params.get(param_offset + i) {
            push_zir_edge(graph, ctx, inp, pv, force_secret);
        }
    }
}

fn wire_region_results_pos(
    graph: &mut RpcGraph,
    ctx: &BridgeCtx<'_>,
    child_region: RegionId,
    outputs: &[ValueId],
    force_secret: bool,
) {
    let Some(reg) = ctx.module.regions.get(child_region) else {
        return;
    };
    for (&res, &out) in reg.results.iter().zip(outputs.iter()) {
        push_zir_edge(graph, ctx, res, out, force_secret);
    }
}

fn wire_region_results_all(
    graph: &mut RpcGraph,
    ctx: &BridgeCtx<'_>,
    child_region: RegionId,
    outputs: &[ValueId],
    force_secret: bool,
) {
    let Some(reg) = ctx.module.regions.get(child_region) else {
        return;
    };
    for &res in &reg.results {
        for &out in outputs {
            push_zir_edge(graph, ctx, res, out, force_secret);
        }
    }
}

fn wire_theta_edges(
    graph: &mut RpcGraph,
    ctx: &BridgeCtx<'_>,
    body: RegionId,
    inputs: &[ValueId],
    outputs: &[ValueId],
) {
    wire_inputs_to_region_params(graph, ctx, inputs, body, 0, false);
    let Some(reg) = ctx.module.regions.get(body) else {
        return;
    };
    if let Some(&cond) = reg.results.first() {
        for &out in outputs {
            push_zir_edge(graph, ctx, cond, out, false);
        }
    }
    for (i, &next_val) in reg.results.iter().skip(1).enumerate() {
        if let Some(&pvid) = reg.params.get(i) {
            push_zir_edge(graph, ctx, next_val, pvid, false);
        }
        if let Some(&out) = outputs.get(i) {
            push_zir_edge(graph, ctx, next_val, out, false);
        }
    }
}

fn wire_else_handler(
    graph: &mut RpcGraph,
    ctx: &BridgeCtx<'_>,
    handler: RegionId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    raised_fail: Option<ValueId>,
) {
    wire_inputs_to_region_params(graph, ctx, inputs, handler, 1, false);
    if let (Some(fail_v), Some(&p0)) = (
        raised_fail,
        ctx.module
            .regions
            .get(handler)
            .and_then(|r| r.params.first()),
    ) {
        push_zir_edge(graph, ctx, fail_v, p0, false);
    }
    wire_region_results_pos(graph, ctx, handler, outputs, false);
}

fn wire_par_bool_edges(
    graph: &mut RpcGraph,
    ctx: &BridgeCtx<'_>,
    full_scan: bool,
    branches: zed_zir::IdSpan,
    inputs: &[ValueId],
    outputs: &[ValueId],
) {
    if full_scan {
        mark_values_secret(graph, outputs);
    }
    for &br in ctx.module.par_bool_branches(branches).unwrap_or(&[]) {
        if full_scan && let Some(reg) = ctx.module.regions.get(br) {
            mark_values_secret(graph, &reg.params);
        }
        wire_inputs_to_region_params(graph, ctx, inputs, br, 0, full_scan);
        for cap in collect_branch_outer_captures(ctx.module, br) {
            for &out in outputs {
                push_zir_edge(graph, ctx, cap, out, full_scan);
            }
        }
        wire_region_results_all(graph, ctx, br, outputs, full_scan);
    }
}

fn wire_par_fork_or_dag_edges(
    graph: &mut RpcGraph,
    ctx: &BridgeCtx<'_>,
    nid: NodeId,
    kind: NodeKind,
    inputs: &[ValueId],
    outputs: &[ValueId],
) {
    let (fork_mode, branches, crypto, sched_opt) = match kind {
        NodeKind::ParFork {
            fork_mode,
            branches,
            ..
        } => (
            fork_mode,
            branches,
            ctx.crypto_par_forks.contains(&nid),
            None,
        ),
        NodeKind::DagSchedule {
            fork_mode,
            schedule_idx,
            chunks,
        } => (fork_mode, chunks, false, Some(schedule_idx)),
        _ => return,
    };
    let (guard, fwd) = if matches!(fork_mode, zed_zir::ForkMode::Guarded) {
        (inputs.first().copied(), inputs.get(1..).unwrap_or(&[]))
    } else {
        (None, inputs)
    };
    if let Some(g) = guard {
        outputs
            .iter()
            .for_each(|&out| push_zir_edge(graph, ctx, g, out, crypto));
    }
    if let Some(plan) = sched_opt.and_then(|i| ctx.module.dag_schedules.get(i as usize)) {
        let chunk_res = |ci: u32, ri: u32| -> Option<ValueId> {
            let reg = ctx
                .module
                .regions
                .get(plan.chunks.get(ci as usize)?.region)?;
            reg.results.get(ri as usize).copied()
        };
        for ch in &plan.chunks {
            let Some(reg) = ctx.module.regions.get(ch.region) else {
                continue;
            };
            for (&src, &pv) in ch.input_sources.iter().zip(&reg.params) {
                let s_val = match src {
                    zed_zir::DagInputSource::OuterInput(k) => fwd.get(k as usize).copied(),
                    zed_zir::DagInputSource::ChunkOutput { chunk, result_idx } => {
                        chunk_res(chunk, result_idx)
                    }
                };
                if let Some(sv) = s_val {
                    push_zir_edge(graph, ctx, sv, pv, false);
                }
            }
        }
        for (&(cidx, ridx), &ov) in plan.output_sources.iter().zip(outputs) {
            if let Some(rv) = chunk_res(cidx, ridx) {
                push_zir_edge(graph, ctx, rv, ov, false);
            }
        }
    } else {
        wire_par_bool_edges(graph, ctx, crypto, branches, fwd, outputs);
    }
}

fn wire_node_dataflow(
    graph: &mut RpcGraph,
    ctx: &BridgeCtx<'_>,
    nid: NodeId,
    node: &Node,
    inputs: &[ValueId],
    outputs: &[ValueId],
) {
    match node.kind {
        NodeKind::Gamma { branches } => {
            if let Some((&pred, caps)) = inputs.split_first() {
                for &out in outputs {
                    push_zir_edge(graph, ctx, pred, out, false);
                }
                for &br in ctx.module.gamma_branches(branches).unwrap_or(&[]) {
                    wire_inputs_to_region_params(graph, ctx, caps, br, 0, false);
                    wire_region_results_pos(graph, ctx, br, outputs, false);
                }
            }
        }
        NodeKind::ParBool {
            full_scan,
            branches,
            ..
        } => wire_par_bool_edges(graph, ctx, full_scan, branches, inputs, outputs),
        NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. } => {
            wire_par_fork_or_dag_edges(graph, ctx, nid, node.kind, inputs, outputs);
        }
        NodeKind::Theta { body } => wire_theta_edges(graph, ctx, body, inputs, outputs),
        NodeKind::Lambda {
            body, param_count, ..
        } => {
            wire_inputs_to_region_params(graph, ctx, inputs, body, param_count as usize, false);
            wire_region_results_all(graph, ctx, body, outputs, false);
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            wire_inputs_to_region_params(graph, ctx, inputs, body, 0, false);
            wire_region_results_pos(graph, ctx, body, outputs, false);
            let raised = ctx
                .module
                .regions
                .get(body)
                .and_then(|r| r.results.first().copied());
            let arms_s = ctx.module.else_arms(arms).unwrap_or(&[]);
            for h in arms_s.iter().map(|a| a.handler).chain(default_arm) {
                wire_else_handler(graph, ctx, h, inputs, outputs, raised);
            }
        }
        NodeKind::LoadParam { index } => {
            let reg = ctx.module.regions.get(node.region);
            if let Some(&pvid) = reg.and_then(|r| r.params.get(index as usize)) {
                outputs
                    .iter()
                    .for_each(|&out| push_zir_edge(graph, ctx, pvid, out, false));
            }
        }
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => {
            if let Some(fdef) = ctx.module.funcs.get(fid) {
                wire_inputs_to_region_params(graph, ctx, inputs, fdef.body, 0, false);
                wire_region_results_pos(graph, ctx, fdef.body, outputs, false);
            }
        }
        _ => {
            for &inp in inputs {
                for &out in outputs {
                    push_zir_edge(graph, ctx, inp, out, false);
                }
            }
        }
    }
}

/// Strictly iterative `O(V + E)` forward propagation of secret taint along
/// directed ZIR dataflow edges so secrets cannot launder through flexible
/// intermediate values across child regions or direct calls.
fn propagate_secret_taint(graph: &mut RpcGraph) {
    let n = graph.nodes.len();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut queue: Vec<usize> = Vec::new();
    for (idx, nd) in graph.nodes.iter().enumerate() {
        if nd.secret {
            queue.push(idx);
        }
    }
    for e in &graph.edges {
        let u = e.src.0 as usize;
        let v = e.dst.0 as usize;
        adj[u].push(v);
        if e.secret_payload && !graph.nodes[v].secret {
            graph.nodes[v].secret = true;
            queue.push(v);
        }
    }
    let mut head = 0usize;
    while head < queue.len() {
        let u = queue[head];
        head += 1;
        for &v in &adj[u] {
            if !graph.nodes[v].secret {
                graph.nodes[v].secret = true;
                queue.push(v);
            }
        }
    }
    for e in &mut graph.edges {
        if graph.nodes[e.src.0 as usize].secret {
            e.secret_payload = true;
        }
    }
}

/// Builds an [`RpcGraph`] directly from a [`ZirModule`] plus Client/Server authority
/// pins and `#secret` value markers in strictly iterative `O(V + E)` time.
pub fn build_rpc_graph_from_zir(
    module: &ZirModule,
    interner: &Interner,
    client_pins: &FastHashSet<ValueId>,
    server_pins: &FastHashSet<ValueId>,
    secret_values: &FastHashSet<ValueId>,
) -> Result<RpcGraph, RpcCutError> {
    let mut graph = RpcGraph::new();
    let val_count = module.values.len();
    graph.nodes.reserve(val_count);

    let mut kp_by_val: FastHashMap<ValueId, String> = FastHashMap::default();
    kp_by_val.reserve(module.keypaths.len());
    for kp in &module.keypaths {
        kp_by_val.insert(kp.value, kp.keypath.show(interner));
    }

    for raw in 0..val_count {
        let vid = ValueId(u32::try_from(raw).unwrap_or(u32::MAX));
        let is_client = client_pins.contains(&vid);
        let is_server = server_pins.contains(&vid);
        if is_client && is_server {
            return Err(RpcCutError::DirectAuthorityConflict { value: vid });
        }
        let authority = if is_client {
            AuthorityPin::ClientOnly
        } else if is_server {
            AuthorityPin::ServerOnly
        } else {
            AuthorityPin::Flexible
        };
        let cap_bearing = module
            .edge_fact(vid)
            .is_some_and(|f| zir_type_contains_state(&f.ty));
        graph.add_node(
            format!("{vid}"),
            authority,
            secret_values.contains(&vid) || !module.cryptosafe_funcs.is_empty(),
            cap_bearing,
        );
    }

    let crypto_par_forks: FastHashSet<NodeId> = module
        .par_fork_plans
        .iter()
        .filter(|p| p.cryptosafe)
        .map(|p| p.node)
        .collect();
    let ctx = BridgeCtx {
        module,
        kp_by_val: &kp_by_val,
        secret_values,
        crypto_par_forks: &crypto_par_forks,
    };
    for node_idx in 0..module.nodes.len() {
        let nid = NodeId(u32::try_from(node_idx).unwrap_or(u32::MAX));
        let Some(node) = module.nodes.get(nid) else {
            continue;
        };
        let inputs = module.node_inputs(nid).unwrap_or(&[]);
        let outputs = module.node_outputs(nid).unwrap_or(&[]);
        wire_node_dataflow(&mut graph, &ctx, nid, node, inputs, outputs);
    }
    propagate_secret_taint(&mut graph);
    Ok(graph)
}
