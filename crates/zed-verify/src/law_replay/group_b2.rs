//! Group B2 law replay (Laws 10–11): `MapReduceFusion` and demand-honest `DeadPruning`.

use zed_hash::FxHashMap;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirType,
};

use super::guards::{
    cert_is_identity, is_identity_lambda, is_pure_total_lambda_val, is_pure_total_node,
    lambda_arity, lambda_body_of, proved_nonzero_int, region_cannot_fail,
};
use super::index::{
    EmitSite, ReplayBatch, ReplayIndex, collect_prim_nodes, node_span, set_region_results,
};
use super::monoid::{const_i64, nonzero_int_problem};

const SCAN_STRATEGY_MASK: i64 = 3 << 2;
const SCAN_FAST_OP_MASK: i64 = 0x1F << 5;

/// Law 10 (`MapReduceFusion`):
/// `fold(reindex(f, id, g), ⊕, z) ≡ fold(f, λ(acc, x). acc ⊕ g(x), z)`.
pub(crate) fn replay_map_reduce_fusion(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, batch, PrimOp::PrefixScan) {
        if !batch.can_fire_one(nid) {
            continue;
        }
        try_map_reduce_one(module, idx, batch, rid, nid);
    }
}

fn try_map_reduce_one(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    rid: RegionId,
    nid: NodeId,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let Some(r_nid) = (inputs.len() >= 3 && outputs.len() == 1)
        .then(|| idx.producer(inputs[0]))
        .flatten()
    else {
        return;
    };
    let r_in = module.node_inputs(r_nid).unwrap_or(&[]).to_vec();
    let eligible = batch.can_fire_pair(nid, r_nid)
        && module
            .nodes
            .get(r_nid)
            .is_some_and(|n| n.region == rid && matches!(n.kind, NodeKind::Prim(PrimOp::Reindex)))
        && idx.remap_of(module, r_nid).is_some_and(|info| {
            !info.may_collide
                && r_in.len() == 3
                && (is_identity_lambda(module, idx, r_in[1]) || cert_is_identity(info))
        })
        && lambda_arity(module, idx, r_in[2]) == Some((1, 1))
        && lambda_body_of(module, idx, r_in[2]).is_some_and(|b| region_cannot_fail(module, idx, b))
        && is_pure_total_lambda_val(module, idx, inputs[2]);
    if !eligible {
        return;
    }
    let Some(orig_flags) = const_i64(module, idx, inputs[1]) else {
        return;
    };
    if !is_identity_lambda(module, idx, r_in[2]) && (orig_flags & SCAN_STRATEGY_MASK) != 0 {
        return;
    }
    let site = EmitSite::before(rid, nid, node_span(module, nid));
    let fused_step = emit_fused_step_lambda(
        module,
        batch,
        site,
        (r_in[2], inputs[2]),
        node_span(module, r_nid),
    );
    let raw_flags = orig_flags & !SCAN_FAST_OP_MASK;
    let (_, flags_v) = batch.emit_const(
        module,
        site,
        ConstVal::Int(Int::from(raw_flags)),
        EdgeFact::typed(ZirType::Int),
    );
    let mut new_args = vec![batch.resolve(r_in[0]), flags_v, fused_step];
    new_args.extend(inputs.get(3).map(|&v| batch.resolve(v)));
    let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
    let (_, fused_out) = batch.emit_prim(module, site, PrimOp::PrefixScan, &new_args, out_fact);
    batch.substitute(outputs[0], fused_out);
    batch.mark_dead(nid);
    if idx.is_single_use(inputs[0]) {
        batch.mark_dead(r_nid);
    }
    batch.mark_covered_pair(nid, r_nid);
}

fn emit_fused_step_lambda(
    module: &mut ZirModule,
    batch: &mut ReplayBatch,
    site: EmitSite,
    fns: (ValueId, ValueId),
    sp_r: Span,
) -> ValueId {
    let (v_cap, s_cap) = (batch.resolve(fns.0), batch.resolve(fns.1));
    let v_fact = module.edge_fact(v_cap).cloned().unwrap_or_default();
    let s_fact = module.edge_fact(s_cap).cloned().unwrap_or_default();
    let (body, params) = batch.create_region(
        module,
        RegionKind::Lambda,
        &[EdgeFact::default(), EdgeFact::default(), v_fact, s_fact],
    );
    let (_, mapped) = batch.emit_apply_indirect(
        module,
        EmitSite::append(body, sp_r),
        &[params[2], params[1]],
        EdgeFact::default(),
    );
    let (_, stepped) = batch.emit_apply_indirect(
        module,
        EmitSite::append(body, site.span),
        &[params[3], params[0], mapped],
        EdgeFact::default(),
    );
    set_region_results(module, body, vec![stepped]);
    batch
        .emit_lambda(
            module,
            site,
            body,
            &[v_cap, s_cap],
            (
                vec![ZirType::Unknown, ZirType::Unknown],
                vec![ZirType::Unknown],
            ),
        )
        .1
}

fn outputs_all_dead(
    outputs: &[ValueId],
    idx: &ReplayIndex,
    use_dec: &FxHashMap<ValueId, u32>,
) -> bool {
    !outputs.is_empty()
        && outputs.iter().all(|&v| {
            idx.use_count(v)
                .saturating_sub(use_dec.get(&v).copied().unwrap_or(0))
                == 0
        })
}

/// Law 11 (`DeadPruning`): Demand-honest elimination of unused pure, total nodes.
///
/// Requires a verified nonzero-divisor Farkas witness whenever pruning `Div` or `Mod`.
/// Replays `matched` via an `O(|matched| + |edges|)` causal consumer-before-producer
/// worklist so dead chains with `consumer_nid < producer_nid` across regions or branches
/// verify cleanly while any forged deletion of a live consumer fails side conditions.
pub(crate) fn replay_dead_pruning(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    let mut use_dec: FxHashMap<ValueId, u32> = FxHashMap::default();
    let mut ready: Vec<NodeId> = batch
        .matched_nodes
        .iter()
        .copied()
        .filter(|&nid| outputs_all_dead(module.node_outputs(nid).unwrap_or(&[]), idx, &use_dec))
        .collect();
    while let Some(nid) = ready.pop() {
        let Some(node) = batch
            .can_fire_one(nid)
            .then(|| module.nodes.get(nid))
            .flatten()
        else {
            continue;
        };
        if matches!(node.kind, NodeKind::Return | NodeKind::PortCall { .. })
            || !is_pure_total_node(module, idx, nid)
        {
            continue;
        }
        if matches!(node.kind, NodeKind::Prim(PrimOp::Div | PrimOp::Mod)) {
            let Some(prob) = module
                .node_inputs(nid)
                .and_then(|ins| ins.get(1).copied())
                .and_then(|d| proved_nonzero_int(module, idx, d))
                .and_then(|nz| nonzero_int_problem(&nz))
            else {
                continue;
            };
            batch.require_linear(prob);
        }
        for &inp in module.node_inputs(nid).unwrap_or(&[]) {
            let dec = use_dec.entry(inp).or_insert(0);
            *dec += 1;
            if idx.use_count(inp) == *dec
                && let Some(prod) = idx.producer(inp)
                && batch.can_fire_one(prod)
                && outputs_all_dead(module.node_outputs(prod).unwrap_or(&[]), idx, &use_dec)
            {
                ready.push(prod);
            }
        }
        batch.mark_dead(nid);
        batch.mark_covered(nid);
    }
}
