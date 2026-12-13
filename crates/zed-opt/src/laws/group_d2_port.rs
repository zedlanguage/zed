//! Law 23 (`PortCommutationBarrier`): canonicalization of adjacent independent
//! `PortCall` pairs under explicit `#all`, `#interchangeable`, `#distinctKeys`,
//! and `#keypath` policies.

use zed_ds::Id;
use zed_intern::SymId;
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{EdgeFact, NodeId, NodeKind, PortOp, RegionId, RegionKind, ValueId, ZirModule};

use super::clone::node_span;
use super::guards::debug_filter_allows;
use super::index::{ModuleIndex, RewriteBatch};
use super::linear::{check_port_commutation, port_const_int_key};
use super::{LawConfig, LawWitnessDetail, PortCommutativity};

/// Law 23 (`PortCommutationBarrier`): Canonicalizes adjacent independent `PortCall`
/// pairs ONLY when permitted by explicit `#all`, `#interchangeable` (outside `Theta`,
/// never CSEd), `#distinctKeys` (with Farkas [`LinearWitness`]), or `#keypath` barriers.
pub(crate) fn apply_port_commutation_barrier(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    let rids: Vec<RegionId> = module.regions.iter_enumerated().map(|(r, _)| r).collect();
    for rid in rids {
        if idx.is_cryptosafe_region(rid) {
            continue;
        }
        let in_theta = region_inside_theta(module, idx, rid);
        let nodes = module
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        let mut i = 0usize;
        while i + 1 < nodes.len() && batch.has_budget() {
            let (n1, n2) = (nodes[i], nodes[i + 1]);
            if !batch.is_dead(n1)
                && !batch.is_dead(n2)
                && try_commute_port_pair(module, idx, config, batch, rid, n1, n2, in_theta)
            {
                i += 2;
            } else {
                i += 1;
            }
        }
    }
}

struct PortPairInfo {
    p1: SymId,
    op1: PortOp,
    p2: SymId,
    op2: PortOp,
    in1: Vec<ValueId>,
    in2: Vec<ValueId>,
    out1: Vec<ValueId>,
    out2: Vec<ValueId>,
    sp1: Span,
    sp2: Span,
}

#[expect(
    clippy::too_many_arguments,
    reason = "port commutation helper checks policy, canonical order, and linear state rewiring"
)]
fn try_commute_port_pair(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
    rid: RegionId,
    n1: NodeId,
    n2: NodeId,
    in_theta: bool,
) -> bool {
    let Some(pair) = extract_port_pair(module, n1, n2) else {
        return false;
    };
    if !debug_filter_allows(
        AlgebraLawId::PortCommutationBarrier,
        &[pair.sp1, pair.sp2],
        config,
    ) {
        return false;
    }
    let Some((policy, linear)) =
        check_port_commutation(module, idx, config, (n1, pair.p1), (n2, pair.p2), in_theta)
    else {
        return false;
    };
    let s1 = port_state_output_index(pair.op1);
    let threaded = pair.p1 == pair.p2 && pair.in2[0] == pair.out1[s1];
    if (threaded && !idx.is_single_use(pair.out1[s1]))
        || has_non_state_data_dep(&pair)
        || !is_out_of_canonical_order(module, idx, n1, n2, &pair, policy)
    {
        return false;
    }
    if let Some(ref lw) = linear
        && !batch.can_accept_linear(lw)
    {
        return false;
    }
    emit_swapped_ports(module, batch, rid, n1, &pair);
    batch.mark_dead(n1);
    batch.mark_dead(n2);
    batch.add_matched(n2);
    batch.record_fire(
        n1,
        AlgebraLawId::PortCommutationBarrier,
        LawWitnessDetail::PortCommute {
            first: n1.0,
            second: n2.0,
            policy,
        },
        linear,
    );
    true
}

fn extract_port_pair(module: &ZirModule, n1: NodeId, n2: NodeId) -> Option<PortPairInfo> {
    let (NodeKind::PortCall { port: p1, op: op1 }, NodeKind::PortCall { port: p2, op: op2 }) =
        (module.nodes.get(n1)?.kind, module.nodes.get(n2)?.kind)
    else {
        return None;
    };
    let in1 = module.node_inputs(n1)?.to_vec();
    let in2 = module.node_inputs(n2)?.to_vec();
    let out1 = module.node_outputs(n1)?.to_vec();
    let out2 = module.node_outputs(n2)?.to_vec();
    if in1.is_empty()
        || in2.is_empty()
        || out1.len() <= port_state_output_index(op1)
        || out2.len() <= port_state_output_index(op2)
    {
        return None;
    }
    Some(PortPairInfo {
        p1,
        op1,
        p2,
        op2,
        in1,
        in2,
        out1,
        out2,
        sp1: node_span(module, n1),
        sp2: node_span(module, n2),
    })
}

fn has_non_state_data_dep(pair: &PortPairInfo) -> bool {
    let s1 = port_state_output_index(pair.op1);
    pair.out1.iter().enumerate().any(|(oi, v)| {
        if pair.p1 == pair.p2 && oi == s1 && pair.in2[0] == *v {
            pair.in2.iter().skip(1).any(|x| x == v)
        } else {
            pair.in2.iter().any(|x| x == v)
        }
    })
}

fn is_out_of_canonical_order(
    module: &ZirModule,
    idx: &ModuleIndex,
    n1: NodeId,
    n2: NodeId,
    pair: &PortPairInfo,
    policy: PortCommutativity,
) -> bool {
    if pair.p1 != pair.p2 {
        return pair.p1 > pair.p2;
    }
    if policy == PortCommutativity::DistinctKeys {
        return port_const_int_key(module, idx, n1) > port_const_int_key(module, idx, n2);
    }
    port_canonical_rank(module, idx, n1, pair.op1) > port_canonical_rank(module, idx, n2, pair.op2)
}

fn emit_swapped_ports(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    pair: &PortPairInfo,
) {
    let s1 = port_state_output_index(pair.op1);
    let s2 = port_state_output_index(pair.op2);
    let facts1: Vec<EdgeFact> = pair
        .out1
        .iter()
        .map(|&v| module.edge_fact(v).cloned().unwrap_or_default())
        .collect();
    let facts2: Vec<EdgeFact> = pair
        .out2
        .iter()
        .map(|&v| module.edge_fact(v).cloned().unwrap_or_default())
        .collect();
    let threaded = pair.p1 == pair.p2 && pair.in2[0] == pair.out1[s1];
    let mut new_in2: Vec<ValueId> = pair.in2.iter().map(|&v| batch.resolve(v)).collect();
    if threaded {
        new_in2[0] = batch.resolve(pair.in1[0]);
    }
    let (_, new_out2) = batch.emit_node(
        module,
        rid,
        Some(anchor),
        NodeKind::PortCall {
            port: pair.p2,
            op: pair.op2,
        },
        &new_in2,
        &facts2,
        pair.sp2,
    );
    let mut new_in1: Vec<ValueId> = pair.in1.iter().map(|&v| batch.resolve(v)).collect();
    if threaded {
        new_in1[0] = new_out2[s2];
    }
    let (_, new_out1) = batch.emit_node(
        module,
        rid,
        Some(anchor),
        NodeKind::PortCall {
            port: pair.p1,
            op: pair.op1,
        },
        &new_in1,
        &facts1,
        pair.sp1,
    );
    for (oi, (&old_v, &new_v)) in pair.out1.iter().zip(new_out1.iter()).enumerate() {
        if !threaded || oi != s1 {
            batch.substitute(old_v, new_v);
        }
    }
    for (oi, (&old_v, &new_v)) in pair.out2.iter().zip(new_out2.iter()).enumerate() {
        batch.substitute(
            old_v,
            if threaded && oi == s2 {
                new_out1[s1]
            } else {
                new_v
            },
        );
    }
}

const fn port_state_output_index(op: PortOp) -> usize {
    match op {
        PortOp::Read => 1,
        PortOp::Push | PortOp::Sync => 0,
    }
}

fn port_canonical_rank(
    module: &ZirModule,
    idx: &ModuleIndex,
    nid: NodeId,
    op: PortOp,
) -> (u8, i64) {
    let op_ord = match op {
        PortOp::Read => 0,
        PortOp::Push => 1,
        PortOp::Sync => 2,
    };
    let key = port_const_int_key(module, idx, nid)
        .and_then(|n| n.to_i64())
        .unwrap_or(0);
    (op_ord, key)
}

fn region_inside_theta(module: &ZirModule, idx: &ModuleIndex, mut rid: RegionId) -> bool {
    loop {
        if module
            .regions
            .get(rid)
            .is_some_and(|r| r.kind == RegionKind::ThetaBody)
        {
            return true;
        }
        let Some(parent) = idx.region_parent.get(rid.index()).copied().flatten() else {
            return false;
        };
        rid = parent;
    }
}
