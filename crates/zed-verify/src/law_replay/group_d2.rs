//! Group D2 law replay (Laws 22–23): outer-join-safe `PredicatePushdown` and
//! fail-closed `PortCommutationBarrier`.

use zed_ds::Id;
use zed_hash::FxHashMap;
use zed_intern::SymId;
use zed_span::Span;
use zed_zir::{
    AliasClass, EdgeFact, NodeId, NodeKind, NodeRemapInfo, PortOp, PrimOp, RegionId, RegionKind,
    ValueId, ZirModule, ZirType,
};

use super::clone::{clone_region_tree, is_key_only_binary_pred};
use super::guards::{
    POLICY_DROP, POLICY_KEEP, decode_join3_flags, is_bool_selector_lambda, lambda_arity,
};
use super::index::{EmitSite, ReplayBatch, ReplayIndex, collect_prim_nodes, node_span};
use super::monoid::{check_port_commutation, const_i64, port_const_int_key};
use super::{LawReplayContext, PortCommutePolicy};

/// Law 22 (`PredicatePushdown`): `discard(join3(L, R, inner), p) ≡ join3(discard(L, p), discard(R, p), inner)`.
///
/// Strictly refuses pushdown across outer `#keep` joins, `#assertEmpty`, or handlers.
pub(crate) fn replay_predicate_pushdown(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    for (rid, n_disc) in collect_prim_nodes(module, batch, PrimOp::Discard) {
        if !batch.can_fire_one(n_disc) {
            continue;
        }
        try_pushdown_one(module, idx, batch, rid, n_disc);
    }
}

struct PushdownMatch {
    d_info: NodeRemapInfo,
    n_join: NodeId,
    d_in: Vec<ValueId>,
    j_in: Vec<ValueId>,
    out_v: ValueId,
    left_semi: bool,
    sp_d: Span,
    sp_j: Span,
}

fn try_pushdown_one(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    rid: RegionId,
    n_disc: NodeId,
) {
    let Some(m) = match_pushdown(module, idx, batch, rid, n_disc) else {
        return;
    };
    let p_res = batch.resolve(m.d_in[1]);
    let site_d = EmitSite::before(rid, n_disc, m.sp_d);
    let l_fact = discard_side_fact(module.edge_fact(m.j_in[0]).cloned().unwrap_or_default());
    let (pl_val, pr_val) = if m.left_semi {
        (p_res, p_res)
    } else {
        let r_in_fact = module.edge_fact(m.j_in[1]).cloned().unwrap_or_default();
        let Some(pl) = synth_key_only_pred(module, idx, batch, site_d, m.d_in[1], &l_fact.ty)
        else {
            return;
        };
        let Some(pr) = synth_key_only_pred(module, idx, batch, site_d, m.d_in[1], &r_in_fact.ty)
        else {
            return;
        };
        (pl, pr)
    };
    let (dl_nid, dl_val) = batch.emit_prim(
        module,
        site_d,
        PrimOp::Discard,
        &[batch.resolve(m.j_in[0]), pl_val],
        l_fact,
    );
    module.remaps.push(NodeRemapInfo {
        node: dl_nid,
        ..m.d_info.clone()
    });
    let rhs_val = if m.left_semi {
        batch.resolve(m.j_in[1])
    } else {
        let r_fact = discard_side_fact(module.edge_fact(m.j_in[1]).cloned().unwrap_or_default());
        let (dr_nid, dr_val) = batch.emit_prim(
            module,
            site_d,
            PrimOp::Discard,
            &[batch.resolve(m.j_in[1]), pr_val],
            r_fact,
        );
        module.remaps.push(NodeRemapInfo {
            node: dr_nid,
            ..m.d_info
        });
        dr_val
    };
    let out_fact = module.edge_fact(m.out_v).cloned().unwrap_or_default();
    let (_, new_j) = batch.emit_prim(
        module,
        EmitSite::before(rid, n_disc, m.sp_j),
        PrimOp::Join3,
        &[dl_val, rhs_val, batch.resolve(m.j_in[2])],
        out_fact,
    );
    batch.substitute(m.out_v, new_j);
    batch.mark_dead(n_disc);
    if idx.is_single_use(m.d_in[0]) {
        batch.mark_dead(m.n_join);
    }
    batch.mark_covered_pair(n_disc, m.n_join);
}

fn discard_side_fact(mut fact: EdgeFact) -> EdgeFact {
    if let ZirType::Array(v) | ZirType::Range(v) = &fact.ty {
        fact.ty = ZirType::Map(Box::new(ZirType::Int), v.clone());
    }
    if matches!(fact.alias, AliasClass::Unique) {
        fact.alias = AliasClass::Shared;
    }
    fact
}

fn synth_key_only_pred(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    site: EmitSite,
    pred_val: ValueId,
    side_ty: &ZirType,
) -> Option<ValueId> {
    let p_nid = idx.producer(pred_val)?;
    let NodeKind::Lambda { body, .. } = module.nodes.get(p_nid)?.kind else {
        return None;
    };
    let p_caps: Vec<ValueId> = module
        .node_inputs(p_nid)?
        .iter()
        .map(|&v| batch.resolve(v))
        .collect();
    for &c in &p_caps {
        batch.downgrade_unique(module, c);
    }
    let (side_k, side_v) = match side_ty {
        ZirType::Map(k, v) => ((**k).clone(), (**v).clone()),
        ZirType::Array(v) | ZirType::Range(v) => (ZirType::Int, (**v).clone()),
        ZirType::Set(k) => ((**k).clone(), ZirType::Unit),
        _ => (ZirType::Unknown, ZirType::Unknown),
    };
    let new_body = clone_region_tree(
        batch,
        module,
        idx,
        body,
        RegionKind::Lambda,
        &FxHashMap::default(),
    );
    let params = module.regions.get(new_body)?.params.clone();
    let k_ty = module
        .edge_fact(*params.first()?)
        .map(|f| f.ty.clone())
        .filter(|t| !matches!(t, ZirType::Unknown))
        .unwrap_or(side_k);
    if let Some(&v_param) = params.get(1)
        && let Some(slot) = module.edge_facts.get_mut(v_param.index())
    {
        *slot = EdgeFact::typed(side_v.clone());
    }
    for &cap_p in params.iter().skip(2) {
        if let Some(slot) = module.edge_facts.get_mut(cap_p.index())
            && matches!(slot.alias, AliasClass::Unique)
        {
            slot.alias = AliasClass::Shared;
        }
    }
    Some(
        batch
            .emit_lambda(
                module,
                site,
                new_body,
                &p_caps,
                (vec![k_ty, side_v], vec![ZirType::Bool]),
            )
            .1,
    )
}

fn match_pushdown(
    module: &ZirModule,
    idx: &ReplayIndex,
    batch: &ReplayBatch,
    rid: RegionId,
    n_disc: NodeId,
) -> Option<PushdownMatch> {
    let d_in = module.node_inputs(n_disc).unwrap_or(&[]).to_vec();
    let d_out = module.node_outputs(n_disc).unwrap_or(&[]).to_vec();
    if d_in.len() != 2 || d_out.len() != 1 || !is_bool_selector_lambda(module, idx, d_in[1]) {
        return None;
    }
    let d_info = idx.remap_of(module, n_disc)?.clone();
    let n_join = idx.producer(d_in[0])?;
    let j_in = module.node_inputs(n_join)?.to_vec();
    let raw = (j_in.len() == 3)
        .then(|| const_i64(module, idx, j_in[2]))
        .flatten()?;
    let f = decode_join3_flags(raw);
    let pred_ok = if f.left_semi {
        matches!(lambda_arity(module, idx, d_in[1]), Some((1 | 2, 1)))
    } else {
        is_key_only_binary_pred(module, idx, d_in[1])
    };
    let ok = !d_info.may_collide
        && batch.can_fire_pair(n_disc, n_join)
        && module
            .nodes
            .get(n_join)
            .is_some_and(|n| n.region == rid && matches!(n.kind, NodeKind::Prim(PrimOp::Join3)))
        && f.lp == POLICY_DROP
        && f.rp == POLICY_DROP
        && f.bp == POLICY_KEEP
        && !f.has_handlers
        && pred_ok;
    ok.then(|| PushdownMatch {
        d_info,
        n_join,
        d_in,
        j_in,
        out_v: d_out[0],
        left_semi: f.left_semi,
        sp_d: node_span(module, n_disc),
        sp_j: node_span(module, n_join),
    })
}

/// Law 23 (`PortCommutationBarrier`): Canonicalizes adjacent independent `PortCall`
/// pairs ONLY when permitted by explicit context policy and linear witness.
pub(crate) fn replay_port_commutation_barrier(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    ctx: &LawReplayContext,
    batch: &mut ReplayBatch,
) {
    let matched_nodes = batch.matched_nodes.clone();
    let matched_ranks = batch.matched_ranks.clone();
    let mut i = 0usize;
    while i + 1 < matched_nodes.len() {
        let (n1, n2) = (matched_nodes[i], matched_nodes[i + 1]);
        if matched_ranks[i + 1] == matched_ranks[i].saturating_add(1)
            && batch.can_fire_pair(n1, n2)
            && let (Some(r1), Some(r2)) = (
                module.nodes.get(n1).map(|n| n.region),
                module.nodes.get(n2).map(|n| n.region),
            )
            && r1 == r2
            && try_commute_port_pair(
                module,
                idx,
                ctx,
                batch,
                (r1, region_inside_theta(module, idx, r1)),
                (n1, n2),
            )
        {
            i += 2;
        } else {
            i += 1;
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

fn try_commute_port_pair(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    ctx: &LawReplayContext,
    batch: &mut ReplayBatch,
    loc: (RegionId, bool),
    nodes: (NodeId, NodeId),
) -> bool {
    let (rid, in_theta) = loc;
    let (n1, n2) = nodes;
    let Some(pair) = extract_port_pair(module, n1, n2) else {
        return false;
    };
    let Some((policy, req_prob)) =
        check_port_commutation(module, idx, ctx, (n1, pair.p1), (n2, pair.p2), in_theta)
    else {
        return false;
    };
    if has_non_state_data_dep(&pair)
        || !is_out_of_canonical_order(module, idx, (n1, n2), &pair, policy)
    {
        return false;
    }
    emit_swapped_ports(module, batch, rid, n1, &pair);
    batch.mark_dead(n1);
    batch.mark_dead(n2);
    if let Some(prob) = req_prob {
        batch.require_linear(prob);
    }
    batch.mark_covered_pair(n1, n2);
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
    if in1.is_empty() || in2.is_empty() {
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
    idx: &ReplayIndex,
    nodes: (NodeId, NodeId),
    pair: &PortPairInfo,
    policy: PortCommutePolicy,
) -> bool {
    let (n1, n2) = nodes;
    if pair.p1 != pair.p2 {
        return pair.p1 > pair.p2;
    }
    if policy == PortCommutePolicy::DistinctKeys {
        return port_const_int_key(module, idx, n1) > port_const_int_key(module, idx, n2);
    }
    port_canonical_rank(module, idx, n1, pair.op1) > port_canonical_rank(module, idx, n2, pair.op2)
}

fn emit_swapped_ports(
    module: &mut ZirModule,
    batch: &mut ReplayBatch,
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
        EmitSite::before(rid, anchor, pair.sp2),
        NodeKind::PortCall {
            port: pair.p2,
            op: pair.op2,
        },
        &new_in2,
        &facts2,
    );
    let mut new_in1: Vec<ValueId> = pair.in1.iter().map(|&v| batch.resolve(v)).collect();
    if threaded {
        new_in1[0] = new_out2[s2];
    }
    let (_, new_out1) = batch.emit_node(
        module,
        EmitSite::before(rid, anchor, pair.sp1),
        NodeKind::PortCall {
            port: pair.p1,
            op: pair.op1,
        },
        &new_in1,
        &facts1,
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
    idx: &ReplayIndex,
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

fn region_inside_theta(module: &ZirModule, idx: &ReplayIndex, mut rid: RegionId) -> bool {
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
