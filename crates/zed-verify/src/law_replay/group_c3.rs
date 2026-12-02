//! Group C3 law replay (Laws 16–18): `FailureBubbling`, `ElseRecovery`,
//! and `ConditionalCommuting`.

use zed_hash::FxHashMap;
use zed_intern::SymId;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ZirModule,
};

use super::clone::{clone_region_tree, inline_region_into};
use super::guards::{
    is_hard_bubbling_boundary, is_pure_total_node, is_pure_total_region, region_cannot_fail,
    static_failure_atom, value_non_atom_pure,
};
use super::index::{EmitSite, ReplayBatch, ReplayIndex, node_span, set_region_results};

/// Law 16 (`FailureBubbling`): `strict_op(..., #fail, ...) ≡ #fail`, strictly
/// stopping at ALL 10 hard boundaries of `design/03-02 §2.6`.
pub(crate) fn replay_failure_bubbling(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    let rids: Vec<RegionId> = module.regions.iter_enumerated().map(|(r, _)| r).collect();
    for rid in rids {
        let nodes = module
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        for nid in nodes {
            if !batch.can_fire_one(nid) {
                continue;
            }
            let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
            let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
            if outputs.len() != 1 {
                continue;
            }
            let Some((fail_idx, fail_val, fail_sym)) =
                inputs.iter().enumerate().find_map(|(i, &v)| {
                    let rv = batch.resolve(v);
                    static_failure_atom(module, idx, rv).map(|sym| (i, rv, sym))
                })
            else {
                continue;
            };
            let fail_is_bare = is_bare_const_atom(module, idx, fail_val, fail_sym);
            let siblings_safe = inputs.iter().enumerate().all(|(j, &v)| {
                if j == fail_idx {
                    return true;
                }
                let rv = batch.resolve(v);
                value_non_atom_pure(module, idx, rv)
                    || (fail_is_bare && is_bare_const_atom(module, idx, rv, fail_sym))
            });
            if is_hard_bubbling_boundary(module, idx, nid, fail_idx) || !siblings_safe {
                continue;
            }
            batch.substitute(outputs[0], fail_val);
            batch.mark_dead(nid);
            batch.mark_covered(nid);
        }
    }
}

fn is_bare_const_atom(module: &ZirModule, idx: &ReplayIndex, v: ValueId, sym: SymId) -> bool {
    matches!(idx.const_of(module, v), Some(ConstVal::Atom(s)) if *s == sym)
}

/// Law 17 (`ElseRecovery`): `(#a else #a -> d) ≡ d` and `(v else ...) ≡ v`
/// when `body` is provably pure and cannot fail.
pub(crate) fn replay_else_recovery(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    let mut else_nodes = Vec::new();
    for (rid, reg) in module.regions.iter_enumerated() {
        for &nid in &reg.nodes {
            if let Some(NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            }) = module.nodes.get(nid).map(|n| n.kind)
            {
                else_nodes.push((rid, nid, body, arms, default_arm));
            }
        }
    }
    for (rid, nid, body, arms, default_arm) in else_nodes {
        if !batch.can_fire_one(nid) {
            continue;
        }
        try_else_recovery_one(module, idx, batch, (rid, nid), (body, arms, default_arm));
    }
}

fn try_else_recovery_one(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    target: (RegionId, NodeId),
    handle: (RegionId, IdSpan, Option<RegionId>),
) {
    let (rid, nid) = target;
    let (body, arms, default_arm) = handle;
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let body_res = module
        .regions
        .get(body)
        .map(|r| r.results.clone())
        .unwrap_or_default();

    if is_pure_total_region(module, idx, body)
        && body_res.len() == 1
        && let Some(sym) = static_failure_atom(module, idx, body_res[0])
        && let Some(h_rid) = module
            .else_arms(arms)
            .unwrap_or(&[])
            .iter()
            .find(|a| a.atom == sym)
            .map(|a| a.handler)
            .or(default_arm)
    {
        let mut b_inlined = inline_region_into(batch, module, idx, body, rid, Some(nid), &inputs);
        let mut h_args = Vec::with_capacity(inputs.len() + 1);
        h_args.push(b_inlined.remove(0));
        h_args.extend_from_slice(&inputs);
        let h_res = inline_region_into(batch, module, idx, h_rid, rid, Some(nid), &h_args);
        finish_else_elim(batch, nid, &outputs, &h_res);
        return;
    }

    if region_cannot_fail(module, idx, body) {
        let b_res = inline_region_into(batch, module, idx, body, rid, Some(nid), &inputs);
        finish_else_elim(batch, nid, &outputs, &b_res);
    }
}

fn finish_else_elim(batch: &mut ReplayBatch, nid: NodeId, outputs: &[ValueId], repls: &[ValueId]) {
    for (&ov, &nv) in outputs.iter().zip(repls.iter()) {
        batch.substitute(ov, nv);
    }
    batch.mark_dead(nid);
    batch.mark_covered(nid);
}

/// Law 18 (`ConditionalCommuting`): Constant-condition `Gamma` elimination and
/// strict pure context `E[_]` commuting into a 2-branch `Gamma`.
pub(crate) fn replay_conditional_commuting(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    replay_const_gamma_elim(module, idx, batch);
    replay_strict_context_commute(module, idx, batch);
}

fn replay_const_gamma_elim(module: &mut ZirModule, idx: &ReplayIndex, batch: &mut ReplayBatch) {
    let mut gammas = Vec::new();
    for (rid, reg) in module.regions.iter_enumerated() {
        for &nid in &reg.nodes {
            if let Some(NodeKind::Gamma { branches }) = module.nodes.get(nid).map(|n| n.kind) {
                gammas.push((rid, nid, branches));
            }
        }
    }
    for (rid, nid, branches) in gammas {
        if !batch.can_fire_one(nid) {
            continue;
        }
        let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
        let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        let brs = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
        let chosen = inputs
            .first()
            .and_then(|&pred| match idx.const_of(module, pred) {
                Some(ConstVal::Bool(b)) if brs.len() == 2 => Some(brs[usize::from(*b)]),
                Some(ConstVal::Int(n)) if !brs.is_empty() => {
                    let raw = n.to_i64().unwrap_or(-1);
                    if raw >= 0 && (raw as usize) + 1 < brs.len() {
                        Some(brs[raw as usize])
                    } else {
                        brs.last().copied()
                    }
                }
                _ => None,
            });
        let Some(chosen_rid) = chosen else {
            continue;
        };
        let res = inline_region_into(batch, module, idx, chosen_rid, rid, Some(nid), &inputs[1..]);
        for (&ov, &nv) in outputs.iter().zip(res.iter()) {
            batch.substitute(ov, nv);
        }
        batch.mark_dead(nid);
        batch.mark_covered(nid);
    }
}

fn replay_strict_context_commute(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    let rids: Vec<RegionId> = module.regions.iter_enumerated().map(|(r, _)| r).collect();
    for rid in rids {
        let nodes = module
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        for e_nid in nodes {
            if !batch.can_fire_one(e_nid) {
                continue;
            }
            try_commute_context_one(module, idx, batch, rid, e_nid);
        }
    }
}

fn try_commute_context_one(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    rid: RegionId,
    e_nid: NodeId,
) {
    let Some(NodeKind::Prim(op)) = module.nodes.get(e_nid).map(|n| n.kind) else {
        return;
    };
    if !is_pure_total_node(module, idx, e_nid) || idx.remap_of(module, e_nid).is_some() {
        return;
    }
    let e_in = module.node_inputs(e_nid).unwrap_or(&[]).to_vec();
    let e_out = module.node_outputs(e_nid).unwrap_or(&[]).to_vec();
    if e_in.is_empty() || e_out.len() != 1 {
        return;
    }
    let Some((g_pos, g_nid, brs)) = find_single_use_gamma_input(module, idx, rid, &e_in, batch)
    else {
        return;
    };
    if !batch.can_fire_pair(e_nid, g_nid) {
        return;
    }
    let extra_ok = e_in.iter().enumerate().all(|(i, &v)| {
        i == g_pos || idx.const_of(module, v).is_some() || idx.producer(v).is_none()
    });
    if !extra_ok
        || is_hard_bubbling_boundary(module, idx, e_nid, g_pos)
        || !brs
            .iter()
            .all(|&br| module.regions.get(br).is_some_and(|r| r.results.len() == 1))
        || !any_branch_returns_const(module, idx, &brs)
    {
        return;
    }
    let g_in = module.node_inputs(g_nid).unwrap_or(&[]).to_vec();
    let out_fact = module.edge_fact(e_out[0]).cloned().unwrap_or_default();
    let (sp_e, sp_g) = (node_span(module, e_nid), node_span(module, g_nid));
    let br_start = u32::try_from(module.region_pool.len()).unwrap_or(u32::MAX);
    let push_spec = BranchPushSpec {
        op,
        e_in: &e_in,
        g_pos,
        out_fact: &out_fact,
        sp_e,
    };
    for &br in &brs {
        clone_branch_with_prim(module, idx, batch, br, &push_spec);
    }
    let (_, new_g_outs) = batch.emit_node(
        module,
        EmitSite::before(rid, e_nid, sp_g),
        NodeKind::Gamma {
            branches: IdSpan::new(br_start, u32::try_from(brs.len()).unwrap_or(0)),
        },
        &g_in,
        &[out_fact],
    );
    batch.substitute(e_out[0], new_g_outs[0]);
    batch.mark_dead(e_nid);
    batch.mark_dead(g_nid);
    batch.mark_covered_pair(e_nid, g_nid);
}

struct BranchPushSpec<'a> {
    op: PrimOp,
    e_in: &'a [ValueId],
    g_pos: usize,
    out_fact: &'a EdgeFact,
    sp_e: Span,
}

fn clone_branch_with_prim(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    br: RegionId,
    spec: &BranchPushSpec<'_>,
) {
    let new_br = clone_region_tree(
        batch,
        module,
        idx,
        br,
        RegionKind::GammaBranch,
        &FxHashMap::default(),
    );
    let br_val = module
        .regions
        .get(new_br)
        .and_then(|r| r.results.first().copied())
        .unwrap_or(spec.e_in[spec.g_pos]);
    let pushed_args: Vec<ValueId> = spec
        .e_in
        .iter()
        .enumerate()
        .map(|(i, &v)| {
            if i == spec.g_pos {
                br_val
            } else {
                batch.resolve(v)
            }
        })
        .collect();
    let (_, new_r) = batch.emit_prim(
        module,
        EmitSite::append(new_br, spec.sp_e),
        spec.op,
        &pushed_args,
        spec.out_fact.clone(),
    );
    set_region_results(module, new_br, vec![new_r]);
    module.region_pool.push(new_br);
}

fn find_single_use_gamma_input(
    module: &ZirModule,
    idx: &ReplayIndex,
    rid: RegionId,
    e_in: &[ValueId],
    batch: &ReplayBatch,
) -> Option<(usize, NodeId, Vec<RegionId>)> {
    for (i, &v) in e_in.iter().enumerate() {
        if !idx.is_single_use(v) {
            continue;
        }
        let Some(g_nid) = idx.producer(v) else {
            continue;
        };
        if batch.is_dead(g_nid) || module.nodes.get(g_nid)?.region != rid {
            continue;
        }
        if let NodeKind::Gamma { branches } = module.nodes.get(g_nid)?.kind {
            let brs = module.gamma_branches(branches)?.to_vec();
            if brs.len() == 2 && module.node_outputs(g_nid)?.len() == 1 {
                return Some((i, g_nid, brs));
            }
        }
    }
    None
}

fn any_branch_returns_const(module: &ZirModule, idx: &ReplayIndex, brs: &[RegionId]) -> bool {
    brs.iter().any(|&br| {
        module
            .regions
            .get(br)
            .and_then(|r| r.results.first().copied())
            .and_then(|v| idx.const_of(module, v))
            .is_some()
    })
}
