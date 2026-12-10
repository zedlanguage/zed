//! Group C2 laws (Laws 16–18): `FailureBubbling` (strictly respecting ALL 10
//! hard boundaries of `design/03-02 §2.6`), `ElseRecovery`, and `ConditionalCommuting`.

use zed_hash::FxHashMap;
use zed_intern::SymId;
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ZirModule,
};

use super::clone::{clone_region_tree, inline_region_into, node_span, set_region_results};
use super::guards::{
    debug_filter_allows, is_hard_bubbling_boundary, is_pure_total_node, is_pure_total_region,
    region_cannot_fail, region_inline_preserves_boundary_repr, static_failure_atom,
    subst_preserves_boundary_repr, value_non_atom_pure,
};
use super::index::{ModuleIndex, RewriteBatch};
use super::{LawConfig, LawWitnessDetail};

/// Law 16 (`FailureBubbling`): `strict_op(..., #fail, ...) ≡ #fail`, STRICTLY
/// stopping at ALL 10 hard boundaries of `design/03-02 §2.6` and NEVER masking
/// distinct failure atoms (`#errs` merge preservation).
pub(crate) fn apply_failure_bubbling(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    let rids: Vec<RegionId> = module.regions.iter_enumerated().map(|(r, _)| r).collect();
    for rid in rids {
        let nodes = module
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        for nid in nodes {
            if !batch.can_visit(nid) {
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
            if is_hard_bubbling_boundary(module, idx, nid, fail_idx)
                || !siblings_safe
                || !subst_preserves_boundary_repr(module, idx, outputs[0], fail_val)
                || !debug_filter_allows(
                    AlgebraLawId::FailureBubbling,
                    &[node_span(module, nid)],
                    config,
                )
            {
                continue;
            }
            batch.substitute(outputs[0], fail_val);
            batch.mark_dead(nid);
            batch.record_fire(
                nid,
                AlgebraLawId::FailureBubbling,
                LawWitnessDetail::Substitute {
                    node: nid.0,
                    replacement: fail_val.0,
                },
                None,
            );
        }
    }
}

fn is_bare_const_atom(module: &ZirModule, idx: &ModuleIndex, v: ValueId, sym: SymId) -> bool {
    matches!(idx.const_of(module, v), Some(ConstVal::Atom(s)) if *s == sym)
}

/// Law 17 (`ElseRecovery`): `(#a else #a -> d) ≡ d` and `(v else ...) ≡ v` when
/// `body` is provably pure and cannot fail.
pub(crate) fn apply_else_recovery(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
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
        if !batch.can_visit(nid) {
            continue;
        }
        try_else_recovery_one(
            module,
            idx,
            config,
            batch,
            rid,
            nid,
            body,
            arms,
            default_arm,
        );
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "ElseHandle recovery checks both static atom match and non-failing body elimination"
)]
fn try_else_recovery_one(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
    rid: RegionId,
    nid: NodeId,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let body_res = module
        .regions
        .get(body)
        .map(|r| r.results.clone())
        .unwrap_or_default();
    let allowed = debug_filter_allows(
        AlgebraLawId::ElseRecovery,
        &[node_span(module, nid)],
        config,
    );

    if allowed
        && is_pure_total_region(module, idx, body)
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
        let mut h_check_args = Vec::with_capacity(inputs.len() + 1);
        h_check_args.push(body_res[0]);
        h_check_args.extend(inputs.iter().map(|&v| batch.resolve(v)));
        if region_inline_preserves_boundary_repr(module, idx, h_rid, &h_check_args, &outputs) {
            let mut b_inlined =
                inline_region_into(batch, module, idx, body, rid, Some(nid), &inputs);
            let mut h_args = Vec::with_capacity(inputs.len() + 1);
            h_args.push(b_inlined.remove(0));
            h_args.extend_from_slice(&inputs);
            let h_res = inline_region_into(batch, module, idx, h_rid, rid, Some(nid), &h_args);
            finish_else_elim(batch, nid, &outputs, &h_res);
            return;
        }
    }

    let resolved_inputs: Vec<ValueId> = inputs.iter().map(|&v| batch.resolve(v)).collect();
    if allowed
        && region_cannot_fail(module, idx, body)
        && region_inline_preserves_boundary_repr(module, idx, body, &resolved_inputs, &outputs)
    {
        let b_res = inline_region_into(batch, module, idx, body, rid, Some(nid), &inputs);
        finish_else_elim(batch, nid, &outputs, &b_res);
    }
}

fn finish_else_elim(batch: &mut RewriteBatch, nid: NodeId, outputs: &[ValueId], repls: &[ValueId]) {
    for (&ov, &nv) in outputs.iter().zip(repls.iter()) {
        batch.substitute(ov, nv);
    }
    batch.mark_dead(nid);
    batch.record_fire(
        nid,
        AlgebraLawId::ElseRecovery,
        LawWitnessDetail::ControlRewrite {
            node: nid.0,
            partner: None,
        },
        None,
    );
}

/// Law 18 (`ConditionalCommuting`): Constant-condition `Gamma` elimination and
/// strict pure context `E[_]` commuting into a 2-branch `Gamma`.
pub(crate) fn apply_conditional_commuting(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    apply_const_gamma_elim(module, idx, config, batch);
    apply_strict_context_commute(module, idx, config, batch);
}

fn apply_const_gamma_elim(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    let mut gammas = Vec::new();
    for (rid, reg) in module.regions.iter_enumerated() {
        for &nid in &reg.nodes {
            if let Some(NodeKind::Gamma { branches }) = module.nodes.get(nid).map(|n| n.kind) {
                gammas.push((rid, nid, branches));
            }
        }
    }
    for (rid, nid, branches) in gammas {
        if !batch.can_visit(nid) {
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
        let resolved_fwd: Vec<ValueId> = inputs[1..].iter().map(|&v| batch.resolve(v)).collect();
        let Some(chosen_rid) = chosen.filter(|&cr| {
            region_inline_preserves_boundary_repr(module, idx, cr, &resolved_fwd, &outputs)
                && debug_filter_allows(
                    AlgebraLawId::ConditionalCommuting,
                    &[node_span(module, nid)],
                    config,
                )
        }) else {
            continue;
        };
        let res = inline_region_into(batch, module, idx, chosen_rid, rid, Some(nid), &inputs[1..]);
        for (&ov, &nv) in outputs.iter().zip(res.iter()) {
            batch.substitute(ov, nv);
        }
        batch.mark_dead(nid);
        batch.record_fire(
            nid,
            AlgebraLawId::ConditionalCommuting,
            LawWitnessDetail::ControlRewrite {
                node: nid.0,
                partner: None,
            },
            None,
        );
    }
}

fn apply_strict_context_commute(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    let rids: Vec<RegionId> = module.regions.iter_enumerated().map(|(r, _)| r).collect();
    for rid in rids {
        let nodes = module
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        for e_nid in nodes {
            if !batch.can_visit(e_nid) {
                continue;
            }
            try_commute_context_one(module, idx, config, batch, rid, e_nid);
        }
    }
}

fn try_commute_context_one(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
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
    let g_in = module.node_inputs(g_nid).unwrap_or(&[]).to_vec();
    let sel_ok = g_in
        .first()
        .is_some_and(|&sel| value_non_atom_pure(module, idx, sel));
    let extra_ok = e_in.iter().enumerate().all(|(i, &v)| {
        i == g_pos
            || ((idx.const_of(module, v).is_some() || idx.producer(v).is_none())
                && value_non_atom_pure(module, idx, v))
    });
    let (sp_e, sp_g) = (node_span(module, e_nid), node_span(module, g_nid));
    if !sel_ok
        || !extra_ok
        || is_hard_bubbling_boundary(module, idx, e_nid, g_pos)
        || !brs
            .iter()
            .all(|&br| module.regions.get(br).is_some_and(|r| r.results.len() == 1))
        || !any_branch_returns_const(module, idx, &brs)
        || !debug_filter_allows(AlgebraLawId::ConditionalCommuting, &[sp_g, sp_e], config)
    {
        return;
    }
    let out_fact = module.edge_fact(e_out[0]).cloned().unwrap_or_default();
    // Clone every branch before reserving the pool span: cloning a branch that
    // holds nested `Gamma`s appends their branch regions to `region_pool`.
    let new_brs: Vec<RegionId> = brs
        .iter()
        .map(|&br| {
            clone_branch_with_prim(module, idx, batch, br, op, &e_in, g_pos, &out_fact, sp_e)
        })
        .collect();
    let br_start = u32::try_from(module.region_pool.len()).unwrap_or(u32::MAX);
    module.region_pool.extend(new_brs);
    let (_, new_g_outs) = batch.emit_node(
        module,
        rid,
        Some(e_nid),
        NodeKind::Gamma {
            branches: IdSpan::new(br_start, u32::try_from(brs.len()).unwrap_or(0)),
        },
        &g_in,
        &[out_fact],
        sp_g,
    );
    batch.substitute(e_out[0], new_g_outs[0]);
    batch.mark_dead(e_nid);
    batch.mark_dead(g_nid);
    batch.add_matched(g_nid);
    batch.record_fire(
        e_nid,
        AlgebraLawId::ConditionalCommuting,
        LawWitnessDetail::ControlRewrite {
            node: e_nid.0,
            partner: Some(g_nid.0),
        },
        None,
    );
}

#[expect(
    clippy::too_many_arguments,
    reason = "clones one Gamma branch and pushes the strict primitive into its result"
)]
fn clone_branch_with_prim(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    br: RegionId,
    op: PrimOp,
    e_in: &[ValueId],
    g_pos: usize,
    out_fact: &EdgeFact,
    sp_e: Span,
) -> RegionId {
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
        .unwrap_or(e_in[g_pos]);
    let pushed_args: Vec<ValueId> = e_in
        .iter()
        .enumerate()
        .map(|(i, &v)| if i == g_pos { br_val } else { batch.resolve(v) })
        .collect();
    let (_, new_r) = batch.emit_prim(
        module,
        new_br,
        None,
        op,
        &pushed_args,
        out_fact.clone(),
        sp_e,
    );
    set_region_results(module, new_br, vec![new_r]);
    new_br
}

fn find_single_use_gamma_input(
    module: &ZirModule,
    idx: &ModuleIndex,
    rid: RegionId,
    e_in: &[ValueId],
    batch: &RewriteBatch,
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

fn any_branch_returns_const(module: &ZirModule, idx: &ModuleIndex, brs: &[RegionId]) -> bool {
    brs.iter().any(|&br| {
        module
            .regions
            .get(br)
            .and_then(|r| r.results.first().copied())
            .and_then(|v| idx.const_of(module, v))
            .is_some()
    })
}
