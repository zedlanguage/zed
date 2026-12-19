//! Structured control-flow (`Gamma`, `Theta`, `ElseHandle`) closure provenance
//! propagation and closed-set join analysis for [`crate::closure_defunc`].

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::SymId;
use zed_zir::{NodeId, NodeKind, RegionId, ValueId, ZirModule};

use crate::closure_defunc::ClosureDefuncConfig;
use crate::closure_defunc::analyze::{DirectCallLog, analyze_region};
use crate::closure_defunc::plan::{
    CapRef, ClosureTarget, ClosureVal, DefuncPlan, ForwardPlan, GammaExtraPlan, SwitchVariant,
};

/// Appends all `CapRef`s needed by `cval` onto `fwd_caps` and returns the starting offset.
pub(crate) fn push_closure_forward_caps(cval: &ClosureVal, fwd_caps: &mut Vec<CapRef>) -> usize {
    let start = fwd_caps.len();
    match cval {
        ClosureVal::Single(target) => {
            fwd_caps.extend_from_slice(&target.captures);
        }
        ClosureVal::Switch { tag, variants, .. } => {
            fwd_caps.push(*tag);
            for v in variants {
                fwd_caps.extend_from_slice(&v.captures);
            }
        }
    }
    start
}

/// Rebinds a forwarded `ClosureVal` to `CapRef::Forwarded(child_rid, start..)` inside `child_rid`.
pub(crate) fn rebind_forwarded_closure(
    cval: &ClosureVal,
    child_rid: RegionId,
    start: usize,
) -> ClosureVal {
    match cval {
        ClosureVal::Single(target) => {
            let end = start + target.captures.len();
            ClosureVal::Single(ClosureTarget {
                lambda_nid: target.lambda_nid,
                owner_name: target.owner_name,
                param_count: target.param_count,
                result_count: target.result_count,
                captures: (start..end)
                    .map(|idx| CapRef::Forwarded(child_rid, idx))
                    .collect(),
            })
        }
        ClosureVal::Switch {
            param_count,
            result_count,
            variants,
            ..
        } => {
            let tag = CapRef::Forwarded(child_rid, start);
            let mut cursor = start + 1;
            let mut rebound = Vec::with_capacity(variants.len());
            for v in variants {
                let end = cursor + v.captures.len();
                rebound.push(SwitchVariant {
                    lambda_nid: v.lambda_nid,
                    owner_name: v.owner_name,
                    captures: (cursor..end)
                        .map(|idx| CapRef::Forwarded(child_rid, idx))
                        .collect(),
                });
                cursor = end;
            }
            ClosureVal::Switch {
                tag,
                param_count: *param_count,
                result_count: *result_count,
                variants: rebound,
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "gamma analyzer propagates forwarded captures and joins branch closure outputs"
)]
pub(crate) fn analyze_gamma_node(
    module: &ZirModule,
    cfg: &ClosureDefuncConfig,
    in_crypto: &[bool],
    owner_name: SymId,
    rid: RegionId,
    nid: NodeId,
    branches: zed_zir::IdSpan,
    known: &mut BTreeMap<ValueId, ClosureVal>,
    plan: &mut DefuncPlan,
    calls: &mut DirectCallLog,
) {
    let br_ids = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    let fwd_in = inputs.get(1..).unwrap_or(&[]);

    let mut fwd_caps = Vec::new();
    let mut forwarded_slots: Vec<(usize, ClosureVal, usize)> = Vec::new();
    for (i, &in_vid) in fwd_in.iter().enumerate() {
        if let Some(cval) = known.get(&in_vid) {
            let start = push_closure_forward_caps(cval, &mut fwd_caps);
            forwarded_slots.push((i, cval.clone(), start));
        }
    }
    if !fwd_caps.is_empty() {
        plan.forwards.insert(
            nid,
            ForwardPlan {
                parent_region: rid,
                node: nid,
                caps: fwd_caps,
                child_regions: br_ids.clone(),
                is_theta: false,
            },
        );
    }

    let mut branch_envs = Vec::with_capacity(br_ids.len());
    for &br_rid in &br_ids {
        let mut br_known = known.clone();
        if let Some(br_reg) = module.regions.get(br_rid) {
            for (slot_i, cval, start) in &forwarded_slots {
                if let Some(&br_p) = br_reg.params.get(*slot_i) {
                    br_known.insert(br_p, rebind_forwarded_closure(cval, br_rid, *start));
                }
            }
        }
        analyze_region(
            module,
            cfg,
            in_crypto,
            owner_name,
            br_rid,
            &mut br_known,
            plan,
            calls,
        );
        branch_envs.push(br_known);
    }

    join_gamma_closure_outputs(module, cfg, nid, &br_ids, &branch_envs, known, plan);
}

fn join_gamma_closure_outputs(
    module: &ZirModule,
    cfg: &ClosureDefuncConfig,
    gamma_nid: NodeId,
    br_ids: &[RegionId],
    branch_envs: &[BTreeMap<ValueId, ClosureVal>],
    known: &mut BTreeMap<ValueId, ClosureVal>,
    plan: &mut DefuncPlan,
) {
    let outputs = module.node_outputs(gamma_nid).unwrap_or(&[]);
    if br_ids.is_empty() || outputs.is_empty() {
        return;
    }
    for (out_j, &out_vid) in outputs.iter().enumerate() {
        let mut per_branch = Vec::with_capacity(br_ids.len());
        let mut ok = true;
        for (b_idx, &br_rid) in br_ids.iter().enumerate() {
            let Some(res_vid) = module
                .regions
                .get(br_rid)
                .and_then(|r| r.results.get(out_j))
                .copied()
            else {
                ok = false;
                break;
            };
            if let Some(ClosureVal::Single(t)) = branch_envs[b_idx].get(&res_vid) {
                per_branch.push(t.clone());
            } else {
                ok = false;
                break;
            }
        }
        if !ok || per_branch.is_empty() {
            continue;
        }
        let param_count = per_branch[0].param_count;
        let result_count = per_branch[0].result_count;
        if !per_branch
            .iter()
            .all(|t| t.param_count == param_count && t.result_count == result_count)
        {
            continue;
        }

        let mut distinct: Vec<(NodeId, SymId, usize)> = Vec::new();
        let mut branch_tags = Vec::with_capacity(per_branch.len());
        for t in &per_branch {
            if let Some(pos) = distinct.iter().position(|(l, _, _)| *l == t.lambda_nid) {
                branch_tags.push(pos as i64);
            } else {
                branch_tags.push(distinct.len() as i64);
                distinct.push((t.lambda_nid, t.owner_name, t.captures.len()));
            }
        }
        if distinct.len() > cfg.max_switch_tags {
            continue;
        }
        build_gamma_extra_for_output(
            module,
            gamma_nid,
            out_vid,
            param_count,
            result_count,
            &per_branch,
            &distinct,
            &branch_tags,
            known,
            plan,
        );
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "gamma closure join builder records tag and capture extra slots for 1..=K variants"
)]
fn build_gamma_extra_for_output(
    module: &ZirModule,
    gamma_nid: NodeId,
    out_vid: ValueId,
    param_count: u32,
    result_count: u32,
    per_branch: &[ClosureTarget],
    distinct: &[(NodeId, SymId, usize)],
    branch_tags: &[i64],
    known: &mut BTreeMap<ValueId, ClosureVal>,
    plan: &mut DefuncPlan,
) {
    let entry = plan
        .gamma_extras
        .entry(gamma_nid)
        .or_insert_with(|| GammaExtraPlan {
            branch_values: vec![Vec::new(); per_branch.len()],
            tag_slots: BTreeMap::new(),
            extra_facts: Vec::new(),
        });

    if distinct.len() == 1 {
        let (lam_nid, owner_name, cap_len) = distinct[0];
        let base = entry.extra_facts.len();
        for c_idx in 0..cap_len {
            let fact = lambda_capture_fact(module, lam_nid, c_idx);
            entry.extra_facts.push(fact);
            for (b_idx, t) in per_branch.iter().enumerate() {
                entry.branch_values[b_idx].push(Some(t.captures[c_idx]));
            }
        }
        let captures = (0..cap_len)
            .map(|c| CapRef::GammaExtra {
                gamma_nid,
                extra_idx: base + c,
            })
            .collect();
        known.insert(
            out_vid,
            ClosureVal::Single(ClosureTarget {
                lambda_nid: lam_nid,
                owner_name,
                param_count,
                result_count,
                captures,
            }),
        );
        return;
    }

    // Multiple distinct lambdas (2..=max_switch_tags): emit integer tag + per-variant captures.
    let (tag_extra_idx, variants) =
        build_gamma_switch_variants(module, gamma_nid, per_branch, distinct, branch_tags, entry);
    known.insert(
        out_vid,
        ClosureVal::Switch {
            tag: CapRef::GammaExtra {
                gamma_nid,
                extra_idx: tag_extra_idx,
            },
            param_count,
            result_count,
            variants,
        },
    );
}

fn build_gamma_switch_variants(
    module: &ZirModule,
    gamma_nid: NodeId,
    per_branch: &[ClosureTarget],
    distinct: &[(NodeId, SymId, usize)],
    branch_tags: &[i64],
    entry: &mut GammaExtraPlan,
) -> (usize, Vec<SwitchVariant>) {
    let tag_extra_idx = entry.extra_facts.len();
    entry
        .extra_facts
        .push(zed_zir::EdgeFact::typed(zed_zir::ZirType::Int));
    entry.tag_slots.insert(tag_extra_idx, branch_tags.to_vec());
    for row in entry.branch_values.iter_mut().take(per_branch.len()) {
        row.push(None);
    }

    let mut variants = Vec::with_capacity(distinct.len());
    for (v_idx, &(lam_nid, owner_name, cap_len)) in distinct.iter().enumerate() {
        let mut captures = Vec::with_capacity(cap_len);
        for c_idx in 0..cap_len {
            let extra_idx = entry.extra_facts.len();
            entry
                .extra_facts
                .push(lambda_capture_fact(module, lam_nid, c_idx));
            captures.push(CapRef::GammaExtra {
                gamma_nid,
                extra_idx,
            });
            for (b_idx, t) in per_branch.iter().enumerate() {
                let val = (branch_tags[b_idx] as usize == v_idx)
                    .then(|| t.captures.get(c_idx).copied())
                    .flatten();
                entry.branch_values[b_idx].push(val);
            }
        }
        variants.push(SwitchVariant {
            lambda_nid: lam_nid,
            owner_name,
            captures,
        });
    }
    (tag_extra_idx, variants)
}

pub(crate) fn lambda_capture_fact(
    module: &ZirModule,
    lam_nid: NodeId,
    cap_idx: usize,
) -> zed_zir::EdgeFact {
    if let Some(NodeKind::Lambda {
        body, param_count, ..
    }) = module.nodes.get(lam_nid).map(|n| n.kind)
        && let Some(&pvid) = module
            .regions
            .get(body)
            .and_then(|r| r.params.get(param_count as usize + cap_idx))
        && let Some(fact) = module.edge_fact(pvid)
    {
        return fact.clone();
    }
    zed_zir::EdgeFact::default()
}

#[expect(
    clippy::too_many_arguments,
    reason = "theta analyzer forwards loop-invariant closure captures into loop body and outputs"
)]
pub(crate) fn analyze_theta_node(
    module: &ZirModule,
    cfg: &ClosureDefuncConfig,
    in_crypto: &[bool],
    owner_name: SymId,
    rid: RegionId,
    nid: NodeId,
    body: RegionId,
    known: &mut BTreeMap<ValueId, ClosureVal>,
    plan: &mut DefuncPlan,
    calls: &mut DirectCallLog,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let mut fwd_caps = Vec::new();
    let mut child_known = known.clone();
    let mut propagated_outs: Vec<(ValueId, ClosureVal)> = Vec::new();
    if let Some(body_reg) = module.regions.get(body) {
        for (i, &in_vid) in inputs.iter().enumerate() {
            let is_invariant = body_reg.params.get(i).is_some()
                && body_reg.results.get(i + 1) == body_reg.params.get(i);
            if is_invariant
                && let Some(cval) = known.get(&in_vid)
                && let Some(&inner_p) = body_reg.params.get(i)
            {
                let start = push_closure_forward_caps(cval, &mut fwd_caps);
                child_known.insert(inner_p, rebind_forwarded_closure(cval, body, start));
                if let Some(&out_vid) = outputs.get(i) {
                    propagated_outs.push((out_vid, cval.clone()));
                }
            }
        }
    }
    if !fwd_caps.is_empty() {
        plan.forwards.insert(
            nid,
            ForwardPlan {
                parent_region: rid,
                node: nid,
                caps: fwd_caps,
                child_regions: vec![body],
                is_theta: true,
            },
        );
    }
    analyze_region(
        module,
        cfg,
        in_crypto,
        owner_name,
        body,
        &mut child_known,
        plan,
        calls,
    );
    for (out_vid, cval) in propagated_outs {
        known.insert(out_vid, cval);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "else-handle analyzer propagates forwarded captures into body and handler regions"
)]
pub(crate) fn analyze_else_node(
    module: &ZirModule,
    cfg: &ClosureDefuncConfig,
    in_crypto: &[bool],
    owner_name: SymId,
    rid: RegionId,
    nid: NodeId,
    body: RegionId,
    arms: zed_zir::IdSpan,
    default_arm: Option<RegionId>,
    known: &BTreeMap<ValueId, ClosureVal>,
    plan: &mut DefuncPlan,
    calls: &mut DirectCallLog,
) {
    let mut child_regions = vec![body];
    for arm in module.else_arms(arms).unwrap_or(&[]) {
        child_regions.push(arm.handler);
    }
    if let Some(def_r) = default_arm {
        child_regions.push(def_r);
    }
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    let mut fwd_caps = Vec::new();
    let mut forwarded_slots: Vec<(usize, ClosureVal, usize)> = Vec::new();
    for (i, &in_vid) in inputs.iter().enumerate() {
        if let Some(cval) = known.get(&in_vid) {
            let start = push_closure_forward_caps(cval, &mut fwd_caps);
            forwarded_slots.push((i, cval.clone(), start));
        }
    }
    if !fwd_caps.is_empty() {
        plan.forwards.insert(
            nid,
            ForwardPlan {
                parent_region: rid,
                node: nid,
                caps: fwd_caps,
                child_regions: child_regions.clone(),
                is_theta: false,
            },
        );
    }
    for &crid in &child_regions {
        let mut child_known = known.clone();
        let param_offset = usize::from(crid != body);
        if let Some(creg) = module.regions.get(crid) {
            for (slot_i, cval, start) in &forwarded_slots {
                if let Some(&cp) = creg.params.get(param_offset + *slot_i) {
                    child_known.insert(cp, rebind_forwarded_closure(cval, crid, *start));
                }
            }
        }
        analyze_region(
            module,
            cfg,
            in_crypto,
            owner_name,
            crid,
            &mut child_known,
            plan,
            calls,
        );
    }
}
