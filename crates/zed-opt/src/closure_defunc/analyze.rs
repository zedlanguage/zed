//! Deterministic `O(N log N)` closure provenance analysis for
//! [`crate::closure_defunc`].
//!
//! Discovers pure closure-returning factories, intraprocedural `NodeKind::Lambda`
//! values, monomorphic private higher-order helpers, nested region capture
//! forwarding (`Lambda`, invariant `Theta`, `Gamma`, `ElseHandle`), and small
//! closed-set `Gamma` joins (`<= 4` tags).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_ds::Id;
use zed_intern::SymId;
use zed_zir::{ApplyTarget, FuncId, NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::closure_defunc::ClosureDefuncConfig;
use crate::closure_defunc::analyze_ctrl::{
    analyze_else_node, analyze_gamma_node, analyze_theta_node, push_closure_forward_caps,
    rebind_forwarded_closure,
};
use crate::closure_defunc::analyze_helpers::specialize_monomorphic_helpers;
use crate::closure_defunc::clone::push_child_regions;
use crate::closure_defunc::plan::{
    CapRef, ClosureTarget, ClosureVal, DefuncPlan, DevirtKind, DevirtSite, FactoryInfo, ForwardPlan,
};

/// Log of direct call sites and their argument closure provenance per callee.
pub(crate) type DirectCallLog = BTreeMap<FuncId, Vec<(NodeId, Vec<Option<ClosureVal>>)>>;

/// Computes which regions belong to `@cryptosafe` functions.
pub(crate) fn compute_cryptosafe_regions(module: &ZirModule) -> Vec<bool> {
    let mut in_crypto = vec![false; module.regions.len()];
    let mut stack = Vec::new();
    for &fid in &module.cryptosafe_funcs {
        if let Some(fdef) = module.funcs.get(fid) {
            stack.push(fdef.body);
        }
    }
    let mut children = Vec::new();
    while let Some(rid) = stack.pop() {
        let idx = rid.index();
        if idx >= in_crypto.len() || in_crypto[idx] {
            continue;
        }
        in_crypto[idx] = true;
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    children.clear();
                    push_child_regions(module, node.kind, &mut children);
                    stack.extend_from_slice(&children);
                }
            }
        }
    }
    in_crypto
}

/// Runs deterministic `O(N log N)` closure provenance analysis over `module`.
pub(crate) fn analyze_closure_defunc(module: &ZirModule, cfg: &ClosureDefuncConfig) -> DefuncPlan {
    let in_crypto = compute_cryptosafe_regions(module);
    let factories = discover_factories(module, &in_crypto, cfg);
    let mut plan = DefuncPlan {
        factories,
        ..DefuncPlan::default()
    };
    let mut calls = DirectCallLog::new();

    for (fid, fdef) in module.funcs.iter_enumerated() {
        if module.is_cryptosafe_func(fid) {
            continue;
        }
        let mut known = BTreeMap::new();
        analyze_region(
            module, cfg, &in_crypto, fdef.name, fdef.body, &mut known, &mut plan, &mut calls,
        );
    }

    specialize_monomorphic_helpers(module, cfg, &in_crypto, &calls, &mut plan);
    plan
}

fn discover_factories(
    module: &ZirModule,
    in_crypto: &[bool],
    cfg: &ClosureDefuncConfig,
) -> BTreeMap<FuncId, FactoryInfo> {
    let mut out = BTreeMap::new();
    for (fid, fdef) in module.funcs.iter_enumerated() {
        if module.is_cryptosafe_func(fid) || module.is_memoized_func(fid) {
            continue;
        }
        if let Some(info) = match_factory(module, in_crypto, fdef.name, fdef.body, cfg) {
            out.insert(fid, info);
        }
    }
    out
}

fn resolve_factory_param_index(
    module: &ZirModule,
    body_rid: RegionId,
    cap_vid: ValueId,
) -> Option<usize> {
    match module.values.get(cap_vid)?.origin {
        ValueOrigin::RegionParam { region, index } if region == body_rid => Some(index as usize),
        ValueOrigin::NodeOutput { node, .. } => match module.nodes.get(node)?.kind {
            NodeKind::LoadParam { index } => Some(index as usize),
            _ => None,
        },
        ValueOrigin::RegionParam { .. } => None,
    }
}

fn match_factory(
    module: &ZirModule,
    in_crypto: &[bool],
    owner_name: SymId,
    body_rid: RegionId,
    cfg: &ClosureDefuncConfig,
) -> Option<FactoryInfo> {
    if *in_crypto.get(body_rid.index()).unwrap_or(&true) {
        return None;
    }
    let reg = module
        .regions
        .get(body_rid)
        .filter(|r| r.results.len() == 1 && r.nodes.len() <= cfg.max_factory_nodes)?;
    let ret_val = reg.results[0];
    let Some(ValueOrigin::NodeOutput { node: lam_nid, .. }) =
        module.values.get(ret_val).map(|d| d.origin)
    else {
        return None;
    };
    let Some(NodeKind::Lambda {
        param_count,
        result_count,
        ..
    }) = module.nodes.get(lam_nid).map(|n| n.kind)
    else {
        return None;
    };
    for &nid in &reg.nodes {
        if nid == lam_nid {
            continue;
        }
        let is_pure_setup = module
            .nodes
            .get(nid)
            .is_some_and(|n| matches!(n.kind, NodeKind::Const(_) | NodeKind::LoadParam { .. }));
        if !is_pure_setup {
            return None;
        }
    }
    let caps = module.node_inputs(lam_nid).unwrap_or(&[]);
    if caps.len() > cfg.max_captures {
        return None;
    }
    let mut capture_param_indices = Vec::with_capacity(caps.len());
    for &cap_vid in caps {
        let index = resolve_factory_param_index(module, body_rid, cap_vid)?;
        capture_param_indices.push(index);
    }
    Some(FactoryInfo {
        owner_name,
        lambda_nid: lam_nid,
        param_count,
        result_count,
        capture_param_indices,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "region analyzer threads module, config, crypto mask, owner, env, plan, and call log"
)]
pub(crate) fn analyze_region(
    module: &ZirModule,
    cfg: &ClosureDefuncConfig,
    in_crypto: &[bool],
    owner_name: SymId,
    rid: RegionId,
    known: &mut BTreeMap<ValueId, ClosureVal>,
    plan: &mut DefuncPlan,
    calls: &mut DirectCallLog,
) {
    if *in_crypto.get(rid.index()).unwrap_or(&true) {
        return;
    }
    plan.region_preorder.push(rid);
    let Some(reg) = module.regions.get(rid) else {
        return;
    };
    let nodes = reg.nodes.clone();
    for nid in nodes {
        analyze_region_node(
            module, cfg, in_crypto, owner_name, rid, nid, known, plan, calls,
        );
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "node dispatcher threads region analyzer state"
)]
fn analyze_region_node(
    module: &ZirModule,
    cfg: &ClosureDefuncConfig,
    in_crypto: &[bool],
    owner_name: SymId,
    rid: RegionId,
    nid: NodeId,
    known: &mut BTreeMap<ValueId, ClosureVal>,
    plan: &mut DefuncPlan,
    calls: &mut DirectCallLog,
) {
    let Some(node) = module.nodes.get(nid) else {
        return;
    };
    match node.kind {
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => analyze_lambda_node(
            module,
            cfg,
            in_crypto,
            owner_name,
            rid,
            nid,
            body,
            param_count,
            result_count,
            known,
            plan,
            calls,
        ),
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => {
            record_direct_call(module, nid, fid, known, calls);
            record_factory_call(module, nid, fid, known, plan);
        }
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => record_indirect_apply(module, nid, known, plan),
        NodeKind::Gamma { branches } => analyze_gamma_node(
            module, cfg, in_crypto, owner_name, rid, nid, branches, known, plan, calls,
        ),
        NodeKind::Theta { body } => analyze_theta_node(
            module, cfg, in_crypto, owner_name, rid, nid, body, known, plan, calls,
        ),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => analyze_else_node(
            module,
            cfg,
            in_crypto,
            owner_name,
            rid,
            nid,
            body,
            arms,
            default_arm,
            known,
            plan,
            calls,
        ),
        _ => analyze_other_children(
            module, cfg, in_crypto, owner_name, node.kind, known, plan, calls,
        ),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "walks generic child regions with analyzer state"
)]
fn analyze_other_children(
    module: &ZirModule,
    cfg: &ClosureDefuncConfig,
    in_crypto: &[bool],
    owner_name: SymId,
    kind: NodeKind,
    known: &BTreeMap<ValueId, ClosureVal>,
    plan: &mut DefuncPlan,
    calls: &mut DirectCallLog,
) {
    let mut children = Vec::new();
    push_child_regions(module, kind, &mut children);
    for child_rid in children {
        let mut child_known = known.clone();
        analyze_region(
            module,
            cfg,
            in_crypto,
            owner_name,
            child_rid,
            &mut child_known,
            plan,
            calls,
        );
    }
}

fn record_direct_call(
    module: &ZirModule,
    nid: NodeId,
    fid: FuncId,
    known: &BTreeMap<ValueId, ClosureVal>,
    calls: &mut DirectCallLog,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    let arg_closures = inputs.iter().map(|v| known.get(v).cloned()).collect();
    calls.entry(fid).or_default().push((nid, arg_closures));
}

#[expect(
    clippy::too_many_arguments,
    reason = "lambda node analyzer forwards captures into child region and registers closure provenance"
)]
fn analyze_lambda_node(
    module: &ZirModule,
    cfg: &ClosureDefuncConfig,
    in_crypto: &[bool],
    owner_name: SymId,
    rid: RegionId,
    nid: NodeId,
    body: RegionId,
    param_count: u32,
    result_count: u32,
    known: &mut BTreeMap<ValueId, ClosureVal>,
    plan: &mut DefuncPlan,
    calls: &mut DirectCallLog,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    let mut fwd_caps = Vec::new();
    let mut child_known = BTreeMap::new();
    if let Some(body_reg) = module.regions.get(body) {
        for (i, &cap_vid) in inputs.iter().enumerate() {
            if let Some(cval) = known.get(&cap_vid)
                && let Some(&inner_p) = body_reg.params.get(param_count as usize + i)
            {
                let start = push_closure_forward_caps(cval, &mut fwd_caps);
                child_known.insert(inner_p, rebind_forwarded_closure(cval, body, start));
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
                is_theta: false,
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

    if inputs.len() <= cfg.max_captures
        && let Some(&out_vid) = module.node_outputs(nid).and_then(|o| o.first())
    {
        known.insert(
            out_vid,
            ClosureVal::Single(ClosureTarget {
                lambda_nid: nid,
                owner_name,
                param_count,
                result_count,
                captures: inputs.iter().copied().map(CapRef::Local).collect(),
            }),
        );
    }
}

fn record_factory_call(
    module: &ZirModule,
    nid: NodeId,
    fid: FuncId,
    known: &mut BTreeMap<ValueId, ClosureVal>,
    plan: &DefuncPlan,
) {
    let Some(factory) = plan.factories.get(&fid) else {
        return;
    };
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    let Some(&out_vid) = module.node_outputs(nid).and_then(|o| o.first()) else {
        return;
    };
    let mut caps = Vec::with_capacity(factory.capture_param_indices.len());
    for &pidx in &factory.capture_param_indices {
        let Some(&arg_vid) = inputs.get(pidx) else {
            return;
        };
        caps.push(CapRef::Local(arg_vid));
    }
    known.insert(
        out_vid,
        ClosureVal::Single(ClosureTarget {
            lambda_nid: factory.lambda_nid,
            owner_name: factory.owner_name,
            param_count: factory.param_count,
            result_count: factory.result_count,
            captures: caps,
        }),
    );
}

fn record_indirect_apply(
    module: &ZirModule,
    nid: NodeId,
    known: &BTreeMap<ValueId, ClosureVal>,
    plan: &mut DefuncPlan,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    let outputs = module.node_outputs(nid).unwrap_or(&[]);
    let Some(&callee) = inputs.first() else {
        return;
    };
    let arg_count = inputs.len() - 1;
    match known.get(&callee) {
        Some(ClosureVal::Single(target))
            if arg_count == target.param_count as usize
                && outputs.len() == target.result_count as usize =>
        {
            plan.sites.push(DevirtSite {
                apply_nid: nid,
                kind: DevirtKind::Direct {
                    lambda_nid: target.lambda_nid,
                    owner_name: target.owner_name,
                    captures: target.captures.clone(),
                },
            });
        }
        Some(ClosureVal::Switch {
            tag,
            param_count,
            result_count,
            variants,
        }) if arg_count == *param_count as usize && outputs.len() == *result_count as usize => {
            plan.sites.push(DevirtSite {
                apply_nid: nid,
                kind: DevirtKind::Switch {
                    tag: *tag,
                    variants: variants.clone(),
                },
            });
        }
        _ => {}
    }
}
