//! Monomorphic private higher-order helper specialization analysis for
//! [`crate::closure_defunc`].
//!
//! When every direct call to a private helper `h(..., f, ...)` passes the same
//! known `ClosureVal::Single(L)` lambda (with `<= max_captures` scalar captures),
//! we append `L`'s scalar captures as direct parameters of `h`, seed `f` inside
//! `h`'s body (including across `Theta` loops and `Gamma` branches), and let
//! `prune` eliminate both the dead `Function`-typed parameter and the call-site
//! `NodeKind::Lambda` heap allocation.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use zed_ds::Id;
use zed_zir::{ApplyTarget, FuncId, NodeId, NodeKind, ZirModule};

use crate::closure_defunc::ClosureDefuncConfig;
use crate::closure_defunc::analyze::{DirectCallLog, analyze_region};
use crate::closure_defunc::analyze_ctrl::lambda_capture_fact;
use crate::closure_defunc::plan::{
    CapRef, ClosureTarget, ClosureVal, DefuncPlan, HelperCallSite, HelperSpecPlan,
};

/// Discovers monomorphic private higher-order helpers and extends `plan`.
pub(crate) fn specialize_monomorphic_helpers(
    module: &ZirModule,
    cfg: &ClosureDefuncConfig,
    in_crypto: &[bool],
    calls: &DirectCallLog,
    plan: &mut DefuncPlan,
) {
    let protected = collect_protected_helpers(module);
    let crypto_callees = collect_crypto_called_funcs(module, in_crypto);
    let mut existing_sites: BTreeSet<NodeId> = plan.sites.iter().map(|s| s.apply_nid).collect();

    for (&callee_fid, site_list) in calls {
        if site_list.is_empty()
            || protected.contains(&callee_fid)
            || crypto_callees.contains(&callee_fid)
            || plan.factories.contains_key(&callee_fid)
        {
            continue;
        }
        let Some(fdef) = module.funcs.get(callee_fid) else {
            continue;
        };
        if fdef.exported
            || module.entry == Some(callee_fid)
            || is_self_recursive(module, callee_fid)
        {
            continue;
        }
        try_specialize_helper(
            module,
            cfg,
            in_crypto,
            callee_fid,
            fdef.name,
            fdef.body,
            site_list,
            &mut existing_sites,
            plan,
        );
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "helper specialization seeds monomorphic closure params and merges new devirt sites"
)]
fn try_specialize_helper(
    module: &ZirModule,
    cfg: &ClosureDefuncConfig,
    in_crypto: &[bool],
    callee_fid: FuncId,
    owner_name: zed_intern::SymId,
    body_rid: zed_zir::RegionId,
    site_list: &[(NodeId, Vec<Option<ClosureVal>>)],
    existing_sites: &mut BTreeSet<NodeId>,
    plan: &mut DefuncPlan,
) {
    let Some(body_reg) = module.regions.get(body_rid) else {
        return;
    };
    let mut seeded_known: BTreeMap<zed_zir::ValueId, ClosureVal> = BTreeMap::new();
    let mut cap_facts = Vec::new();
    let mut per_site_caps: Vec<Vec<CapRef>> = vec![Vec::new(); site_list.len()];

    for (p_idx, &param_vid) in body_reg.params.iter().enumerate() {
        let Some(first_target) = match_mono_closure_param(site_list, p_idx, cfg.max_captures)
        else {
            continue;
        };
        let base = cap_facts.len();
        for c_idx in 0..first_target.captures.len() {
            cap_facts.push(lambda_capture_fact(module, first_target.lambda_nid, c_idx));
        }
        for (s_idx, (_, args)) in site_list.iter().enumerate() {
            if let Some(Some(ClosureVal::Single(t))) = args.get(p_idx) {
                per_site_caps[s_idx].extend_from_slice(&t.captures);
            }
        }
        let inner_caps = (base..cap_facts.len())
            .map(|idx| CapRef::HelperParam(callee_fid, idx))
            .collect();
        seeded_known.insert(
            param_vid,
            ClosureVal::Single(ClosureTarget {
                lambda_nid: first_target.lambda_nid,
                owner_name: first_target.owner_name,
                param_count: first_target.param_count,
                result_count: first_target.result_count,
                captures: inner_caps,
            }),
        );
    }

    if seeded_known.is_empty() {
        return;
    }
    let cand = HelperCand {
        callee_fid,
        owner_name,
        body_rid,
        cap_facts,
        per_site_caps,
        seeded_known,
    };
    commit_helper_spec(
        module,
        cfg,
        in_crypto,
        site_list,
        cand,
        existing_sites,
        plan,
    );
}

fn match_mono_closure_param(
    site_list: &[(NodeId, Vec<Option<ClosureVal>>)],
    p_idx: usize,
    max_captures: usize,
) -> Option<&ClosureTarget> {
    let first_target = site_list
        .first()
        .and_then(|(_, args)| args.get(p_idx))
        .and_then(|opt| match opt {
            Some(ClosureVal::Single(t)) => Some(t),
            _ => None,
        })?;
    if first_target.captures.len() > max_captures {
        return None;
    }
    let all_match = site_list.iter().all(|(_, args)| {
        matches!(
            args.get(p_idx),
            Some(Some(ClosureVal::Single(t)))
                if t.lambda_nid == first_target.lambda_nid
                    && t.captures.len() == first_target.captures.len()
        )
    });
    all_match.then_some(first_target)
}

struct HelperCand {
    callee_fid: FuncId,
    owner_name: zed_intern::SymId,
    body_rid: zed_zir::RegionId,
    cap_facts: Vec<zed_zir::EdgeFact>,
    per_site_caps: Vec<Vec<CapRef>>,
    seeded_known: BTreeMap<zed_zir::ValueId, ClosureVal>,
}

fn commit_helper_spec(
    module: &ZirModule,
    cfg: &ClosureDefuncConfig,
    in_crypto: &[bool],
    site_list: &[(NodeId, Vec<Option<ClosureVal>>)],
    mut cand: HelperCand,
    existing_sites: &mut BTreeSet<NodeId>,
    plan: &mut DefuncPlan,
) {
    let HelperCand {
        callee_fid,
        owner_name,
        body_rid,
        cap_facts,
        per_site_caps,
        seeded_known: _,
    } = HelperCand {
        callee_fid: cand.callee_fid,
        owner_name: cand.owner_name,
        body_rid: cand.body_rid,
        cap_facts: cand.cap_facts,
        per_site_caps: cand.per_site_caps,
        seeded_known: BTreeMap::new(),
    };
    let seeded_known = &mut cand.seeded_known;
    let mut sub_plan = DefuncPlan {
        factories: plan.factories.clone(),
        ..DefuncPlan::default()
    };
    let mut sub_calls = DirectCallLog::new();
    analyze_region(
        module,
        cfg,
        in_crypto,
        owner_name,
        body_rid,
        seeded_known,
        &mut sub_plan,
        &mut sub_calls,
    );
    let new_sites: Vec<_> = sub_plan
        .sites
        .into_iter()
        .filter(|s| existing_sites.insert(s.apply_nid))
        .collect();
    if new_sites.is_empty() {
        return;
    }
    let call_sites = site_list
        .iter()
        .zip(per_site_caps)
        .map(|(&(apply_nid, _), caps)| HelperCallSite { apply_nid, caps })
        .collect();
    plan.helper_specs.insert(
        callee_fid,
        HelperSpecPlan {
            body_rid,
            cap_facts,
            call_sites,
        },
    );
    for (nid, fwd) in sub_plan.forwards {
        plan.forwards.entry(nid).or_insert(fwd);
    }
    for (nid, gextra) in sub_plan.gamma_extras {
        plan.gamma_extras.entry(nid).or_insert(gextra);
    }
    plan.sites.extend(new_sites);
}

fn collect_protected_helpers(module: &ZirModule) -> BTreeSet<FuncId> {
    let mut out = BTreeSet::new();
    out.extend(module.cryptosafe_funcs.iter().copied());
    out.extend(module.memoized_funcs.iter().copied());
    for t in &module.intrinsics {
        out.insert(t.func);
    }
    for e in &module.c_exports {
        out.insert(e.func);
    }
    for i in &module.foreign_imports {
        out.insert(i.func);
    }
    for t in &module.linalg_tags {
        out.insert(t.func);
    }
    for a in &module.ad_sites {
        out.insert(a.func);
    }
    out
}

fn collect_crypto_called_funcs(module: &ZirModule, in_crypto: &[bool]) -> BTreeSet<FuncId> {
    let mut out = BTreeSet::new();
    for (r_idx, reg) in module.regions.iter_enumerated() {
        if !*in_crypto.get(r_idx.index()).unwrap_or(&false) {
            continue;
        }
        for &nid in &reg.nodes {
            if let Some(NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            }) = module.nodes.get(nid).map(|n| n.kind)
            {
                out.insert(fid);
            }
        }
    }
    out
}

fn is_self_recursive(module: &ZirModule, fid: FuncId) -> bool {
    let Some(fdef) = module.funcs.get(fid) else {
        return true;
    };
    let mut stack = vec![fdef.body];
    let mut children = Vec::new();
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            if matches!(
                node.kind,
                NodeKind::Apply {
                    target: ApplyTarget::Direct(c)
                } if c == fid
            ) {
                return true;
            }
            children.clear();
            crate::closure_defunc::clone::push_child_regions(module, node.kind, &mut children);
            stack.extend_from_slice(&children);
        }
    }
    false
}
