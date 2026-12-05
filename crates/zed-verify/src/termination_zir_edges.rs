//! Intra-SCC call edge and Farkas premise grounding against ZIR call sites.

use zed_hash::FastHashMap;

use crate::linear::{FarkasStep, LinearIneq};
use crate::termination::{
    LinearObligationWitness, MeasureCallWitness, NumericEdgeWitness, TermCallEdge, TermEdgeOrigin,
    TermSizeRel, TerminationProofWitness, TerminationSccCert, TerminationVerifyError,
};
use crate::termination_zir_ineq::{
    FlatArg, project_slot_guards, push_measure_arg_ineqs, push_slot_arg_ineqs,
};
use crate::termination_zir_walk::{ZirCallSite, ZirMemberFacts};

pub(crate) fn verify_call_edges_against_zir(
    scc: &TerminationSccCert,
    facts: &[ZirMemberFacts],
) -> Result<bool, TerminationVerifyError> {
    let mut buckets: FastHashMap<(u32, u32), Vec<&ZirCallSite>> = FastHashMap::default();
    let mut total_sites = 0usize;
    for (u, f) in facts.iter().enumerate() {
        for site in &f.intra_calls {
            buckets
                .entry((u as u32, site.callee))
                .or_default()
                .push(site);
            total_sites += 1;
        }
    }
    if total_sites != scc.call_edges.len() {
        return Err(TerminationVerifyError::ZirBindingMismatch {
            detail: "certificate intra-SCC call edge count disagrees with ZIR",
        });
    }
    let mut measure_by_edge: Vec<Option<&MeasureCallWitness>> = Vec::new();
    let effective_proof = match &scc.proof {
        TerminationProofWitness::RecursiveWithLoops { recursion, .. } => recursion.as_ref(),
        other => other,
    };
    if let TerminationProofWitness::ExplicitMeasure { call_witnesses, .. } = effective_proof {
        measure_by_edge.resize(scc.call_edges.len(), None);
        for cw in call_witnesses {
            measure_by_edge[cw.call_edge_idx as usize] = Some(cw);
        }
    }
    let mut used_param_bounds = false;
    for (eidx, edge) in scc.call_edges.iter().enumerate() {
        let Some(sites) = buckets
            .get_mut(&(edge.caller, edge.callee))
            .filter(|s| !s.is_empty())
        else {
            return Err(TerminationVerifyError::ZirBindingMismatch {
                detail: "certificate call edge has no matching ZIR Apply site",
            });
        };
        let cw = measure_by_edge.get(eidx).copied().flatten();
        let caller_params = scc.members[edge.caller as usize].param_count;
        let (idx, used) = find_matching_site(edge, sites, cw, caller_params)?;
        used_param_bounds |= used;
        sites.swap_remove(idx);
    }
    Ok(used_param_bounds)
}

fn find_matching_site(
    edge: &TermCallEdge,
    sites: &[&ZirCallSite],
    cw: Option<&MeasureCallWitness>,
    caller_params: u32,
) -> Result<(usize, bool), TerminationVerifyError> {
    let mut last_err = TerminationVerifyError::ZirBindingMismatch {
        detail: "certificate call edge has no matching ZIR Apply site",
    };
    for (idx, site) in sites.iter().enumerate() {
        match verify_single_edge_against_site(edge, site).and_then(|u1| match cw {
            Some(w) => verify_measure_call_against_site(w, caller_params, site).map(|u2| u1 || u2),
            None => Ok(u1),
        }) {
            Ok(used) => return Ok((idx, used)),
            Err(err) => last_err = err,
        }
    }
    Err(last_err)
}

fn verify_single_edge_against_site(
    edge: &TermCallEdge,
    site: &ZirCallSite,
) -> Result<bool, TerminationVerifyError> {
    if edge.is_tail_call && !site.is_tail_call {
        return Err(TerminationVerifyError::ZirBindingMismatch {
            detail: "certificate claims tail call on non-tail ZIR Apply",
        });
    }
    for se in &edge.edges {
        if se.origin == TermEdgeOrigin::StructuralSubterm {
            let ok = match se.rel {
                TermSizeRel::Strict => matches!(
                    site.args.get(se.dst_param as usize),
                    Some(Some(FlatArg::SubtermOf(src))) if *src == se.src_param
                ),
                TermSizeRel::Weak => matches!(
                    site.args.get(se.dst_param as usize),
                    Some(Some(FlatArg::Param(src) | FlatArg::SubtermOf(src))) if *src == se.src_param
                ),
            };
            if !ok {
                return Err(TerminationVerifyError::ZirBindingMismatch {
                    detail: "StructuralSubterm edge not backed by ZIR subterm or passthrough",
                });
            }
        }
    }
    let mut used_param_bounds = false;
    for sw in &edge.numeric_witnesses {
        let mut allowed = project_slot_guards(&site.guards, sw.src_param);
        let mut explicit = project_slot_guards(&site.explicit_guards, sw.src_param);
        let (floor_w, step_w) = match &sw.witness {
            NumericEdgeWitness::LinearDecrease {
                floor, decrease, ..
            }
            | NumericEdgeWitness::ConstantHalving {
                floor, decrease, ..
            } => (floor, decrease),
            NumericEdgeWitness::WeakNonIncrease {
                floor,
                non_increase,
                ..
            } => (floor, non_increase),
        };
        used_param_bounds |= check_cited_premises_grounded(floor_w, &allowed, &explicit, &[])?;
        if let Some(Some(arg_m)) = site.args.get(sw.dst_param as usize) {
            push_slot_arg_ineqs(sw.src_param, arg_m, &mut allowed);
            push_slot_arg_ineqs(sw.src_param, arg_m, &mut explicit);
        }
        used_param_bounds |= check_cited_premises_grounded(step_w, &allowed, &explicit, &[])?;
    }
    Ok(used_param_bounds)
}

fn verify_measure_call_against_site(
    cw: &MeasureCallWitness,
    caller_params: u32,
    site: &ZirCallSite,
) -> Result<bool, TerminationVerifyError> {
    let u1 = check_cited_premises_grounded(&cw.floor, &site.guards, &site.explicit_guards, &[])?;
    let mut arg_ineqs = Vec::new();
    for (j, opt_arg) in site.args.iter().enumerate() {
        if let Some(arg_m) = opt_arg
            && let Some(y_var) = caller_params.checked_add(j as u32)
        {
            push_measure_arg_ineqs(y_var, arg_m, &mut arg_ineqs);
        }
    }
    let u2 = check_cited_premises_grounded(
        &cw.decrease,
        &site.guards,
        &site.explicit_guards,
        &arg_ineqs,
    )?;
    Ok(u1 || u2)
}

fn check_cited_premises_grounded(
    witness: &LinearObligationWitness,
    guards: &[LinearIneq],
    explicit_guards: &[LinearIneq],
    extra: &[LinearIneq],
) -> Result<bool, TerminationVerifyError> {
    let entails = |pool: &[LinearIneq], p: &LinearIneq| {
        pool.iter()
            .any(|g| g.terms == p.terms && g.bound <= p.bound)
    };
    let mut used_non_explicit = false;
    for step in &witness.cert.steps {
        if let FarkasStep::Premise(id) = step {
            let Some(p) = witness.problem.premises.get(*id as usize) else {
                return Err(TerminationVerifyError::ZirBindingMismatch {
                    detail: "Farkas premise is not backed by ZIR guards or call arguments",
                });
            };
            if !(entails(guards, p) || entails(extra, p)) {
                return Err(TerminationVerifyError::ZirBindingMismatch {
                    detail: "Farkas premise is not backed by ZIR guards or call arguments",
                });
            }
            if !(entails(explicit_guards, p) || entails(extra, p)) {
                used_non_explicit = true;
            }
        }
    }
    Ok(used_non_explicit)
}
