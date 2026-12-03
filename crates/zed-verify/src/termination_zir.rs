//! Independent ZIR-bound verification for [`TerminationCert`]
//! (`design/05-02 §4.1–§4.4`).
//!
//! Anchors every SCC member, parameter arity, intra-SCC call edge, tail-call
//! flag, external callee, indirect call, heap allocation, loop/combinator site,
//! structural subterm edge, and Farkas premise directly against a validated
//! [`ZirModule`].

#[path = "termination_zir_ineq.rs"]
mod ineq;
#[path = "termination_zir_walk.rs"]
mod walk;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_zir::{FuncId, ZirModule, validate_module};

use crate::linear::{FarkasStep, LinearIneq};
use crate::termination::{
    LinearObligationWitness, MeasureCallWitness, NumericEdgeWitness, TermCallEdge, TermEdgeOrigin,
    TermSizeRel, TerminationCert, TerminationProofWitness, TerminationSccCert,
    TerminationVerifyError, VerifiedTerminationReport, verify_termination_cert,
};

use ineq::{ValModel, project_slot_guards, push_measure_arg_ineqs, push_slot_arg_ineqs};
use walk::{ZirCallSite, ZirMemberFacts, extract_member_facts};

/// Independently verifies `cert` AND binds every member, call edge, allocation
/// flag, loop/combinator claim, structural subterm claim, and Farkas premise
/// directly against `module`.
///
/// # Errors
/// Returns [`TerminationVerifyError`] on any invalid certificate obligation or
/// any discrepancy between `cert` and `module`.
pub fn verify_termination_cert_against_zir(
    cert: &TerminationCert,
    module: &ZirModule,
    interner: &Interner,
) -> Result<VerifiedTerminationReport, TerminationVerifyError> {
    let report = verify_termination_cert(cert)?;
    validate_module(module).map_err(|_| TerminationVerifyError::ZirBindingMismatch {
        detail: "ZIR module failed structural validation",
    })?;
    let (member_bodies, func_to_member) = resolve_scc_funcs(&cert.scc, module, interner)?;
    let mut facts = Vec::with_capacity(member_bodies.len());
    for (idx, &body) in member_bodies.iter().enumerate() {
        let arity = cert.scc.members[idx].param_count;
        facts.push(extract_member_facts(module, body, &func_to_member, arity));
    }
    verify_member_facts(&cert.scc, &facts, module, interner)?;
    verify_call_edges_against_zir(&cert.scc, &facts)?;
    Ok(report)
}

fn resolve_scc_funcs(
    scc: &TerminationSccCert,
    module: &ZirModule,
    interner: &Interner,
) -> Result<(Vec<zed_zir::RegionId>, FastHashMap<FuncId, u32>), TerminationVerifyError> {
    let mut by_name: FastHashMap<&str, (FuncId, zed_zir::RegionId)> = FastHashMap::default();
    for (fid, func) in module.funcs.iter_enumerated() {
        if let Some(name) = interner.resolve(func.name) {
            by_name.insert(name, (fid, func.body));
        }
    }
    let mut member_bodies = Vec::with_capacity(scc.members.len());
    let mut func_to_member = FastHashMap::default();
    for (idx, m) in scc.members.iter().enumerate() {
        let Some(&(fid, body)) = by_name.get(m.name.as_str()) else {
            return Err(TerminationVerifyError::ZirBindingMismatch {
                detail: "SCC member function not found in ZIR module",
            });
        };
        let arity = module.regions.get(body).map(|r| r.params.len());
        if arity != Some(m.param_count as usize) {
            return Err(TerminationVerifyError::ZirBindingMismatch {
                detail: "SCC member param_count disagrees with ZIR region arity",
            });
        }
        member_bodies.push(body);
        func_to_member.insert(fid, idx as u32);
    }
    Ok((member_bodies, func_to_member))
}

fn verify_member_facts(
    scc: &TerminationSccCert,
    facts: &[ZirMemberFacts],
    module: &ZirModule,
    interner: &Interner,
) -> Result<(), TerminationVerifyError> {
    let mut total_thetas = 0usize;
    let mut total_combinators = 0usize;
    for (m, f) in scc.members.iter().zip(facts.iter()) {
        if f.has_indirect_call && !m.has_indirect_call {
            return Err(TerminationVerifyError::ZirBindingMismatch {
                detail: "ZIR contains indirect call omitted by certificate",
            });
        }
        if f.has_heap_alloc && !m.has_heap_alloc {
            return Err(TerminationVerifyError::ZirBindingMismatch {
                detail: "ZIR performs heap allocation omitted by certificate",
            });
        }
        let declared_exts: FastHashSet<&str> =
            m.external_callees.iter().map(|e| e.name.as_str()).collect();
        for &ext_fid in &f.ext_callees {
            let ext_name = module
                .funcs
                .get(ext_fid)
                .and_then(|fn_def| interner.resolve(fn_def.name))
                .unwrap_or("");
            if !declared_exts.contains(ext_name) {
                return Err(TerminationVerifyError::ZirBindingMismatch {
                    detail: "ZIR invokes external callee omitted by certificate",
                });
            }
        }
        total_thetas += f.theta_count;
        total_combinators += usize::from(f.has_combinator_op);
    }
    match &scc.proof {
        TerminationProofWitness::Acyclic if total_thetas > 0 => {
            return Err(TerminationVerifyError::ZirBindingMismatch {
                detail: "Acyclic certificate disagrees with ZIR Theta loop",
            });
        }
        TerminationProofWitness::BoundedLoop { loops } if loops.len() != total_thetas => {
            return Err(TerminationVerifyError::ZirBindingMismatch {
                detail: "BoundedLoop witness count disagrees with ZIR Theta loop count",
            });
        }
        TerminationProofWitness::FiniteCombinator { .. }
            if facts.iter().any(|f| f.has_open_range)
                || (total_combinators == 0 && total_thetas == 0) =>
        {
            return Err(TerminationVerifyError::ZirBindingMismatch {
                detail: "FiniteCombinator disagrees with ZIR ops or open range",
            });
        }
        _ => {}
    }
    Ok(())
}

fn verify_call_edges_against_zir(
    scc: &TerminationSccCert,
    facts: &[ZirMemberFacts],
) -> Result<(), TerminationVerifyError> {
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
    if let TerminationProofWitness::ExplicitMeasure { call_witnesses, .. } = &scc.proof {
        measure_by_edge.resize(scc.call_edges.len(), None);
        for cw in call_witnesses {
            measure_by_edge[cw.call_edge_idx as usize] = Some(cw);
        }
    }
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
        let idx = find_matching_site(edge, sites, cw, caller_params)?;
        sites.swap_remove(idx);
    }
    Ok(())
}

fn find_matching_site(
    edge: &TermCallEdge,
    sites: &[&ZirCallSite],
    cw: Option<&MeasureCallWitness>,
    caller_params: u32,
) -> Result<usize, TerminationVerifyError> {
    let mut last_err = TerminationVerifyError::ZirBindingMismatch {
        detail: "certificate call edge has no matching ZIR Apply site",
    };
    for (idx, site) in sites.iter().enumerate() {
        match verify_single_edge_against_site(edge, site).and_then(|()| match cw {
            Some(w) => verify_measure_call_against_site(w, caller_params, site),
            None => Ok(()),
        }) {
            Ok(()) => return Ok(idx),
            Err(err) => last_err = err,
        }
    }
    Err(last_err)
}

fn verify_single_edge_against_site(
    edge: &TermCallEdge,
    site: &ZirCallSite,
) -> Result<(), TerminationVerifyError> {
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
                    Some(Some(ValModel::SubtermOf(src))) if *src == se.src_param
                ),
                TermSizeRel::Weak => matches!(
                    site.args.get(se.dst_param as usize),
                    Some(Some(ValModel::Param(src) | ValModel::SubtermOf(src))) if *src == se.src_param
                ),
            };
            if !ok {
                return Err(TerminationVerifyError::ZirBindingMismatch {
                    detail: "StructuralSubterm edge not backed by ZIR subterm or passthrough",
                });
            }
        }
    }
    for sw in &edge.numeric_witnesses {
        let mut allowed = project_slot_guards(&site.guards, sw.src_param);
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
        check_cited_premises_grounded(floor_w, &allowed, &[])?;
        if let Some(Some(arg_m)) = site.args.get(sw.dst_param as usize) {
            push_slot_arg_ineqs(sw.src_param, arg_m, &mut allowed);
        }
        check_cited_premises_grounded(step_w, &allowed, &[])?;
    }
    Ok(())
}

fn verify_measure_call_against_site(
    cw: &MeasureCallWitness,
    caller_params: u32,
    site: &ZirCallSite,
) -> Result<(), TerminationVerifyError> {
    check_cited_premises_grounded(&cw.floor, &site.guards, &[])?;
    let mut arg_ineqs = Vec::new();
    for (j, opt_arg) in site.args.iter().enumerate() {
        if let Some(arg_m) = opt_arg
            && let Some(y_var) = caller_params.checked_add(j as u32)
        {
            push_measure_arg_ineqs(y_var, arg_m, &mut arg_ineqs);
        }
    }
    check_cited_premises_grounded(&cw.decrease, &site.guards, &arg_ineqs)
}

fn check_cited_premises_grounded(
    witness: &LinearObligationWitness,
    guards: &[LinearIneq],
    extra: &[LinearIneq],
) -> Result<(), TerminationVerifyError> {
    for step in &witness.cert.steps {
        if let FarkasStep::Premise(id) = step
            && !witness
                .problem
                .premises
                .get(*id as usize)
                .is_some_and(|p| guards.contains(p) || extra.contains(p))
        {
            return Err(TerminationVerifyError::ZirBindingMismatch {
                detail: "Farkas premise is not backed by ZIR guards or call arguments",
            });
        }
    }
    Ok(())
}
