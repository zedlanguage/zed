//! Newtonian semiring cost extraction (`zed_opt::newton_fix`) and
//! `BoundaryRepr` + `DomainSummary`-preserving ZIR splicing for
//! [`super::egraph_pass`] (`R7-02a`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_opt::egraph::zir_bridge::splice_extracted_funcs_into_module;
use zed_opt::egraph::{CostModel, DefaultCostModel, EClassId, EGraph, ENodeId, ExtractedDag};
use zed_opt::newton_fix::{
    NewtonConfig, NewtonError, PolySystem, PolyTerm, PolyVar, TropicalU64, solve_newton,
    solve_selective_superior,
};
use zed_zir::{DomainSummary, EdgeFact, FuncId, ValueRepr, ZirModule, validate_module};

use super::egraph_pass::egraph_err;
use crate::DriverError;

fn egraph_err_val<E: std::fmt::Display>(err: E) -> DriverError {
    egraph_err(&err)
}

/// Builds the exact tropical min-plus [`PolySystem<TropicalU64>`] over `eg`'s
/// live canonical classes and solves optimal tree costs via Tarjan-SCC
/// Newtonian iteration ([`solve_newton`]), falling back to Knuth–Dijkstra
/// ([`solve_selective_superior`]) when an SCC exceeds `newton_cfg.max_scc_dim`.
pub fn solve_egraph_newton_costs(
    eg: &mut EGraph,
    root: EClassId,
    model: &DefaultCostModel,
    newton_cfg: NewtonConfig,
) -> Result<(u64, usize), DriverError> {
    let (sys, root_dense, num_live) = build_egraph_cost_system(eg, root, model)?;
    let (costs, scc_count) = match solve_newton(&sys, newton_cfg) {
        Ok((vals, rep)) if rep.converged => (vals, rep.scc_count),
        Ok(_) | Err(NewtonError::SccDimExceeded { .. }) => {
            let vals = solve_selective_superior(&sys).map_err(egraph_err_val)?;
            (vals, num_live)
        }
        Err(err) => return Err(egraph_err(&err)),
    };
    match costs.get(root_dense).copied() {
        Some(TropicalU64::Finite(c)) => Ok((c, scc_count)),
        _ => Err(egraph_err(
            &"newtonian semiring cost extraction found no finite representative",
        )),
    }
}

fn build_egraph_cost_system(
    eg: &mut EGraph,
    root: EClassId,
    model: &DefaultCostModel,
) -> Result<(PolySystem<TropicalU64>, usize, usize), DriverError> {
    let total = eg.total_classes();
    let mut class_to_dense = vec![u32::MAX; total];
    let mut live_classes = Vec::with_capacity(eg.num_classes());
    for (raw, slot) in class_to_dense.iter_mut().enumerate() {
        let cid = EClassId(u32::try_from(raw).unwrap_or(u32::MAX));
        let leader = eg.find_immutable(cid).map_err(egraph_err_val)?;
        if leader == cid {
            let dense = u32::try_from(live_classes.len()).unwrap_or(u32::MAX);
            *slot = dense;
            live_classes.push(cid);
        }
    }
    let root_leader = eg.find_immutable(root).map_err(egraph_err_val)?;
    let root_dense = class_to_dense[root_leader.0 as usize] as usize;
    let num_live = live_classes.len();

    let mut live_has_wipe = vec![false; num_live];
    for (&cid, wipe_slot) in live_classes.iter().zip(live_has_wipe.iter_mut()) {
        *wipe_slot = eg.class_has_wipe(cid).map_err(egraph_err_val)?;
    }

    let mut sys = PolySystem::with_vars(num_live);
    let mut scratch_nids: Vec<ENodeId> = Vec::new();
    for (dense, &cid) in live_classes.iter().enumerate() {
        let var = PolyVar(u32::try_from(dense).unwrap_or(u32::MAX));
        scratch_nids.clear();
        scratch_nids.extend_from_slice(eg.class_nodes(cid).map_err(egraph_err_val)?);
        for &nid in &scratch_nids {
            let canon = eg.node(nid).map_err(egraph_err_val)?;
            if live_has_wipe[dense] && !canon.is_wipe() {
                let mut child_wipe = false;
                canon.for_each_child(|ch| {
                    let cd = class_to_dense[ch.0 as usize] as usize;
                    if live_has_wipe.get(cd).copied().unwrap_or(false) {
                        child_wipe = true;
                    }
                });
                if !child_wipe {
                    continue;
                }
            }
            let op_cost = model.op_cost(&canon);
            let mut child_vars = Vec::new();
            canon.for_each_child(|ch| child_vars.push(PolyVar(class_to_dense[ch.0 as usize])));
            sys.push_term(var, PolyTerm::new(TropicalU64::Finite(op_cost), child_vars))
                .map_err(egraph_err_val)?;
        }
    }
    Ok((sys, root_dense, num_live))
}

pub(super) struct FuncBoundarySnapshot {
    pub(super) fid: FuncId,
    pub(super) param_reprs: Vec<ValueRepr>,
    pub(super) result_repr: ValueRepr,
    pub(super) result_domain: Option<DomainSummary>,
}

fn snapshot_boundaries(
    module: &ZirModule,
    replacements: &[(FuncId, ExtractedDag)],
) -> Result<Vec<FuncBoundarySnapshot>, DriverError> {
    let mut snapshots = Vec::with_capacity(replacements.len());
    for &(fid, _) in replacements {
        let Some(fdef) = module.funcs.get(fid) else {
            return Err(egraph_err(&"missing replaced function"));
        };
        let Some(reg) = module.regions.get(fdef.body) else {
            return Err(egraph_err(&"missing replaced function body"));
        };
        let param_reprs = reg
            .params
            .iter()
            .map(|&v| {
                module
                    .edge_fact(v)
                    .map_or(ValueRepr::Mixed, EdgeFact::value_repr)
            })
            .collect();
        let Some(&res_vid) = reg.results.first() else {
            return Err(egraph_err(&"missing replaced function result"));
        };
        let result_repr = module
            .edge_fact(res_vid)
            .map_or(ValueRepr::Mixed, EdgeFact::value_repr);
        let result_domain = module.edge_fact(res_vid).and_then(|f| f.domain.clone());
        snapshots.push(FuncBoundarySnapshot {
            fid,
            param_reprs,
            result_repr,
            result_domain,
        });
    }
    Ok(snapshots)
}

/// Splices verified `replacements` back into `module`, restores proven
/// `DomainSummary` bounds on replaced non-parameter root values, enforces strict
/// parameter & result `BoundaryRepr` preservation, and runs `validate_module`.
pub(crate) fn splice_and_verify_boundaries(
    module: &ZirModule,
    replacements: &[(FuncId, ExtractedDag)],
    interner: &Interner,
) -> Result<ZirModule, DriverError> {
    let snapshots = snapshot_boundaries(module, replacements)?;
    let refs: Vec<(FuncId, &ExtractedDag)> =
        replacements.iter().map(|(fid, dag)| (*fid, dag)).collect();
    let mut spliced =
        splice_extracted_funcs_into_module(module, &refs, interner).map_err(egraph_err_val)?;
    verify_spliced_boundaries(&mut spliced, &snapshots)?;
    Ok(spliced)
}

pub(super) fn verify_spliced_boundaries(
    spliced: &mut ZirModule,
    snapshots: &[FuncBoundarySnapshot],
) -> Result<(), DriverError> {
    for snap in snapshots {
        let Some(fdef) = spliced.funcs.get(snap.fid) else {
            return Err(egraph_err(&"spliced function disappeared"));
        };
        let Some(reg) = spliced.regions.get(fdef.body) else {
            return Err(egraph_err(&"spliced function body disappeared"));
        };
        if reg.params.len() != snap.param_reprs.len() || reg.results.len() != 1 {
            return Err(egraph_err(&"spliced function boundary arity mismatch"));
        }
        for (&pv, &expected_repr) in reg.params.iter().zip(snap.param_reprs.iter()) {
            let actual = spliced
                .edge_fact(pv)
                .map_or(ValueRepr::Mixed, EdgeFact::value_repr);
            if actual != expected_repr {
                return Err(egraph_err(&"spliced parameter BoundaryRepr drift"));
            }
        }
        let new_root = reg.results[0];
        if !reg.params.contains(&new_root)
            && let Some(dom) = &snap.result_domain
            && let Some(fact) = spliced.edge_fact_mut(new_root)
            && fact.domain.is_none()
        {
            fact.domain = Some(dom.clone());
        }
        let actual_res = spliced
            .edge_fact(new_root)
            .map_or(ValueRepr::Mixed, EdgeFact::value_repr);
        if actual_res != snap.result_repr {
            return Err(egraph_err(&"spliced result BoundaryRepr drift"));
        }
    }
    validate_module(spliced).map_err(egraph_err_val)?;
    Ok(())
}

#[cfg(test)]
#[path = "egraph_strat_cov_tests.rs"]
mod cov_tests;
