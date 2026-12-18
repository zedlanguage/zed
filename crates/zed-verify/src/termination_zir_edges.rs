//! Intra-SCC call edge and Farkas premise grounding against ZIR call sites.

use std::collections::BTreeMap;

use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;

use crate::linear::{FarkasStep, LinearIneq, LinearTerm};
use crate::termination::zir::GuardTimeline;
use crate::termination::{
    LinearObligationWitness, MeasureCallWitness, NumericEdgeWitness, TermCallEdge, TermEdgeOrigin,
    TermSizeRel, TerminationProofWitness, TerminationSccCert, TerminationVerifyError,
};
use crate::termination_zir_ineq::{FlatArg, push_measure_arg_ineqs, push_slot_arg_ineqs};
use crate::termination_zir_walk::{ZirCallSite, ZirMemberFacts};

pub(crate) fn verify_call_edges_against_zir(
    scc: &TerminationSccCert,
    facts: &[ZirMemberFacts],
) -> Result<bool, TerminationVerifyError> {
    let mut raw_buckets: FastHashMap<(u32, u32), Vec<&ZirCallSite>> = FastHashMap::default();
    let mut total_sites = 0usize;
    for (u, f) in facts.iter().enumerate() {
        for site in &f.intra_calls {
            raw_buckets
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
    let mut buckets: FastHashMap<(u32, u32), SiteBucket<'_>> =
        FastHashMap::with_capacity_and_hasher(raw_buckets.len(), Default::default());
    for (pair, sites) in raw_buckets {
        buckets.insert(pair, SiteBucket::new(sites));
    }
    let guard_timelines: Vec<GuardTimeline> = facts
        .iter()
        .map(|f| GuardTimeline::build(&f.guard_tree))
        .collect();

    let mut measure_by_edge: Vec<Option<&MeasureCallWitness>> = Vec::new();
    let effective_proof = match &scc.proof {
        TerminationProofWitness::RecursiveWithLoops { recursion, .. } => recursion.as_ref(),
        other => other,
    };
    if let TerminationProofWitness::ExplicitMeasure { call_witnesses, .. } = effective_proof {
        measure_by_edge.resize(scc.call_edges.len(), None);
        for cw in call_witnesses {
            let Some(slot) = measure_by_edge.get_mut(cw.call_edge_idx as usize) else {
                return Err(TerminationVerifyError::ZirBindingMismatch {
                    detail: "MeasureCallWitness call_edge_idx out of range",
                });
            };
            *slot = Some(cw);
        }
    }
    let mut used_param_bounds = false;
    for (eidx, edge) in scc.call_edges.iter().enumerate() {
        let caller_idx = edge.caller as usize;
        let (Some(caller_facts), Some(gtl), Some(caller_member)) = (
            facts.get(caller_idx),
            guard_timelines.get(caller_idx),
            scc.members.get(caller_idx),
        ) else {
            return Err(TerminationVerifyError::ZirBindingMismatch {
                detail: "certificate call edge caller index out of range",
            });
        };
        let Some(bucket) = buckets.get_mut(&(edge.caller, edge.callee)) else {
            return Err(TerminationVerifyError::ZirBindingMismatch {
                detail: "certificate call edge has no matching ZIR Apply site",
            });
        };
        let cw = measure_by_edge.get(eidx).copied().flatten();
        let ctx = CallerGuardCtx {
            gtl,
            lo: &caller_facts.surviving_lo,
            hi: &caller_facts.surviving_hi,
            caller_params: caller_member.param_count,
        };
        used_param_bounds |= bucket.claim_matching_site(edge, cw, &ctx)?;
    }
    Ok(used_param_bounds)
}

struct CallerGuardCtx<'a> {
    gtl: &'a GuardTimeline,
    lo: &'a BTreeMap<u32, Int>,
    hi: &'a BTreeMap<u32, Int>,
    caller_params: u32,
}

enum SiteHint {
    Subterm(u32, u32),
    Div(u32, u32, i64),
    Delta(u32, u32, Int),
}

struct SiteBucket<'a> {
    sites: Vec<&'a ZirCallSite>,
    used: Vec<bool>,
    head: usize,
    tail: usize,
    by_subterm: FastHashMap<(u32, u32), Vec<usize>>,
    by_div: FastHashMap<(u32, u32, i64), Vec<usize>>,
    by_delta: FastHashMap<(u32, u32, Int), Vec<usize>>,
}

impl<'a> SiteBucket<'a> {
    fn new(sites: Vec<&'a ZirCallSite>) -> Self {
        let len = sites.len();
        let mut by_subterm: FastHashMap<(u32, u32), Vec<usize>> = FastHashMap::default();
        let mut by_div: FastHashMap<(u32, u32, i64), Vec<usize>> = FastHashMap::default();
        let mut by_delta: FastHashMap<(u32, u32, Int), Vec<usize>> = FastHashMap::default();
        for (idx, site) in sites.iter().enumerate() {
            for (dst_idx, opt_arg) in site.args.iter().enumerate() {
                let dst = dst_idx as u32;
                match opt_arg {
                    Some(FlatArg::SubtermOf(src)) => {
                        by_subterm.entry((*src, dst)).or_default().push(idx);
                    }
                    Some(FlatArg::DivParam { param, divisor }) => {
                        by_div.entry((*param, dst, *divisor)).or_default().push(idx);
                    }
                    Some(FlatArg::Param(src)) => {
                        by_delta
                            .entry((*src, dst, Int::zero()))
                            .or_default()
                            .push(idx);
                    }
                    Some(FlatArg::Affine(map, c)) if map.len() == 1 => {
                        if let Some((&src, coeff)) = map.iter().next()
                            && *coeff == Int::one()
                        {
                            by_delta.entry((src, dst, c.clone())).or_default().push(idx);
                        }
                    }
                    _ => {}
                }
            }
        }
        Self {
            sites,
            used: vec![false; len],
            head: 0,
            tail: len,
            by_subterm,
            by_div,
            by_delta,
        }
    }

    fn claim_matching_site(
        &mut self,
        edge: &TermCallEdge,
        cw: Option<&MeasureCallWitness>,
        ctx: &CallerGuardCtx<'_>,
    ) -> Result<bool, TerminationVerifyError> {
        while self.head < self.tail && self.used[self.head] {
            self.head += 1;
        }
        while self.tail > self.head && self.used[self.tail - 1] {
            self.tail -= 1;
        }
        let mut last_err = TerminationVerifyError::ZirBindingMismatch {
            detail: "certificate call edge has no matching ZIR Apply site",
        };
        if self.head >= self.tail {
            return Err(last_err);
        }
        let mut tried: FastHashSet<usize> = FastHashSet::default();
        let hinted = extract_edge_hint(edge, cw, ctx.caller_params).and_then(|h| match h {
            SiteHint::Subterm(s, d) => self.by_subterm.get_mut(&(s, d)),
            SiteHint::Div(s, d, div) => self.by_div.get_mut(&(s, d, div)),
            SiteHint::Delta(s, d, c) => self.by_delta.get_mut(&(s, d, c)),
        });
        if let Some(list) = hinted {
            list.retain(|&idx| !self.used[idx]);
            for &idx in list.iter() {
                tried.insert(idx);
                match check_site(edge, self.sites[idx], cw, ctx) {
                    Ok(u) => {
                        self.used[idx] = true;
                        return Ok(u);
                    }
                    Err(e) => last_err = e,
                }
            }
        }
        for idx in self.head..self.tail {
            if !self.used[idx] && tried.insert(idx) {
                match check_site(edge, self.sites[idx], cw, ctx) {
                    Ok(u) => {
                        self.used[idx] = true;
                        return Ok(u);
                    }
                    Err(e) => last_err = e,
                }
            }
        }
        Err(last_err)
    }
}

fn extract_edge_hint(
    edge: &TermCallEdge,
    cw: Option<&MeasureCallWitness>,
    caller_params: u32,
) -> Option<SiteHint> {
    for se in &edge.edges {
        if se.origin == TermEdgeOrigin::StructuralSubterm && se.rel == TermSizeRel::Strict {
            return Some(SiteHint::Subterm(se.src_param, se.dst_param));
        }
    }
    if let Some(sw) = edge.numeric_witnesses.first() {
        match &sw.witness {
            NumericEdgeWitness::ConstantHalving { divisor, .. } => {
                return Some(SiteHint::Div(sw.src_param, sw.dst_param, *divisor));
            }
            NumericEdgeWitness::LinearDecrease { decrease: w, .. }
            | NumericEdgeWitness::WeakNonIncrease {
                non_increase: w, ..
            } => {
                if let Some(c) = first_two_var_delta(w, 0, 1) {
                    return Some(SiteHint::Delta(sw.src_param, sw.dst_param, c));
                }
            }
        }
    }
    let mw = cw?;
    for step in &mw.decrease.cert.steps {
        if let FarkasStep::Premise(id) = step
            && let Some(p) = mw.decrease.problem.premises.get(*id as usize)
            && let [a, b] = p.terms.as_slice()
            && a.var < caller_params
            && b.var >= caller_params
            && a.coeff == Int::from(-1)
            && b.coeff == Int::one()
        {
            return Some(SiteHint::Delta(
                a.var,
                b.var - caller_params,
                p.bound.clone(),
            ));
        }
    }
    None
}

fn first_two_var_delta(w: &LinearObligationWitness, v0: u32, v1: u32) -> Option<Int> {
    for step in &w.cert.steps {
        if let FarkasStep::Premise(id) = step
            && let Some(p) = w.problem.premises.get(*id as usize)
            && let [a, b] = p.terms.as_slice()
            && a.var == v0
            && b.var == v1
            && a.coeff == Int::from(-1)
            && b.coeff == Int::one()
        {
            return Some(p.bound.clone());
        }
    }
    None
}

fn check_site(
    edge: &TermCallEdge,
    site: &ZirCallSite,
    cw: Option<&MeasureCallWitness>,
    ctx: &CallerGuardCtx<'_>,
) -> Result<bool, TerminationVerifyError> {
    let u1 = verify_single_edge_against_site(edge, site, ctx)?;
    match cw {
        Some(w) => verify_measure_call_against_site(w, site, ctx).map(|u2| u1 || u2),
        None => Ok(u1),
    }
}

fn verify_single_edge_against_site(
    edge: &TermCallEdge,
    site: &ZirCallSite,
    ctx: &CallerGuardCtx<'_>,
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
        used_param_bounds |= check_slot_premises(floor_w, site.guard_ctx, sw.src_param, &[], ctx)?;
        let mut extra = Vec::new();
        if let Some(Some(arg_m)) = site.args.get(sw.dst_param as usize) {
            push_slot_arg_ineqs(sw.src_param, arg_m, &mut extra);
        }
        used_param_bounds |=
            check_slot_premises(step_w, site.guard_ctx, sw.src_param, &extra, ctx)?;
    }
    Ok(used_param_bounds)
}

fn verify_measure_call_against_site(
    cw: &MeasureCallWitness,
    site: &ZirCallSite,
    ctx: &CallerGuardCtx<'_>,
) -> Result<bool, TerminationVerifyError> {
    let u1 = check_measure_premises(&cw.floor, site.guard_ctx, &[], ctx)?;
    let mut arg_ineqs = Vec::new();
    for (j, opt_arg) in site.args.iter().enumerate() {
        if let Some(arg_m) = opt_arg
            && let Some(y_var) = ctx.caller_params.checked_add(j as u32)
        {
            push_measure_arg_ineqs(y_var, arg_m, &mut arg_ineqs);
        }
    }
    let u2 = check_measure_premises(&cw.decrease, site.guard_ctx, &arg_ineqs, ctx)?;
    Ok(u1 || u2)
}

fn pool_entails(pool: &[LinearIneq], p: &LinearIneq) -> bool {
    pool.iter()
        .any(|g| g.terms == p.terms && g.bound <= p.bound)
}

fn check_slot_premises(
    witness: &LinearObligationWitness,
    guard_ctx: u32,
    src_param: u32,
    extra: &[LinearIneq],
    ctx: &CallerGuardCtx<'_>,
) -> Result<bool, TerminationVerifyError> {
    let mut used_non_explicit = false;
    for step in &witness.cert.steps {
        if let FarkasStep::Premise(id) = step {
            let Some(p) = witness.problem.premises.get(*id as usize) else {
                return Err(TerminationVerifyError::ZirBindingMismatch {
                    detail: "Farkas premise is not backed by ZIR guards or call arguments",
                });
            };
            if pool_entails(extra, p) {
                continue;
            }
            let lifted = match p.terms.as_slice() {
                [t] if t.var == 0 => Some([LinearTerm {
                    var: src_param,
                    coeff: t.coeff.clone(),
                }]),
                _ => None,
            };
            let Some(lifted_terms) = lifted else {
                return Err(TerminationVerifyError::ZirBindingMismatch {
                    detail: "Farkas premise is not backed by ZIR guards or call arguments",
                });
            };
            if !ctx
                .gtl
                .full_entails(guard_ctx, &lifted_terms, &p.bound, ctx.lo, ctx.hi)
            {
                return Err(TerminationVerifyError::ZirBindingMismatch {
                    detail: "Farkas premise is not backed by ZIR guards or call arguments",
                });
            }
            if !ctx.gtl.explicit_entails(guard_ctx, &lifted_terms, &p.bound) {
                used_non_explicit = true;
            }
        }
    }
    Ok(used_non_explicit)
}

fn check_measure_premises(
    witness: &LinearObligationWitness,
    guard_ctx: u32,
    extra: &[LinearIneq],
    ctx: &CallerGuardCtx<'_>,
) -> Result<bool, TerminationVerifyError> {
    let mut extra_best: FastHashMap<&[LinearTerm], &Int> =
        FastHashMap::with_capacity_and_hasher(extra.len(), Default::default());
    for g in extra {
        match extra_best.get_mut(g.terms.as_slice()) {
            Some(cur) if g.bound < **cur => *cur = &g.bound,
            Some(_) => {}
            None => {
                extra_best.insert(g.terms.as_slice(), &g.bound);
            }
        }
    }
    let mut used_non_explicit = false;
    for step in &witness.cert.steps {
        if let FarkasStep::Premise(id) = step {
            let Some(p) = witness.problem.premises.get(*id as usize) else {
                return Err(TerminationVerifyError::ZirBindingMismatch {
                    detail: "Farkas premise is not backed by ZIR guards or call arguments",
                });
            };
            if extra_best
                .get(p.terms.as_slice())
                .is_some_and(|b| **b <= p.bound)
            {
                continue;
            }
            if !ctx
                .gtl
                .full_entails(guard_ctx, &p.terms, &p.bound, ctx.lo, ctx.hi)
            {
                return Err(TerminationVerifyError::ZirBindingMismatch {
                    detail: "Farkas premise is not backed by ZIR guards or call arguments",
                });
            }
            if !ctx.gtl.explicit_entails(guard_ctx, &p.terms, &p.bound) {
                used_non_explicit = true;
            }
        }
    }
    Ok(used_non_explicit)
}
