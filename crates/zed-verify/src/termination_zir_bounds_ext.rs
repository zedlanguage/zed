//! External call-site parameter bound checking and proof-used bound collection
//! backing `R4-R3-U2b` cross-SCC termination soundness.

use std::collections::BTreeMap;

use zed_ds::{DiGraphBuilder, NodeId as DsNodeId, tarjan_scc};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_zir::{FuncId, ZirModule};

use crate::termination::{ExternalCalleeObligation, TerminationMemberSpec, TerminationVerifyError};
use crate::termination_zir_bounds::{ResolvedSccBounds, caller_param_bounds};
use crate::termination_zir_ctx::{NameSlot, VerifiedCalleeContext};
use crate::termination_zir_euler::is_verified_euler_driver;
use crate::termination_zir_ineq::FlatArg;
use crate::termination_zir_walk::{ZirExtCallSite, ZirMemberFacts};

fn eval_arg_bound(
    arg: &FlatArg,
    primary: &FastHashMap<u32, Int>,
    secondary: &FastHashMap<u32, Int>,
    cand_ret_lo: Option<&FastHashMap<u32, Int>>,
) -> Option<Int> {
    match arg {
        FlatArg::Param(p) => primary.get(p).cloned(),
        FlatArg::CallResult(callee) => cand_ret_lo.and_then(|m| m.get(callee).cloned()),
        FlatArg::DivParam { param, divisor } if *divisor >= 2 => {
            let b = primary.get(param)?;
            (*b >= Int::zero())
                .then(|| b.div_euclid(&Int::from(*divisor)).ok())
                .flatten()
        }
        FlatArg::Affine(map, c) => {
            let mut sum = c.clone();
            for (var, coeff) in map {
                let bound = if *coeff > Int::zero() {
                    primary.get(var)?
                } else {
                    secondary.get(var)?
                };
                sum = sum.add(&coeff.mul(bound));
            }
            Some(sum)
        }
        _ => None,
    }
}

pub(super) fn eval_arg_lb(
    arg: &FlatArg,
    lbs: &FastHashMap<u32, Int>,
    ubs: &FastHashMap<u32, Int>,
    cand_ret_lo: &FastHashMap<u32, Int>,
) -> Option<Int> {
    eval_arg_bound(arg, lbs, ubs, Some(cand_ret_lo))
}

pub(super) fn eval_arg_ub(
    arg: &FlatArg,
    lbs: &FastHashMap<u32, Int>,
    ubs: &FastHashMap<u32, Int>,
) -> Option<Int> {
    eval_arg_bound(arg, ubs, lbs, None)
}

/// Proved parameter lower/upper bound required at every external call site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ParamBoundReq {
    pub(crate) param: u32,
    pub(crate) lo: Option<Int>,
    pub(crate) hi: Option<Int>,
}

/// Checks external callees, verified callee facts, and external call-site
/// parameter bounds for one SCC member.
#[expect(
    clippy::too_many_arguments,
    reason = "external callee checking threads module, interner, member facts, bounds, and callee context"
)]
pub(crate) fn verify_member_ext_callees(
    module: &ZirModule,
    interner: &Interner,
    by_name: &FastHashMap<&str, NameSlot>,
    u: u32,
    claim_preallocated: bool,
    allows_euler: bool,
    m: &TerminationMemberSpec,
    f: &ZirMemberFacts,
    bounds: &ResolvedSccBounds,
    reject_ambiguous_ext_names: bool,
    callees: Option<&VerifiedCalleeContext>,
    known_user_funcs: Option<&FastHashSet<FuncId>>,
) -> Result<(usize, bool), TerminationVerifyError> {
    let mut euler_calls = 0usize;
    let mut declared_exts: FastHashMap<&str, Vec<&ExternalCalleeObligation>> =
        FastHashMap::default();
    for ext in &m.external_callees {
        declared_exts
            .entry(ext.name.as_str())
            .or_default()
            .push(ext);
    }
    let mut ext_names: FastHashMap<FuncId, &str> = FastHashMap::default();
    for &ext_fid in &f.ext_callees {
        if !claim_preallocated
            && allows_euler
            && let Some(user_fids) = known_user_funcs
            && is_verified_euler_driver(module, ext_fid, interner, user_fids)
        {
            euler_calls += 1;
            continue;
        }
        let Some(ext_name) = module
            .funcs
            .get(ext_fid)
            .and_then(|fn_def| interner.resolve(fn_def.name))
        else {
            return Err(zir_err("ZIR external callee has unresolved symbol name"));
        };
        if reject_ambiguous_ext_names && matches!(by_name.get(ext_name), Some(NameSlot::Duplicate))
        {
            return Err(zir_err("ZIR external callee name is duplicated in module"));
        }
        let Some(ext_obs) = declared_exts.get(ext_name) else {
            return Err(zir_err(
                "ZIR invokes external callee omitted by certificate",
            ));
        };
        ext_names.insert(ext_fid, ext_name);
        let uniq = matches!(by_name.get(ext_name), Some(NameSlot::Unique(..)));
        if let Some(ctx) = callees {
            for ext_ob in ext_obs {
                verify_external_callee_against_context(ext_fid, ext_name, uniq, ext_ob, ctx)?;
            }
        }
    }
    let used_b = match callees {
        Some(ctx) => check_member_ext_call_bounds(u, f, &ext_names, by_name, bounds, ctx)?,
        None => false,
    };
    Ok((euler_calls, used_b))
}

fn check_member_ext_call_bounds(
    u: u32,
    f: &ZirMemberFacts,
    ext_names: &FastHashMap<FuncId, &str>,
    by_name: &FastHashMap<&str, NameSlot>,
    bounds: &ResolvedSccBounds,
    ctx: &VerifiedCalleeContext,
) -> Result<bool, TerminationVerifyError> {
    let mut used_b = false;
    for site in &f.ext_calls {
        let Some(&name) = ext_names.get(&site.callee) else {
            continue;
        };
        let uniq = matches!(by_name.get(name), Some(NameSlot::Unique(..)));
        let cb = ctx.lookup_bounds(site.callee, name, uniq);
        if !check_ext_call_bounds(u, site, cb, bounds, &mut used_b) {
            return Err(zir_err(
                "external call argument does not satisfy callee's proved parameter bounds",
            ));
        }
    }
    Ok(used_b)
}

fn verify_external_callee_against_context(
    ext_fid: FuncId,
    ext_name: &str,
    allow_name_fallback: bool,
    ext_ob: &ExternalCalleeObligation,
    ctx: &VerifiedCalleeContext,
) -> Result<(), TerminationVerifyError> {
    let Some(actual) = ctx.lookup(ext_fid, ext_name, allow_name_fallback) else {
        return Err(zir_err(
            "external callee lacks verified certificate in callee context",
        ));
    };
    if ext_ob.is_proved_total && !actual.is_proved_total {
        return Err(zir_err(
            "certificate claims external callee is total, but callee is unproved",
        ));
    }
    if let Some(claimed_b) = ext_ob.static_bytes
        && !actual.static_bytes.is_some_and(|ab| claimed_b >= ab)
    {
        return Err(zir_err(
            "certificate external callee static_bytes disagrees with verified callee",
        ));
    }
    Ok(())
}

/// Checks that one external call site satisfies all proof-used callee parameter
/// bounds, recording in `used_caller_bounds` whether the caller relied on its
/// own surviving parameter `EdgeFact` bounds to discharge them.
pub(crate) fn check_ext_call_bounds(
    caller_idx: u32,
    site: &ZirExtCallSite,
    reqs: &[ParamBoundReq],
    bounds: &ResolvedSccBounds,
    used_caller_bounds: &mut bool,
) -> bool {
    if reqs.is_empty() {
        return true;
    }
    let empty = BTreeMap::new();
    let empty_ret = FastHashMap::default();
    if site_satisfies_reqs(site, reqs, &empty, &empty, &empty_ret) {
        return true;
    }
    let u = caller_idx as usize;
    let member_lo = bounds.cand_lo.get(u).unwrap_or(&empty);
    let member_hi = bounds.cand_hi.get(u).unwrap_or(&empty);
    if site_satisfies_reqs(site, reqs, member_lo, member_hi, &bounds.cand_ret_lo) {
        *used_caller_bounds = true;
        return true;
    }
    false
}

fn site_satisfies_reqs(
    site: &ZirExtCallSite,
    reqs: &[ParamBoundReq],
    member_lo: &BTreeMap<u32, Int>,
    member_hi: &BTreeMap<u32, Int>,
    cand_ret_lo: &FastHashMap<u32, Int>,
) -> bool {
    let (lbs, ubs) = caller_param_bounds(
        &site.explicit_guards,
        &site.raw_neq_guards,
        member_lo,
        member_hi,
    );
    for req in reqs {
        let Some(Some(arg)) = site.args.get(req.param as usize) else {
            return false;
        };
        if let Some(req_lo) = &req.lo
            && !eval_arg_lb(arg, &lbs, &ubs, cand_ret_lo).is_some_and(|v| v >= *req_lo)
        {
            return false;
        }
        if let Some(req_hi) = &req.hi
            && !eval_arg_ub(arg, &lbs, &ubs).is_some_and(|v| v <= *req_hi)
        {
            return false;
        }
    }
    true
}

/// Collects the surviving parameter bounds relied upon by member `u`'s SCC proof.
pub(crate) fn collect_member_required_bounds(
    u: u32,
    used_proof_bounds: bool,
    bounds: &ResolvedSccBounds,
) -> Vec<ParamBoundReq> {
    if !used_proof_bounds {
        return Vec::new();
    }
    let mut by_param: BTreeMap<u32, (Option<Int>, Option<Int>)> = BTreeMap::new();
    if let Some(lo_map) = bounds.cand_lo.get(u as usize) {
        for (&p, lo) in lo_map {
            by_param.entry(p).or_default().0 = Some(lo.clone());
        }
    }
    if let Some(hi_map) = bounds.cand_hi.get(u as usize) {
        for (&p, hi) in hi_map {
            by_param.entry(p).or_default().1 = Some(hi.clone());
        }
    }
    by_param
        .into_iter()
        .map(|(param, (lo, hi))| ParamBoundReq { param, lo, hi })
        .collect()
}

/// Scans every uncertified function in `module` (including nested `Lambda`
/// bodies and transitive multi-hop acyclic uncertified wrapper chains) in
/// `O(V + E)` and returns all verified callee [`FuncId`]s whose recorded
/// proof-used parameter bounds are violated (`R4-R4-U4`, `R5-R3-U1`).
pub(crate) fn find_uncertified_bound_violations(
    module: &ZirModule,
    interner: &Interner,
    by_name: &FastHashMap<&str, NameSlot>,
    certified_fids: &FastHashSet<FuncId>,
    callees: &VerifiedCalleeContext,
) -> FastHashSet<FuncId> {
    if !callees.has_any_bounds() {
        return FastHashSet::default();
    }
    let empty_members: FastHashMap<FuncId, u32> = FastHashMap::default();
    let mut uncert_fids: Vec<FuncId> = Vec::new();
    let mut uncert_idx: FastHashMap<FuncId, usize> = FastHashMap::default();
    let mut uncert_facts: Vec<ZirMemberFacts> = Vec::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        if certified_fids.contains(&fid) {
            continue;
        }
        uncert_idx.insert(fid, uncert_fids.len());
        uncert_fids.push(fid);
        uncert_facts.push(crate::termination_zir_walk::extract_member_facts(
            module,
            func.body,
            &empty_members,
        ));
    }
    if uncert_fids.is_empty() {
        return FastHashSet::default();
    }

    let mut builder = DiGraphBuilder::with_nodes(uncert_fids.len());
    for (u_pos, facts) in uncert_facts.iter().enumerate() {
        let u_node = DsNodeId(u32::try_from(u_pos).unwrap_or(u32::MAX));
        for &callee in &facts.ext_callees {
            if let Some(&v_pos) = uncert_idx.get(&callee) {
                let v_node = DsNodeId(u32::try_from(v_pos).unwrap_or(u32::MAX));
                builder.add_edge(u_node, v_node);
            }
        }
    }
    let graph = builder.build();
    let sccs = tarjan_scc(&graph);

    let uctx = UncertCtx {
        module,
        interner,
        by_name,
        callees,
        uncert_idx: &uncert_idx,
    };
    let n = uncert_fids.len();
    let mut state = UncertBoundState {
        prop_reqs: vec![Vec::new(); n],
        req_deps: vec![Vec::new(); n],
        violated_cert: FastHashSet::default(),
        bad_uncert: Vec::new(),
    };
    for comp in &sccs.components {
        let is_acyclic = comp.len() == 1 && !graph.successors(comp[0]).contains(&comp[0]);
        for &node in comp {
            let pos = node.index();
            check_uncertified_func_sites(
                &uctx,
                uncert_fids[pos],
                pos,
                &uncert_facts[pos],
                is_acyclic,
                &mut state,
            );
        }
    }
    propagate_violated_uncert_deps(&state)
}

struct UncertBoundState {
    prop_reqs: Vec<Vec<ParamBoundReq>>,
    req_deps: Vec<Vec<BoundDepTarget>>,
    violated_cert: FastHashSet<FuncId>,
    bad_uncert: Vec<usize>,
}

#[derive(Clone, Copy)]
enum BoundDepTarget {
    Cert(FuncId),
    Uncert(usize),
}

struct UncertCtx<'a> {
    module: &'a ZirModule,
    interner: &'a Interner,
    by_name: &'a FastHashMap<&'a str, NameSlot>,
    callees: &'a VerifiedCalleeContext,
    uncert_idx: &'a FastHashMap<FuncId, usize>,
}

fn check_uncertified_func_sites(
    uctx: &UncertCtx<'_>,
    fid: FuncId,
    pos: usize,
    facts: &ZirMemberFacts,
    is_acyclic: bool,
    state: &mut UncertBoundState,
) {
    let (module, interner, by_name, callees, uncert_idx) = (
        uctx.module,
        uctx.interner,
        uctx.by_name,
        uctx.callees,
        uctx.uncert_idx,
    );
    let empty_cand: BTreeMap<u32, Int> = BTreeMap::new();
    let empty_ret: FastHashMap<u32, Int> = FastHashMap::default();
    let mut own_lo = BTreeMap::new();
    let mut own_hi = BTreeMap::new();
    if is_acyclic {
        own_lo.extend(facts.param_cand_lo.iter().map(|(&p, v)| (p, v.clone())));
        own_hi.extend(facts.param_cand_hi.iter().map(|(&p, v)| (p, v.clone())));
    }
    let mut relied_on_own = false;
    for site in &facts.ext_calls {
        let (reqs, target) = if let Some(&v_pos) = uncert_idx.get(&site.callee) {
            (
                state.prop_reqs[v_pos].as_slice(),
                BoundDepTarget::Uncert(v_pos),
            )
        } else {
            let ext_name = module
                .funcs
                .get(site.callee)
                .and_then(|f| interner.resolve(f.name))
                .unwrap_or("");
            (
                callees.lookup_bounds(
                    site.callee,
                    ext_name,
                    matches!(by_name.get(ext_name), Some(NameSlot::Unique(..))),
                ),
                BoundDepTarget::Cert(site.callee),
            )
        };
        if reqs.is_empty() {
            continue;
        }
        if site_satisfies_reqs(site, reqs, &empty_cand, &empty_cand, &empty_ret) {
            continue;
        }
        if is_acyclic
            && (!own_lo.is_empty() || !own_hi.is_empty())
            && site_satisfies_reqs(site, reqs, &own_lo, &own_hi, &empty_ret)
        {
            relied_on_own = true;
            state.req_deps[pos].push(target);
            continue;
        }
        match target {
            BoundDepTarget::Cert(fid) => {
                state.violated_cert.insert(fid);
            }
            BoundDepTarget::Uncert(v_pos) => state.bad_uncert.push(v_pos),
        }
    }
    if relied_on_own {
        state.prop_reqs[pos] = collect_uncert_param_reqs(facts);
        if module.entry == Some(fid) || module.c_exports.iter().any(|e| e.func == fid) {
            state.bad_uncert.push(pos);
        }
    }
}

fn collect_uncert_param_reqs(facts: &ZirMemberFacts) -> Vec<ParamBoundReq> {
    let mut by_param: FastHashMap<u32, (Option<Int>, Option<Int>)> = FastHashMap::default();
    for (&p, lo) in &facts.param_cand_lo {
        by_param.entry(p).or_default().0 = Some(lo.clone());
    }
    for (&p, hi) in &facts.param_cand_hi {
        by_param.entry(p).or_default().1 = Some(hi.clone());
    }
    let mut reqs: Vec<ParamBoundReq> = by_param
        .into_iter()
        .map(|(param, (lo, hi))| ParamBoundReq { param, lo, hi })
        .collect();
    reqs.sort_unstable_by_key(|r| r.param);
    reqs
}

fn propagate_violated_uncert_deps(state: &UncertBoundState) -> FastHashSet<FuncId> {
    let mut violated = state.violated_cert.clone();
    let mut seen = vec![false; state.req_deps.len()];
    let mut work = state.bad_uncert.clone();
    while let Some(u) = work.pop() {
        if seen[u] {
            continue;
        }
        seen[u] = true;
        for &dep in &state.req_deps[u] {
            match dep {
                BoundDepTarget::Cert(fid) => {
                    violated.insert(fid);
                }
                BoundDepTarget::Uncert(next) => {
                    if !seen[next] {
                        work.push(next);
                    }
                }
            }
        }
    }
    violated
}

fn zir_err(detail: &'static str) -> TerminationVerifyError {
    TerminationVerifyError::ZirBindingMismatch { detail }
}
