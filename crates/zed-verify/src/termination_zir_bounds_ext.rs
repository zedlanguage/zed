//! External call-site parameter bound checking and proof-used bound collection
//! backing `R4-R3-U2b` cross-SCC termination soundness.

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_zir::{FuncId, ZirModule};

use crate::termination::{ExternalCalleeObligation, TerminationMemberSpec, TerminationVerifyError};
use crate::termination_zir_bounds::{
    ResolvedSccBounds, caller_param_bounds, eval_arg_lb, eval_arg_ub,
};
use crate::termination_zir_ctx::{NameSlot, VerifiedCalleeContext};
use crate::termination_zir_euler::is_verified_euler_driver;
use crate::termination_zir_walk::{ZirExtCallSite, ZirMemberFacts};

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
            return Err(TerminationVerifyError::ZirBindingMismatch {
                detail: "ZIR external callee has unresolved symbol name",
            });
        };
        if reject_ambiguous_ext_names && matches!(by_name.get(ext_name), Some(NameSlot::Duplicate))
        {
            return Err(TerminationVerifyError::ZirBindingMismatch {
                detail: "ZIR external callee name is duplicated in module",
            });
        }
        let Some(ext_obs) = declared_exts.get(ext_name) else {
            return Err(TerminationVerifyError::ZirBindingMismatch {
                detail: "ZIR invokes external callee omitted by certificate",
            });
        };
        ext_names.insert(ext_fid, ext_name);
        if let Some(ctx) = callees {
            for ext_ob in ext_obs {
                verify_external_callee_against_context(ext_fid, ext_name, ext_ob, ctx)?;
            }
        }
    }
    let mut used_b = false;
    if let Some(ctx) = callees {
        for site in &f.ext_calls {
            if let Some(&ext_name) = ext_names.get(&site.callee)
                && !check_ext_call_bounds(
                    u,
                    site,
                    ctx.lookup_bounds(site.callee, ext_name),
                    bounds,
                    &mut used_b,
                )
            {
                return Err(TerminationVerifyError::ZirBindingMismatch {
                    detail: "external call argument does not satisfy callee's proved parameter bounds",
                });
            }
        }
    }
    Ok((euler_calls, used_b))
}

fn verify_external_callee_against_context(
    ext_fid: FuncId,
    ext_name: &str,
    ext_ob: &ExternalCalleeObligation,
    ctx: &VerifiedCalleeContext,
) -> Result<(), TerminationVerifyError> {
    let Some(actual) = ctx.lookup(ext_fid, ext_name) else {
        return Err(TerminationVerifyError::ZirBindingMismatch {
            detail: "external callee lacks verified certificate in callee context",
        });
    };
    if ext_ob.is_proved_total && !actual.is_proved_total {
        return Err(TerminationVerifyError::ZirBindingMismatch {
            detail: "certificate claims external callee is total, but callee is unproved",
        });
    }
    if let Some(claimed_b) = ext_ob.static_bytes
        && !actual.static_bytes.is_some_and(|ab| claimed_b >= ab)
    {
        return Err(TerminationVerifyError::ZirBindingMismatch {
            detail: "certificate external callee static_bytes disagrees with verified callee",
        });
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
    let empty = FastHashMap::default();
    let empty_ret = FastHashMap::default();
    if site_satisfies_reqs(caller_idx, site, reqs, &empty, &empty, &empty_ret) {
        return true;
    }
    if site_satisfies_reqs(
        caller_idx,
        site,
        reqs,
        &bounds.cand_lo,
        &bounds.cand_hi,
        &bounds.cand_ret_lo,
    ) {
        *used_caller_bounds = true;
        return true;
    }
    false
}

fn site_satisfies_reqs(
    caller_idx: u32,
    site: &ZirExtCallSite,
    reqs: &[ParamBoundReq],
    cand_lo: &FastHashMap<(u32, u32), Int>,
    cand_hi: &FastHashMap<(u32, u32), Int>,
    cand_ret_lo: &FastHashMap<u32, Int>,
) -> bool {
    let (lbs, ubs) = caller_param_bounds(
        caller_idx,
        &site.explicit_guards,
        &site.raw_neq_guards,
        cand_lo,
        cand_hi,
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
    let mut by_param: FastHashMap<u32, (Option<Int>, Option<Int>)> = FastHashMap::default();
    for (&(m, p), lo) in &bounds.cand_lo {
        if m == u {
            by_param.entry(p).or_default().0 = Some(lo.clone());
        }
    }
    for (&(m, p), hi) in &bounds.cand_hi {
        if m == u {
            by_param.entry(p).or_default().1 = Some(hi.clone());
        }
    }
    let mut reqs: Vec<ParamBoundReq> = by_param
        .into_iter()
        .map(|(param, (lo, hi))| ParamBoundReq { param, lo, hi })
        .collect();
    reqs.sort_unstable_by_key(|r| r.param);
    reqs
}

/// Scans every uncertified function in `module` (including nested `Lambda`
/// bodies) in `O(V + E)` and returns all verified callee [`FuncId`]s whose
/// recorded proof-used parameter bounds are violated by a direct `Apply` call
/// site under constants and explicit dominating guards only (`R4-R4-U4`).
pub(crate) fn find_uncertified_bound_violations(
    module: &ZirModule,
    interner: &Interner,
    certified_fids: &FastHashSet<FuncId>,
    callees: &VerifiedCalleeContext,
) -> FastHashSet<FuncId> {
    if !callees.has_any_bounds() {
        return FastHashSet::default();
    }
    let empty_members: FastHashMap<FuncId, u32> = FastHashMap::default();
    let empty_cand: FastHashMap<(u32, u32), Int> = FastHashMap::default();
    let empty_ret: FastHashMap<u32, Int> = FastHashMap::default();
    let mut violated = FastHashSet::default();
    for (fid, func) in module.funcs.iter_enumerated() {
        if certified_fids.contains(&fid) {
            continue;
        }
        let facts =
            crate::termination_zir_walk::extract_member_facts(module, func.body, &empty_members);
        for site in &facts.ext_calls {
            let ext_name = module
                .funcs
                .get(site.callee)
                .and_then(|f| interner.resolve(f.name))
                .unwrap_or("");
            let reqs = callees.lookup_bounds(site.callee, ext_name);
            if !reqs.is_empty()
                && !site_satisfies_reqs(0, site, reqs, &empty_cand, &empty_cand, &empty_ret)
            {
                violated.insert(site.callee);
            }
        }
    }
    violated
}
