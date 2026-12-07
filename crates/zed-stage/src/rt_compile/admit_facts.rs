//! Transitive `#secret`/`@cryptosafe` callee auditing and `SpecArg::Const`
//! static `ZirType` + `DomainSummary` refinement validation for
//! [`crate::rt_compile`].

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_num::Int;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, FuncId, NodeKind, RegionId, ZirModule, ZirType,
};

use crate::bta::BtaSeeds;
use crate::residual_topo::push_child_regions;
use crate::rt_compile::admit::{RtCompileError, RtCompileRefusal};
use crate::rt_compile::policy::StaticInput;
use crate::spec::SpecArg;

/// Returns `true` if `root_fid` or any transitively reachable direct callee is
/// marked `@cryptosafe` or touches `#secret` values/parameters.
pub(crate) fn has_transitive_secret_or_cryptosafe(
    pre_spec: &ZirModule,
    root_fid: FuncId,
    seeds: &BtaSeeds,
) -> bool {
    let mut visited = FastHashSet::default();
    let mut fstack = vec![root_fid];
    let mut rstack: Vec<RegionId> = Vec::new();
    let mut kids: Vec<RegionId> = Vec::new();
    while let Some(fid) = fstack.pop() {
        if !visited.insert(fid) {
            continue;
        }
        if seeds.cryptosafe_funcs.contains(&fid) {
            return true;
        }
        let Some(fdef) = pre_spec.funcs.get(fid) else {
            continue;
        };
        if scan_func_body_for_secrets(
            pre_spec,
            fid,
            fdef.body,
            fid != root_fid,
            seeds,
            &mut fstack,
            &mut rstack,
            &mut kids,
        ) {
            return true;
        }
    }
    false
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative region scan threads module, func id, body, callee flag, seeds, and scratch stacks"
)]
fn scan_func_body_for_secrets(
    pre_spec: &ZirModule,
    fid: FuncId,
    body: RegionId,
    is_callee: bool,
    seeds: &BtaSeeds,
    fstack: &mut Vec<FuncId>,
    rstack: &mut Vec<RegionId>,
    kids: &mut Vec<RegionId>,
) -> bool {
    rstack.clear();
    rstack.push(body);
    while let Some(rid) = rstack.pop() {
        let Some(reg) = pre_spec.regions.get(rid) else {
            continue;
        };
        for (pi, &pv) in reg.params.iter().enumerate() {
            let slot = u32::try_from(pi).unwrap_or(u32::MAX);
            if (is_callee && rid == body && seeds.secret_params.contains(&(fid, slot)))
                || ((is_callee || rid != body) && seeds.secret_values.contains(&pv))
            {
                return true;
            }
        }
        for &nid in &reg.nodes {
            let Some(nd) = pre_spec.nodes.get(nid) else {
                continue;
            };
            if (is_callee || !matches!(nd.kind, NodeKind::LoadParam { .. }))
                && pre_spec
                    .node_outputs(nid)
                    .unwrap_or(&[])
                    .iter()
                    .any(|v| seeds.secret_values.contains(v))
            {
                return true;
            }
            if let NodeKind::Apply {
                target: ApplyTarget::Direct(callee),
            } = nd.kind
            {
                fstack.push(callee);
            }
            kids.clear();
            push_child_regions(pre_spec, nd.kind, kids);
            rstack.extend(kids.iter().copied());
        }
    }
    false
}

/// Validates every supplied `SpecArg::Const` against the target function
/// parameter's static [`ZirType`] and [`DomainSummary`] refinement bounds.
pub(crate) fn validate_static_arg_facts(
    pre_spec: &ZirModule,
    fid: FuncId,
    static_inputs: &[StaticInput],
) -> Result<(), RtCompileError> {
    let Some(reg) = pre_spec
        .funcs
        .get(fid)
        .and_then(|f| pre_spec.regions.get(f.body))
    else {
        return Ok(());
    };
    for (idx, si) in static_inputs.iter().enumerate() {
        let SpecArg::Const(cv) = &si.arg else {
            continue;
        };
        let Some(ef) = reg.params.get(idx).and_then(|&pv| pre_spec.edge_fact(pv)) else {
            continue;
        };
        if !const_matches_zir_type(cv, &ef.ty) {
            return Err(RtCompileRefusal::InvalidTarget {
                reason: format!(
                    "static constant at parameter {idx} does not match expected type {:?}",
                    ef.ty
                ),
            }
            .into());
        }
        if let (ConstVal::Int(n), Some(dom)) = (cv, ef.domain.as_ref())
            && !int_satisfies_domain(n, dom)
        {
            return Err(RtCompileRefusal::InvalidTarget {
                reason: format!(
                    "static integer constant {n} at parameter {idx} violates domain refinement"
                ),
            }
            .into());
        }
    }
    Ok(())
}

fn const_matches_zir_type(cv: &ConstVal, root: &ZirType) -> bool {
    let mut stack = vec![root];
    while let Some(ty) = stack.pop() {
        let matched = match (cv, ty) {
            (_, ZirType::Unknown)
            | (ConstVal::Unit, ZirType::Unit)
            | (ConstVal::Bool(_), ZirType::Bool)
            | (ConstVal::Int(_), ZirType::Int)
            | (ConstVal::Rat(_), ZirType::Rat)
            | (ConstVal::F64(_), ZirType::F64)
            | (ConstVal::F32(_), ZirType::F32)
            | (ConstVal::Str(_), ZirType::Str)
            | (ConstVal::Bytes(_), ZirType::Bytes)
            | (ConstVal::Atom(_), ZirType::Atom(None)) => true,
            (ConstVal::Atom(s), ZirType::Atom(Some(exp))) => s == exp,
            (_, ZirType::Union(alts)) => {
                stack.extend(alts.iter());
                false
            }
            _ => false,
        };
        if matched {
            return true;
        }
    }
    false
}

fn int_satisfies_domain(n: &Int, dom: &DomainSummary) -> bool {
    if dom.is_bottom {
        return false;
    }
    if let Some(iv) = &dom.interval
        && (iv.lo.as_ref().is_some_and(|lo| n < lo) || iv.hi.as_ref().is_some_and(|hi| n > hi))
    {
        return false;
    }
    if let Some(cong) = &dom.congruence {
        if cong.modulus.is_zero() {
            if n != &cong.rem {
                return false;
            }
        } else if n.mod_floor(&cong.modulus).ok().as_ref() != Some(&cong.rem) {
            return false;
        }
    }
    dom.finite_set.as_ref().is_none_or(|fset| fset.contains(n))
}
