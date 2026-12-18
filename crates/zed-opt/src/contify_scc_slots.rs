//! Deterministic-chain cycle detection, edge-coalesced typed shared-slot allocation,
//! and stateful-thread result slot mapping for `contify_scc`.

#![forbid(unsafe_code)]

use zed_ds::{DenseMap, Id};
use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;
use zed_zir::{
    ApplyTarget, DomainSummary, EdgeFact, FuncId, IntInterval, NodeKind, RegionId, ValueId,
    ValueRepr, ZirModule, ZirType,
};

use crate::contify_scc::DEFAULT_MAX_SCC_SLOTS;
use crate::contify_scc_analyze::{FuncTailInfo, find_strict_tail_node};

pub(crate) fn detect_deterministic_chain(
    infos: &[FuncTailInfo],
    members: &[FuncId],
    member_set: &FastHashSet<FuncId>,
) -> Option<Vec<FuncId>> {
    // Identify unconditional link functions: no tail gamma/else, no base return, 1 intra tail call.
    let mut next_of: Vec<Option<FuncId>> = Vec::with_capacity(members.len());
    let mut header_idx: Option<usize> = None;
    for (idx, &fid) in members.iter().enumerate() {
        let info = &infos[fid.index()];
        let is_uncond_link = !info.has_tail_gamma
            && !info.has_base_return
            && info.tail_callees.len() == 1
            && member_set.contains(&info.tail_callees[0])
            && info.tail_callees[0] != fid;
        if is_uncond_link {
            next_of.push(Some(info.tail_callees[0]));
        } else {
            if header_idx.is_some() {
                return None;
            }
            header_idx = Some(idx);
            next_of.push(None);
        }
    }
    let h_idx = header_idx?;
    let header = members[h_idx];
    let h_info = &infos[header.index()];
    if !h_info.has_base_return {
        return None;
    }
    let mut first_link: Option<FuncId> = None;
    for &c in &h_info.tail_callees {
        if !member_set.contains(&c) || c == header {
            continue;
        }
        match first_link {
            None => first_link = Some(c),
            Some(prev) if prev != c => return None,
            _ => {}
        }
    }
    let mut cur = first_link?;
    let mut ordered = Vec::with_capacity(members.len());
    ordered.push(header);
    let mut visited = FastHashSet::default();
    visited.insert(header);
    while ordered.len() < members.len() {
        if !visited.insert(cur) {
            return None;
        }
        ordered.push(cur);
        let pos = members.iter().position(|&m| m == cur)?;
        cur = next_of[pos]?;
    }
    if cur == header { Some(ordered) } else { None }
}

pub(crate) fn unify_result_facts(
    module: &ZirModule,
    members: &[FuncId],
    result_count: usize,
) -> Option<Vec<EdgeFact>> {
    let mut unified = Vec::with_capacity(result_count);
    for slot in 0..result_count {
        let mut common_ty: Option<ZirType> = None;
        let mut common_repr: Option<ValueRepr> = None;
        for &fid in members {
            let reg = module.regions.get(module.funcs.get(fid)?.body)?;
            let fact = module.edge_fact(reg.results[slot])?;
            let repr = fact.value_repr();
            match common_repr {
                None => {
                    common_repr = Some(repr);
                    common_ty = Some(fact.ty.clone());
                }
                Some(prev_r) => {
                    if matches!(
                        (prev_r, repr),
                        (ValueRepr::HeapRc, ValueRepr::UnboxedScalar)
                            | (ValueRepr::UnboxedScalar, ValueRepr::HeapRc)
                    ) {
                        return None;
                    }
                    if common_ty.as_ref() != Some(&fact.ty) {
                        common_ty = Some(ZirType::Unknown);
                        common_repr = Some(ValueRepr::Mixed);
                    }
                }
            }
        }
        unified.push(EdgeFact::typed(common_ty.unwrap_or(ZirType::Unknown)));
    }
    Some(unified)
}

/// Builds edge-coalesced typed shared parameter slots (`<= DEFAULT_MAX_SCC_SLOTS`)
/// for a `StateMachine` SCC, aligning pass-through parameters along intra-SCC tail
/// edges into identical slots to eliminate register shuffles and unlock LICM.
pub(crate) fn build_shared_slots(
    module: &ZirModule,
    members: &[FuncId],
) -> Option<(Vec<EdgeFact>, Vec<Vec<usize>>)> {
    let affinity = collect_param_affinity(module, members);
    let mut slots: Vec<EdgeFact> = Vec::new();
    let mut param_slots: Vec<Vec<usize>> = Vec::with_capacity(members.len());

    for (m_idx, &fid) in members.iter().enumerate() {
        let reg = module.regions.get(module.funcs.get(fid)?.body)?;
        let mut used = vec![false; slots.len()];
        let mut mapping = Vec::with_capacity(reg.params.len());
        for (p_idx, &pv) in reg.params.iter().enumerate() {
            let fact = clean_slot_fact(module.edge_fact(pv));
            let repr = fact.value_repr();
            let preferred = find_affinity_slot(
                &affinity,
                (m_idx, p_idx),
                &param_slots,
                &slots,
                &used,
                &fact.ty,
                repr,
            );
            let reuse = preferred.or_else(|| {
                slots
                    .iter()
                    .enumerate()
                    .position(|(idx, sf)| !used[idx] && sf.ty == fact.ty && sf.value_repr() == repr)
            });
            if let Some(slot_idx) = reuse {
                slots[slot_idx] = join_slot_fact(&slots[slot_idx], &fact);
                used[slot_idx] = true;
                mapping.push(slot_idx);
            } else {
                let slot_idx = slots.len();
                if slot_idx >= DEFAULT_MAX_SCC_SLOTS {
                    return None;
                }
                slots.push(fact);
                used.push(true);
                mapping.push(slot_idx);
            }
        }
        param_slots.push(mapping);
    }

    for (s_idx, sf) in slots.iter_mut().enumerate() {
        let used_by_all = param_slots.iter().all(|m| m.contains(&s_idx));
        if matches!(sf.ty, ZirType::State(_)) && !used_by_all {
            return None;
        }
        if sf.value_repr() == ValueRepr::HeapRc && !used_by_all {
            sf.ty = ZirType::Union(vec![sf.ty.clone(), ZirType::Unit]);
        }
    }
    Some((slots, param_slots))
}

/// Maps each `ZirType::State(sym)` result in `result_facts` to its unique shared
/// parameter slot so linear state tokens never require `Const` sentinels or duplicate
/// `exit_params`. Fails closed (`None`) if any `State` result has no matching slot.
pub(crate) fn map_result_state_slots(
    shared_slots: &[EdgeFact],
    param_slots: &[Vec<usize>],
    result_facts: &[EdgeFact],
) -> Option<Vec<Option<usize>>> {
    let mut claimed = vec![false; shared_slots.len()];
    let mut out = Vec::with_capacity(result_facts.len());
    for rf in result_facts {
        if let ZirType::State(sym) = rf.ty {
            let slot_idx = shared_slots.iter().enumerate().position(|(idx, sf)| {
                !claimed[idx]
                    && sf.ty == ZirType::State(sym)
                    && param_slots.iter().all(|m| m.contains(&idx))
            })?;
            claimed[slot_idx] = true;
            out.push(Some(slot_idx));
        } else {
            out.push(None);
        }
    }
    Some(out)
}

type AffinityMap = FastHashMap<(usize, usize), Vec<(usize, usize)>>;

fn find_affinity_slot(
    affinity: &AffinityMap,
    key: (usize, usize),
    param_slots: &[Vec<usize>],
    slots: &[EdgeFact],
    used: &[bool],
    ty: &ZirType,
    repr: ValueRepr,
) -> Option<usize> {
    let neighbors = affinity.get(&key)?;
    for &(other_m, other_p) in neighbors {
        if other_m >= key.0 {
            continue;
        }
        let Some(&s_idx) = param_slots.get(other_m).and_then(|m| m.get(other_p)) else {
            continue;
        };
        if s_idx < used.len()
            && !used[s_idx]
            && slots[s_idx].ty == *ty
            && slots[s_idx].value_repr() == repr
        {
            return Some(s_idx);
        }
    }
    None
}

fn collect_param_affinity(module: &ZirModule, members: &[FuncId]) -> AffinityMap {
    let mut member_idx: FastHashMap<FuncId, usize> = FastHashMap::default();
    for (idx, &fid) in members.iter().enumerate() {
        member_idx.insert(fid, idx);
    }
    let mut affinity: AffinityMap = FastHashMap::default();
    for (u_idx, &u_fid) in members.iter().enumerate() {
        let Some(fdef) = module.funcs.get(u_fid) else {
            continue;
        };
        let Some(root_reg) = module.regions.get(fdef.body) else {
            continue;
        };
        let mut val_param: DenseMap<ValueId, usize> = DenseMap::with_capacity(module.values.len());
        for (p_idx, &pv) in root_reg.params.iter().enumerate() {
            val_param.insert(pv, p_idx);
        }
        collect_func_tail_affinity(
            module,
            fdef.body,
            u_idx,
            &member_idx,
            &mut val_param,
            &mut affinity,
        );
    }
    affinity
}

fn collect_func_tail_affinity(
    module: &ZirModule,
    root: RegionId,
    u_idx: usize,
    member_idx: &FastHashMap<FuncId, usize>,
    val_param: &mut DenseMap<ValueId, usize>,
    affinity: &mut AffinityMap,
) {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            if let Some(node) = module.nodes.get(nid)
                && let NodeKind::LoadParam { index } = node.kind
                && let Some(&orig_pv) = reg.params.get(index as usize)
                && let Some(&p_idx) = val_param.get(orig_pv)
                && let Some(&out_v) = module.node_outputs(nid).and_then(|o| o.first())
            {
                val_param.insert(out_v, p_idx);
            }
        }
        let Some(tail_nid) = find_strict_tail_node(module, rid) else {
            continue;
        };
        let Some(tail_node) = module.nodes.get(tail_nid) else {
            continue;
        };
        match tail_node.kind {
            NodeKind::Apply {
                target: ApplyTarget::Direct(callee),
            } => {
                if let Some(&v_idx) = member_idx.get(&callee) {
                    for (arg_idx, &arg_v) in module
                        .node_inputs(tail_nid)
                        .unwrap_or(&[])
                        .iter()
                        .enumerate()
                    {
                        if let Some(&u_pidx) = val_param.get(arg_v) {
                            affinity
                                .entry((v_idx, arg_idx))
                                .or_default()
                                .push((u_idx, u_pidx));
                            affinity
                                .entry((u_idx, u_pidx))
                                .or_default()
                                .push((v_idx, arg_idx));
                        }
                    }
                }
            }
            NodeKind::Gamma { branches } => {
                let fwd = module
                    .node_inputs(tail_nid)
                    .and_then(|s| s.get(1..))
                    .unwrap_or(&[]);
                for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                    propagate_forwarded_params(module, br, fwd, 0, val_param);
                    stack.push(br);
                }
            }
            NodeKind::ElseHandle {
                arms, default_arm, ..
            } => {
                let fwd = module.node_inputs(tail_nid).unwrap_or(&[]);
                for arm in module.else_arms(arms).unwrap_or(&[]) {
                    propagate_forwarded_params(module, arm.handler, fwd, 1, val_param);
                    stack.push(arm.handler);
                }
                if let Some(d) = default_arm {
                    propagate_forwarded_params(module, d, fwd, 1, val_param);
                    stack.push(d);
                }
            }
            _ => {}
        }
    }
}

fn propagate_forwarded_params(
    module: &ZirModule,
    child: RegionId,
    fwd: &[ValueId],
    param_offset: usize,
    val_param: &mut DenseMap<ValueId, usize>,
) {
    let Some(creg) = module.regions.get(child) else {
        return;
    };
    for (&fv, &cpv) in fwd.iter().zip(creg.params.iter().skip(param_offset)) {
        if let Some(&p_idx) = val_param.get(fv) {
            val_param.insert(cpv, p_idx);
        }
    }
}

pub(crate) fn clean_slot_fact(fact: Option<&EdgeFact>) -> EdgeFact {
    let Some(f) = fact else {
        return EdgeFact::typed(ZirType::Unknown);
    };
    let mut out = EdgeFact::typed(f.ty.clone());
    if f.ty == ZirType::Int
        && let Some((lo, hi)) = closed_i64_interval(f)
    {
        out = out.with_domain(DomainSummary::from_interval(IntInterval::closed(
            Int::from(lo),
            Int::from(hi),
        )));
    }
    out
}

fn closed_i64_interval(f: &EdgeFact) -> Option<(i64, i64)> {
    let dom = f.domain.as_ref()?;
    if let Some(iv) = dom.interval.as_ref()
        && let (Some(lo), Some(hi)) = (iv.lo.as_ref()?.to_i64(), iv.hi.as_ref()?.to_i64())
    {
        return Some((lo, hi));
    }
    if let Some(fs) = dom.finite_set.as_ref()
        && let (Some(lo), Some(hi)) = (
            fs.first().and_then(Int::to_i64),
            fs.last().and_then(Int::to_i64),
        )
    {
        return Some((lo, hi));
    }
    None
}

fn join_slot_fact(a: &EdgeFact, b: &EdgeFact) -> EdgeFact {
    let mut out = EdgeFact::typed(a.ty.clone());
    if a.ty == ZirType::Int
        && let (Some((alo, ahi)), Some((blo, bhi))) =
            (closed_i64_interval(a), closed_i64_interval(b))
    {
        out = out.with_domain(DomainSummary::from_interval(IntInterval::closed(
            Int::from(alo.min(blo)),
            Int::from(ahi.max(bhi)),
        )));
    }
    out
}
