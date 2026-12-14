//! Deterministic-chain cycle detection and typed shared-slot allocation for `contify_scc`.

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_num::Int;
use zed_zir::{DomainSummary, EdgeFact, FuncId, IntInterval, ValueRepr, ZirModule, ZirType};

use crate::contify_scc_analyze::FuncTailInfo;

pub(crate) fn detect_deterministic_chain(
    infos: &[FuncTailInfo],
    members: &[FuncId],
    member_set: &FastHashSet<FuncId>,
) -> Option<Vec<FuncId>> {
    // Identify unconditional link functions: no tail gamma, no base return, exactly 1 tail callee in SCC.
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
    // Header must have at least one base return and all intra-SCC tail calls must go to
    // a single next node `first_link` (or `header` itself).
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

pub(crate) fn build_shared_slots(
    module: &ZirModule,
    members: &[FuncId],
) -> Option<(Vec<EdgeFact>, Vec<Vec<usize>>)> {
    let mut slots: Vec<EdgeFact> = Vec::new();
    let mut param_slots: Vec<Vec<usize>> = Vec::with_capacity(members.len());

    for &fid in members {
        let reg = module.regions.get(module.funcs.get(fid)?.body)?;
        let mut used = vec![false; slots.len()];
        let mut mapping = Vec::with_capacity(reg.params.len());
        for &pv in &reg.params {
            let fact = clean_slot_fact(module.edge_fact(pv));
            let repr = fact.value_repr();
            let reuse = slots
                .iter()
                .enumerate()
                .position(|(idx, sf)| !used[idx] && sf.ty == fact.ty && sf.value_repr() == repr);
            if let Some(slot_idx) = reuse {
                slots[slot_idx] = join_slot_fact(&slots[slot_idx], &fact);
                used[slot_idx] = true;
                mapping.push(slot_idx);
            } else {
                let slot_idx = slots.len();
                slots.push(fact);
                used.push(true);
                mapping.push(slot_idx);
            }
        }
        param_slots.push(mapping);
    }

    // If a HeapRc slot is unused by at least one member, widen it with Unit so entry
    // wrappers can pass a Unit sentinel without triggering BoundaryReprMismatch.
    for (s_idx, sf) in slots.iter_mut().enumerate() {
        if sf.value_repr() == ValueRepr::HeapRc {
            let used_by_all = param_slots.iter().all(|m| m.contains(&s_idx));
            if !used_by_all {
                sf.ty = ZirType::Union(vec![sf.ty.clone(), ZirType::Unit]);
            }
        }
    }
    Some((slots, param_slots))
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
