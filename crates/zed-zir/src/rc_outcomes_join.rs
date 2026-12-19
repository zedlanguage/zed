//! Join operators and ownership-transfer lockstep checks for §2.4.1
//! per-parameter outcome row evaluation.

use std::collections::BTreeSet;

use zed_ds::DenseMap;
use zed_intern::SymId;

use crate::facts::ZirType;
use crate::ir::{ApplyTarget, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::rc_borrow::{BorrowPlan, value_needs_rc};
use crate::rc_liveness::ModuleLiveness;
use crate::rc_outcomes_atoms::AtomSet;
use crate::rc_plan::OwnershipMode;
use crate::rc_restitute_plan::node_children_mention;

/// Returns `(failure_atom, untouched_slot_mask)` for built-in fallible primitives
/// whose inputs are statically non-atom and whose output union names the sole
/// failure atom (`ArraySet` -> `#outOfBounds`, `ArrayPop` -> `#empty`).
#[must_use]
pub(crate) fn extract_prim_untouched(module: &ZirModule, nid: NodeId) -> Option<(SymId, u64)> {
    let (Some(node), Some(inputs), Some(&out)) = (
        module.nodes.get(nid),
        module.node_inputs(nid),
        module.node_outputs(nid).and_then(|o| o.first()),
    ) else {
        return None;
    };
    let out_fact = module.edge_fact(out)?;
    match node.kind {
        NodeKind::Prim(PrimOp::ArraySet) if inputs.len() == 3 => {
            let arr_ok = module
                .edge_fact(inputs[0])
                .is_some_and(|f| zir_type_is_array(&f.ty));
            let idx_ok = matches!(
                module.edge_fact(inputs[1]).map(|f| &f.ty),
                Some(ZirType::Int)
            );
            if !arr_ok || !idx_ok {
                return None;
            }
            let tag = extract_sole_union_atom(&out_fact.ty)?;
            let mut mask = 1u64 << 0;
            if value_needs_rc(module, inputs[2]) {
                mask |= 1u64 << 2;
            }
            Some((tag, mask))
        }
        NodeKind::Prim(PrimOp::ArrayPop) if inputs.len() == 1 => {
            let arr_ok = module
                .edge_fact(inputs[0])
                .is_some_and(|f| zir_type_is_array(&f.ty));
            if !arr_ok {
                return None;
            }
            Some((extract_sole_union_atom(&out_fact.ty)?, 1u64 << 0))
        }
        _ => None,
    }
}

/// Returns `true` iff `ty` is statically an array or a non-empty union whose
/// every leaf arm is an array (e.g. `[WordKey] | [Unknown]` from `else #outOfBounds -> []`).
#[must_use]
pub(crate) fn zir_type_is_array(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Array(_) => {}
            ZirType::Union(arms) if !arms.is_empty() => stack.extend(arms.iter()),
            _ => return false,
        }
    }
    true
}

/// Extracts the unique concrete `ZirType::Atom(Some(sym))` from a union type whose
/// remaining arms are strictly non-atom (no `Atom(None)` or `Unknown`).
#[must_use]
pub(crate) fn extract_sole_union_atom(ty: &ZirType) -> Option<SymId> {
    let ZirType::Union(arms) = ty else {
        return None;
    };
    let mut stack: Vec<&ZirType> = arms.iter().collect();
    let mut found: Option<SymId> = None;
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Atom(Some(sym)) => {
                if let Some(prev) = found {
                    if prev != *sym {
                        return None;
                    }
                } else {
                    found = Some(*sym);
                }
            }
            ZirType::Atom(None) | ZirType::Unknown => return None,
            ZirType::Union(nested) => stack.extend(nested.iter()),
            _ => {}
        }
    }
    found
}

/// Returns `true` when `ty` statically excludes every atom value (iterative).
#[must_use]
pub(crate) fn zir_type_is_non_atom(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    let mut saw_leaf = false;
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Unknown | ZirType::Atom(_) => return false,
            ZirType::Union(arms) => {
                if arms.is_empty() {
                    return false;
                }
                stack.extend(arms.iter());
            }
            _ => saw_leaf = true,
        }
    }
    saw_leaf
}

/// Returns `true` if any node strictly after `target_nid` in `rid`'s
/// `node_order` mentions `vid` directly or through a child region.
pub(crate) fn value_live_after_node_in(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    rid: RegionId,
    target_nid: NodeId,
    vid: ValueId,
) -> bool {
    let Some((order, pos)) = liveness.region(rid).and_then(|r| {
        r.node_order
            .iter()
            .position(|&n| n == target_nid)
            .map(|p| (r.node_order.as_slice(), p))
    }) else {
        return true;
    };
    order[pos + 1..].iter().any(|&nid| {
        module.node_inputs(nid).unwrap_or(&[]).contains(&vid)
            || node_children_mention(module, liveness, nid, vid)
    })
}

/// Checks whether `ElseHandle` body `body` satisfies the exact Shape-1
/// ownership-transfer preconditions of `rc_restitute_else::check_else_body_consumer`.
pub(crate) fn else_body_transfers_owned(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    borrows: &BorrowPlan,
    body: RegionId,
    v_body: ValueId,
) -> bool {
    let Some((call_nid, border, call_pos)) = resolve_else_body_call(module, liveness, body) else {
        return false;
    };
    let inputs = module.node_inputs(call_nid).unwrap_or(&[]);
    let modes = borrows.node_inputs(call_nid);
    let mut owned_hits = 0usize;
    for (slot, &inp) in inputs.iter().enumerate() {
        if inp == v_body {
            if slot >= 64 || modes.get(slot).copied() != Some(OwnershipMode::Owned) {
                return false;
            }
            owned_hits += 1;
        }
    }
    if owned_hits != 1 {
        return false;
    }
    for (p, &nid) in border.iter().enumerate() {
        if nid == call_nid {
            continue;
        }
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        let nmodes = borrows.node_inputs(nid);
        if p > call_pos {
            if ins.contains(&v_body) || node_children_mention(module, liveness, nid, v_body) {
                return false;
            }
        } else {
            let owned_before = ins
                .iter()
                .enumerate()
                .any(|(s, &x)| x == v_body && nmodes.get(s).copied() == Some(OwnershipMode::Owned));
            if owned_before || node_children_mention(module, liveness, nid, v_body) {
                return false;
            }
        }
    }
    true
}

fn resolve_else_body_call<'a>(
    module: &ZirModule,
    liveness: &'a ModuleLiveness,
    body: RegionId,
) -> Option<(NodeId, &'a [NodeId], usize)> {
    let breg = module.regions.get(body).filter(|r| r.results.len() == 1)?;
    let def = module
        .values
        .get(breg.results[0])
        .filter(|d| d.region == body)?;
    let ValueOrigin::NodeOutput {
        node: call_nid,
        index: 0,
    } = def.origin
    else {
        return None;
    };
    let kind = module.nodes.get(call_nid)?.kind;
    if !matches!(
        kind,
        NodeKind::Prim(_)
            | NodeKind::Apply {
                target: ApplyTarget::Direct(_)
            }
    ) {
        return None;
    }
    let border = liveness.region(body)?.node_order.as_slice();
    let call_pos = border.iter().position(|&n| n == call_nid)?;
    Some((call_nid, border, call_pos))
}

/// Joins per-branch `Present` atom sets across a `Gamma` node.
pub(crate) fn join_gamma_present(
    region_atoms: &DenseMap<RegionId, AtomSet>,
    branches: &[RegionId],
    br_present: &[BTreeSet<SymId>],
) -> BTreeSet<SymId> {
    let mut candidates = BTreeSet::new();
    for p in br_present {
        candidates.extend(p.iter().copied());
    }
    let mut out = BTreeSet::new();
    'tag: for tag in candidates {
        for (&br, present) in branches.iter().zip(br_present.iter()) {
            let may_emit = region_atoms
                .get(br)
                .is_none_or(|a| a.unknown || a.atoms.contains(&tag));
            if may_emit && !present.contains(&tag) {
                continue 'tag;
            }
        }
        out.insert(tag);
    }
    out
}

/// Joins `body`, arm handler, and optional default-arm `Present` atom sets
/// across an `ElseHandle` node in strict lockstep with `rc_restitute_else`.
pub(crate) fn join_else_present(
    region_atoms: &DenseMap<RegionId, AtomSet>,
    body: RegionId,
    arms: &[(SymId, RegionId)],
    arm_uses: &[bool],
    default_arm: Option<RegionId>,
    def_uses: bool,
    parts: &[BTreeSet<SymId>],
) -> BTreeSet<SymId> {
    let Some((body_present, rest)) = parts.split_first() else {
        return BTreeSet::new();
    };
    if body_present.is_empty() {
        return BTreeSet::new();
    }
    if arms
        .iter()
        .zip(arm_uses.iter())
        .any(|(&(arm_a, _), &uses)| uses && !body_present.contains(&arm_a))
    {
        return BTreeSet::new();
    }
    let can_restitute_default = default_arm.is_some()
        && region_atoms.get(body).is_some_and(|ba| {
            let mut has_uncaught = false;
            !ba.unknown
                && ba.atoms.iter().all(|a| {
                    if arms.iter().any(|&(arm_a, _)| arm_a == *a) {
                        true
                    } else {
                        has_uncaught = true;
                        body_present.contains(a)
                    }
                })
                && has_uncaught
        });
    let all_tags_explicit = body_present
        .iter()
        .all(|t| arms.iter().any(|&(a, _)| a == *t));
    if default_arm.is_some()
        && ((def_uses && !can_restitute_default) || (!can_restitute_default && !all_tags_explicit))
    {
        return BTreeSet::new();
    }
    let (arm_presents, def_slice) = rest.split_at(arms.len().min(rest.len()));
    let def_present = can_restitute_default.then(|| def_slice.first()).flatten();
    let arm_entry_ok: Vec<bool> = arms
        .iter()
        .map(|&(arm_atom, _)| body_present.contains(&arm_atom))
        .collect();
    let candidates = collect_else_candidates(
        body_present,
        arms,
        arm_presents,
        &arm_entry_ok,
        default_arm.is_none(),
        def_present,
    );
    filter_else_candidates(
        region_atoms,
        body,
        body_present,
        arms,
        arm_presents,
        &arm_entry_ok,
        default_arm,
        def_present,
        &candidates,
    )
}

fn collect_else_candidates(
    body_present: &BTreeSet<SymId>,
    arms: &[(SymId, RegionId)],
    arm_presents: &[BTreeSet<SymId>],
    arm_entry_ok: &[bool],
    no_default: bool,
    def_present: Option<&BTreeSet<SymId>>,
) -> BTreeSet<SymId> {
    let mut candidates = BTreeSet::new();
    if no_default {
        for &tag in body_present {
            if !arms.iter().any(|&(a, _)| a == tag) {
                candidates.insert(tag);
            }
        }
    }
    for (p, &ok) in arm_presents.iter().zip(arm_entry_ok.iter()) {
        if ok {
            candidates.extend(p.iter().copied());
        }
    }
    if let Some(dp) = def_present {
        candidates.extend(dp.iter().copied());
    }
    candidates
}

#[expect(
    clippy::too_many_arguments,
    reason = "filters candidate ElseHandle return atoms against body, arms, and default handler"
)]
fn filter_else_candidates(
    region_atoms: &DenseMap<RegionId, AtomSet>,
    body: RegionId,
    body_present: &BTreeSet<SymId>,
    arms: &[(SymId, RegionId)],
    arm_presents: &[BTreeSet<SymId>],
    arm_entry_ok: &[bool],
    default_arm: Option<RegionId>,
    def_present: Option<&BTreeSet<SymId>>,
    candidates: &BTreeSet<SymId>,
) -> BTreeSet<SymId> {
    let mut out = BTreeSet::new();
    'tag: for &tag in candidates {
        if default_arm.is_none() && !arms.iter().any(|&(a, _)| a == tag) {
            let body_may = region_atoms
                .get(body)
                .is_none_or(|a| a.unknown || a.atoms.contains(&tag));
            if body_may && !body_present.contains(&tag) {
                continue 'tag;
            }
        }
        for ((&(_, h_rid), hp), &entry_ok) in arms
            .iter()
            .zip(arm_presents.iter())
            .zip(arm_entry_ok.iter())
        {
            let h_may = region_atoms
                .get(h_rid)
                .is_none_or(|a| a.unknown || a.atoms.contains(&tag));
            if h_may && (!entry_ok || !hp.contains(&tag)) {
                continue 'tag;
            }
        }
        if let Some(def_rid) = default_arm {
            let d_may = region_atoms
                .get(def_rid)
                .is_none_or(|a| a.unknown || a.atoms.contains(&tag));
            if d_may && !def_present.is_some_and(|dp| dp.contains(&tag)) {
                continue 'tag;
            }
        }
        out.insert(tag);
    }
    out
}
