//! Strictly `O(V + E)` execution-order-aware `AliasClass::Unique` conflict
//! detection shared by the TCB verifier and optimizer compaction.

use zed_ds::Id;
use zed_hash::FxHashMap;
use zed_zir::reuse_loop::prim_is_non_retaining_read;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, ModuleRcPlan, NodeId, NodeKind, OwnershipMode, PrimOp,
    RegionId, RegionKind, ValueId, ValueOrigin, ZirModule, ZirType,
};

use super::index::{collect_child_regions, node_ins};
use super::unique_alias_tree::{borrowed_read_safe_before, summarize_consuming_sites};

type GammaOwner = Option<(NodeId, usize, usize)>;
type ParentCtrl = Option<(RegionId, NodeId, usize)>;

pub(super) struct RegionOwners {
    pub(super) gamma_owner: Vec<GammaOwner>,
    pub(super) parent_ctrl: Vec<ParentCtrl>,
    pub(super) non_branch_owner: Vec<Option<RegionId>>,
    lambda_owner: Vec<Option<RegionId>>,
}

#[derive(Clone, Copy)]
pub(super) enum UseSite {
    Consuming(Option<RegionId>, usize),
    Borrowed(RegionId, usize),
}

/// Downgrades any `AliasClass::Unique` edge whose live uses conflict along a
/// single execution path to `AliasClass::Shared`, strictly in `O(V + E)` time.
pub(crate) fn downgrade_shared_container_aliases(module: &mut ZirModule) {
    for vid in find_multi_use_unique_values(module) {
        if let Some(fact) = module.edge_facts.get_mut(vid.index()) {
            fact.alias = AliasClass::Shared;
        }
    }
}

/// Returns every `AliasClass::Unique` value whose live uses conflict along a
/// single execution path (consuming multi-use, cross-scope capture, or
/// borrowed read not provably strictly preceding every reachable consume),
/// strictly in `O(V + E)` time.
#[must_use]
pub fn find_multi_use_unique_values(module: &ZirModule) -> Vec<ValueId> {
    find_multi_use_unique_values_with_rc(module, None)
}

/// Like [`find_multi_use_unique_values`], additionally honoring verified
/// `OwnershipMode::Borrowed` parameter modes on `ApplyTarget::Direct` calls
/// when a `verify_rc_balance`-checked [`ModuleRcPlan`] is supplied.
#[must_use]
pub fn find_multi_use_unique_values_with_rc(
    module: &ZirModule,
    rc_plan: Option<&ModuleRcPlan>,
) -> Vec<ValueId> {
    let owners = build_region_owners(module);
    let mut sites: FxHashMap<ValueId, Vec<UseSite>> = FxHashMap::default();
    for (vid, _) in module.values.iter_enumerated() {
        if module
            .edge_fact(vid)
            .is_some_and(|f| matches!(f.alias, AliasClass::Unique))
        {
            sites.insert(vid, Vec::new());
        }
    }
    if sites.is_empty() {
        return Vec::new();
    }
    collect_use_sites(module, rc_plan, &mut sites);
    let mut multi = Vec::new();
    for (vid, use_sites) in sites {
        if unique_use_sites_conflict(module, vid, &use_sites, &owners) {
            multi.push(vid);
        }
    }
    multi
}

fn collect_use_sites(
    module: &ZirModule,
    rc_plan: Option<&ModuleRcPlan>,
    sites: &mut FxHashMap<ValueId, Vec<UseSite>>,
) {
    for (rid, reg) in module.regions.iter_enumerated() {
        for (pos, &nid) in reg.nodes.iter().enumerate() {
            let kind = module.nodes.get(nid).map(|n| n.kind);
            if matches!(kind, Some(NodeKind::Return)) {
                continue;
            }
            if let Some(NodeKind::LoadParam { index }) = kind
                && let Some(&param_vid) = reg.params.get(index as usize)
                && let Some(list) = sites.get_mut(&param_vid)
            {
                list.push(UseSite::Consuming(Some(rid), pos));
            }
            let ins = node_ins(module, nid);
            for (slot, &iv) in ins.iter().enumerate() {
                if let Some(list) = sites.get_mut(&iv) {
                    let site = if is_borrowed_read_slot(module, rc_plan, ins, iv, kind, slot) {
                        UseSite::Borrowed(rid, pos)
                    } else {
                        UseSite::Consuming(Some(rid), pos)
                    };
                    list.push(site);
                }
            }
        }
        for &rv in &reg.results {
            if let Some(list) = sites.get_mut(&rv) {
                list.push(UseSite::Consuming(Some(rid), usize::MAX));
            }
        }
    }
    for kp in &module.keypaths {
        if let Some(src) = kp.source
            && !keypath_source_is_producer_input(module, kp.value, src)
            && let Some(list) = sites.get_mut(&src)
        {
            list.push(UseSite::Consuming(None, usize::MAX));
        }
        for step in kp.keypath.as_slice() {
            if let Some(dv) = step.dynamic_value()
                && let Some(list) = sites.get_mut(&dv)
            {
                list.push(UseSite::Consuming(None, usize::MAX));
            }
        }
    }
}

/// Returns `true` when `kp_val`'s producing node already takes `src` as a direct
/// operand (so `kp.source` describes that same edge rather than a second use).
fn keypath_source_is_producer_input(module: &ZirModule, kp_val: ValueId, src: ValueId) -> bool {
    let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(kp_val).map(|v| v.origin)
    else {
        return false;
    };
    node_ins(module, node).contains(&src)
}

fn build_region_owners(module: &ZirModule) -> RegionOwners {
    let r_len = module.regions.len();
    let mut gamma_owner: Vec<GammaOwner> = vec![None; r_len];
    let mut parent_ctrl: Vec<ParentCtrl> = vec![None; r_len];
    let mut non_branch_owner: Vec<Option<RegionId>> = vec![None; r_len];
    let mut lambda_owner: Vec<Option<RegionId>> = vec![None; r_len];
    let mut queue = Vec::with_capacity(r_len);
    for (_, func) in module.funcs.iter_enumerated() {
        if let Some(slot) = non_branch_owner.get_mut(func.body.index())
            && slot.is_none()
        {
            *slot = Some(func.body);
            lambda_owner[func.body.index()] = Some(func.body);
            queue.push(func.body);
        }
    }
    let mut head = 0usize;
    let mut children = Vec::new();
    while head < queue.len() {
        let rid = queue[head];
        head += 1;
        let owner = non_branch_owner[rid.index()].unwrap_or(rid);
        let lam_owner = lambda_owner[rid.index()].unwrap_or(rid);
        if let Some(reg) = module.regions.get(rid) {
            for (pos, &nid) in reg.nodes.iter().enumerate() {
                if let Some(NodeKind::Gamma { branches }) = module.nodes.get(nid).map(|n| n.kind) {
                    for (bi, &br) in module
                        .gamma_branches(branches)
                        .unwrap_or(&[])
                        .iter()
                        .enumerate()
                    {
                        if let Some(slot) = gamma_owner.get_mut(br.index()) {
                            *slot = Some((nid, bi, pos));
                        }
                    }
                }
                children.clear();
                collect_child_regions(module, nid, &mut children);
                for &child in &children {
                    if let Some(slot) = non_branch_owner.get_mut(child.index())
                        && slot.is_none()
                    {
                        let child_kind = module.regions.get(child).map(|r| r.kind);
                        *slot = Some(match child_kind {
                            Some(
                                RegionKind::ThetaBody
                                | RegionKind::Lambda
                                | RegionKind::ParBoolBranch
                                | RegionKind::ParForkBranch
                                | RegionKind::DagChunk,
                            ) => child,
                            _ => owner,
                        });
                        lambda_owner[child.index()] = Some(match child_kind {
                            Some(RegionKind::Lambda) => child,
                            _ => lam_owner,
                        });
                        parent_ctrl[child.index()] = Some((rid, nid, pos));
                        queue.push(child);
                    }
                }
            }
        }
    }
    RegionOwners {
        gamma_owner,
        parent_ctrl,
        non_branch_owner,
        lambda_owner,
    }
}

fn is_atom_inspection_op(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::AtomTag | PrimOp::AtomIs(_) | PrimOp::IsAnyAtom | PrimOp::AtomPayload
    )
}

fn value_may_be_atom(module: &ZirModule, vid: ValueId) -> bool {
    if let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(vid).map(|v| v.origin) {
        match module.nodes.get(node).map(|n| n.kind) {
            Some(NodeKind::Prim(PrimOp::AtomWrap(_))) => return true,
            Some(NodeKind::Const(cid))
                if matches!(module.const_val(cid), Some(ConstVal::Atom(_))) =>
            {
                return true;
            }
            _ => {}
        }
    }
    let Some(fact) = module.edge_fact(vid) else {
        return true;
    };
    let mut stack = vec![&fact.ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Atom(_) | ZirType::Unknown => return true,
            ZirType::Union(elems) => stack.extend(elems.iter()),
            _ => {}
        }
    }
    false
}

fn value_is_numeric_non_atom(module: &ZirModule, vid: ValueId) -> bool {
    !value_may_be_atom(module, vid)
        && matches!(
            module.edge_fact(vid).map(|f| &f.ty),
            Some(ZirType::Int | ZirType::Rat | ZirType::F64 | ZirType::F32)
        )
}

fn is_borrowed_read_slot(
    module: &ZirModule,
    rc_plan: Option<&ModuleRcPlan>,
    ins: &[ValueId],
    vid: ValueId,
    kind: Option<NodeKind>,
    slot: usize,
) -> bool {
    match kind {
        Some(NodeKind::Prim(PrimOp::Add)) => {
            !ins.is_empty() && ins.iter().all(|&v| value_is_numeric_non_atom(module, v))
        }
        Some(NodeKind::Prim(op)) => {
            prim_is_non_retaining_read(op, slot)
                && (is_atom_inspection_op(op) || !value_may_be_atom(module, vid))
        }
        Some(NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        }) => rc_plan.is_some_and(|rc| {
            rc.func_param_modes
                .get(fid)
                .and_then(|modes| modes.get(slot))
                .copied()
                == Some(OwnershipMode::Borrowed)
        }),
        Some(NodeKind::Apply {
            target: ApplyTarget::Indirect,
        }) => slot == 0,
        Some(NodeKind::Gamma { .. }) => slot == 0,
        _ => false,
    }
}

fn unique_use_sites_conflict(
    module: &ZirModule,
    vid: ValueId,
    use_sites: &[UseSite],
    owners: &RegionOwners,
) -> bool {
    let Some(def_reg) = module.values.get(vid).map(|vd| vd.region) else {
        return false;
    };
    let Some(def_scope) = owners
        .non_branch_owner
        .get(def_reg.index())
        .copied()
        .flatten()
    else {
        return true;
    };
    let def_lam = owners.lambda_owner.get(def_reg.index()).copied().flatten();
    let Some(summary) = summarize_consuming_sites(def_reg, Some(def_scope), use_sites, owners)
    else {
        return true;
    };
    for &site in use_sites {
        let UseSite::Borrowed(r_read, pos_read) = site else {
            continue;
        };
        if owners.lambda_owner.get(r_read.index()).copied().flatten() != def_lam {
            return true;
        }
        if !borrowed_read_safe_before(def_reg, r_read, pos_read, &summary, owners) {
            return true;
        }
    }
    false
}
