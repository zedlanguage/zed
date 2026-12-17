//! Reusable `O(V + E)` Perceus candidate pool with exact-layout and size-class
//! LIFO stacks, lazy deletion, child-holder eviction, and `O(1)` input-overlap
//! stamping.

use std::collections::BTreeMap;

use zed_ds::{DenseMap, Id};

use crate::facts::ZirType;
use crate::ir::{ApplyTarget, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};
use crate::rc_borrow::{BorrowPlan, value_needs_rc};
use crate::rc_dismantle_layout::value_ownership_layout;
use crate::rc_liveness::{LastUseSite, ModuleLiveness};
use crate::rc_outcomes::ModuleOutcomes;
use crate::rc_plan::OwnershipMode;
use crate::rc_restitute_plan::{RestitutionPlan, compute_local_outer_last_use, is_live_after_in};
use crate::rc_reuse::{ReuseLayout, ReuseSizeClass, alloc_layout};

#[derive(Clone, Copy, Debug)]
pub(super) enum DropSource {
    Entry(usize),
    Post(NodeId, usize),
}

#[derive(Clone, Copy, Debug)]
pub(super) struct ReuseCandidate {
    pub(super) from: ValueId,
    pub(super) layout: ReuseLayout,
    pub(super) source: DropSource,
}

/// Reusable `O(V + E)` Perceus candidate pool with exact-layout and size-class
/// LIFO stacks, lazy deletion, and `O(1)` input-overlap stamping.
pub(crate) struct ReusePool {
    candidates: Vec<Option<ReuseCandidate>>,
    child_holder_ids: Vec<u32>,
    non_zero_residual_ids: Vec<u32>,
    by_exact: BTreeMap<ReuseLayout, Vec<u32>>,
    by_class: BTreeMap<ReuseSizeClass, Vec<u32>>,
    skipped: Vec<u32>,
    input_stamp: Vec<u32>,
    pub(super) cur_stamp: u32,
}

impl ReusePool {
    pub(crate) fn new(value_count: usize) -> Self {
        Self {
            candidates: Vec::new(),
            child_holder_ids: Vec::new(),
            non_zero_residual_ids: Vec::new(),
            by_exact: BTreeMap::new(),
            by_class: BTreeMap::new(),
            skipped: Vec::new(),
            input_stamp: vec![0u32; value_count],
            cur_stamp: 0,
        }
    }

    pub(super) fn clear(&mut self) {
        self.candidates.clear();
        self.child_holder_ids.clear();
        self.non_zero_residual_ids.clear();
        self.by_exact.clear();
        self.by_class.clear();
        self.skipped.clear();
    }

    pub(super) fn evict_child_holders(&mut self) {
        while let Some(id) = self.child_holder_ids.pop() {
            self.candidates[id as usize] = None;
        }
    }

    /// Evicts every candidate except zero-mask dismantled shells (`DropResidual { remaining_mask: 0 }`),
    /// which safely survive infallible direct calls (`ApplyTarget::Direct`).
    pub(super) fn evict_for_infallible_call(&mut self) {
        while let Some(id) = self.non_zero_residual_ids.pop() {
            self.candidates[id as usize] = None;
        }
    }

    #[cfg(test)]
    pub(super) fn push(&mut self, cand: ReuseCandidate, holds_children: bool) {
        self.push_with_shell(cand, holds_children, !holds_children);
    }

    pub(super) fn push_with_shell(
        &mut self,
        cand: ReuseCandidate,
        holds_children: bool,
        zero_residual: bool,
    ) {
        let Ok(id) = u32::try_from(self.candidates.len()) else {
            return;
        };
        self.candidates.push(Some(cand));
        if holds_children {
            self.child_holder_ids.push(id);
        }
        if !zero_residual {
            self.non_zero_residual_ids.push(id);
        }
        self.by_exact.entry(cand.layout).or_default().push(id);
        self.by_class
            .entry(cand.layout.size_class())
            .or_default()
            .push(id);
    }

    fn stamp_inputs(&mut self, inputs: &[ValueId]) -> u32 {
        if self.cur_stamp == u32::MAX {
            self.input_stamp.fill(0);
            self.cur_stamp = 1;
        } else {
            self.cur_stamp += 1;
        }
        let stamp = self.cur_stamp;
        for &inp in inputs {
            if let Some(slot) = self.input_stamp.get_mut(inp.index()) {
                *slot = stamp;
            }
        }
        stamp
    }

    pub(super) fn take(
        &mut self,
        target_layout: ReuseLayout,
        inputs: &[ValueId],
    ) -> Option<ReuseCandidate> {
        let stamp = self.stamp_inputs(inputs);
        if let Some(stack) = self.by_exact.get_mut(&target_layout)
            && let Some(cand) = pop_non_input(
                stack,
                &mut self.candidates,
                &self.input_stamp,
                stamp,
                &mut self.skipped,
            )
        {
            return Some(cand);
        }
        let stack = self.by_class.get_mut(&target_layout.size_class())?;
        pop_non_input(
            stack,
            &mut self.candidates,
            &self.input_stamp,
            stamp,
            &mut self.skipped,
        )
    }
}

fn pop_non_input(
    stack: &mut Vec<u32>,
    candidates: &mut [Option<ReuseCandidate>],
    input_stamp: &[u32],
    stamp: u32,
    skipped: &mut Vec<u32>,
) -> Option<ReuseCandidate> {
    skipped.clear();
    let mut chosen = None;
    while let Some(id) = stack.pop() {
        let slot = &mut candidates[id as usize];
        let Some(cand) = *slot else { continue };
        if input_stamp.get(cand.from.index()).copied() == Some(stamp) {
            skipped.push(id);
            continue;
        }
        *slot = None;
        chosen = Some(cand);
        break;
    }
    while let Some(id) = skipped.pop() {
        stack.push(id);
    }
    chosen
}

/// Extracts a unique `ReuseLayout::Tuple(n)` from a union whose other arms are all non-RC.
pub(super) fn union_single_tuple_layout(arms: &[ZirType]) -> Option<ReuseLayout> {
    let mut found: Option<ReuseLayout> = None;
    let mut stack: Vec<&ZirType> = arms.iter().collect();
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Union(inner) => stack.extend(inner.iter()),
            _ if !cur.value_repr(None).needs_rc() => {}
            ZirType::Tuple(elems) => {
                if found.is_some() {
                    return None;
                }
                found = u32::try_from(elems.len()).ok().map(ReuseLayout::Tuple);
            }
            _ => return None,
        }
    }
    found
}

#[derive(Clone, Copy)]
enum ParamReuseSite {
    DirectBody,
    GammaOuter(NodeId),
}

/// Promotes borrowed RC function parameters to `Owned` when an infallible callee
/// dismantles and rebuilds the parameter into a layout-compatible allocation
/// (Perceus §2.4 reuse-driven ownership).
pub(crate) fn promote_reuse_owned_params(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    outcomes: &ModuleOutcomes,
    layouts: &DenseMap<ValueId, Option<ReuseLayout>>,
    borrows: &mut BorrowPlan,
    rest: &mut RestitutionPlan,
) {
    let direct_calls = index_direct_calls(module);
    let empty_moved: BTreeMap<RegionId, Vec<ValueId>> = BTreeMap::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        let body = func.body;
        let Some(breg) = module.regions.get(body) else {
            continue;
        };
        let mut outer_last: Option<BTreeMap<ValueId, LastUseSite>> = None;
        for (slot, &param) in breg.params.iter().enumerate() {
            if !value_needs_rc(module, param)
                || borrows.func_params(fid).get(slot).copied() != Some(OwnershipMode::Borrowed)
                || outcomes
                    .func_summary(fid)
                    .is_some_and(|s| !s.untouched_tags_for_param(slot).is_empty())
            {
                continue;
            }
            let Some(p_layout) = layouts.get(param).copied().flatten() else {
                continue;
            };
            if value_ownership_layout(module, param).is_none() {
                continue;
            }
            let last_map = outer_last.get_or_insert_with(|| {
                compute_local_outer_last_use(module, body, liveness, &breg.params, &empty_moved)
            });
            let Some(site) =
                find_param_reuse_site(module, liveness, body, last_map, param, p_layout)
            else {
                continue;
            };
            apply_param_owned_promotion(
                module,
                fid,
                body,
                slot,
                param,
                site,
                &direct_calls,
                borrows,
                rest,
            );
        }
    }
}

fn index_direct_calls(module: &ZirModule) -> Vec<Vec<NodeId>> {
    let mut calls = vec![Vec::new(); module.funcs.len()];
    for (nid, node) in module.nodes.iter_enumerated() {
        if let NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } = node.kind
            && let Some(slot) = calls.get_mut(fid.index())
        {
            slot.push(nid);
        }
    }
    calls
}

fn find_param_reuse_site(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    body: RegionId,
    outer_last: &BTreeMap<ValueId, LastUseSite>,
    param: ValueId,
    p_layout: ReuseLayout,
) -> Option<ParamReuseSite> {
    if region_dismantles_and_rebuilds(module, body, param, p_layout) {
        return Some(ParamReuseSite::DirectBody);
    }
    let breg = module.regions.get(body)?;
    for (pos, &nid) in breg.nodes.iter().enumerate() {
        let Some(NodeKind::Gamma { branches }) = module.nodes.get(nid).map(|n| n.kind) else {
            continue;
        };
        let pos_u32 = u32::try_from(pos).unwrap_or(u32::MAX);
        if module
            .node_inputs(nid)
            .is_some_and(|ins| ins.contains(&param))
            || is_live_after_in(module, body, liveness, outer_last, param, pos_u32)
        {
            continue;
        }
        let brs = module.gamma_branches(branches).unwrap_or(&[]);
        if brs.iter().any(|&br| {
            liveness.region_subtree_uses(br, param)
                && region_dismantles_and_rebuilds(module, br, param, p_layout)
        }) {
            return Some(ParamReuseSite::GammaOuter(nid));
        }
    }
    None
}

fn region_dismantles_and_rebuilds(
    module: &ZirModule,
    rid: RegionId,
    param: ValueId,
    p_layout: ReuseLayout,
) -> bool {
    let Some(reg) = module.regions.get(rid) else {
        return false;
    };
    let mut has_rc_proj = false;
    let mut has_compat_alloc = false;
    for &nid in &reg.nodes {
        let Some(node) = module.nodes.get(nid) else {
            continue;
        };
        if matches!(
            node.kind,
            NodeKind::Prim(PrimOp::TupleGet(_) | PrimOp::RecordGet(_))
        ) && module.node_inputs(nid).and_then(|ins| ins.first()) == Some(&param)
            && module
                .node_outputs(nid)
                .and_then(|outs| outs.first())
                .is_some_and(|&out| value_needs_rc(module, out))
        {
            has_rc_proj = true;
        }
        if alloc_layout(module, nid).is_some_and(|tl| p_layout.is_compatible(tl))
            && module
                .node_outputs(nid)
                .and_then(|outs| outs.first())
                .is_some_and(|&out| value_needs_rc(module, out))
        {
            has_compat_alloc = true;
        }
        if has_rc_proj && has_compat_alloc {
            return true;
        }
    }
    false
}

#[expect(
    clippy::too_many_arguments,
    reason = "applies consistent Owned promotion across func, body, call sites, and Gamma moved_outer"
)]
fn apply_param_owned_promotion(
    module: &ZirModule,
    fid: FuncId,
    body: RegionId,
    slot: usize,
    param: ValueId,
    site: ParamReuseSite,
    direct_calls: &[Vec<NodeId>],
    borrows: &mut BorrowPlan,
    rest: &mut RestitutionPlan,
) {
    if let Some(modes) = borrows.func_param_modes.get_mut(fid)
        && let Some(m) = modes.get_mut(slot)
    {
        *m = OwnershipMode::Owned;
    }
    if let Some(modes) = borrows.region_param_modes.get_mut(body)
        && let Some(m) = modes.get_mut(slot)
    {
        *m = OwnershipMode::Owned;
    }
    if let Some(calls) = direct_calls.get(fid.index()) {
        for &call_nid in calls {
            if module
                .node_inputs(call_nid)
                .and_then(|ins| ins.get(slot))
                .is_some_and(|&arg| value_needs_rc(module, arg))
                && let Some(in_modes) = borrows.node_input_modes.get_mut(call_nid)
                && let Some(m) = in_modes.get_mut(slot)
            {
                *m = OwnershipMode::Owned;
            }
        }
    }
    if let ParamReuseSite::GammaOuter(gamma_nid) = site
        && let Some(NodeKind::Gamma { branches }) = module.nodes.get(gamma_nid).map(|n| n.kind)
    {
        let entry = rest.moved_outer.entry(gamma_nid).or_default();
        if !entry.contains(&param) {
            entry.push(param);
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                rest.push_owned_outer(br, param);
            }
        }
    }
}
