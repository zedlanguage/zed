//! Independent outer-reference liveness walk and region-postorder verification
//! for [`crate::rc_verify`] (`S4-13`).
//!
//! Operates directly on raw [`ZirModule`] arenas without calling
//! [`crate::rc_liveness`], ensuring bugs or corrupted assumptions in the RC
//! planner's liveness pass cannot escape verification.

use zed_ds::{BitSet, DenseMap, Id};

use crate::ir::{NodeKind, RegionId, ValueId, ZirModule};
use crate::rc_liveness::ModuleLiveness;
use crate::rc_model::RcPlanError;

/// Independently computed bottom-up region postorder and per-region transitive
/// outer-reference liveness sets.
pub(super) struct IndepLiveness {
    pub(super) region_postorder: Vec<RegionId>,
    outer_live_in: DenseMap<RegionId, Vec<ValueId>>,
}

impl IndepLiveness {
    /// Walks `module` directly in `O(V + E)` without invoking [`crate::rc_liveness`].
    pub(super) fn compute(module: &ZirModule) -> Self {
        let region_postorder = compute_region_postorder(module);
        let mut outer_live_in: DenseMap<RegionId, Vec<ValueId>> =
            DenseMap::with_capacity(module.regions.len());
        let mut seen = BitSet::with_capacity(module.values.len());
        let mut touched: Vec<ValueId> = Vec::new();
        let mut child_buf: Vec<RegionId> = Vec::new();

        for &rid in &region_postorder {
            let outer = collect_region_outer_refs(
                module,
                rid,
                &outer_live_in,
                &mut seen,
                &mut touched,
                &mut child_buf,
            );
            outer_live_in.insert(rid, outer);
        }

        Self {
            region_postorder,
            outer_live_in,
        }
    }

    /// Returns the sorted, deduplicated outer values referenced inside `rid` or
    /// any of its descendant regions.
    pub(super) fn outer_live_in(&self, rid: RegionId) -> &[ValueId] {
        self.outer_live_in.get(rid).map_or(&[], Vec::as_slice)
    }

    /// Rejects any `NodeKind::Lambda` whose body subtree references an outer
    /// value not captured in `Lambda.inputs`.
    pub(super) fn check_no_uncaptured_lambda_refs(
        &self,
        module: &ZirModule,
    ) -> Result<(), RcPlanError> {
        for (nid, node) in module.nodes.iter_enumerated() {
            if let NodeKind::Lambda { body, .. } = node.kind
                && let Some(&value) = self.outer_live_in(body).first()
            {
                return Err(RcPlanError::UncapturedLambdaOuterRef {
                    region: body,
                    node: nid,
                    value,
                });
            }
        }
        Ok(())
    }

    /// Cross-checks a planner-supplied [`ModuleLiveness`] against this
    /// independent walk, rejecting missing regions or mismatched outer captures.
    pub(super) fn cross_check_liveness(&self, assumed: &ModuleLiveness) -> Result<(), RcPlanError> {
        if assumed.region_postorder.len() != self.region_postorder.len() {
            let missing = self
                .region_postorder
                .iter()
                .copied()
                .find(|rid| !assumed.region_postorder.contains(rid))
                .unwrap_or(RegionId(0));
            return Err(RcPlanError::MissingRegionPlan { region: missing });
        }
        for &rid in &self.region_postorder {
            let Some(reg) = assumed.region(rid) else {
                return Err(RcPlanError::MissingRegionPlan { region: rid });
            };
            let expected = self.outer_live_in(rid);
            if reg.outer_live_in.as_slice() != expected {
                let diff = first_sorted_diff(expected, &reg.outer_live_in);
                return Err(RcPlanError::UseAfterDrop {
                    region: rid,
                    value: diff,
                    node: None,
                });
            }
        }
        Ok(())
    }
}

fn compute_region_postorder(module: &ZirModule) -> Vec<RegionId> {
    let r_count = module.regions.len();
    let mut children: Vec<Vec<RegionId>> = vec![Vec::new(); r_count];
    let mut buf: Vec<RegionId> = Vec::new();
    for (rid, region) in module.regions.iter_enumerated() {
        for &nid in &region.nodes {
            if let Some(node) = module.nodes.get(nid) {
                buf.clear();
                push_direct_children(module, node.kind, &mut buf);
                children[rid.index()].extend(buf.iter().copied());
            }
        }
    }

    let mut postorder = Vec::with_capacity(r_count);
    let mut visited = BitSet::with_capacity(r_count);
    let mut stack: Vec<(RegionId, bool)> = Vec::new();
    for (_, func) in module.funcs.iter_enumerated() {
        if !visited.insert(func.body.index()) {
            continue;
        }
        stack.push((func.body, false));
        while let Some((rid, expanded)) = stack.pop() {
            if expanded {
                postorder.push(rid);
                continue;
            }
            stack.push((rid, true));
            for &child in children[rid.index()].iter().rev() {
                if visited.insert(child.index()) {
                    stack.push((child, false));
                }
            }
        }
    }
    postorder
}

fn collect_region_outer_refs(
    module: &ZirModule,
    rid: RegionId,
    outer_map: &DenseMap<RegionId, Vec<ValueId>>,
    seen: &mut BitSet,
    touched: &mut Vec<ValueId>,
    child_buf: &mut Vec<RegionId>,
) -> Vec<ValueId> {
    let mut outer: Vec<ValueId> = Vec::new();
    if let Some(region) = module.regions.get(rid) {
        let mut record = |vid: ValueId| {
            if let Some(def) = module.values.get(vid)
                && def.region != rid
                && seen.insert(vid.index())
            {
                touched.push(vid);
                outer.push(vid);
            }
        };
        for &res in &region.results {
            record(res);
        }
        for &nid in &region.nodes {
            for &inp in module.node_inputs(nid).unwrap_or(&[]) {
                record(inp);
            }
            if let Some(node) = module.nodes.get(nid) {
                child_buf.clear();
                push_direct_children(module, node.kind, child_buf);
                for &child in child_buf.iter() {
                    for &ov in outer_map.get(child).map_or(&[][..], Vec::as_slice) {
                        record(ov);
                    }
                }
            }
        }
    }
    outer.sort_unstable();
    for v in touched.drain(..) {
        seen.remove(v.index());
    }
    outer
}

pub(super) fn push_direct_children(module: &ZirModule, kind: NodeKind, out: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => out.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            out.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            out.push(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                out.push(arm.handler);
            }
            if let Some(def) = default_arm {
                out.push(def);
            }
        }
        _ => {}
    }
}

fn first_sorted_diff(a: &[ValueId], b: &[ValueId]) -> ValueId {
    for (&x, &y) in a.iter().zip(b.iter()) {
        if x != y {
            return x.min(y);
        }
    }
    if a.len() > b.len() {
        a[b.len()]
    } else {
        b[a.len()]
    }
}
