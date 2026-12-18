//! Canonical atomic-promotion boundary site collection shared by
//! [`crate::share_analyze`] and [`crate::share_verify`].

use zed_ds::Id;
use zed_hash::FastHashSet;

use crate::ir::{ApplyTarget, NodeId, NodeKind, PortOp, RegionId, ValueId, ZirModule};
use crate::rc_borrow::value_needs_rc;
use crate::share::{PromoteKind, PromoteSite, ShareMode, ShareRoots};
use crate::share_graph::{OUTER_REF_SLOT, RegionShareMeta, crosses_parallel_boundary};

struct PromoteCtx<'a> {
    module: &'a ZirModule,
    roots: &'a ShareRoots,
    meta: &'a RegionShareMeta,
    modes: &'a [ShareMode],
    deepest_shared_lambdas: &'a [Option<(u32, NodeId, ValueId)>],
    seen_par_outer: FastHashSet<(RegionId, ValueId)>,
    seen_lam_outer: FastHashSet<(NodeId, ValueId)>,
}

impl PromoteCtx<'_> {
    #[inline]
    fn mode(&self, v: ValueId) -> ShareMode {
        self.modes
            .get(v.index())
            .copied()
            .unwrap_or(ShareMode::Local)
    }

    #[inline]
    fn lambda_is_shared(&self, lam_nid: NodeId) -> bool {
        self.module
            .node_outputs(lam_nid)
            .and_then(|o| o.first())
            .is_some_and(|&lv| self.mode(lv).is_shared())
    }

    fn push_outer_ref(
        &mut self,
        rid: RegionId,
        node: Option<NodeId>,
        slot: u32,
        val: ValueId,
        sites: &mut Vec<PromoteSite>,
    ) {
        if !value_needs_rc(self.module, val) {
            return;
        }
        if crosses_parallel_boundary(self.module, self.meta, rid, val) {
            self.push_parallel_boundary_sites(rid, node, slot, val, sites);
        }
        if let Some((lam_nid, _lam_val)) = self.meta.deepest_shared_crossed_lambda(
            self.module,
            self.deepest_shared_lambdas,
            rid,
            val,
        ) && self.seen_lam_outer.insert((lam_nid, val))
        {
            let lam_region = self.module.nodes.get(lam_nid).map_or(rid, |n| n.region);
            sites.push(PromoteSite {
                region: lam_region,
                node: Some(lam_nid),
                slot: OUTER_REF_SLOT,
                value: val,
                kind: PromoteKind::SharedLambdaCapture,
            });
        }
    }

    fn push_parallel_boundary_sites(
        &mut self,
        rid: RegionId,
        node: Option<NodeId>,
        slot: u32,
        val: ValueId,
        sites: &mut Vec<PromoteSite>,
    ) {
        let def_par = self.module.values.get(val).and_then(|def| {
            self.meta
                .nearest_par_boundary
                .get(def.region.index())
                .copied()
                .flatten()
        });
        let mut cur = self
            .meta
            .nearest_par_boundary
            .get(rid.index())
            .copied()
            .flatten();
        let mut emitted_non_pb = false;
        while let Some(b_rid) = cur {
            if Some(b_rid) == def_par {
                break;
            }
            if let Some((owner_rid, pb_nid)) = self
                .meta
                .par_boundary_owner
                .get(b_rid.index())
                .copied()
                .flatten()
            {
                if !self.seen_par_outer.insert((b_rid, val)) {
                    break;
                }
                sites.push(PromoteSite {
                    region: owner_rid,
                    node: Some(pb_nid),
                    slot: OUTER_REF_SLOT,
                    value: val,
                    kind: PromoteKind::ParallelRegionEntry,
                });
            } else if !emitted_non_pb {
                emitted_non_pb = true;
                sites.push(PromoteSite {
                    region: rid,
                    node,
                    slot,
                    value: val,
                    kind: PromoteKind::ParallelRegionEntry,
                });
            }
            cur = self
                .meta
                .parent_par_boundary
                .get(b_rid.index())
                .copied()
                .flatten();
        }
    }

    fn push_slice(
        &self,
        rid: RegionId,
        nid: NodeId,
        base_slot: usize,
        vals: &[ValueId],
        kind: PromoteKind,
        sites: &mut Vec<PromoteSite>,
    ) {
        for (idx, &v) in vals.iter().enumerate() {
            if value_needs_rc(self.module, v) {
                sites.push(PromoteSite {
                    region: rid,
                    node: Some(nid),
                    slot: u32::try_from(base_slot + idx).unwrap_or(u32::MAX),
                    value: v,
                    kind,
                });
            }
        }
    }

    fn collect_node(&mut self, nid: NodeId, sites: &mut Vec<PromoteSite>) {
        let Some(node) = self.module.nodes.get(nid) else {
            return;
        };
        let rid = node.region;
        let inputs = self.module.node_inputs(nid).unwrap_or(&[]);

        if !matches!(node.kind, NodeKind::Return) {
            for &inp in inputs {
                self.push_outer_ref(rid, Some(nid), OUTER_REF_SLOT, inp, sites);
            }
        }
        if self.roots.parallel_nodes.contains(&nid) {
            self.push_slice(rid, nid, 0, inputs, PromoteKind::ParallelNodeInput, sites);
        }
        self.collect_node_kind(nid, rid, node.kind, inputs, sites);
    }

    fn collect_node_kind(
        &self,
        nid: NodeId,
        rid: RegionId,
        kind: NodeKind,
        inputs: &[ValueId],
        sites: &mut Vec<PromoteSite>,
    ) {
        if self.node_enters_parallel_region(kind) {
            let fwd = crate::par_fork_io::par_node_fwd_inputs(kind, inputs);
            let base = inputs.len().saturating_sub(fwd.len());
            self.push_slice(rid, nid, base, fwd, PromoteKind::ParallelRegionEntry, sites);
            return;
        }
        match kind {
            NodeKind::Lambda { .. } if self.lambda_is_shared(nid) => {
                self.push_slice(rid, nid, 0, inputs, PromoteKind::SharedLambdaCapture, sites);
            }
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            } if self
                .meta
                .func_is_parallel_entry
                .get(fid.index())
                .copied()
                .unwrap_or(false) =>
            {
                self.push_slice(rid, nid, 0, inputs, PromoteKind::ParallelFuncArg, sites);
            }
            NodeKind::PortCall {
                op: PortOp::Push | PortOp::Sync,
                ..
            } if self.roots.ports_share_values => {
                self.push_slice(
                    rid,
                    nid,
                    1,
                    inputs.get(1..).unwrap_or(&[]),
                    PromoteKind::PortChannelEscape,
                    sites,
                );
            }
            _ => {}
        }
    }

    fn node_enters_parallel_region(&self, kind: NodeKind) -> bool {
        match kind {
            NodeKind::Gamma { branches } => {
                self.any_par_branch(self.module.gamma_branches(branches))
            }
            NodeKind::ParBool {
                full_scan,
                branches,
                ..
            } => !full_scan || self.any_par_branch(self.module.par_bool_branches(branches)),
            NodeKind::ParFork {
                fork_mode,
                branches,
                ..
            }
            | NodeKind::DagSchedule {
                fork_mode,
                chunks: branches,
                ..
            } => {
                !matches!(fork_mode, crate::ir::ForkMode::Inline)
                    || self.any_par_branch(self.module.gamma_branches(branches))
            }
            NodeKind::Theta { body } => self.roots.parallel_regions.contains(&body),
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                self.roots.parallel_regions.contains(&body)
                    || self
                        .module
                        .else_arms(arms)
                        .unwrap_or(&[])
                        .iter()
                        .any(|a| self.roots.parallel_regions.contains(&a.handler))
                    || default_arm.is_some_and(|d| self.roots.parallel_regions.contains(&d))
            }
            _ => false,
        }
    }

    fn any_par_branch(&self, brs: Option<&[RegionId]>) -> bool {
        brs.unwrap_or(&[])
            .iter()
            .any(|b| self.roots.parallel_regions.contains(b))
    }
}

/// Collects the canonical sorted, deduplicated list of [`PromoteSite`] records
/// required for `module` under `roots` and `modes`.
pub(crate) fn collect_required_promote_sites(
    module: &ZirModule,
    roots: &ShareRoots,
    meta: &RegionShareMeta,
    modes: &[ShareMode],
) -> Vec<PromoteSite> {
    let deepest_shared_lambdas = meta.compute_deepest_shared_lambdas(|v| {
        modes
            .get(v.index())
            .copied()
            .is_some_and(ShareMode::is_shared)
    });
    let mut ctx = PromoteCtx {
        module,
        roots,
        meta,
        modes,
        deepest_shared_lambdas: &deepest_shared_lambdas,
        seen_par_outer: FastHashSet::default(),
        seen_lam_outer: FastHashSet::default(),
    };
    let mut sites: Vec<PromoteSite> = Vec::new();
    for (nid, _) in module.nodes.iter_enumerated() {
        ctx.collect_node(nid, &mut sites);
    }
    for (rid, region) in module.regions.iter_enumerated() {
        for (slot, &res) in region.results.iter().enumerate() {
            let slot_u32 = u32::try_from(slot).unwrap_or(u32::MAX);
            ctx.push_outer_ref(rid, None, slot_u32, res, &mut sites);
        }
    }
    sites.sort_unstable();
    sites.dedup();
    sites
}
