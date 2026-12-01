//! Canonical atomic-promotion boundary site collection shared by
//! [`crate::share_analyze`] and [`crate::share_verify`].

use zed_ds::Id;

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
        &self,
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
            sites.push(PromoteSite {
                region: rid,
                node,
                slot,
                value: val,
                kind: PromoteKind::ParallelRegionEntry,
            });
        }
        if self
            .meta
            .deepest_shared_crossed_lambda(self.module, self.deepest_shared_lambdas, rid, val)
            .is_some()
        {
            sites.push(PromoteSite {
                region: rid,
                node,
                slot,
                value: val,
                kind: PromoteKind::SharedLambdaCapture,
            });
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

    fn collect_node(&self, nid: NodeId, sites: &mut Vec<PromoteSite>) {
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
        match kind {
            NodeKind::Gamma { branches } => {
                let enters_par = self
                    .module
                    .gamma_branches(branches)
                    .unwrap_or(&[])
                    .iter()
                    .any(|b| self.roots.parallel_regions.contains(b));
                if enters_par {
                    let fwd = inputs.get(1..).unwrap_or(&[]);
                    self.push_slice(rid, nid, 1, fwd, PromoteKind::ParallelRegionEntry, sites);
                }
            }
            NodeKind::Theta { body } if self.roots.parallel_regions.contains(&body) => {
                self.push_slice(rid, nid, 0, inputs, PromoteKind::ParallelRegionEntry, sites);
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                let enters_par = self.roots.parallel_regions.contains(&body)
                    || self
                        .module
                        .else_arms(arms)
                        .unwrap_or(&[])
                        .iter()
                        .any(|a| self.roots.parallel_regions.contains(&a.handler))
                    || default_arm.is_some_and(|d| self.roots.parallel_regions.contains(&d));
                if enters_par {
                    self.push_slice(rid, nid, 0, inputs, PromoteKind::ParallelRegionEntry, sites);
                }
            }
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
                let payload = inputs.get(1..).unwrap_or(&[]);
                self.push_slice(rid, nid, 1, payload, PromoteKind::PortChannelEscape, sites);
            }
            _ => {}
        }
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
    let ctx = PromoteCtx {
        module,
        roots,
        meta,
        modes,
        deepest_shared_lambdas: &deepest_shared_lambdas,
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
