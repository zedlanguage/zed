//! Stack-resident synthetic-object origin tracking for `UMP-1B` (`ssa_ump_elide`).
//!
//! Ensures Cranelift stack-allocated objects (`STACK_UNIQ_RC`, frame-callable lambdas,
//! `ssa_fast_loop_stack` arrays) are never lowered to `zed_rt_drop_unique` or elided
//! heap CoW checks, even after flowing through `Theta`, `Gamma`, `ElseHandle`,
//! `RecordMake` -> `RecordGet`, `ArrayPush`/`ArraySet`, or `LoadParam`.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::ssa_lower_frame::FrameLowerIndex;

/// Maps a child region to the enclosing node and parameter-to-input index mapping.
#[derive(Clone, Copy)]
enum RegionParamParent {
    /// `Theta { body }` and `ElseHandle { body }`: param `i` maps to `inputs[i]`.
    Direct(NodeId),
    /// `Gamma { branches }`: param `i` maps to `inputs[i + 1]` (skipping predicate).
    GammaBranch(NodeId),
    /// `ElseHandle { arms, default_arm }`: param `0` is failure atom; `i >= 1` -> `inputs[i - 1]`.
    ElseHandler(NodeId),
}

/// Tracks frame-callable and function-local stack-resident values across regions.
#[derive(Default)]
pub(super) struct StackOriginTracker {
    pub(super) frame_excluded: FastHashSet<ValueId>,
    func_stack_excluded: FastHashSet<ValueId>,
    region_parents: FastHashMap<RegionId, RegionParamParent>,
}

impl StackOriginTracker {
    pub(super) fn build(zir: &ZirModule, frame_index: &FrameLowerIndex) -> Self {
        let mut frame_excluded = FastHashSet::default();
        let mut region_parents = FastHashMap::default();
        for (nid, node) in zir.nodes.iter_enumerated() {
            match node.kind {
                NodeKind::Lambda { .. } if frame_index.is_frame_callable(nid) => {
                    for &ov in zir.node_outputs(nid).unwrap_or(&[]) {
                        frame_excluded.insert(ov);
                    }
                }
                NodeKind::Theta { body } => {
                    region_parents.insert(body, RegionParamParent::Direct(nid));
                }
                NodeKind::Gamma { branches } => {
                    for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                        region_parents.insert(br, RegionParamParent::GammaBranch(nid));
                    }
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    region_parents.insert(body, RegionParamParent::Direct(nid));
                    for a in zir.else_arms(arms).unwrap_or(&[]) {
                        region_parents.insert(a.handler, RegionParamParent::ElseHandler(nid));
                    }
                    if let Some(dr) = default_arm {
                        region_parents.insert(dr, RegionParamParent::ElseHandler(nid));
                    }
                }
                _ => {}
            }
        }
        Self {
            frame_excluded,
            func_stack_excluded: FastHashSet::default(),
            region_parents,
        }
    }

    pub(super) fn clear_func(&mut self) {
        self.func_stack_excluded.clear();
    }

    pub(super) fn mark_func_stack_resident(&mut self, vid: ValueId) {
        self.func_stack_excluded.insert(vid);
    }

    pub(super) fn is_stack_excluded(
        &self,
        zir: &ZirModule,
        o15b_stack_uniq: &FastHashSet<ValueId>,
        vid: ValueId,
    ) -> bool {
        (!self.frame_excluded.is_empty()
            || !self.func_stack_excluded.is_empty()
            || !o15b_stack_uniq.is_empty())
            && self.may_originate_on_stack(zir, o15b_stack_uniq, vid, 8)
    }

    pub(super) fn may_originate_on_stack(
        &self,
        zir: &ZirModule,
        o15b_ex: &FastHashSet<ValueId>,
        vid: ValueId,
        depth: u8,
    ) -> bool {
        if self.frame_excluded.contains(&vid)
            || self.func_stack_excluded.contains(&vid)
            || o15b_ex.contains(&vid)
        {
            return true;
        }
        let Some(vdef) = (depth > 0).then(|| zir.values.get(vid)).flatten() else {
            return false;
        };
        let rec = |v: ValueId| self.may_originate_on_stack(zir, o15b_ex, v, depth - 1);
        let reg_res = |r: RegionId, idx: usize| {
            zir.regions
                .get(r)
                .and_then(|reg| reg.results.get(idx).copied())
                .is_some_and(rec)
        };
        match vdef.origin {
            ValueOrigin::RegionParam { index, .. } => self
                .region_param_source(zir, vdef.region, index as usize)
                .is_some_and(rec),
            ValueOrigin::NodeOutput { node: nid, index } => {
                self.node_output_on_stack(zir, nid, index as usize, &rec, &reg_res)
            }
        }
    }

    fn node_output_on_stack(
        &self,
        zir: &ZirModule,
        nid: NodeId,
        idx: usize,
        rec: &impl Fn(ValueId) -> bool,
        reg_res: &impl Fn(RegionId, usize) -> bool,
    ) -> bool {
        match zir.nodes.get(nid).map(|n| (n.region, n.kind)) {
            Some((_, NodeKind::Gamma { branches })) => zir
                .gamma_branches(branches)
                .unwrap_or(&[])
                .iter()
                .any(|&br| reg_res(br, idx)),
            Some((_, NodeKind::Theta { body })) => reg_res(body, idx + 1),
            Some((
                _,
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                },
            )) => {
                reg_res(body, idx)
                    || zir
                        .else_arms(arms)
                        .unwrap_or(&[])
                        .iter()
                        .any(|a| reg_res(a.handler, idx))
                    || default_arm.is_some_and(|dr| reg_res(dr, idx))
            }
            Some((nreg, NodeKind::LoadParam { index: pi })) => zir
                .regions
                .get(nreg)
                .and_then(|r| r.params.get(pi as usize).copied())
                .is_some_and(rec),
            Some((_, NodeKind::Prim(PrimOp::ArrayPush | PrimOp::ArraySet))) => zir
                .node_inputs(nid)
                .and_then(|ins| ins.first().copied())
                .is_some_and(rec),
            Some((_, NodeKind::Prim(PrimOp::RecordGet(_)))) => zir
                .node_inputs(nid)
                .and_then(|ins| ins.first().copied())
                .and_then(|rv| zir.values.get(rv))
                .and_then(|rd| match rd.origin {
                    ValueOrigin::NodeOutput { node: rn, .. }
                        if matches!(
                            zir.nodes.get(rn).map(|n| n.kind),
                            Some(NodeKind::Prim(PrimOp::RecordMake))
                        ) =>
                    {
                        zir.node_inputs(rn)
                    }
                    _ => None,
                })
                .is_some_and(|rins| rins.iter().copied().any(rec)),
            _ => false,
        }
    }

    fn region_param_source(&self, zir: &ZirModule, rid: RegionId, index: usize) -> Option<ValueId> {
        let &parent = self.region_parents.get(&rid)?;
        let (nid, inp_idx) = match parent {
            RegionParamParent::Direct(n) => (n, Some(index)),
            RegionParamParent::GammaBranch(n) => (n, index.checked_add(1)),
            RegionParamParent::ElseHandler(n) => (n, index.checked_sub(1)),
        };
        inp_idx.and_then(|k| zir.node_inputs(nid).and_then(|ins| ins.get(k).copied()))
    }
}
