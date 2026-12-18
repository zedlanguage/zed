//! Dense arena compaction and handle remapping for [`crate::tree_shake`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_intern::Interner;

use crate::error::ZirError;
use crate::facts::AliasClass;
use crate::ir::{
    ApplyTarget, ConstId, ElseArm, FuncDef, IdSpan, Node, NodeKind, Region, RegionId, ValueDef,
    ValueId, ValueOrigin, ZirModule,
};

use super::meta::{remap_dag_schedules, remap_metadata_and_plans};
use super::tables::{ConstValRef, RemapTables};
use super::{Reachability, TreeShakeStats};

/// Rebuilds a strictly compact [`ZirModule`] containing only entities marked
/// live in `reach`, remapping all arenas, flat pools, edge facts, and plans.
pub(super) fn rebuild_shaken_module(
    module: &ZirModule,
    reach: &Reachability,
    interner: &Interner,
) -> Result<(ZirModule, TreeShakeStats), ZirError> {
    let mut maps = RemapTables::build(module, reach)?;
    let mut shaken = ZirModule::new();
    shaken.entry = module.entry.and_then(|e| maps.funcs[e.index()]);

    let (dag_schedules, dag_remap) = remap_dag_schedules(module, &maps)?;
    shaken.dag_schedules = dag_schedules;
    maps.dag_schedules = dag_remap;

    rebuild_funcs(module, &maps, &mut shaken);
    rebuild_regions(module, &maps, &mut shaken)?;
    rebuild_nodes(module, &maps, &mut shaken)?;
    rebuild_values_and_facts(module, &maps, &mut shaken)?;
    remap_metadata_and_plans(module, &maps, interner, &mut shaken)?;

    let funcs_before = module.funcs.len();
    let funcs_after = shaken.funcs.len();
    let stats = TreeShakeStats {
        funcs_before,
        funcs_after,
        funcs_removed: funcs_before.saturating_sub(funcs_after),
        regions_removed: module.regions.len().saturating_sub(shaken.regions.len()),
        nodes_removed: module.nodes.len().saturating_sub(shaken.nodes.len()),
        func_remap: maps.funcs,
    };
    Ok((shaken, stats))
}

fn rebuild_funcs(module: &ZirModule, maps: &RemapTables, shaken: &mut ZirModule) {
    for (fid, fdef) in module.funcs.iter_enumerated() {
        if maps.funcs[fid.index()].is_none() {
            continue;
        }
        // `shaken.funcs` is a strict subset of `module.funcs`, so `try_push` cannot overflow `u32`.
        let _ = shaken.funcs.try_push(FuncDef {
            name: fdef.name,
            body: maps.live_region(fdef.body),
            exported: fdef.exported,
            span: fdef.span,
        });
    }
}

fn rebuild_regions(
    module: &ZirModule,
    maps: &RemapTables,
    shaken: &mut ZirModule,
) -> Result<(), ZirError> {
    for (rid, reg) in module.regions.iter_enumerated() {
        if maps.regions[rid.index()].is_none() {
            continue;
        }
        let mut params = Vec::with_capacity(reg.params.len());
        for &vid in &reg.params {
            params.push(maps.remap_value(vid)?);
        }
        let mut nodes = Vec::with_capacity(reg.nodes.len());
        for &nid in &reg.nodes {
            if let Some(new_nid) = maps.nodes.get(nid.index()).copied().flatten() {
                nodes.push(new_nid);
            }
        }
        let mut results = Vec::with_capacity(reg.results.len());
        for &vid in &reg.results {
            results.push(maps.remap_value(vid)?);
        }
        let _ = shaken.regions.try_push(Region {
            kind: reg.kind,
            params,
            nodes,
            results,
        });
    }
    Ok(())
}

struct ConstDedup<'a> {
    by_cid: Vec<Option<ConstId>>,
    by_val: FastHashMap<ConstValRef<'a>, ConstId>,
}

impl<'a> ConstDedup<'a> {
    fn new(const_count: usize) -> Self {
        Self {
            by_cid: vec![None; const_count],
            by_val: FastHashMap::default(),
        }
    }

    fn remap_or_insert(
        &mut self,
        module: &'a ZirModule,
        cid: ConstId,
        shaken: &mut ZirModule,
    ) -> Result<ConstId, ZirError> {
        let val = module.consts.get(cid).ok_or(ZirError::ConstOutOfBounds {
            constant: cid,
            count: module.consts.len(),
        })?;
        if let Some(existing) = self.by_cid[cid.index()] {
            return Ok(existing);
        }
        if let Some(&dedup_cid) = self.by_val.get(&ConstValRef(val)) {
            self.by_cid[cid.index()] = Some(dedup_cid);
            return Ok(dedup_cid);
        }
        let new_cid = ConstId(u32::try_from(shaken.consts.len()).unwrap_or(u32::MAX));
        let _ = shaken.consts.try_push(val.clone());
        self.by_cid[cid.index()] = Some(new_cid);
        self.by_val.insert(ConstValRef(val), new_cid);
        Ok(new_cid)
    }
}

fn rebuild_nodes(
    module: &ZirModule,
    maps: &RemapTables,
    shaken: &mut ZirModule,
) -> Result<(), ZirError> {
    let mut const_dedup = ConstDedup::new(module.consts.len());
    for (nid, node) in module.nodes.iter_enumerated() {
        if maps.nodes[nid.index()].is_none() {
            continue;
        }
        let region = maps.remap_region(node.region)?;
        let inputs = copy_value_span(module, node.inputs, maps, &mut shaken.value_pool)?;
        let outputs = copy_value_span(module, node.outputs, maps, &mut shaken.value_pool)?;
        let kind = remap_node_kind(module, node.kind, maps, &mut const_dedup, shaken)?;
        let _ = shaken.nodes.try_push(Node {
            region,
            kind,
            inputs,
            outputs,
        });
        shaken.node_spans.push(module.node_spans[nid.index()]);
    }
    Ok(())
}

fn remap_node_kind<'a>(
    module: &'a ZirModule,
    kind: NodeKind,
    maps: &RemapTables,
    const_dedup: &mut ConstDedup<'a>,
    shaken: &mut ZirModule,
) -> Result<NodeKind, ZirError> {
    match kind {
        NodeKind::Const(cid) => Ok(NodeKind::Const(
            const_dedup.remap_or_insert(module, cid, shaken)?,
        )),
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => Ok(NodeKind::Apply {
            target: ApplyTarget::Direct(maps.live_func(fid)),
        }),
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => Ok(NodeKind::Lambda {
            body: maps.live_region(body),
            param_count,
            result_count,
        }),
        NodeKind::Theta { body } => Ok(NodeKind::Theta {
            body: maps.live_region(body),
        }),
        NodeKind::Gamma { branches } => Ok(NodeKind::Gamma {
            branches: copy_live_region_span(module, branches, maps, &mut shaken.region_pool),
        }),
        NodeKind::ParBool {
            op,
            full_scan,
            branches,
        } => Ok(NodeKind::ParBool {
            op,
            full_scan,
            branches: copy_live_region_span(module, branches, maps, &mut shaken.region_pool),
        }),
        NodeKind::ParFork {
            join_mode,
            fork_mode,
            spec_arm_mask,
            branches,
        } => Ok(NodeKind::ParFork {
            join_mode,
            fork_mode,
            spec_arm_mask,
            branches: copy_live_region_span(module, branches, maps, &mut shaken.region_pool),
        }),
        NodeKind::DagSchedule {
            fork_mode,
            chunks,
            schedule_idx,
        } => remap_dag_schedule_kind(module, fork_mode, chunks, schedule_idx, maps, shaken),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => Ok(remap_else_handle(
            module,
            body,
            arms,
            default_arm,
            maps,
            shaken,
        )),
        NodeKind::Prim(_)
        | NodeKind::Apply {
            target: ApplyTarget::Indirect,
        }
        | NodeKind::PortCall { .. }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => Ok(kind),
    }
}

fn remap_dag_schedule_kind(
    module: &ZirModule,
    fork_mode: crate::ForkMode,
    chunks: IdSpan,
    schedule_idx: u32,
    maps: &RemapTables,
    shaken: &mut ZirModule,
) -> Result<NodeKind, ZirError> {
    let new_idx = maps
        .dag_schedules
        .get(schedule_idx as usize)
        .copied()
        .flatten()
        .ok_or_else(|| ZirError::InvalidAttachedPlan {
            kind: "dag_schedule",
            index: schedule_idx as usize,
            detail: "DagSchedule schedule_idx unmapped or out of bounds".to_owned(),
        })?;
    Ok(NodeKind::DagSchedule {
        fork_mode,
        chunks: copy_live_region_span(module, chunks, maps, &mut shaken.region_pool),
        schedule_idx: new_idx,
    })
}

fn remap_else_handle(
    module: &ZirModule,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    maps: &RemapTables,
    shaken: &mut ZirModule,
) -> NodeKind {
    let new_body = maps.live_region(body);
    let new_default = default_arm.map(|r| maps.live_region(r));
    let arm_slice = module.else_arms(arms).unwrap_or(&[]);
    let start = u32::try_from(shaken.else_arm_pool.len()).unwrap_or(u32::MAX);
    for arm in arm_slice {
        shaken.else_arm_pool.push(ElseArm {
            atom: arm.atom,
            handler: maps.live_region(arm.handler),
        });
    }
    let len = u32::try_from(arm_slice.len()).unwrap_or(u32::MAX);
    NodeKind::ElseHandle {
        body: new_body,
        arms: IdSpan::new(start, len),
        default_arm: new_default,
    }
}

fn copy_value_span(
    module: &ZirModule,
    span: IdSpan,
    maps: &RemapTables,
    dst_pool: &mut Vec<ValueId>,
) -> Result<IdSpan, ZirError> {
    let range =
        span.checked_range(module.value_pool.len())
            .ok_or(ZirError::PoolRangeOutOfBounds {
                pool: "value_pool",
                start: span.start,
                len: span.len,
                pool_len: module.value_pool.len(),
            })?;
    let slice = &module.value_pool[range];
    let start = u32::try_from(dst_pool.len()).unwrap_or(u32::MAX);
    for &vid in slice {
        dst_pool.push(maps.remap_value(vid)?);
    }
    let len = u32::try_from(slice.len()).unwrap_or(u32::MAX);
    Ok(IdSpan::new(start, len))
}

fn copy_live_region_span(
    module: &ZirModule,
    span: IdSpan,
    maps: &RemapTables,
    dst_pool: &mut Vec<RegionId>,
) -> IdSpan {
    let slice = module.gamma_branches(span).unwrap_or(&[]);
    let start = u32::try_from(dst_pool.len()).unwrap_or(u32::MAX);
    for &rid in slice {
        dst_pool.push(maps.live_region(rid));
    }
    let len = u32::try_from(slice.len()).unwrap_or(u32::MAX);
    IdSpan::new(start, len)
}

fn rebuild_values_and_facts(
    module: &ZirModule,
    maps: &RemapTables,
    shaken: &mut ZirModule,
) -> Result<(), ZirError> {
    for (vid, def) in module.values.iter_enumerated() {
        if maps.values[vid.index()].is_none() {
            continue;
        }
        let region = maps.live_region(def.region);
        let origin = match def.origin {
            ValueOrigin::RegionParam { region: r, index } => ValueOrigin::RegionParam {
                region: maps.remap_region(r)?,
                index,
            },
            ValueOrigin::NodeOutput { node, index } => ValueOrigin::NodeOutput {
                node: maps.live_node(node),
                index,
            },
        };
        let _ = shaken.values.try_push(ValueDef {
            region,
            origin,
            name: def.name,
        });
        let mut fact = module.edge_facts[vid.index()].clone();
        if let AliasClass::Region(old_rid) = fact.alias {
            if old_rid.index() >= module.regions.len() {
                return Err(ZirError::RegionOutOfBounds {
                    region: old_rid,
                    count: module.regions.len(),
                });
            }
            let Some(new_rid) = maps.regions[old_rid.index()] else {
                return Err(ZirError::InvalidEdgeFact {
                    value: vid,
                    reason: "AliasClass::Region references unreachable region",
                });
            };
            fact.alias = AliasClass::Region(new_rid);
        }
        shaken.edge_facts.push(fact);
    }
    Ok(())
}
