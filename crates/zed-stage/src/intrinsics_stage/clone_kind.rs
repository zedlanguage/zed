//! Compound RVSDG node child-region extraction, constant-boolean folding, and
//! pool rebuilding helpers for [`super::clone_fn`] (`R9-04b/target-intrinsics-rust`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ConstId, ConstVal, DagChunkMeta, DagSchedulePlan, ElseArm, IdSpan, KeyPath, KeyStep, NodeId,
    NodeKind, ParForkPlan, PrimOp, RegionId, ValueDdgRank, ValueId, ValueKeyPath, ZirError,
    ZirModule, ZirType,
};

/// Pre-indexed `O(1)` lookup tables over a module's original side-tables and
/// cached boolean constants, built once per staging pass so cloning `N`
/// tier-sensitive functions remains strictly `O(V + E)` rather than `O(N^2)`.
#[derive(Default)]
pub(super) struct SideTableIndex {
    remap_by_node: FastHashMap<NodeId, usize>,
    par_fork_by_node: FastHashMap<NodeId, usize>,
    dag_by_node: FastHashMap<NodeId, usize>,
    kp_by_val: FastHashMap<ValueId, usize>,
    ddg_by_val: FastHashMap<ValueId, usize>,
    kp_seen: FastHashSet<ValueId>,
    ddg_seen: FastHashSet<ValueId>,
    bool_consts: [Option<ConstId>; 2],
}

impl SideTableIndex {
    pub(super) fn build(module: &ZirModule) -> Self {
        let mut idx = Self::default();
        for (i, r) in module.remaps.iter().enumerate() {
            idx.remap_by_node.entry(r.node).or_insert(i);
        }
        for (i, p) in module.par_fork_plans.iter().enumerate() {
            idx.par_fork_by_node.entry(p.node).or_insert(i);
        }
        for (i, d) in module.dag_schedules.iter().enumerate() {
            idx.dag_by_node.entry(d.node).or_insert(i);
        }
        for (i, kp) in module.keypaths.iter().enumerate() {
            idx.kp_by_val.entry(kp.value).or_insert(i);
            idx.kp_seen.insert(kp.value);
        }
        for (i, r) in module.ddg_ranks.iter().enumerate() {
            idx.ddg_by_val.entry(r.value).or_insert(i);
            idx.ddg_seen.insert(r.value);
        }
        for (cid, cv) in module.consts.iter_enumerated() {
            if let ConstVal::Bool(b) = *cv {
                let slot = &mut idx.bool_consts[usize::from(b)];
                if slot.is_none() {
                    *slot = Some(cid);
                }
            }
        }
        idx
    }
}

pub(super) fn cap_u32(len: usize, what: &'static str) -> Result<u32, ZirError> {
    u32::try_from(len).map_err(|_| ZirError::CapacityOverflow { what })
}

pub(super) fn push_cap<I: zed_ds::Id, T>(
    arena: &mut zed_ds::Arena<I, T>,
    val: T,
    what: &'static str,
) -> Result<I, ZirError> {
    match arena.try_push(val) {
        Ok(id) => Ok(id),
        Err(_) => Err(ZirError::CapacityOverflow { what }),
    }
}

pub(super) fn push_const_bool(
    module: &mut ZirModule,
    idx: &mut SideTableIndex,
    b: bool,
) -> Result<ConstId, ZirError> {
    if let Some(cid) = idx.bool_consts[usize::from(b)] {
        return Ok(cid);
    }
    let cid = push_cap(&mut module.consts, ConstVal::Bool(b), "consts")?;
    idx.bool_consts[usize::from(b)] = Some(cid);
    Ok(cid)
}

fn is_bool_edge(module: &ZirModule, v: ValueId) -> bool {
    module.edge_fact(v).is_some_and(|ef| ef.ty == ZirType::Bool)
}

pub(super) fn eval_const_bool_prim(
    module: &ZirModule,
    op: PrimOp,
    ins: &[ValueId],
    cbools: &FastHashMap<ValueId, bool>,
) -> Option<bool> {
    match (op, ins) {
        (PrimOp::Not, [a]) => cbools.get(a).map(|b| !*b),
        (PrimOp::And, [a, b]) => match (cbools.get(a).copied(), cbools.get(b).copied()) {
            (Some(false), Some(_)) | (Some(_), Some(false)) => Some(false),
            (Some(false), None) if is_bool_edge(module, *b) => Some(false),
            (None, Some(false)) if is_bool_edge(module, *a) => Some(false),
            (Some(true), Some(true)) => Some(true),
            _ => None,
        },
        (PrimOp::Or, [a, b]) => match (cbools.get(a).copied(), cbools.get(b).copied()) {
            (Some(true), Some(_)) | (Some(_), Some(true)) => Some(true),
            (Some(true), None) if is_bool_edge(module, *b) => Some(true),
            (None, Some(true)) if is_bool_edge(module, *a) => Some(true),
            (Some(false), Some(false)) => Some(false),
            _ => None,
        },
        _ => None,
    }
}

/// Clones node-, region-, and value-indexed side-table entries (`remaps`,
/// `par_fork_plans`, `dag_schedules`, `keypaths`, `ddg_ranks`) in strict
/// `O(|F_nodes| + |F_vals|)` time via pre-built [`SideTableIndex`].
pub(super) fn clone_side_tables(
    module: &mut ZirModule,
    idx: &mut SideTableIndex,
    cloned_nodes: &[(NodeId, NodeId)],
    region_map: &FastHashMap<RegionId, RegionId>,
    cloned_vals: &[(ValueId, ValueId)],
    val_map: &FastHashMap<ValueId, ValueId>,
) -> Result<(), ZirError> {
    clone_node_side_tables(module, idx, cloned_nodes, region_map, val_map)?;
    clone_value_side_tables(module, idx, cloned_vals, val_map);
    Ok(())
}

fn clone_node_side_tables(
    module: &mut ZirModule,
    idx: &SideTableIndex,
    cloned_nodes: &[(NodeId, NodeId)],
    region_map: &FastHashMap<RegionId, RegionId>,
    val_map: &FastHashMap<ValueId, ValueId>,
) -> Result<(), ZirError> {
    if idx.remap_by_node.is_empty() && idx.par_fork_by_node.is_empty() && idx.dag_by_node.is_empty()
    {
        return Ok(());
    }
    for &(old_nid, new_nid) in cloned_nodes {
        if let Some(&i) = idx.remap_by_node.get(&old_nid) {
            let mut cloned = module.remaps[i].clone();
            cloned.node = new_nid;
            module.remaps.push(cloned);
        }
        if let Some(&i) = idx.par_fork_by_node.get(&old_nid) {
            let plan = &module.par_fork_plans[i];
            let new_guard = plan.guard.map(|g| val_map.get(&g).copied().unwrap_or(g));
            module.par_fork_plans.push(ParForkPlan {
                node: new_nid,
                branch_quanta: plan.branch_quanta.clone(),
                guard: new_guard,
                spec_mem_headroom_pct: plan.spec_mem_headroom_pct,
                cryptosafe: plan.cryptosafe,
            });
        }
        if let Some(&i) = idx.dag_by_node.get(&old_nid) {
            let plan = module.dag_schedules[i].clone();
            let chunks = plan
                .chunks
                .iter()
                .map(|ch| DagChunkMeta {
                    region: region_map.get(&ch.region).copied().unwrap_or(ch.region),
                    quantum: ch.quantum,
                    heft_rank: ch.heft_rank,
                    lpt_rank: ch.lpt_rank,
                    heft_lane: ch.heft_lane,
                    input_sources: ch.input_sources.clone(),
                    result_count: ch.result_count,
                })
                .collect();
            let new_idx = cap_u32(module.dag_schedules.len(), "dag_schedules")?;
            module.dag_schedules.push(DagSchedulePlan {
                node: new_nid,
                fork_mode: plan.fork_mode,
                chunks,
                edges: plan.edges,
                output_sources: plan.output_sources,
            });
            if let Some(n) = module.nodes.get_mut(new_nid)
                && let NodeKind::DagSchedule {
                    ref mut schedule_idx,
                    ..
                } = n.kind
            {
                *schedule_idx = new_idx;
            }
        }
    }
    Ok(())
}

fn clone_value_side_tables(
    module: &mut ZirModule,
    idx: &mut SideTableIndex,
    cloned_vals: &[(ValueId, ValueId)],
    val_map: &FastHashMap<ValueId, ValueId>,
) {
    if idx.kp_by_val.is_empty() && idx.ddg_by_val.is_empty() {
        return;
    }
    for &(old_val, new_val) in cloned_vals {
        if let Some(&i) = idx.kp_by_val.get(&old_val)
            && idx.kp_seen.insert(new_val)
        {
            let kp = module.keypaths[i].clone();
            let new_src = kp.source.map(|s| val_map.get(&s).copied().unwrap_or(s));
            let steps: Vec<KeyStep> = kp
                .keypath
                .as_slice()
                .iter()
                .map(|st| match st {
                    KeyStep::DynamicKey(d) => {
                        KeyStep::DynamicKey(val_map.get(d).copied().unwrap_or(*d))
                    }
                    other => other.clone(),
                })
                .collect();
            module.keypaths.push(ValueKeyPath {
                value: new_val,
                source: new_src,
                transform: kp.transform,
                keypath: KeyPath::from_steps(steps),
                origin: kp.origin,
            });
        }
        if let Some(&i) = idx.ddg_by_val.get(&old_val)
            && idx.ddg_seen.insert(new_val)
        {
            let r = module.ddg_ranks[i];
            module.ddg_ranks.push(ValueDdgRank {
                value: new_val,
                source: r.source.map(|s| val_map.get(&s).copied().unwrap_or(s)),
                edge_rank: r.edge_rank,
                version_rank: r.version_rank,
            });
        }
    }
}

pub(super) fn child_regions_of(module: &ZirModule, kind: NodeKind) -> Vec<RegionId> {
    match kind {
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => module.gamma_branches(branches).unwrap_or(&[]).to_vec(),
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => vec![body],
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let mut out = vec![body];
            out.extend(
                module
                    .else_arms(arms)
                    .unwrap_or(&[])
                    .iter()
                    .map(|a| a.handler),
            );
            out.extend(default_arm);
            out
        }
        _ => Vec::new(),
    }
}

fn push_region_pool(module: &mut ZirModule, rs: &[RegionId]) -> IdSpan {
    let start = u32::try_from(module.region_pool.len()).unwrap_or(u32::MAX);
    module.region_pool.extend_from_slice(rs);
    IdSpan::new(start, u32::try_from(rs.len()).unwrap_or(u32::MAX))
}

pub(super) fn rebuild_kind_with_children(
    module: &mut ZirModule,
    kind: NodeKind,
    children: &[RegionId],
) -> NodeKind {
    match kind {
        NodeKind::Gamma { .. } => NodeKind::Gamma {
            branches: push_region_pool(module, children),
        },
        NodeKind::ParBool { op, full_scan, .. } => NodeKind::ParBool {
            op,
            full_scan,
            branches: push_region_pool(module, children),
        },
        NodeKind::ParFork {
            join_mode,
            fork_mode,
            spec_arm_mask,
            ..
        } => NodeKind::ParFork {
            join_mode,
            fork_mode,
            spec_arm_mask,
            branches: push_region_pool(module, children),
        },
        NodeKind::DagSchedule {
            fork_mode,
            schedule_idx,
            ..
        } => NodeKind::DagSchedule {
            fork_mode,
            chunks: push_region_pool(module, children),
            schedule_idx,
        },
        NodeKind::Lambda {
            param_count,
            result_count,
            ..
        } => NodeKind::Lambda {
            body: children[0],
            param_count,
            result_count,
        },
        NodeKind::Theta { .. } => NodeKind::Theta { body: children[0] },
        NodeKind::ElseHandle {
            arms, default_arm, ..
        } => {
            let old_arms = module.else_arms(arms).unwrap_or(&[]).to_vec();
            let astart = u32::try_from(module.else_arm_pool.len()).unwrap_or(u32::MAX);
            for (i, a) in old_arms.iter().enumerate() {
                module.else_arm_pool.push(ElseArm {
                    atom: a.atom,
                    handler: children[1 + i],
                });
            }
            let aspan = IdSpan::new(astart, u32::try_from(old_arms.len()).unwrap_or(u32::MAX));
            NodeKind::ElseHandle {
                body: children[0],
                arms: aspan,
                default_arm: default_arm.map(|_| children[1 + old_arms.len()]),
            }
        }
        other => other,
    }
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_zir::{ForkMode, ModuleBuilder};

    use super::*;

    #[test]
    fn const_bool_folding_and_cap_u32_overflow() {
        let mut m = ModuleBuilder::new().finish();
        let tys = [
            ZirType::Bool,
            ZirType::Bool,
            ZirType::Bool,
            ZirType::Unknown,
        ];
        for ty in tys {
            m.edge_facts.push(zed_zir::EdgeFact::typed(ty));
        }
        let (v0, v1, v2, vu) = (ValueId(0), ValueId(1), ValueId(2), ValueId(3));
        let cb = FastHashMap::from_iter([(v0, false), (v1, true)]);
        let cases: &[(PrimOp, &[ValueId], Option<bool>)] = &[
            (PrimOp::Not, &[v0], Some(true)),
            (PrimOp::And, &[v0, v2], Some(false)),
            (PrimOp::And, &[v2, v0], Some(false)),
            (PrimOp::And, &[v0, vu], None),
            (PrimOp::And, &[v1, v1], Some(true)),
            (PrimOp::And, &[v1, v2], None),
            (PrimOp::Or, &[v1, v2], Some(true)),
            (PrimOp::Or, &[v2, v1], Some(true)),
            (PrimOp::Or, &[v1, vu], None),
            (PrimOp::Or, &[v0, v0], Some(false)),
            (PrimOp::Or, &[v0, v2], None),
            (PrimOp::Add, &[v0, v1], None),
        ];
        for &(op, ins, want) in cases {
            assert_eq!(eval_const_bool_prim(&m, op, ins, &cb), want);
        }
        assert!(cap_u32(usize::MAX, "test").is_err());
    }

    fn seed_side_table_module() -> ZirModule {
        use zed_zir::{
            DdgEdgeRank as Ddg, EmptyLevelPolicy as Elp, LineageTransform as Lt, Node,
            NodeRemapInfo, OriginDescriptor, VersionRank, WorkQuantum, ZirRemapOp,
        };
        let mut m = ModuleBuilder::new().finish();
        let (n0, r0, v0, v2) = (NodeId(0), RegionId(0), ValueId(0), ValueId(2));
        let _ = (
            m.consts.try_push(ConstVal::Bool(false)),
            m.consts.try_push(ConstVal::Bool(false)),
        );
        let ds = NodeKind::DagSchedule {
            fork_mode: ForkMode::Always,
            chunks: IdSpan::EMPTY,
            schedule_idx: 0,
        };
        for _ in 0..2 {
            let _ = m.nodes.try_push(Node {
                region: r0,
                kind: ds,
                inputs: IdSpan::EMPTY,
                outputs: IdSpan::EMPTY,
            });
        }
        let q = WorkQuantum {
            work_lb_us: 1,
            work_ub_us: 2,
            depth_ub_us: 1,
            alloc_bytes_ub: 0,
            super_constant: false,
        };
        m.remaps.push(NodeRemapInfo {
            node: n0,
            op: ZirRemapOp::Group,
            cert: None,
            lineage: Lt::Preserve,
            empty_level_policy: Elp::PreserveEmpty,
            may_collide: false,
        });
        m.par_fork_plans.push(ParForkPlan {
            node: n0,
            branch_quanta: vec![q],
            guard: Some(v0),
            spec_mem_headroom_pct: 10,
            cryptosafe: false,
        });
        let ch = DagChunkMeta {
            region: r0,
            quantum: q,
            heft_rank: 1,
            lpt_rank: 1,
            heft_lane: 0,
            input_sources: Vec::new(),
            result_count: 0,
        };
        m.dag_schedules.push(DagSchedulePlan {
            node: n0,
            fork_mode: ForkMode::Always,
            chunks: vec![ch],
            edges: Vec::new(),
            output_sources: Vec::new(),
        });
        m.keypaths.push(ValueKeyPath {
            value: v0,
            source: Some(v2),
            transform: Lt::Preserve,
            keypath: KeyPath::from_steps(vec![KeyStep::DynamicKey(v2), KeyStep::Rank(0)]),
            origin: OriginDescriptor::new(None, zed_span::Span::synthetic()),
        });
        m.ddg_ranks.push(ValueDdgRank {
            value: v0,
            source: Some(v2),
            edge_rank: Ddg::Tier1Static,
            version_rank: VersionRank::new(0, 0),
        });
        m
    }

    #[test]
    fn clone_side_tables_remaps_all_entries_and_empty_tier_stage() {
        let mut interner = Interner::new();
        let mut m = seed_side_table_module();
        let mut idx = SideTableIndex::build(&m);
        assert_eq!(
            push_const_bool(&mut m, &mut idx, false).ok(),
            Some(ConstId(0))
        );
        assert!(push_const_bool(&mut m, &mut idx, true).is_ok());
        let cn = [(NodeId(0), NodeId(1))];
        let rm = FastHashMap::from_iter([(RegionId(0), RegionId(1))]);
        let cv = [(ValueId(0), ValueId(1)), (ValueId(2), ValueId(3))];
        let vm = FastHashMap::from_iter(cv);
        assert!(clone_side_tables(&mut m, &mut idx, &cn, &rm, &cv, &vm).is_ok());
        assert_eq!(m.remaps[1].node, NodeId(1));
        assert_eq!(m.par_fork_plans[1].guard, Some(ValueId(1)));
        assert_eq!(m.dag_schedules[1].chunks[0].region, RegionId(1));
        assert_eq!(m.keypaths[1].value, ValueId(1));
        assert_eq!(m.ddg_ranks[1].source, Some(ValueId(3)));
        assert!(clone_side_tables(&mut m, &mut idx, &cn, &rm, &cv, &vm).is_ok());
        assert_eq!((m.keypaths.len(), m.ddg_ranks.len()), (2, 2));
        let empty = ModuleBuilder::new().finish();
        assert!(super::super::stage_intrinsics_multi_tier(empty, &[], &mut interner).is_ok());
    }
}
