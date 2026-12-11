//! Iterative `O((V + E) log V)` structural, acyclicity, arity, and dominance validator.
//!
//! Every handle (`RegionId`, `NodeId`, `ValueId`, `FuncId`, `ConstId`) and every
//! flat pool [`crate::IdSpan`] is bounds-checked before indexing. Intra-region
//! acyclicity is verified with [`zed_ds::topo_sort`], region-tree containment
//! with [`zed_ds::Dominators`], and lexical value dominance in `O(1)` via an
//! iterative Euler tour over the region/node hierarchy.

mod repr;

use zed_ds::{BitSet, Id};
use zed_hash::FastHashSet;

use crate::ddg_validate::{check_attached_plans, check_ddg_ranks};
use crate::error::ZirError;
use crate::facts::{AliasClass, ZirType};
use crate::ir::{
    ApplyTarget, IdSpan, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ValueOrigin,
    ZirModule,
};
use crate::keypath_hash::validate_keypath_entry;
use crate::remap_emit::validate_remap_entry;
use crate::validate_arity::validate_all_arities;
pub use crate::validate_ports::consume::{
    ConsumeViolation, ConsumeViolationKind, MustConsumeSpec, validate_must_consume,
};
use crate::validate_ports::validate_port_linearity;
use crate::validate_scope::{
    build_region_dominators, check_dominance_and_scoping, check_intra_region_acyclicity,
};

/// Validates `module` completely without native recursion.
///
/// Checks parallel table lengths, arena and pool bounds, edge-fact invariants,
/// strict region-tree ownership, all RVSDG node/region arities, required remap
/// descriptors, linear port-state discipline, intra-region acyclicity via
/// [`zed_ds::topo_sort`], and strict lexical dominance/scoping.
pub fn validate_module(module: &ZirModule) -> Result<(), ZirError> {
    check_tables_and_facts(module)?;
    check_arena_bounds_and_ownership(module)?;
    let (dom, root_regions) = build_region_dominators(module)?;
    validate_all_arities(module)?;
    repr::check_boundary_reprs(module)?;
    check_required_remap_descriptors(module)?;
    let region_orders = check_intra_region_acyclicity(module, &dom)?;
    validate_port_linearity(module)?;
    check_dominance_and_scoping(module, &dom, &root_regions, &region_orders)
}

fn check_tables_and_facts(module: &ZirModule) -> Result<(), ZirError> {
    if module.edge_facts.len() != module.values.len() {
        return Err(ZirError::EdgeFactTableMismatch {
            values: module.values.len(),
            facts: module.edge_facts.len(),
        });
    }
    if module.node_spans.len() != module.nodes.len() {
        return Err(ZirError::NodeSpanTableMismatch {
            nodes: module.nodes.len(),
            spans: module.node_spans.len(),
        });
    }
    if let Some(entry) = module.entry
        && entry.index() >= module.funcs.len()
    {
        return Err(ZirError::FuncOutOfBounds {
            func: entry,
            count: module.funcs.len(),
        });
    }
    for (idx, fact) in module.edge_facts.iter().enumerate() {
        let vid = ValueId(u32::try_from(idx).unwrap_or(u32::MAX));
        if let AliasClass::Region(rid) = fact.alias
            && rid.index() >= module.regions.len()
        {
            return Err(ZirError::RegionOutOfBounds {
                region: rid,
                count: module.regions.len(),
            });
        }
        if let Some(dom) = &fact.domain {
            if let Some(interval) = &dom.interval
                && interval.is_inverted()
                && !dom.is_bottom
            {
                return Err(ZirError::InvalidEdgeFact {
                    value: vid,
                    reason: "inverted integer interval on non-bottom domain",
                });
            }
            if let Some(cong) = &dom.congruence
                && !cong.is_valid()
            {
                return Err(ZirError::InvalidEdgeFact {
                    value: vid,
                    reason: "invalid congruence modulus or remainder",
                });
            }
            if let Some(vals) = &dom.finite_set {
                for pair in vals.windows(2) {
                    if pair[0] >= pair[1] {
                        return Err(ZirError::InvalidEdgeFact {
                            value: vid,
                            reason: "finite_set must be strictly ascending without duplicates",
                        });
                    }
                }
            }
        }
        check_type_well_formed(vid, &fact.ty)?;
    }
    check_keypath_table(module)?;
    check_remap_table(module)?;
    let rank_by_val = check_ddg_ranks(module)?;
    crate::intrinsics_tiers::validate_intrinsics_metadata(module)?;
    crate::ffi_meta::validate_ffi_metadata(module)?;
    crate::linalg_ad_meta::validate_linalg_ad_metadata(module)?;
    check_attached_plans(module, &rank_by_val)
}

fn check_type_well_formed(vid: ValueId, root: &ZirType) -> Result<(), ZirError> {
    if matches!(
        root,
        ZirType::Unknown
            | ZirType::Unit
            | ZirType::Bool
            | ZirType::Int
            | ZirType::Rat
            | ZirType::F64
            | ZirType::F32
            | ZirType::Str
            | ZirType::Bytes
            | ZirType::Atom(_)
            | ZirType::State(_)
    ) {
        return Ok(());
    }
    let mut stack = vec![root];
    while let Some(ty) = stack.pop() {
        match ty {
            ZirType::Record(fields) => {
                if fields.len() > 1 {
                    let mut seen = FastHashSet::default();
                    seen.reserve(fields.len());
                    for (sym, fty) in fields {
                        if !seen.insert(*sym) {
                            return Err(ZirError::InvalidEdgeFact {
                                value: vid,
                                reason: "record type contains duplicate field name",
                            });
                        }
                        stack.push(fty);
                    }
                } else if let Some((_, fty)) = fields.first() {
                    stack.push(fty);
                }
            }
            ZirType::Tuple(items) | ZirType::Union(items) => stack.extend(items.iter()),
            ZirType::Array(elem) | ZirType::Set(elem) | ZirType::Range(elem) => stack.push(elem),
            ZirType::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            ZirType::Function { params, results } => {
                stack.extend(params.iter());
                stack.extend(results.iter());
            }
            ZirType::Unknown
            | ZirType::Unit
            | ZirType::Bool
            | ZirType::Int
            | ZirType::Rat
            | ZirType::F64
            | ZirType::F32
            | ZirType::Str
            | ZirType::Bytes
            | ZirType::Atom(_)
            | ZirType::State(_) => {}
        }
    }
    Ok(())
}

fn check_required_remap_descriptors(module: &ZirModule) -> Result<(), ZirError> {
    let mut has_remap = BitSet::with_capacity(module.nodes.len());
    for info in &module.remaps {
        has_remap.insert(info.node.index());
    }
    for (nid, node) in module.nodes.iter_enumerated() {
        let needs_remap = matches!(
            node.kind,
            NodeKind::Prim(PrimOp::Reindex | PrimOp::Group | PrimOp::Discard | PrimOp::Classes)
        );
        if needs_remap && !has_remap.contains(nid.index()) {
            return Err(ZirError::InvalidRemap {
                node: nid,
                reason: "remap primitive requires NodeRemapInfo metadata",
            });
        }
    }
    Ok(())
}

fn check_remap_table(module: &ZirModule) -> Result<(), ZirError> {
    if module.remaps.is_empty() {
        return Ok(());
    }
    let mut seen = BitSet::with_capacity(module.nodes.len());
    for info in &module.remaps {
        validate_remap_entry(module, info)?;
        if !seen.insert(info.node.index()) {
            return Err(ZirError::InvalidRemap {
                node: info.node,
                reason: "duplicate remap metadata on node",
            });
        }
    }
    Ok(())
}

fn check_keypath_table(module: &ZirModule) -> Result<(), ZirError> {
    if module.keypaths.is_empty() {
        return Ok(());
    }
    let count = module.values.len();
    let mut seen = BitSet::with_capacity(count);
    for kp in &module.keypaths {
        validate_keypath_entry(kp, count)?;
        if !seen.insert(kp.value.index()) {
            return Err(ZirError::InvalidKeyPath {
                value: kp.value,
                reason: "duplicate keypath annotation on value",
            });
        }
    }
    Ok(())
}

fn check_arena_bounds_and_ownership(module: &ZirModule) -> Result<(), ZirError> {
    let mut owned_nodes = BitSet::with_capacity(module.nodes.len());
    for (rid, region) in module.regions.iter_enumerated() {
        for (p_idx, &vid) in region.params.iter().enumerate() {
            let def = get_value(module, vid)?;
            let expected_origin = ValueOrigin::RegionParam {
                region: rid,
                index: u32::try_from(p_idx).unwrap_or(u32::MAX),
            };
            if def.region != rid || def.origin != expected_origin {
                return Err(ZirError::ValueOriginMismatch {
                    value: vid,
                    region: rid,
                });
            }
        }
        for &nid in &region.nodes {
            check_region_node_bounds(module, rid, nid, &mut owned_nodes)?;
        }
        for &res in &region.results {
            let _ = get_value(module, res)?;
        }
    }
    for (nid, node) in module.nodes.iter_enumerated() {
        if !owned_nodes.contains(nid.index()) {
            if node.region.index() >= module.regions.len() {
                return Err(ZirError::RegionOutOfBounds {
                    region: node.region,
                    count: module.regions.len(),
                });
            }
            return Err(ZirError::OrphanNode {
                node: nid,
                region: node.region,
            });
        }
    }
    check_all_value_defs_match(module)
}

fn check_region_node_bounds(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    owned_nodes: &mut BitSet,
) -> Result<(), ZirError> {
    let node = get_node(module, nid)?;
    if !owned_nodes.insert(nid.index()) {
        return Err(ZirError::DuplicateNodeOwnership { node: nid });
    }
    if node.region != rid {
        return Err(ZirError::NodeRegionMismatch {
            node: nid,
            expected: rid,
            got: node.region,
        });
    }
    for &inp in check_value_span(module, node.inputs)? {
        let _ = get_value(module, inp)?;
    }
    for (o_idx, &out_vid) in check_value_span(module, node.outputs)?.iter().enumerate() {
        let def = get_value(module, out_vid)?;
        let expected_origin = ValueOrigin::NodeOutput {
            node: nid,
            index: u32::try_from(o_idx).unwrap_or(u32::MAX),
        };
        if def.region != rid || def.origin != expected_origin {
            return Err(ZirError::ValueOriginMismatch {
                value: out_vid,
                region: rid,
            });
        }
    }
    check_node_kind_handles(module, node.kind)
}

fn check_all_value_defs_match(module: &ZirModule) -> Result<(), ZirError> {
    for (vid, def) in module.values.iter_enumerated() {
        let reg = get_region(module, def.region)?;
        match def.origin {
            ValueOrigin::RegionParam { region, index } => {
                if region != def.region || reg.params.get(index as usize) != Some(&vid) {
                    return Err(ZirError::ValueOriginMismatch {
                        value: vid,
                        region: def.region,
                    });
                }
            }
            ValueOrigin::NodeOutput { node, index } => {
                let n = get_node(module, node)?;
                let outs = check_value_span(module, n.outputs)?;
                if n.region != def.region || outs.get(index as usize) != Some(&vid) {
                    return Err(ZirError::ValueOriginMismatch {
                        value: vid,
                        region: def.region,
                    });
                }
            }
        }
    }
    Ok(())
}

fn check_node_kind_handles(module: &ZirModule, kind: NodeKind) -> Result<(), ZirError> {
    match kind {
        NodeKind::Const(cid) => {
            if cid.index() >= module.consts.len() {
                return Err(ZirError::ConstOutOfBounds {
                    constant: cid,
                    count: module.consts.len(),
                });
            }
        }
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => {
            if fid.index() >= module.funcs.len() {
                return Err(ZirError::FuncOutOfBounds {
                    func: fid,
                    count: module.funcs.len(),
                });
            }
        }
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => {
            let _ = get_region(module, body)?;
        }
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            let slice = module
                .gamma_branches(branches)
                .ok_or(ZirError::PoolRangeOutOfBounds {
                    pool: "region_pool",
                    start: branches.start,
                    len: branches.len,
                    pool_len: module.region_pool.len(),
                })?;
            for &br in slice {
                let _ = get_region(module, br)?;
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let _ = get_region(module, body)?;
            let slice = module
                .else_arms(arms)
                .ok_or(ZirError::PoolRangeOutOfBounds {
                    pool: "else_arm_pool",
                    start: arms.start,
                    len: arms.len,
                    pool_len: module.else_arm_pool.len(),
                })?;
            for arm in slice {
                let _ = get_region(module, arm.handler)?;
            }
            if let Some(def) = default_arm {
                let _ = get_region(module, def)?;
            }
        }
        NodeKind::Prim(_)
        | NodeKind::Apply {
            target: ApplyTarget::Indirect,
        }
        | NodeKind::PortCall { .. }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => {}
    }
    Ok(())
}

pub(crate) fn for_each_child_region(
    module: &ZirModule,
    kind: NodeKind,
    mut f: impl FnMut(RegionId, RegionKind) -> Result<(), ZirError>,
) -> Result<(), ZirError> {
    match kind {
        NodeKind::Lambda { body, .. } => f(body, RegionKind::Lambda),
        NodeKind::Theta { body } => f(body, RegionKind::ThetaBody),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            let child_kind = match kind {
                NodeKind::Gamma { .. } => RegionKind::GammaBranch,
                NodeKind::ParBool { .. } => RegionKind::ParBoolBranch,
                NodeKind::ParFork { .. } => RegionKind::ParForkBranch,
                _ => RegionKind::DagChunk,
            };
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                f(br, child_kind)?;
            }
            Ok(())
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            f(body, RegionKind::ElseBody)?;
            if let Some(slice) = module.else_arms(arms) {
                for arm in slice {
                    f(arm.handler, RegionKind::ElseHandler)?;
                }
            }
            if let Some(def) = default_arm {
                f(def, RegionKind::ElseHandler)?;
            }
            Ok(())
        }
        NodeKind::Const(_)
        | NodeKind::Prim(_)
        | NodeKind::Apply { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => Ok(()),
    }
}

fn check_value_span(module: &ZirModule, span: IdSpan) -> Result<&[ValueId], ZirError> {
    let range =
        span.checked_range(module.value_pool.len())
            .ok_or(ZirError::PoolRangeOutOfBounds {
                pool: "value_pool",
                start: span.start,
                len: span.len,
                pool_len: module.value_pool.len(),
            })?;
    Ok(&module.value_pool[range])
}

fn get_region(module: &ZirModule, rid: RegionId) -> Result<&crate::ir::Region, ZirError> {
    module.regions.get(rid).ok_or(ZirError::RegionOutOfBounds {
        region: rid,
        count: module.regions.len(),
    })
}

fn get_node(module: &ZirModule, nid: NodeId) -> Result<&crate::ir::Node, ZirError> {
    module.nodes.get(nid).ok_or(ZirError::NodeOutOfBounds {
        node: nid,
        count: module.nodes.len(),
    })
}

fn get_value(module: &ZirModule, vid: ValueId) -> Result<&crate::ir::ValueDef, ZirError> {
    module.values.get(vid).ok_or(ZirError::ValueOutOfBounds {
        value: vid,
        count: module.values.len(),
    })
}
