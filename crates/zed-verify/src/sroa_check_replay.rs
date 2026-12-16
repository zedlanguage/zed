//! Iterative `O(V + E + |C|)` site verification helpers for [`crate::sroa_check`].

use std::collections::{HashMap, HashSet};

use zed_ds::Id;
use zed_intern::SymId;
use zed_zir::{
    ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::inline_check_replay::{push_child_regions, type_admits_specific_atom};
use crate::sroa_check::{SroaCheckError, SroaSiteCert, SroaSiteKind, SroaSlotMap};

pub(crate) struct UseIndex {
    node_uses: Vec<Vec<NodeId>>,
    escapes_region_result: Vec<bool>,
}

impl UseIndex {
    pub(crate) fn build(module: &ZirModule) -> Self {
        let mut node_uses = vec![Vec::new(); module.values.len()];
        let mut escapes_region_result = vec![false; module.values.len()];
        for (nid, _) in module.nodes.iter_enumerated() {
            for &vid in module.node_inputs(nid).unwrap_or(&[]) {
                if let Some(slot) = node_uses.get_mut(vid.index()) {
                    slot.push(nid);
                }
            }
        }
        for (_, reg) in module.regions.iter_enumerated() {
            for &vid in &reg.results {
                if let Some(flag) = escapes_region_result.get_mut(vid.index()) {
                    *flag = true;
                }
            }
        }
        Self {
            node_uses,
            escapes_region_result,
        }
    }
}

pub(crate) fn verify_sroa_site(
    before: &ZirModule,
    after: &ZirModule,
    site: &SroaSiteCert,
    site_index: usize,
    cs_regions: &[bool],
    uses: &UseIndex,
    seen_sources: &mut [bool],
) -> Result<(), SroaCheckError> {
    check_sroa_bounds(before, after, site, site_index)?;
    let src_idx = site.source_node.index();
    if seen_sources[src_idx] {
        return Err(SroaCheckError::DuplicateSourceSite {
            source_node: site.source_node,
        });
    }
    seen_sources[src_idx] = true;
    if cs_regions[site.region.index()] {
        return Err(SroaCheckError::CryptosafeRegionViolation {
            region: site.region,
        });
    }
    check_slot_bijection(site)?;
    verify_source_layout(before, after, site)?;
    verify_slot_types(before, after, site)?;
    verify_non_escaping_and_gets(before, site, uses)?;
    verify_sroa_failure_atoms(after, site)
}

fn check_sroa_bounds(
    before: &ZirModule,
    after: &ZirModule,
    site: &SroaSiteCert,
    site_index: usize,
) -> Result<(), SroaCheckError> {
    let ok = site.region.index() < before.regions.len()
        && site.source_node.index() < before.nodes.len()
        && site.record_value.index() < before.values.len()
        && site.slots.iter().all(|s| {
            s.orig_value.index() < before.values.len()
                && s.scalar_value.index() < after.values.len()
        })
        && site.folded_gets.iter().all(|fg| {
            fg.get_node.index() < before.nodes.len()
                && fg.folded_value.index() < after.values.len()
                && (fg.slot_index as usize) < site.slots.len()
        });
    if !ok {
        return Err(SroaCheckError::InvalidSiteId { site_index });
    }
    Ok(())
}

fn check_slot_bijection(site: &SroaSiteCert) -> Result<(), SroaCheckError> {
    if site.slots.is_empty() {
        return Err(SroaCheckError::EmptySlotMapping {
            source_node: site.source_node,
        });
    }
    let k = site.slots.len();
    let mut seen_idx = vec![false; k];
    let mut seen_syms = HashSet::with_capacity(k);
    let mut seen_scalars = HashSet::with_capacity(k);
    for slot in &site.slots {
        let fi = slot.field_index as usize;
        if fi >= k
            || seen_idx[fi]
            || !seen_syms.insert(slot.field_sym)
            || !seen_scalars.insert(slot.scalar_value)
        {
            return Err(SroaCheckError::NonBijectiveSlotMapping {
                source_node: site.source_node,
            });
        }
        seen_idx[fi] = true;
    }
    Ok(())
}

fn verify_source_layout(
    before: &ZirModule,
    after: &ZirModule,
    site: &SroaSiteCert,
) -> Result<(), SroaCheckError> {
    let src = &before.nodes.as_slice()[site.source_node.index()];
    let outs = before.node_outputs(site.source_node).unwrap_or(&[]);
    if src.region != site.region || !outs.contains(&site.record_value) {
        return Err(SroaCheckError::SourceKindMismatch {
            source_node: site.source_node,
        });
    }
    match site.kind {
        SroaSiteKind::DirectRecordMake => {
            if src.kind != NodeKind::Prim(PrimOp::RecordMake) {
                return Err(SroaCheckError::SourceKindMismatch {
                    source_node: site.source_node,
                });
            }
            verify_record_make_fields(before, site.source_node, &site.slots)
        }
        SroaSiteKind::GammaRecordSplit => verify_gamma_source(before, after, site, src.kind),
        SroaSiteKind::ThetaRecordState => verify_theta_source(before, site, src.kind),
    }
}

fn verify_gamma_source(
    before: &ZirModule,
    after: &ZirModule,
    site: &SroaSiteCert,
    kind: NodeKind,
) -> Result<(), SroaCheckError> {
    let NodeKind::Gamma { branches } = kind else {
        return Err(SroaCheckError::SourceKindMismatch {
            source_node: site.source_node,
        });
    };
    let brs = before.gamma_branches(branches).unwrap_or(&[]);
    for &br in brs {
        let res = before
            .regions
            .get(br)
            .and_then(|r| r.results.first().copied());
        let Some(make_nid) = res.and_then(|v| value_producer_node(before, v)) else {
            return Err(SroaCheckError::SourceKindMismatch {
                source_node: site.source_node,
            });
        };
        verify_record_make_syms(before, site.source_node, make_nid, &site.slots)?;
    }
    if let Some(after_node) = after.nodes.get(site.source_node)
        && !matches!(after_node.kind, NodeKind::Gamma { .. })
    {
        return Err(SroaCheckError::SourceKindMismatch {
            source_node: site.source_node,
        });
    }
    Ok(())
}

fn verify_theta_source(
    before: &ZirModule,
    site: &SroaSiteCert,
    kind: NodeKind,
) -> Result<(), SroaCheckError> {
    if !matches!(kind, NodeKind::Theta { .. }) {
        return Err(SroaCheckError::SourceKindMismatch {
            source_node: site.source_node,
        });
    }
    if let Some(ZirType::Record(fields)) = before
        .edge_facts
        .get(site.record_value.index())
        .map(|e| &e.ty)
    {
        if fields.len() != site.slots.len() {
            return Err(SroaCheckError::FieldIndexOrSymbolMismatch {
                source_node: site.source_node,
                slot_index: 0,
            });
        }
        for (si, slot) in site.slots.iter().enumerate() {
            if fields[slot.field_index as usize].0 != slot.field_sym {
                return Err(SroaCheckError::FieldIndexOrSymbolMismatch {
                    source_node: site.source_node,
                    slot_index: si,
                });
            }
        }
    }
    Ok(())
}

fn verify_record_make_fields(
    before: &ZirModule,
    make_nid: NodeId,
    slots: &[SroaSlotMap],
) -> Result<(), SroaCheckError> {
    let inputs = before.node_inputs(make_nid).unwrap_or(&[]);
    if inputs.len() != slots.len() * 2 {
        return Err(SroaCheckError::FieldIndexOrSymbolMismatch {
            source_node: make_nid,
            slot_index: 0,
        });
    }
    for (si, slot) in slots.iter().enumerate() {
        let pair_base = (slot.field_index as usize) * 2;
        if const_atom_of_value(before, inputs[pair_base]) != Some(slot.field_sym)
            || inputs[pair_base + 1] != slot.orig_value
        {
            return Err(SroaCheckError::FieldIndexOrSymbolMismatch {
                source_node: make_nid,
                slot_index: si,
            });
        }
    }
    Ok(())
}

fn verify_record_make_syms(
    before: &ZirModule,
    source_node: NodeId,
    make_nid: NodeId,
    slots: &[SroaSlotMap],
) -> Result<(), SroaCheckError> {
    if before.nodes.get(make_nid).map(|n| n.kind) != Some(NodeKind::Prim(PrimOp::RecordMake)) {
        return Err(SroaCheckError::SourceKindMismatch { source_node });
    }
    let inputs = before.node_inputs(make_nid).unwrap_or(&[]);
    if inputs.len() != slots.len() * 2 {
        return Err(SroaCheckError::FieldIndexOrSymbolMismatch {
            source_node,
            slot_index: 0,
        });
    }
    for (si, slot) in slots.iter().enumerate() {
        let pair_base = (slot.field_index as usize) * 2;
        if const_atom_of_value(before, inputs[pair_base]) != Some(slot.field_sym) {
            return Err(SroaCheckError::FieldIndexOrSymbolMismatch {
                source_node,
                slot_index: si,
            });
        }
    }
    Ok(())
}

fn verify_slot_types(
    before: &ZirModule,
    after: &ZirModule,
    site: &SroaSiteCert,
) -> Result<(), SroaCheckError> {
    for (si, slot) in site.slots.iter().enumerate() {
        let orig_ty = before
            .edge_facts
            .get(slot.orig_value.index())
            .map(|e| &e.ty);
        let scal_ty = after
            .edge_facts
            .get(slot.scalar_value.index())
            .map(|e| &e.ty);
        let compat = match (orig_ty, scal_ty) {
            (Some(ZirType::Unknown), _) | (_, Some(ZirType::Unknown)) => true,
            (Some(a), Some(b)) => a == b,
            _ => false,
        };
        if !compat {
            return Err(SroaCheckError::FieldTypeMismatch {
                source_node: site.source_node,
                slot_index: si,
            });
        }
    }
    Ok(())
}

fn verify_non_escaping_and_gets(
    before: &ZirModule,
    site: &SroaSiteCert,
    uses: &UseIndex,
) -> Result<(), SroaCheckError> {
    if uses.escapes_region_result[site.record_value.index()] {
        return Err(SroaCheckError::EscapingRecordValue {
            record_value: site.record_value,
        });
    }
    let mut get_map = HashMap::with_capacity(site.folded_gets.len());
    for fg in &site.folded_gets {
        if get_map.insert(fg.get_node.0, *fg).is_some() {
            return Err(SroaCheckError::FoldedGetMismatch {
                get_node: fg.get_node,
            });
        }
        let slot = &site.slots[fg.slot_index as usize];
        let gnode = &before.nodes.as_slice()[fg.get_node.index()];
        let gins = before.node_inputs(fg.get_node).unwrap_or(&[]);
        let ok = gnode.kind == NodeKind::Prim(PrimOp::RecordGet(slot.field_sym))
            && gins == [site.record_value]
            && fg.folded_value == slot.scalar_value;
        if !ok {
            return Err(SroaCheckError::FoldedGetMismatch {
                get_node: fg.get_node,
            });
        }
    }
    for &use_nid in &uses.node_uses[site.record_value.index()] {
        let allowed_theta =
            site.kind == SroaSiteKind::ThetaRecordState && use_nid == site.source_node;
        if !allowed_theta && !get_map.contains_key(&use_nid.0) {
            return Err(SroaCheckError::EscapingRecordValue {
                record_value: site.record_value,
            });
        }
    }
    Ok(())
}

fn verify_sroa_failure_atoms(after: &ZirModule, site: &SroaSiteCert) -> Result<(), SroaCheckError> {
    for &atom in &site.preserved_failure_atoms {
        let kept = site.slots.iter().any(|s| {
            after
                .edge_facts
                .get(s.scalar_value.index())
                .is_some_and(|ef| type_admits_specific_atom(&ef.ty, atom))
        });
        if !kept {
            return Err(SroaCheckError::FailureAtomDropped {
                source_node: site.source_node,
                atom,
            });
        }
    }
    Ok(())
}

fn value_producer_node(module: &ZirModule, vid: ValueId) -> Option<NodeId> {
    match module.values.get(vid)?.origin {
        ValueOrigin::NodeOutput { node, .. } => Some(node),
        ValueOrigin::RegionParam { .. } => None,
    }
}

fn const_atom_of_value(module: &ZirModule, vid: ValueId) -> Option<SymId> {
    let nid = value_producer_node(module, vid)?;
    let NodeKind::Const(cid) = module.nodes.get(nid)?.kind else {
        return None;
    };
    match module.consts.get(cid)? {
        ConstVal::Atom(sym) => Some(*sym),
        _ => None,
    }
}

pub(crate) fn compute_cryptosafe_region_mask(module: &ZirModule) -> Vec<bool> {
    let mut mask = vec![false; module.regions.len()];
    let mut stack: Vec<RegionId> = module
        .cryptosafe_funcs
        .iter()
        .filter_map(|&fid| module.funcs.get(fid).map(|f| f.body))
        .collect();
    while let Some(rid) = stack.pop() {
        let idx = rid.index();
        if idx >= mask.len() || mask[idx] {
            continue;
        }
        mask[idx] = true;
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    push_child_regions(module, node.kind, &mut stack);
                }
            }
        }
    }
    mask
}
