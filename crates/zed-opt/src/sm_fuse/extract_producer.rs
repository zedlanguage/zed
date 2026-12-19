//! Producer region validation for Law M4 state-machine fusion.
//!
//! Validates collection lineage through `ArrayPush`, collection-threaded `Gamma`
//! branches, and bounded nested inner `Theta` loops (e.g., RLE decoders and
//! burst emitters).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_zir::{IdSpan, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use super::extract::collect_subtree_regions;

/// Maximum nested inner-`Theta` depth allowed inside a producer body.
const MAX_INNER_THETA_DEPTH: u8 = 2;

/// Validates that all uses of `coll_vals` inside `rid` are `ArrayPush`,
/// collection-threaded `Gamma` branches, or bounded inner `Theta` loops.
pub(crate) fn validate_producer_region(
    module: &ZirModule,
    rid: RegionId,
    coll_vals: &mut FastHashSet<ValueId>,
    emission_sites: &mut usize,
    max_sites: usize,
    theta_depth: u8,
) -> bool {
    try_validate_region(
        module,
        rid,
        coll_vals,
        emission_sites,
        max_sites,
        theta_depth,
    )
    .is_some()
}

fn try_validate_region(
    module: &ZirModule,
    rid: RegionId,
    coll_vals: &mut FastHashSet<ValueId>,
    emission_sites: &mut usize,
    max_sites: usize,
    theta_depth: u8,
) -> Option<()> {
    let reg = module.regions.get(rid)?;
    for (nid, node) in reg
        .nodes
        .iter()
        .filter_map(|&nid| module.nodes.get(nid).map(|n| (nid, n)))
    {
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        let touches_coll = ins.iter().any(|v| coll_vals.contains(v));
        match node.kind {
            NodeKind::Prim(PrimOp::ArrayPush) if touches_coll => {
                if ins.len() != 2 || !coll_vals.contains(&ins[0]) || coll_vals.contains(&ins[1]) {
                    return None;
                }
                *emission_sites += 1;
                if *emission_sites > max_sites {
                    return None;
                }
                let _ = module
                    .node_outputs(nid)
                    .and_then(|o| o.first())
                    .map(|&out| coll_vals.insert(out));
            }
            NodeKind::Gamma { branches } => {
                try_validate_gamma(
                    module,
                    nid,
                    branches,
                    ins,
                    coll_vals,
                    emission_sites,
                    max_sites,
                    theta_depth,
                )?;
            }
            NodeKind::Theta { body } => {
                try_validate_inner_theta(
                    module,
                    nid,
                    body,
                    ins,
                    coll_vals,
                    emission_sites,
                    max_sites,
                    theta_depth,
                )?;
            }
            _ if touches_coll => return None,
            _ => {}
        }
    }
    Some(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "gamma validation threads producer lineage and emission budgets"
)]
fn try_validate_gamma(
    module: &ZirModule,
    nid: NodeId,
    branches: IdSpan,
    ins: &[ValueId],
    coll_vals: &mut FastHashSet<ValueId>,
    emission_sites: &mut usize,
    max_sites: usize,
    theta_depth: u8,
) -> Option<()> {
    // Predicate input may never be a collection value.
    (!ins.first().is_some_and(|p| coll_vals.contains(p))).then_some(())?;
    let brs = module.gamma_branches(branches)?;
    let fwd_coll_indices: Vec<usize> = ins
        .iter()
        .skip(1)
        .enumerate()
        .filter_map(|(i, v)| coll_vals.contains(v).then_some(i))
        .collect();
    let outs = module.node_outputs(nid).unwrap_or(&[]);
    let mut out_coll_counts = vec![0usize; outs.len()];

    for &br in brs {
        let br_reg = module.regions.get(br)?;
        let mut br_coll = coll_vals.clone();
        for &fi in &fwd_coll_indices {
            br_coll.insert(*br_reg.params.get(fi)?);
        }
        try_validate_region(
            module,
            br,
            &mut br_coll,
            emission_sites,
            max_sites,
            theta_depth,
        )?;
        for (oi, count) in out_coll_counts.iter_mut().enumerate() {
            if br_reg
                .results
                .get(oi)
                .is_some_and(|rv| br_coll.contains(rv))
            {
                *count += 1;
            }
        }
    }
    for (oi, &ov) in outs.iter().enumerate() {
        let c = out_coll_counts[oi];
        if c != 0 && c != brs.len() {
            return None;
        }
        if c == brs.len() && !brs.is_empty() {
            coll_vals.insert(ov);
        }
    }
    Some(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "inner theta validation threads producer lineage and emission budgets"
)]
fn try_validate_inner_theta(
    module: &ZirModule,
    nid: NodeId,
    body: RegionId,
    ins: &[ValueId],
    coll_vals: &mut FastHashSet<ValueId>,
    emission_sites: &mut usize,
    max_sites: usize,
    theta_depth: u8,
) -> Option<()> {
    let coll_slots: Vec<usize> = ins
        .iter()
        .enumerate()
        .filter_map(|(i, v)| coll_vals.contains(v).then_some(i))
        .collect();
    if coll_slots.is_empty() {
        // Inner Theta does not take coll as input: ensure it never captures coll freely.
        return (!subtree_uses_any(module, nid, coll_vals)).then_some(());
    }
    let body_reg = module.regions.get(body)?;
    if coll_slots.len() != 1
        || theta_depth >= MAX_INNER_THETA_DEPTH
        || body_reg.params.len() != ins.len()
        || body_reg.results.len() != ins.len() + 1
        || subtree_uses_any(module, nid, coll_vals)
    {
        return None;
    }
    let coll_slot = coll_slots[0];
    let mut inner_coll = FastHashSet::default();
    inner_coll.insert(body_reg.params[coll_slot]);
    try_validate_region(
        module,
        body,
        &mut inner_coll,
        emission_sites,
        max_sites,
        theta_depth + 1,
    )?;
    if !inner_coll.contains(&body_reg.results[1 + coll_slot]) {
        return None;
    }
    if body_reg
        .results
        .iter()
        .enumerate()
        .any(|(i, rv)| i != 1 + coll_slot && inner_coll.contains(rv))
    {
        return None;
    }
    let &coll_out = module.node_outputs(nid).and_then(|o| o.get(coll_slot))?;
    coll_vals.insert(coll_out);
    Some(())
}

fn subtree_uses_any(module: &ZirModule, nid: NodeId, vals: &FastHashSet<ValueId>) -> bool {
    collect_subtree_regions(module, nid)
        .into_iter()
        .filter_map(|sub| module.regions.get(sub))
        .any(|sr| {
            sr.nodes.iter().any(|&sn| {
                module
                    .node_inputs(sn)
                    .unwrap_or(&[])
                    .iter()
                    .any(|v| vals.contains(v))
            })
        })
}
