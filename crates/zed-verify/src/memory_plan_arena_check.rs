//! Independent tiny-TCB Layer-0/1 verifier for [`StaticPlacement::RegionArena`] claims
//! (`design/05-10` §3.3, UMP-3B).
//!
//! Strictly TCB-isolated: depends ONLY on Layer 0/1 primitives (`zed-ds`, `zed-zir`)
//! and NEVER invokes `plan_region_arenas` or depends on `zed-opt`/`zed-codegen`.
//! Re-verifies in `O(V + E)` time that every claimed `RegionArena { enclosing_region }`
//! value has a fresh-allocation origin inside `enclosing_region`, zero `@cryptosafe`
//! or `Par*` violations, zero `ThetaBody` boundary escapes, and zero escape paths out
//! of `enclosing_region`.

#![forbid(unsafe_code)]

use zed_ds::{BitSet, Id};
use zed_zir::{
    EdgeFact, ModuleRcPlan, RegionId, StaticMemoryPlan, StaticPlacement, ValueId, ZirModule,
    is_arena_fresh_alloc,
};

use crate::memory_plan_arena_graph::{VerifyFlowGraph, VerifyRegionIndex};
use crate::memory_plan_check::MemoryPlanCertError;

/// Summary audit returned by [`verify_region_arena_placements`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct RegionArenaAuditReport {
    /// Number of independently verified `StaticPlacement::RegionArena` values.
    pub verified_arena_values: usize,
    /// Number of distinct enclosing regions owning at least one verified arena value.
    pub verified_arena_regions: usize,
}

#[derive(Clone, Copy)]
struct CompSummary {
    escaped: bool,
    shallowest_reg: RegionId,
    max_theta_depth: u32,
    min_result_depth: u32,
}

fn reject_arena(value: ValueId, claimed: StaticPlacement) -> MemoryPlanCertError {
    MemoryPlanCertError::UnsoundPlacementClaim {
        value,
        claimed,
        proved: StaticPlacement::Heap,
    }
}

fn analyze_component_bfs(
    start: usize,
    comp_id: u32,
    module: &ZirModule,
    ridx: &VerifyRegionIndex,
    flow: &VerifyFlowGraph,
    comp_of: &mut [u32],
    queue: &mut Vec<usize>,
) -> CompSummary {
    comp_of[start] = comp_id;
    queue.clear();
    queue.push(start);
    let mut head = 0;
    let mut escaped = false;
    let mut shallowest = module
        .values
        .get(ValueId(start as u32))
        .map_or(RegionId(0), |vd| vd.region);
    let mut max_theta_depth = 0u32;
    let mut min_result_depth = u32::MAX;

    while head < queue.len() {
        let cur = queue[head];
        head += 1;
        if flow.hard_escape[cur] {
            escaped = true;
        }
        let def_reg = module
            .values
            .get(ValueId(cur as u32))
            .map_or(shallowest, |vd| vd.region);
        if ridx.depth[def_reg.index()] < ridx.depth[shallowest.index()] {
            shallowest = def_reg;
        }
        if let Some(t) = ridx.nearest_theta[def_reg.index()] {
            max_theta_depth = max_theta_depth.max(ridx.depth[t.index()]);
        }
        for &rr in &flow.val_res_regions[cur] {
            min_result_depth = min_result_depth.min(ridx.depth[rr.index()]);
        }
        for &ur in &flow.val_use_regions[cur] {
            if ridx.depth[ur.index()] < ridx.depth[shallowest.index()] {
                shallowest = ur;
            }
        }
        for &nbr in &flow.adj[cur] {
            if comp_of[nbr] == 0 {
                comp_of[nbr] = comp_id;
                queue.push(nbr);
            }
        }
    }

    // Verify `shallowest` actually dominates every member definition and use in the component.
    if !escaped {
        for &cur in queue.iter() {
            let def_reg = module
                .values
                .get(ValueId(cur as u32))
                .map_or(shallowest, |vd| vd.region);
            if !ridx.is_ancestor(shallowest, def_reg) {
                escaped = true;
                break;
            }
            for &ur in &flow.val_use_regions[cur] {
                if !ridx.is_ancestor(shallowest, ur) {
                    escaped = true;
                    break;
                }
            }
            if escaped {
                break;
            }
        }
    }

    CompSummary {
        escaped,
        shallowest_reg: shallowest,
        max_theta_depth,
        min_result_depth,
    }
}

/// Independently verifies every [`StaticPlacement::RegionArena`] claim in `plan` in `O(V + E)` time.
///
/// # Errors
/// Returns [`MemoryPlanCertError::UnsoundPlacementClaim`] fail-closed if ANY claimed
/// `RegionArena` value violates fresh-allocation origin, `@cryptosafe`/`Par*` isolation,
/// `ThetaBody` containment, or region-escape soundness.
pub fn verify_region_arena_placements(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    plan: &StaticMemoryPlan,
) -> Result<RegionArenaAuditReport, MemoryPlanCertError> {
    let nv = module.values.len();
    let mut claimed: Vec<(ValueId, RegionId)> = Vec::new();
    for idx in 0..nv {
        let vid = ValueId(idx as u32);
        if let StaticPlacement::RegionArena { enclosing_region } = plan.placement(vid) {
            claimed.push((vid, enclosing_region));
        }
    }
    if claimed.is_empty() {
        return Ok(RegionArenaAuditReport::default());
    }

    let ridx = VerifyRegionIndex::build(module);
    let is_rc: Vec<bool> = (0..nv)
        .map(|i| {
            u32::try_from(i)
                .is_ok_and(|r| module.edge_fact(ValueId(r)).is_some_and(EdgeFact::needs_rc))
        })
        .collect();
    let flow = VerifyFlowGraph::build(module, rc_plan, &ridx, &is_rc);

    let mut comp_of = vec![0u32; nv];
    let mut summaries: Vec<CompSummary> = Vec::new();
    let mut queue = Vec::new();
    let mut regions_seen = BitSet::with_capacity(module.regions.len());
    let mut verified_arena_regions = 0usize;

    for &(vid, enc) in &claimed {
        let pl = StaticPlacement::RegionArena {
            enclosing_region: enc,
        };
        if !is_rc[vid.index()]
            || !is_arena_fresh_alloc(module, vid)
            || enc.index() >= module.regions.len()
            || ridx.in_crypto[enc.index()]
            || ridx.in_par[enc.index()]
        {
            return Err(reject_arena(vid, pl));
        }
        let cid = if comp_of[vid.index()] == 0 {
            let next_id = (summaries.len() + 1) as u32;
            let sum = analyze_component_bfs(
                vid.index(),
                next_id,
                module,
                &ridx,
                &flow,
                &mut comp_of,
                &mut queue,
            );
            summaries.push(sum);
            next_id
        } else {
            comp_of[vid.index()]
        };
        let sum = summaries[(cid - 1) as usize];
        let enc_depth = ridx.depth[enc.index()];
        if sum.escaped
            || !ridx.is_ancestor(enc, sum.shallowest_reg)
            || sum.max_theta_depth > enc_depth
            || enc_depth >= sum.min_result_depth
        {
            return Err(reject_arena(vid, pl));
        }
        if !regions_seen.contains(enc.index()) {
            regions_seen.insert(enc.index());
            verified_arena_regions += 1;
        }
    }

    Ok(RegionArenaAuditReport {
        verified_arena_values: claimed.len(),
        verified_arena_regions,
    })
}
