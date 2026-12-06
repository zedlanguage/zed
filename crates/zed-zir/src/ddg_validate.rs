//! `O(V + R + |plans|)` fail-closed validator for [`ZirModule::ddg_ranks`] and
//! all attached specialized ZIR plans (`theta_plans`, `frame_plans`,
//! `patch_plans`, `splice_plans`, `stream_plans`) invoked directly by
//! [`crate::validate_module`] (`F-13`).

use zed_ds::{BitSet, DenseMap, Id};

use crate::ddg_rank::{DdgEdgeRank, ValueDdgRank, VersionRank};
use crate::error::ZirError;
use crate::frames_validate::validate_frame_window_plan_structural;
use crate::ir::{NodeId, NodeKind, RegionId, ValueId, ZirModule};
use crate::patch_dynamic::DynamicPatchSpec;
use crate::patch_validate::{validate_patch_plan, validate_splice_plan};
use crate::stream_ir_validate::validate_stream_plan;
use crate::theta_validate::validate_theta_plan;

/// Validates `module.ddg_ranks` bounds, uniqueness, payload invariants, and
/// strict well-founded `(epoch, step)` monotonicity in `O(V + R)`, returning
/// the verified `ValueId -> VersionRank` lookup map for cross-plan validation.
pub(crate) fn check_ddg_ranks(
    module: &ZirModule,
) -> Result<DenseMap<ValueId, VersionRank>, ZirError> {
    if module.ddg_ranks.is_empty() {
        return Ok(DenseMap::new());
    }
    let val_count = module.values.len();
    let mut seen = BitSet::with_capacity(val_count);
    let mut rank_by_val: DenseMap<ValueId, VersionRank> =
        DenseMap::with_capacity(module.ddg_ranks.len());

    for entry in &module.ddg_ranks {
        if entry.value.index() >= val_count {
            return Err(ZirError::ValueOutOfBounds {
                value: entry.value,
                count: val_count,
            });
        }
        if !seen.insert(entry.value.index()) {
            return Err(ZirError::InvalidDdgRank {
                value: entry.value,
                reason: "duplicate DDG rank annotation on value",
            });
        }
        validate_ddg_rank_payload(entry)?;
        if let Some(src) = entry.source {
            if src.index() >= val_count {
                return Err(ZirError::ValueOutOfBounds {
                    value: src,
                    count: val_count,
                });
            }
            if src == entry.value {
                return Err(ZirError::InvalidDdgRank {
                    value: entry.value,
                    reason: "DDG rank source cannot self-reference value",
                });
            }
        }
        rank_by_val.insert(entry.value, entry.version_rank);
    }

    for entry in &module.ddg_ranks {
        if let Some(src) = entry.source {
            let Some(&src_rank) = rank_by_val.get(src) else {
                return Err(ZirError::InvalidDdgRank {
                    value: entry.value,
                    reason: "DDG rank source value must carry a DDG rank",
                });
            };
            if let DdgEdgeRank::Tier2VersionedRead { ver_epoch } = entry.edge_rank
                && src_rank.epoch != ver_epoch
            {
                return Err(ZirError::InvalidDdgRank {
                    value: entry.value,
                    reason: "Tier2VersionedRead ver_epoch must match source value epoch",
                });
            }
            if !src_rank.strictly_precedes(entry.version_rank) {
                return Err(ZirError::InvalidDdgRank {
                    value: entry.value,
                    reason: "DDG version_rank must strictly exceed source version_rank",
                });
            }
        }
    }
    check_operand_rank_order(module, &rank_by_val)?;
    Ok(rank_by_val)
}

fn check_operand_rank_order(
    module: &ZirModule,
    rank_by_val: &DenseMap<ValueId, VersionRank>,
) -> Result<(), ZirError> {
    for (nid, node) in module.nodes.iter_enumerated() {
        check_child_param_order(module, nid, node.kind, rank_by_val)?;
        let Some(first_out) = module
            .node_outputs(nid)
            .into_iter()
            .flatten()
            .copied()
            .find(|&o| rank_by_val.get(o).is_some())
        else {
            continue;
        };
        let mut latest_in = max_direct_input_rank(module, nid, node.kind, first_out, rank_by_val)?;
        latest_in = max_child_result_rank(module, node.kind, first_out, rank_by_val, latest_in)?;
        let Some(in_rank) = latest_in else {
            continue;
        };
        for &out in module.node_outputs(nid).into_iter().flatten() {
            if let Some(&out_rank) = rank_by_val.get(out)
                && !in_rank.strictly_precedes(out_rank)
            {
                return Err(ZirError::InvalidDdgRank {
                    value: out,
                    reason: "ranked node output must strictly follow every ranked input",
                });
            }
        }
    }
    Ok(())
}

fn max_direct_input_rank(
    module: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    first_out: ValueId,
    rank_by_val: &DenseMap<ValueId, VersionRank>,
) -> Result<Option<VersionRank>, ZirError> {
    let mut latest: Option<VersionRank> = None;
    for &v in module.node_inputs(nid).into_iter().flatten() {
        let Some(&r) = rank_by_val.get(v) else {
            return Err(ZirError::InvalidDdgRank {
                value: first_out,
                reason: "ranked node output requires every direct input to carry a DDG rank",
            });
        };
        latest = Some(latest.map_or(r, |cur| cur.max(r)));
    }
    if let NodeKind::LoadParam { index } = kind
        && let Some(def) = module.values.get(first_out)
        && let Some(&param) = module
            .regions
            .get(def.region)
            .and_then(|reg| reg.params.get(index as usize))
    {
        let Some(&r) = rank_by_val.get(param) else {
            return Err(ZirError::InvalidDdgRank {
                value: first_out,
                reason: "ranked LoadParam output requires its region parameter to carry a DDG rank",
            });
        };
        latest = Some(latest.map_or(r, |cur| cur.max(r)));
    }
    Ok(latest)
}

fn check_child_param_order(
    module: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    rank_by_val: &DenseMap<ValueId, VersionRank>,
) -> Result<(), ZirError> {
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    let check_slice = |rid: RegionId,
                       inp_slice: &[ValueId],
                       param_off: usize|
     -> Result<(), ZirError> {
        let params = module.regions.get(rid).map_or(&[][..], |r| &r.params);
        for (&inp, &param) in inp_slice.iter().zip(params.iter().skip(param_off)) {
            let Some(&pr) = rank_by_val.get(param) else {
                continue;
            };
            let Some(&ir) = rank_by_val.get(inp) else {
                return Err(ZirError::InvalidDdgRank {
                    value: param,
                    reason: "ranked child region parameter requires ranked parent input",
                });
            };
            if !ir.strictly_precedes(pr) {
                return Err(ZirError::InvalidDdgRank {
                    value: param,
                    reason: "child region parameter rank must strictly follow parent input rank",
                });
            }
        }
        Ok(())
    };
    match kind {
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. } => {
            let fwd = crate::par_fork_io::par_node_fwd_inputs(kind, inputs);
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                check_slice(br, fwd, 0)?;
            }
        }
        NodeKind::Theta { body } => check_slice(body, inputs, 0)?,
        NodeKind::Lambda {
            body, param_count, ..
        } => check_slice(body, inputs, param_count as usize)?,
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            check_slice(body, inputs, 0)?;
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                check_slice(arm.handler, inputs, 1)?;
            }
            if let Some(def_r) = default_arm {
                check_slice(def_r, inputs, 1)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn max_child_result_rank(
    module: &ZirModule,
    kind: NodeKind,
    first_out: ValueId,
    rank_by_val: &DenseMap<ValueId, VersionRank>,
    mut acc: Option<VersionRank>,
) -> Result<Option<VersionRank>, ZirError> {
    let mut absorb_region = |rid| -> Result<(), ZirError> {
        if let Some(reg) = module.regions.get(rid) {
            for &rv in &reg.results {
                let Some(&r) = rank_by_val.get(rv) else {
                    return Err(ZirError::InvalidDdgRank {
                        value: first_out,
                        reason: "ranked node output requires every child region result to carry a DDG rank",
                    });
                };
                acc = Some(acc.map_or(r, |cur| cur.max(r)));
            }
        }
        Ok(())
    };
    match kind {
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            if let Some(brs) = module.gamma_branches(branches) {
                for &br in brs {
                    absorb_region(br)?;
                }
            }
        }
        NodeKind::Theta { body } => absorb_region(body)?,
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            absorb_region(body)?;
            if let Some(arm_slice) = module.else_arms(arms) {
                for arm in arm_slice {
                    absorb_region(arm.handler)?;
                }
            }
            if let Some(def_r) = default_arm {
                absorb_region(def_r)?;
            }
        }
        _ => {}
    }
    Ok(acc)
}

fn validate_ddg_rank_payload(entry: &ValueDdgRank) -> Result<(), ZirError> {
    match entry.edge_rank {
        DdgEdgeRank::Tier2VersionedRead { ver_epoch } => {
            if ver_epoch > entry.version_rank.epoch {
                return Err(ZirError::InvalidDdgRank {
                    value: entry.value,
                    reason: "Tier2VersionedRead ver_epoch cannot exceed value version_rank epoch",
                });
            }
            if entry.source.is_none() {
                return Err(ZirError::InvalidDdgRank {
                    value: entry.value,
                    reason: "Tier2VersionedRead requires a ranked source value",
                });
            }
        }
        DdgEdgeRank::Tier3GenLag {
            min_lag,
            max_window,
        } => {
            if min_lag == 0 || max_window < min_lag {
                return Err(ZirError::InvalidDdgRank {
                    value: entry.value,
                    reason: "Tier3GenLag requires 1 <= min_lag <= max_window",
                });
            }
        }
        DdgEdgeRank::Tier3WaveDelay { min_delay, .. } => {
            if min_delay == 0 {
                return Err(ZirError::InvalidDdgRank {
                    value: entry.value,
                    reason: "Tier3WaveDelay requires min_delay >= 1",
                });
            }
        }
        DdgEdgeRank::Tier1Static
        | DdgEdgeRank::Tier2BranchInduced
        | DdgEdgeRank::Tier2DisjointWrite { .. }
        | DdgEdgeRank::Tier3Hyperplane { .. }
        | DdgEdgeRank::Tier3RecCall { .. } => {}
    }
    Ok(())
}

/// Validates every specialized plan attached to `module` fail-closed.
pub(crate) fn check_attached_plans(
    module: &ZirModule,
    rank_by_val: &DenseMap<ValueId, VersionRank>,
) -> Result<(), ZirError> {
    for (index, plan) in module.theta_plans.iter().enumerate() {
        validate_theta_plan(plan).map_err(|e| ZirError::InvalidAttachedPlan {
            kind: "theta_plan",
            index,
            detail: e.to_string(),
        })?;
    }
    for (index, plan) in module.frame_plans.iter().enumerate() {
        validate_frame_window_plan_structural(plan).map_err(|e| ZirError::InvalidAttachedPlan {
            kind: "frame_plan",
            index,
            detail: e.to_string(),
        })?;
    }
    for (index, plan) in module.patch_plans.iter().enumerate() {
        validate_patch_plan(plan).map_err(|e| ZirError::InvalidAttachedPlan {
            kind: "patch_plan",
            index,
            detail: e.to_string(),
        })?;
        if let Some(spec) = &plan.dynamic_delta {
            check_dynamic_patch_handles(module, spec, rank_by_val)?;
        }
    }
    for (index, plan) in module.splice_plans.iter().enumerate() {
        validate_splice_plan(plan).map_err(|e| ZirError::InvalidAttachedPlan {
            kind: "splice_plan",
            index,
            detail: e.to_string(),
        })?;
        if let Some(spec) = &plan.inner.dynamic_delta {
            check_dynamic_patch_handles(module, spec, rank_by_val)?;
        }
    }
    for (index, plan) in module.stream_plans.iter().enumerate() {
        validate_stream_plan(plan).map_err(|e| ZirError::InvalidAttachedPlan {
            kind: "stream_plan",
            index,
            detail: e.to_string(),
        })?;
    }
    crate::par_fork_validate::check_par_fork_and_dag_plans(module, rank_by_val)?;
    Ok(())
}

fn check_dynamic_patch_handles(
    module: &ZirModule,
    spec: &DynamicPatchSpec,
    rank_by_val: &DenseMap<ValueId, VersionRank>,
) -> Result<(), ZirError> {
    let val_count = module.values.len();
    if spec.delta_src.index() >= val_count {
        return Err(ZirError::ValueOutOfBounds {
            value: spec.delta_src,
            count: val_count,
        });
    }
    if let Some(base) = spec.base_version_edge
        && base.index() >= val_count
    {
        return Err(ZirError::ValueOutOfBounds {
            value: base,
            count: val_count,
        });
    }
    if let Some(post) = spec.post_version_edge
        && post.index() >= val_count
    {
        return Err(ZirError::ValueOutOfBounds {
            value: post,
            count: val_count,
        });
    }
    if let (Some(base), Some(post)) = (spec.base_version_edge, spec.post_version_edge)
        && let (Some(&base_rank), Some(&post_rank)) = (rank_by_val.get(base), rank_by_val.get(post))
        && !base_rank.strictly_precedes(post_rank)
    {
        return Err(ZirError::InvalidDdgRank {
            value: post,
            reason: "dynamic patch post_version_edge rank must strictly exceed base_version_edge rank",
        });
    }
    if let Some(fid) = spec.update_lambda
        && fid.index() >= module.funcs.len()
    {
        return Err(ZirError::FuncOutOfBounds {
            func: fid,
            count: module.funcs.len(),
        });
    }
    Ok(())
}
