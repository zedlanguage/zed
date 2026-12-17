//! Attached metadata and specialized plan compaction/remapping for [`crate::tree_shake`].

#![forbid(unsafe_code)]

use zed_ds::Id;

use crate::ddg_rank::ValueDdgRank;
use crate::error::ZirError;
use crate::ir::{ValueId, ZirModule, checked_u32};
use crate::keypath::{KeyPath, KeyStep, ValueKeyPath};
use crate::par_fork::{DagChunkMeta, DagSchedulePlan, ParForkPlan};
use zed_intern::Interner;

use crate::patch_dynamic::DynamicPatchSpec;
use crate::patch_hash::compute_patch_plan_digest;
use crate::remap::NodeRemapInfo;

use super::tables::RemapTables;

/// Compacts reachable [`DagSchedulePlan`] entries and produces the old-to-new
/// `schedule_idx` mapping required before rewriting [`crate::NodeKind::DagSchedule`] nodes.
pub(super) fn remap_dag_schedules(
    module: &ZirModule,
    maps: &RemapTables,
) -> Result<(Vec<DagSchedulePlan>, Vec<Option<u32>>), ZirError> {
    let mut out = Vec::new();
    let mut idx_remap = vec![None; module.dag_schedules.len()];
    for (old_idx, plan) in module.dag_schedules.iter().enumerate() {
        let Some(&mapped_node) = maps.nodes.get(plan.node.index()) else {
            return Err(ZirError::NodeOutOfBounds {
                node: plan.node,
                count: module.nodes.len(),
            });
        };
        let Some(new_node) = mapped_node else {
            continue;
        };
        let mut chunks = Vec::with_capacity(plan.chunks.len());
        for chunk in &plan.chunks {
            let new_region = maps.remap_region(chunk.region)?;
            chunks.push(DagChunkMeta {
                region: new_region,
                quantum: chunk.quantum,
                heft_rank: chunk.heft_rank,
                lpt_rank: chunk.lpt_rank,
                heft_lane: chunk.heft_lane,
                input_sources: chunk.input_sources.clone(),
                result_count: chunk.result_count,
            });
        }
        let new_idx = checked_u32(out.len(), "dag_schedules")?;
        idx_remap[old_idx] = Some(new_idx);
        out.push(DagSchedulePlan {
            node: new_node,
            fork_mode: plan.fork_mode,
            chunks,
            edges: plan.edges.clone(),
            output_sources: plan.output_sources.clone(),
        });
    }
    Ok((out, idx_remap))
}

/// Compacts and remaps all non-`dag_schedules` metadata and attached plan tables.
pub(super) fn remap_metadata_and_plans(
    module: &ZirModule,
    maps: &RemapTables,
    interner: &Interner,
    shaken: &mut ZirModule,
) -> Result<(), ZirError> {
    remap_keypaths(module, maps, &mut shaken.keypaths)?;
    remap_remaps(module, maps, &mut shaken.remaps)?;
    remap_ddg_ranks(module, maps, &mut shaken.ddg_ranks)?;
    remap_par_fork_plans(module, maps, &mut shaken.par_fork_plans)?;
    remap_patch_plans(module, maps, interner, shaken)?;
    remap_splice_plans(module, maps, interner, shaken)?;
    shaken.theta_plans = module.theta_plans.clone();
    shaken.frame_plans = module.frame_plans.clone();
    shaken.stream_plans = module.stream_plans.clone();
    crate::intrinsics_tiers::remap_intrinsics_metadata(module, &maps.funcs, shaken);
    crate::ffi_meta::remap_ffi_metadata(module, &maps.funcs, shaken);
    crate::linalg_ad_meta::remap_linalg_ad_metadata(module, &maps.funcs, shaken);
    Ok(())
}

fn remap_keypaths(
    module: &ZirModule,
    maps: &RemapTables,
    out: &mut Vec<ValueKeyPath>,
) -> Result<(), ZirError> {
    for kp in &module.keypaths {
        let Some(&mapped_val) = maps.values.get(kp.value.index()) else {
            return Err(ZirError::ValueOutOfBounds {
                value: kp.value,
                count: module.values.len(),
            });
        };
        let Some(new_val) = mapped_val else {
            continue;
        };
        let new_src = match kp.source {
            Some(old_src) => Some(remap_live_value_or_err(
                old_src,
                maps,
                ZirError::InvalidKeyPath {
                    value: kp.value,
                    reason: "keypath source value is unreachable",
                },
            )?),
            None => None,
        };
        let mut steps = Vec::with_capacity(kp.keypath.len());
        for step in kp.keypath.as_slice() {
            match step {
                KeyStep::DynamicKey(old_dyn) => {
                    let new_dyn = remap_live_value_or_err(
                        *old_dyn,
                        maps,
                        ZirError::InvalidKeyPath {
                            value: kp.value,
                            reason: "keypath dynamic key value is unreachable",
                        },
                    )?;
                    steps.push(KeyStep::DynamicKey(new_dyn));
                }
                other => steps.push(other.clone()),
            }
        }
        out.push(ValueKeyPath {
            value: new_val,
            source: new_src,
            transform: kp.transform.clone(),
            keypath: KeyPath::from_steps(steps),
            origin: kp.origin,
        });
    }
    Ok(())
}

fn remap_remaps(
    module: &ZirModule,
    maps: &RemapTables,
    out: &mut Vec<NodeRemapInfo>,
) -> Result<(), ZirError> {
    for info in &module.remaps {
        let Some(&mapped_node) = maps.nodes.get(info.node.index()) else {
            return Err(ZirError::NodeOutOfBounds {
                node: info.node,
                count: module.nodes.len(),
            });
        };
        let Some(new_node) = mapped_node else {
            continue;
        };
        let mut cloned = info.clone();
        cloned.node = new_node;
        out.push(cloned);
    }
    Ok(())
}

fn remap_ddg_ranks(
    module: &ZirModule,
    maps: &RemapTables,
    out: &mut Vec<ValueDdgRank>,
) -> Result<(), ZirError> {
    for rank in &module.ddg_ranks {
        let Some(&mapped_val) = maps.values.get(rank.value.index()) else {
            return Err(ZirError::ValueOutOfBounds {
                value: rank.value,
                count: module.values.len(),
            });
        };
        let Some(new_val) = mapped_val else {
            continue;
        };
        let new_src = match rank.source {
            Some(old_src) => Some(remap_live_value_or_err(
                old_src,
                maps,
                ZirError::InvalidDdgRank {
                    value: rank.value,
                    reason: "DDG rank source value is unreachable",
                },
            )?),
            None => None,
        };
        out.push(ValueDdgRank {
            value: new_val,
            source: new_src,
            edge_rank: rank.edge_rank,
            version_rank: rank.version_rank,
        });
    }
    Ok(())
}

fn remap_par_fork_plans(
    module: &ZirModule,
    maps: &RemapTables,
    out: &mut Vec<ParForkPlan>,
) -> Result<(), ZirError> {
    for (index, plan) in module.par_fork_plans.iter().enumerate() {
        let Some(&mapped_node) = maps.nodes.get(plan.node.index()) else {
            return Err(ZirError::NodeOutOfBounds {
                node: plan.node,
                count: module.nodes.len(),
            });
        };
        let Some(new_node) = mapped_node else {
            continue;
        };
        let new_guard = match plan.guard {
            Some(old_g) => Some(remap_live_value_or_err(
                old_g,
                maps,
                ZirError::InvalidAttachedPlan {
                    kind: "par_fork_plan",
                    index,
                    detail: "ParForkPlan guard value is unreachable".to_owned(),
                },
            )?),
            None => None,
        };
        out.push(ParForkPlan {
            node: new_node,
            branch_quanta: plan.branch_quanta.clone(),
            guard: new_guard,
            spec_mem_headroom_pct: plan.spec_mem_headroom_pct,
            cryptosafe: plan.cryptosafe,
        });
    }
    Ok(())
}

fn remap_patch_plans(
    module: &ZirModule,
    maps: &RemapTables,
    interner: &Interner,
    shaken: &mut ZirModule,
) -> Result<(), ZirError> {
    for (index, plan) in module.patch_plans.iter().enumerate() {
        match &plan.dynamic_delta {
            None => shaken.patch_plans.push(plan.clone()),
            Some(spec) => {
                if let Some(new_spec) = remap_dynamic_patch("patch_plan", index, spec, maps)? {
                    let mut cloned = plan.clone();
                    cloned.dynamic_delta = Some(new_spec);
                    cloned.digest = compute_patch_plan_digest(&cloned, interner);
                    shaken.patch_plans.push(cloned);
                }
            }
        }
    }
    Ok(())
}

fn remap_splice_plans(
    module: &ZirModule,
    maps: &RemapTables,
    interner: &Interner,
    shaken: &mut ZirModule,
) -> Result<(), ZirError> {
    for (index, plan) in module.splice_plans.iter().enumerate() {
        match &plan.inner.dynamic_delta {
            None => shaken.splice_plans.push(plan.clone()),
            Some(spec) => {
                if let Some(new_spec) = remap_dynamic_patch("splice_plan", index, spec, maps)? {
                    let mut cloned = plan.clone();
                    cloned.inner.dynamic_delta = Some(new_spec);
                    cloned.inner.digest = compute_patch_plan_digest(&cloned.inner, interner);
                    shaken.splice_plans.push(cloned);
                }
            }
        }
    }
    Ok(())
}

fn remap_dynamic_patch(
    kind: &'static str,
    index: usize,
    spec: &DynamicPatchSpec,
    maps: &RemapTables,
) -> Result<Option<DynamicPatchSpec>, ZirError> {
    let delta_mapped = maps.values[spec.delta_src.index()];
    let base_mapped = spec.base_version_edge.map(|v| maps.values[v.index()]);
    let post_mapped = spec.post_version_edge.map(|v| maps.values[v.index()]);

    let any_live = delta_mapped.is_some()
        || base_mapped.flatten().is_some()
        || post_mapped.flatten().is_some();
    if !any_live {
        return Ok(None);
    }

    let split_err = || ZirError::InvalidAttachedPlan {
        kind,
        index,
        detail: "dynamic patch mixes live and unreachable values".to_owned(),
    };
    let delta_src = delta_mapped.ok_or_else(split_err)?;
    let base_version_edge = match base_mapped {
        Some(Some(v)) => Some(v),
        Some(None) => return Err(split_err()),
        None => None,
    };
    let post_version_edge = match post_mapped {
        Some(Some(v)) => Some(v),
        Some(None) => return Err(split_err()),
        None => None,
    };
    let update_lambda = match spec.update_lambda {
        Some(fid) => Some(maps.remap_func(fid)?),
        None => None,
    };

    Ok(Some(DynamicPatchSpec {
        delta_src,
        update_lambda,
        base_version_edge,
        post_version_edge,
        max_dynamic_edits: spec.max_dynamic_edits,
        may_contain_insert: spec.may_contain_insert,
        may_contain_delete: spec.may_contain_delete,
        may_contain_update: spec.may_contain_update,
        keys_statically_in_domain: spec.keys_statically_in_domain,
    }))
}

fn remap_live_value_or_err(
    old_val: ValueId,
    maps: &RemapTables,
    unreachable_err: ZirError,
) -> Result<ValueId, ZirError> {
    let Some(&mapped) = maps.values.get(old_val.index()) else {
        return Err(ZirError::ValueOutOfBounds {
            value: old_val,
            count: maps.values.len(),
        });
    };
    mapped.ok_or(unreachable_err)
}
