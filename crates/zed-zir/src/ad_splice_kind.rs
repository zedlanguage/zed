//! Node-kind remapping, constant pool copying, and pool slice helpers backing
//! [`crate::ad_splice`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;

use crate::ad_splice::{SpliceMaps, reg_oob, u32_idx};
use crate::error::ZirError;
use crate::ir::{ApplyTarget, ConstId, ElseArm, IdSpan, NodeKind, RegionId, ZirModule};

pub(crate) fn copy_mapped_pool<K: Copy + Eq + std::hash::Hash>(
    items: &[K],
    map: &FastHashMap<K, K>,
    pool: &mut Vec<K>,
    oob: impl Fn(K, usize) -> ZirError,
) -> Result<IdSpan, ZirError> {
    let start = u32_idx(pool.len());
    for &k in items {
        pool.push(*map.get(&k).ok_or_else(|| oob(k, map.len()))?);
    }
    Ok(IdSpan::new(start, u32_idx(items.len())))
}

pub(crate) fn map_spliced_kind(
    src: &ZirModule,
    kind: NodeKind,
    maps: &mut SpliceMaps,
    dst: &mut ZirModule,
) -> Result<NodeKind, ZirError> {
    match kind {
        NodeKind::Const(cid) => Ok(NodeKind::Const(copy_const(src, cid, maps, dst)?)),
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => {
            let dfid = *maps.funcs.get(&fid).ok_or(ZirError::FuncOutOfBounds {
                func: fid,
                count: src.funcs.len(),
            })?;
            Ok(NodeKind::Apply {
                target: ApplyTarget::Direct(dfid),
            })
        }
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => Ok(NodeKind::Lambda {
            body: maps.regions[&body],
            param_count,
            result_count,
        }),
        NodeKind::Theta { body } => Ok(NodeKind::Theta {
            body: maps.regions[&body],
        }),
        NodeKind::Gamma { branches } => Ok(NodeKind::Gamma {
            branches: copy_branches(src, branches, &maps.regions, dst)?,
        }),
        NodeKind::ParBool {
            op,
            full_scan,
            branches,
        } => Ok(NodeKind::ParBool {
            op,
            full_scan,
            branches: copy_branches(src, branches, &maps.regions, dst)?,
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
            branches: copy_branches(src, branches, &maps.regions, dst)?,
        }),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => Ok(map_else_handle(src, body, arms, default_arm, maps, dst)),
        NodeKind::DagSchedule { .. } => Err(ZirError::InvalidAttachedPlan {
            kind: "dag_schedule",
            index: 0,
            detail: "DagSchedule cannot be spliced across AD modules".to_owned(),
        }),
        other => Ok(other),
    }
}

fn copy_branches(
    src: &ZirModule,
    span: IdSpan,
    regions: &FastHashMap<RegionId, RegionId>,
    dst: &mut ZirModule,
) -> Result<IdSpan, ZirError> {
    copy_mapped_pool(
        src.gamma_branches(span).unwrap_or(&[]),
        regions,
        &mut dst.region_pool,
        reg_oob,
    )
}

fn map_else_handle(
    src: &ZirModule,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    maps: &SpliceMaps,
    dst: &mut ZirModule,
) -> NodeKind {
    let arm_slice = src.else_arms(arms).unwrap_or(&[]);
    let start = u32_idx(dst.else_arm_pool.len());
    dst.else_arm_pool.extend(arm_slice.iter().map(|a| ElseArm {
        atom: a.atom,
        handler: maps.regions[&a.handler],
    }));
    NodeKind::ElseHandle {
        body: maps.regions[&body],
        arms: IdSpan::new(start, u32_idx(arm_slice.len())),
        default_arm: default_arm.map(|r| maps.regions[&r]),
    }
}

fn copy_const(
    src: &ZirModule,
    constant: ConstId,
    maps: &mut SpliceMaps,
    dst: &mut ZirModule,
) -> Result<ConstId, ZirError> {
    if let Some(&e) = maps.consts.get(&constant) {
        return Ok(e);
    }
    let count = src.consts.len();
    let cv = src
        .consts
        .get(constant)
        .cloned()
        .ok_or(ZirError::ConstOutOfBounds { constant, count })?;
    let p = dst.consts.push(cv);
    maps.consts.insert(constant, p);
    Ok(p)
}
