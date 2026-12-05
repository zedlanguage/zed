#![forbid(unsafe_code)]

//! Tier-2/3 witness-to-module binding and structural grounding checks for
//! [`crate::trace_order::verify_trace_order_cert`]:
//! - Value- and region-bound [`DisjointWriteWitness`] grounding,
//! - Value-, region-, and `Theta`-bound [`HyperplaneWitness`] grounding,
//! - Injective `Theta`- and plan-bound [`GenLagWitness`] grounding,
//! - Region-, plan-, and stage-bound [`WaveDelayWitness`] grounding.

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_zir::{
    NodeId, NodeKind, RegionKind, ThetaRetentionSpec, ThetaStepCountSpec, ValueId, ValueOrigin,
    ZirModule,
};

use crate::trace_order::{
    GenLagWitness, GenPlanRef, HyperplaneWitness, TraceOrderError, WaveDelayWitness,
};
use crate::trace_order_stream::stage_positive_delay;

/// Independently verifies every [`HyperplaneWitness`] in `witnesses` (`d >= 1`,
/// non-empty uniform `deps`, exact `i128` dot product `n · d_k >= 1`, valid
/// `target_value`/`region` binding) and indexes them by unique `schedule_id`.
pub(crate) fn verify_and_index_hyperplanes<'a>(
    module: &ZirModule,
    witnesses: &'a [HyperplaneWitness],
) -> Result<FastHashMap<u32, &'a HyperplaneWitness>, TraceOrderError> {
    let mut map: FastHashMap<u32, &'a HyperplaneWitness> =
        FastHashMap::with_capacity_and_hasher(witnesses.len(), Default::default());
    for w in witnesses {
        if map.insert(w.schedule_id, w).is_some() {
            return Err(TraceOrderError::DuplicateHyperplaneWitness {
                schedule_id: w.schedule_id,
            });
        }
        verify_single_hyperplane(module, w)?;
    }
    Ok(map)
}

fn verify_single_hyperplane(
    module: &ZirModule,
    w: &HyperplaneWitness,
) -> Result<(), TraceOrderError> {
    let dim = w.normal.len();
    if dim == 0 {
        return Err(TraceOrderError::InvalidHyperplaneWitness {
            schedule_id: w.schedule_id,
            detail: "hyperplane normal vector must be non-empty",
        });
    }
    if w.deps.is_empty() {
        return Err(TraceOrderError::InvalidHyperplaneWitness {
            schedule_id: w.schedule_id,
            detail: "hyperplane witness requires at least one dependence vector",
        });
    }
    for (dep_index, dep) in w.deps.iter().enumerate() {
        if dep.len() != dim {
            return Err(TraceOrderError::InvalidHyperplaneWitness {
                schedule_id: w.schedule_id,
                detail: "hyperplane dependence vector dimension mismatch",
            });
        }
        let mut dot: i128 = 0;
        for (&n_i, &d_i) in w.normal.iter().zip(dep.iter()) {
            let prod = i128::from(n_i) * i128::from(d_i);
            dot = dot
                .checked_add(prod)
                .ok_or(TraceOrderError::InvalidHyperplaneWitness {
                    schedule_id: w.schedule_id,
                    detail: "hyperplane dot product overflowed i128",
                })?;
        }
        if dot < 1 {
            return Err(TraceOrderError::NonPositiveHyperplaneDot {
                schedule_id: w.schedule_id,
                dep_index,
            });
        }
    }
    let Some(vdef) = module.values.get(w.target_value) else {
        return Err(TraceOrderError::InvalidHyperplaneWitness {
            schedule_id: w.schedule_id,
            detail: "hyperplane witness target_value out of bounds",
        });
    };
    if vdef.region != w.region {
        return Err(TraceOrderError::InvalidHyperplaneWitness {
            schedule_id: w.schedule_id,
            detail: "hyperplane witness region disagrees with target_value region",
        });
    }
    Ok(())
}

/// Validates that `value` matches `witness.target_value` AND is structurally tied
/// to an actual `NodeKind::Theta` loop (a `Theta` output, non-`Const` value inside
/// `RegionKind::ThetaBody`, or non-`Const` node directly consuming a `Theta` output).
pub(crate) fn verify_hyperplane_grounding(
    module: &ZirModule,
    value: ValueId,
    witness: &HyperplaneWitness,
) -> Result<(), TraceOrderError> {
    if witness.target_value != value {
        return Err(TraceOrderError::UngroundedHyperplane {
            value,
            schedule_id: witness.schedule_id,
            detail: "witness target_value does not match annotated SSA value",
        });
    }
    if is_theta_tied_value(module, value, None) {
        return Ok(());
    }
    Err(TraceOrderError::UngroundedHyperplane {
        value,
        schedule_id: witness.schedule_id,
        detail: "value is not structurally tied to a Theta loop wavefront",
    })
}

/// Checks whether `value` is structurally owned by a `NodeKind::Theta` node
/// (matching `required_theta` when `Some(tid)`).
fn is_theta_tied_value(module: &ZirModule, value: ValueId, required_theta: Option<NodeId>) -> bool {
    let Some(vdef) = module.values.get(value) else {
        return false;
    };
    let ValueOrigin::NodeOutput { node, .. } = vdef.origin else {
        return false;
    };
    let Some(n) = module.nodes.get(node) else {
        return false;
    };
    if matches!(
        n.kind,
        NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Return
    ) {
        return false;
    }
    if matches!(n.kind, NodeKind::Theta { .. }) {
        return required_theta.is_none_or(|req| req == node);
    }
    if let Some(req) = required_theta {
        let Some(req_node) = module.nodes.get(req) else {
            return false;
        };
        let NodeKind::Theta { body } = req_node.kind else {
            return false;
        };
        if vdef.region == body {
            return true;
        }
        return module
            .node_inputs(node)
            .into_iter()
            .flatten()
            .any(|&inp| is_output_of_node(module, inp, req));
    }
    if module
        .regions
        .get(vdef.region)
        .is_some_and(|reg| reg.kind == RegionKind::ThetaBody)
    {
        return true;
    }
    module
        .node_inputs(node)
        .into_iter()
        .flatten()
        .any(|&inp| is_theta_output(module, inp))
}

fn is_output_of_node(module: &ZirModule, value: ValueId, target: NodeId) -> bool {
    matches!(
        module.values.get(value).map(|v| v.origin),
        Some(ValueOrigin::NodeOutput { node, .. }) if node == target
    )
}

fn is_theta_output(module: &ZirModule, value: ValueId) -> bool {
    matches!(
        module.values.get(value).map(|v| v.origin),
        Some(ValueOrigin::NodeOutput { node, .. })
            if module
                .nodes
                .get(node)
                .is_some_and(|n| matches!(n.kind, NodeKind::Theta { .. }))
    )
}

/// Indexes [`GenLagWitness`] records by unique `target_value`, verifies bounds,
/// and enforces injective `plan -> theta_node` ownership (preventing cross-loop borrowing).
pub(crate) fn index_gen_lag_witnesses(
    module: &ZirModule,
    witnesses: &[GenLagWitness],
) -> Result<FastHashMap<ValueId, GenLagWitness>, TraceOrderError> {
    let mut map: FastHashMap<ValueId, GenLagWitness> =
        FastHashMap::with_capacity_and_hasher(witnesses.len(), Default::default());
    let mut plan_owner: FastHashMap<GenPlanRef, NodeId> =
        FastHashMap::with_capacity_and_hasher(witnesses.len(), Default::default());
    let val_count = module.values.len();
    for &w in witnesses {
        if w.target_value.index() >= val_count {
            return Err(TraceOrderError::OutOfBoundsValue {
                value: w.target_value,
                count: val_count,
            });
        }
        if map.insert(w.target_value, w).is_some() {
            return Err(TraceOrderError::DuplicateGenLagWitness {
                value: w.target_value,
            });
        }
        if let Some(&prev_theta) = plan_owner.get(&w.plan) {
            if prev_theta != w.theta_node {
                return Err(TraceOrderError::UngroundedGenLag {
                    value: w.target_value,
                    min_lag: 1,
                    max_window: 1,
                });
            }
        } else {
            plan_owner.insert(w.plan, w.theta_node);
        }
    }
    Ok(map)
}

/// Verifies a `Tier3GenLag` annotation against its exact bound [`GenLagWitness`].
pub(crate) fn verify_gen_lag_bound(
    module: &ZirModule,
    value: ValueId,
    min_lag: u32,
    max_window: u32,
    witness: Option<GenLagWitness>,
) -> Result<(), TraceOrderError> {
    if min_lag == 0 || max_window < min_lag {
        return Err(TraceOrderError::InvalidGenLag {
            value,
            min_lag,
            max_window,
        });
    }
    let err = TraceOrderError::UngroundedGenLag {
        value,
        min_lag,
        max_window,
    };
    let Some(w) = witness else {
        return Err(err);
    };
    if !is_theta_tied_value(module, value, Some(w.theta_node)) {
        return Err(err);
    }
    let (retention, step_count) = match w.plan {
        GenPlanRef::FramePlan(idx) => {
            let Some(fp) = module.frame_plans.get(idx as usize) else {
                return Err(err);
            };
            let Some(var) = fp.vars.get(w.var_slot as usize) else {
                return Err(err);
            };
            (var.retention, fp.step_count)
        }
        GenPlanRef::ThetaPlan(idx) => {
            let Some(tp) = module.theta_plans.get(idx as usize) else {
                return Err(err);
            };
            let Some(gv) = tp.gen_vars.get(w.var_slot as usize) else {
                return Err(err);
            };
            (gv.retention, tp.step_count)
        }
    };
    let covered = match retention {
        ThetaRetentionSpec::InPlaceZero => false,
        ThetaRetentionSpec::FixedRing(cap) | ThetaRetentionSpec::BoundedHistory(cap) => {
            max_window <= cap
        }
        ThetaRetentionSpec::FullHistory => match step_count {
            ThetaStepCountSpec::ExactConst(steps) => u64::from(max_window) <= steps,
            _ => step_count.has_proven_upper_bound(),
        },
    };
    if !covered {
        return Err(err);
    }
    Ok(())
}

/// Indexes [`WaveDelayWitness`] records by unique `target_value` and verifies value bounds.
pub(crate) fn index_wave_delay_witnesses(
    module: &ZirModule,
    witnesses: &[WaveDelayWitness],
) -> Result<FastHashMap<ValueId, WaveDelayWitness>, TraceOrderError> {
    let mut map: FastHashMap<ValueId, WaveDelayWitness> =
        FastHashMap::with_capacity_and_hasher(witnesses.len(), Default::default());
    let val_count = module.values.len();
    for &w in witnesses {
        if w.target_value.index() >= val_count {
            return Err(TraceOrderError::OutOfBoundsValue {
                value: w.target_value,
                count: val_count,
            });
        }
        if map.insert(w.target_value, w).is_some() {
            return Err(TraceOrderError::DuplicateWaveDelayWitness {
                value: w.target_value,
            });
        }
    }
    Ok(map)
}

/// Verifies a `Tier3WaveDelay` annotation against its exact bound [`WaveDelayWitness`].
pub(crate) fn verify_wave_delay_bound(
    module: &ZirModule,
    value: ValueId,
    delta_scope: u16,
    min_delay: u32,
    witness: Option<WaveDelayWitness>,
) -> Result<(), TraceOrderError> {
    if min_delay == 0 {
        return Err(TraceOrderError::InvalidWaveDelay {
            value,
            delta_scope,
            min_delay,
        });
    }
    let err = TraceOrderError::UngroundedWaveDelay {
        value,
        delta_scope,
        min_delay,
    };
    let Some(w) = witness else {
        return Err(err);
    };
    let Some(vdef) = module.values.get(value) else {
        return Err(err);
    };
    let ValueOrigin::NodeOutput { node, .. } = vdef.origin else {
        return Err(err);
    };
    if module.nodes.get(node).is_none_or(|n| {
        matches!(
            n.kind,
            NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Return
        )
    }) {
        return Err(err);
    }
    let Some(plan) = module.stream_plans.get(w.plan_index as usize) else {
        return Err(err);
    };
    let Some(stage) = plan.stages.get(w.stage_id as usize) else {
        return Err(err);
    };
    if stage.region_id != vdef.region.index() as u32 || stage.scope.0 != delta_scope {
        return Err(err);
    }
    let Some(delay) = stage_positive_delay(&stage.kind) else {
        return Err(err);
    };
    if delay < min_delay {
        return Err(err);
    }
    Ok(())
}
