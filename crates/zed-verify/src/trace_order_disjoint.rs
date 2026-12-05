#![forbid(unsafe_code)]

//! Tier-2 value- and region-bound [`DisjointWriteWitness`] grounding checks
//! for [`crate::trace_order::verify_trace_order_cert`].

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{DynamicPatchSpec, NodeKind, PrimOp, ValueId, ValueOrigin, ZirModule};

use crate::trace_order::{DisjointWriteWitness, TraceOrderError};

/// Collects SSA value handles explicitly referenced by dynamic `PatchPlan` / `SplicePlan`
/// specifications in `module`.
pub(crate) fn collect_patch_bound_values(module: &ZirModule) -> FastHashSet<ValueId> {
    let mut set = FastHashSet::default();
    let specs = module
        .patch_plans
        .iter()
        .filter_map(|p| p.dynamic_delta.as_ref())
        .chain(
            module
                .splice_plans
                .iter()
                .filter_map(|sp| sp.inner.dynamic_delta.as_ref()),
        );
    for spec in specs {
        record_dynamic_patch_spec(spec, &mut set);
    }
    set
}

fn record_dynamic_patch_spec(spec: &DynamicPatchSpec, set: &mut FastHashSet<ValueId>) {
    set.insert(spec.delta_src);
    if let Some(post) = spec.post_version_edge {
        set.insert(post);
    }
}

/// Validates and indexes [`DisjointWriteWitness`] records by unique `witness_id`.
pub(crate) fn verify_and_index_disjoint<'a>(
    module: &ZirModule,
    witnesses: &'a [DisjointWriteWitness],
) -> Result<FastHashMap<u32, &'a DisjointWriteWitness>, TraceOrderError> {
    let mut map: FastHashMap<u32, &'a DisjointWriteWitness> =
        FastHashMap::with_capacity_and_hasher(witnesses.len(), Default::default());
    for w in witnesses {
        if map.insert(w.witness_id, w).is_some() {
            return Err(TraceOrderError::DuplicateDisjointWitness {
                witness_id: w.witness_id,
            });
        }
        if w.partition_keys.len() < 2 {
            return Err(TraceOrderError::InvalidDisjointWitness {
                witness_id: w.witness_id,
                detail: "disjoint write witness requires at least 2 partition keys",
            });
        }
        for pair in w.partition_keys.windows(2) {
            if pair[0] >= pair[1] {
                return Err(TraceOrderError::InvalidDisjointWitness {
                    witness_id: w.witness_id,
                    detail: "disjoint write partition_keys must be strictly ascending and distinct",
                });
            }
        }
        let Some(vdef) = module.values.get(w.target_value) else {
            return Err(TraceOrderError::InvalidDisjointWitness {
                witness_id: w.witness_id,
                detail: "disjoint write witness target_value out of bounds",
            });
        };
        if vdef.region != w.region {
            return Err(TraceOrderError::InvalidDisjointWitness {
                witness_id: w.witness_id,
                detail: "disjoint write witness region disagrees with target_value region",
            });
        }
    }
    Ok(map)
}

/// Validates that `value` is bound to `witness` AND originates from a structured
/// collection/record/loop/patch write (never a bare `Const` or scalar arithmetic op).
pub(crate) fn verify_disjoint_write_grounding(
    module: &ZirModule,
    value: ValueId,
    witness: &DisjointWriteWitness,
    patch_bound_vals: &FastHashSet<ValueId>,
) -> Result<(), TraceOrderError> {
    if witness.target_value != value {
        return Err(TraceOrderError::UngroundedDisjointWrite {
            value,
            witness_id: witness.witness_id,
            detail: "witness target_value does not match annotated SSA value",
        });
    }
    if patch_bound_vals.contains(&value) || is_structured_write_value(module, value) {
        return Ok(());
    }
    Err(TraceOrderError::UngroundedDisjointWrite {
        value,
        witness_id: witness.witness_id,
        detail: "value does not originate from a collection/loop/patch write construct",
    })
}

fn is_structured_write_value(module: &ZirModule, value: ValueId) -> bool {
    let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(value).map(|v| v.origin)
    else {
        return false;
    };
    module.nodes.get(node).is_some_and(|n| match n.kind {
        NodeKind::Theta { .. } | NodeKind::Apply { .. } | NodeKind::PortCall { .. } => true,
        NodeKind::Prim(op) => is_collection_write_prim(op),
        _ => false,
    })
}

const fn is_collection_write_prim(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::TupleMake
            | PrimOp::ArrayMake
            | PrimOp::ArrayPush
            | PrimOp::ArraySet
            | PrimOp::ArrayConcat
            | PrimOp::RecordMake
            | PrimOp::RecordWith(_)
            | PrimOp::MapMake
            | PrimOp::MapSet
            | PrimOp::MapRemove
            | PrimOp::SetMake
            | PrimOp::SetInsert
            | PrimOp::SetRemove
            | PrimOp::SetUnion
            | PrimOp::SetInter
            | PrimOp::SetDiff
            | PrimOp::SeqMake
            | PrimOp::SeqConcat
            | PrimOp::Reindex
            | PrimOp::Group
            | PrimOp::Discard
            | PrimOp::MapInverse
            | PrimOp::Join3
            | PrimOp::JoinNWay
            | PrimOp::WriteHoleSlot
    )
}
