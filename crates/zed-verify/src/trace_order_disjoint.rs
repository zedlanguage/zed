#![forbid(unsafe_code)]

//! Tier-2 value- and region-bound [`DisjointWriteWitness`] grounding checks
//! for [`crate::trace_order::verify_trace_order_cert`].

use zed_hash::FastHashMap;
use zed_zir::{ConstVal, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::trace_order::{DisjointWriteWitness, TraceOrderError};

/// Per-region sorted constant write keys extracted directly from the ZIR module,
/// or a fail-closed rejection reason when a region contains non-constant,
/// unsupported, or colliding keyed writes.
pub(crate) type RegionWriteKeys = FastHashMap<RegionId, Result<Vec<u64>, &'static str>>;

/// Builds the module-wide keyed-write index in a single `O(|nodes|)` pass.
pub(crate) fn index_region_keyed_writes(module: &ZirModule) -> RegionWriteKeys {
    let mut map: RegionWriteKeys = FastHashMap::default();
    for (nid, node) in module.nodes.iter_enumerated() {
        let NodeKind::Prim(op) = node.kind else {
            continue;
        };
        if op == PrimOp::WriteHoleSlot {
            map.insert(node.region, Err("unsupported keyed write"));
            continue;
        }
        if !is_keyed_write_prim(op) {
            continue;
        }
        let key_opt = module
            .node_inputs(nid)
            .and_then(|ins| ins.get(1).copied())
            .and_then(|kv| resolve_const_u64(module, kv));
        let entry = map.entry(node.region).or_insert_with(|| Ok(Vec::new()));
        match (entry, key_opt) {
            (Ok(keys), Some(k)) => keys.push(k),
            (e @ Ok(_), None) => *e = Err("non-constant write key"),
            (Err(_), _) => {}
        }
    }
    for val in map.values_mut() {
        if let Ok(keys) = val {
            keys.sort_unstable();
            if keys.windows(2).any(|w| w[0] == w[1]) {
                *val = Err("write keys in region are not pairwise distinct");
            }
        }
    }
    map
}

fn resolve_const_u64(module: &ZirModule, vid: ValueId) -> Option<u64> {
    let ValueOrigin::NodeOutput { node, .. } = module.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.get(node)?.kind else {
        return None;
    };
    let ConstVal::Int(ref i) = *module.consts.get(cid)? else {
        return None;
    };
    u64::try_from(i.to_i128()?).ok()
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

/// Validates that `value` matches `witness.target_value`, originates directly
/// from a keyed collection write primitive, AND that the region's actual keyed
/// writes use pairwise distinct constant keys equal to `witness.partition_keys`.
pub(crate) fn verify_disjoint_write_grounding(
    module: &ZirModule,
    value: ValueId,
    witness: &DisjointWriteWitness,
    region_write_keys: &RegionWriteKeys,
) -> Result<(), TraceOrderError> {
    if witness.target_value != value {
        return Err(TraceOrderError::UngroundedDisjointWrite {
            value,
            witness_id: witness.witness_id,
            detail: "witness target_value does not match annotated SSA value",
        });
    }
    let Some(reg_entry) = region_write_keys.get(&witness.region) else {
        return Err(TraceOrderError::UngroundedDisjointWrite {
            value,
            witness_id: witness.witness_id,
            detail: "region has no keyed writes",
        });
    };
    if !is_keyed_write_value(module, value) {
        return Err(TraceOrderError::UngroundedDisjointWrite {
            value,
            witness_id: witness.witness_id,
            detail: "value does not originate from a keyed collection write primitive",
        });
    }
    let keys = match reg_entry {
        Ok(ks) => ks,
        Err(detail) => {
            return Err(TraceOrderError::UngroundedDisjointWrite {
                value,
                witness_id: witness.witness_id,
                detail,
            });
        }
    };
    if keys.as_slice() != witness.partition_keys.as_slice() {
        return Err(TraceOrderError::UngroundedDisjointWrite {
            value,
            witness_id: witness.witness_id,
            detail: "partition_keys do not equal the region's write keys",
        });
    }
    Ok(())
}

fn is_keyed_write_value(module: &ZirModule, value: ValueId) -> bool {
    let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(value).map(|v| v.origin)
    else {
        return false;
    };
    module
        .nodes
        .get(node)
        .is_some_and(|n| matches!(n.kind, NodeKind::Prim(op) if is_keyed_write_prim(op)))
}

const fn is_keyed_write_prim(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::ArraySet
            | PrimOp::MapSet
            | PrimOp::MapRemove
            | PrimOp::SetInsert
            | PrimOp::SetRemove
    )
}
