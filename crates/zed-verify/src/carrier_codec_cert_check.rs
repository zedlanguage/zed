//! Independent fail-closed non-escape, error-order, `@fuel`, and post-ZIR
//! witness checks for [`crate::carrier_codec_cert::verify_carrier_codec_cert`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{FuncId, NodeId, NodeKind, PrimOp, ValueId, ValueOrigin, ZirModule, ZirType};

use crate::carrier_codec_cert::{CarrierCodecCertError, CarrierCodecFuseCert, CarrierKind};
use crate::carrier_codec_cert_index::{
    ModuleIndex, StageIndex, node_has_state_edge, normalize_atom,
};

fn carrier_matches_type(carrier: CarrierKind, ty: &ZirType) -> bool {
    match carrier {
        CarrierKind::Array => matches!(ty, ZirType::Array(_)),
        CarrierKind::Bytes => matches!(ty, ZirType::Bytes),
        CarrierKind::Utf8Str => matches!(ty, ZirType::Str),
        CarrierKind::Map => matches!(ty, ZirType::Map(_, _)),
        CarrierKind::Set => matches!(ty, ZirType::Set(_)),
        CarrierKind::Seq => matches!(
            ty,
            ZirType::Array(_) | ZirType::Range(_) | ZirType::Tuple(_) | ZirType::Record(_)
        ),
        CarrierKind::Stream => !matches!(ty, ZirType::State(_)),
    }
}

fn is_container_ctor(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::ArrayMake
            | PrimOp::TupleMake
            | PrimOp::RecordMake
            | PrimOp::MapMake
            | PrimOp::MapSet
            | PrimOp::SetMake
            | PrimOp::SetInsert
            | PrimOp::SeqMake
    )
}

fn check_consumer_non_escape(
    pre_zir: &ZirModule,
    vid: ValueId,
    consumer_nid: NodeId,
    prod_stage: usize,
    stage_idx: &StageIndex,
    elided_set: &FastHashSet<ValueId>,
) -> Result<(), CarrierCodecCertError> {
    let Some(&cons_stage) = stage_idx.node_to_stage.get(&consumer_nid) else {
        return Err(CarrierCodecCertError::EscapingIntermediate {
            value: vid,
            reason: "intermediate consumed outside claimed downstream stages",
        });
    };
    if cons_stage == prod_stage {
        return Err(CarrierCodecCertError::EscapingIntermediate {
            value: vid,
            reason: "intermediate consumed by its own producing stage",
        });
    }
    let Some(cnode) = pre_zir.nodes.get(consumer_nid) else {
        return Ok(());
    };
    match cnode.kind {
        NodeKind::Apply { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::Lambda { .. }
        | NodeKind::Return => Err(CarrierCodecCertError::EscapingIntermediate {
            value: vid,
            reason: "intermediate escapes into call, closure, port, or return",
        }),
        NodeKind::Prim(op) if is_container_ctor(op) => {
            let outs = pre_zir.node_outputs(consumer_nid).unwrap_or(&[]);
            let stays_elided = !outs.is_empty() && outs.iter().all(|o| elided_set.contains(o));
            if !stays_elided {
                return Err(CarrierCodecCertError::EscapingIntermediate {
                    value: vid,
                    reason: "intermediate stored into a non-elided escaping container",
                });
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn verify_single_intermediate(
    pre_zir: &ZirModule,
    pre_idx: &ModuleIndex,
    cert: &CarrierCodecFuseCert,
    stage_idx: &StageIndex,
    elided_set: &FastHashSet<ValueId>,
    vid: ValueId,
) -> Result<Option<(FuncId, PrimOp)>, CarrierCodecCertError> {
    let Some(vdef) = pre_zir.values.get(vid) else {
        return Err(CarrierCodecCertError::InvalidIntermediate {
            value: vid,
            reason: "ValueId out of bounds in pre_zir",
        });
    };
    let ValueOrigin::NodeOutput { node: prod_nid, .. } = vdef.origin else {
        return Err(CarrierCodecCertError::InvalidIntermediate {
            value: vid,
            reason: "region parameter cannot be an elided intermediate",
        });
    };
    let Some(&prod_stage) = stage_idx.node_to_stage.get(&prod_nid) else {
        return Err(CarrierCodecCertError::InvalidIntermediate {
            value: vid,
            reason: "intermediate not produced by any claimed stage node",
        });
    };
    let st = &cert.stages[prod_stage];
    if st.output_carrier != Some(vid) {
        return Err(CarrierCodecCertError::InvalidIntermediate {
            value: vid,
            reason: "intermediate does not match producing stage output_carrier",
        });
    }
    let fact_ok = pre_zir
        .edge_fact(vid)
        .is_some_and(|ef| carrier_matches_type(st.carrier, &ef.ty));
    if !fact_ok {
        return Err(CarrierCodecCertError::InvalidIntermediate {
            value: vid,
            reason: "intermediate ZirType incompatible with claimed CarrierKind",
        });
    }
    if pre_idx.region_result_values[vid.0 as usize] {
        return Err(CarrierCodecCertError::EscapingIntermediate {
            value: vid,
            reason: "intermediate escapes via region results",
        });
    }
    let consumers = &pre_idx.value_consumers[vid.0 as usize];
    if consumers.is_empty() {
        return Err(CarrierCodecCertError::InvalidIntermediate {
            value: vid,
            reason: "elided intermediate has zero downstream consumers",
        });
    }
    for &cid in consumers {
        check_consumer_non_escape(pre_zir, vid, cid, prod_stage, stage_idx, elided_set)?;
    }
    Ok(match pre_zir.nodes.get(prod_nid).map(|n| n.kind) {
        Some(NodeKind::Prim(op)) => Some((st.func, op)),
        _ => None,
    })
}

/// Proves non-escape and carrier-type soundness for every elided intermediate in `O(V + E)`.
pub(crate) fn check_elided_intermediates(
    pre_zir: &ZirModule,
    pre_idx: &ModuleIndex,
    cert: &CarrierCodecFuseCert,
    stage_idx: &StageIndex,
) -> Result<FastHashMap<(FuncId, PrimOp), usize>, CarrierCodecCertError> {
    let mut elided_set = FastHashSet::default();
    for &vid in &cert.elided_intermediates {
        if !elided_set.insert(vid) {
            return Err(CarrierCodecCertError::InvalidIntermediate {
                value: vid,
                reason: "duplicate ValueId in elided_intermediates",
            });
        }
    }
    let mut elided_prim_counts: FastHashMap<(FuncId, PrimOp), usize> = FastHashMap::default();
    for &vid in &cert.elided_intermediates {
        if let Some(key) =
            verify_single_intermediate(pre_zir, pre_idx, cert, stage_idx, &elided_set, vid)?
        {
            *elided_prim_counts.entry(key).or_insert(0) += 1;
        }
    }
    for st in &cert.stages {
        if let Some(in_vid) = st.input_carrier
            && !elided_set.contains(&in_vid)
        {
            return Err(CarrierCodecCertError::InvalidIntermediate {
                value: in_vid,
                reason: "stage input_carrier is not listed in elided_intermediates",
            });
        }
    }
    Ok(elided_prim_counts)
}

/// Verifies fallible `ElseHandle` error-order preservation and `@fuel` invariance.
pub(crate) fn check_error_order_and_fuel(
    pre_idx: &ModuleIndex,
    post_idx: &ModuleIndex,
    cert: &CarrierCodecFuseCert,
    stage_idx: &StageIndex,
) -> Result<(), CarrierCodecCertError> {
    if !cert.fuel_invariant {
        return Err(CarrierCodecCertError::FuelInvarianceViolation {
            reason: "certificate failed to attest fuel_invariant = true",
        });
    }
    let mut observed_atoms: Vec<&str> = Vec::new();
    for &fid in &stage_idx.fused_funcs {
        let f_idx = fid.0 as usize;
        if pre_idx.func_else_atoms[f_idx] != post_idx.func_else_atoms[f_idx] {
            return Err(CarrierCodecCertError::ErrorOrderViolation {
                reason: "ElseHandle atoms dropped or reordered between pre_zir and post_zir",
            });
        }
        if pre_idx.func_fuel_atom_counts[f_idx] != post_idx.func_fuel_atom_counts[f_idx] {
            return Err(CarrierCodecCertError::FuelInvarianceViolation {
                reason: "#fuelExhausted atom count changed between pre_zir and post_zir",
            });
        }
        for atom in &pre_idx.func_else_atoms[f_idx] {
            observed_atoms.push(atom.as_str());
        }
    }
    let stage_tags: Vec<&str> = cert
        .stages
        .iter()
        .flat_map(|s| s.error_order_tags.iter().map(|t| normalize_atom(t)))
        .collect();
    let proof_tags: Vec<&str> = cert
        .error_order_proof_tags
        .iter()
        .map(|t| normalize_atom(t))
        .collect();
    if stage_tags != proof_tags {
        return Err(CarrierCodecCertError::ErrorOrderViolation {
            reason: "concatenated stage error_order_tags disagree with error_order_proof_tags",
        });
    }
    if !proof_tags.is_empty() && proof_tags != observed_atoms {
        return Err(CarrierCodecCertError::ErrorOrderViolation {
            reason: "error_order_proof_tags disagree with observed ElseHandle atom order",
        });
    }
    Ok(())
}

/// Verifies `post_zir` fused witness nodes and confirms claimed elided allocations vanished.
pub(crate) fn check_post_witnesses(
    post_zir: &ZirModule,
    post_idx: &ModuleIndex,
    pre_idx: &ModuleIndex,
    cert: &CarrierCodecFuseCert,
    elided_prim_counts: &FastHashMap<(FuncId, PrimOp), usize>,
) -> Result<usize, CarrierCodecCertError> {
    let mut total_witnesses = 0usize;
    for st in &cert.stages {
        for &wn in &st.post_witness_nodes {
            let Some(node) = post_zir.nodes.get(wn) else {
                return Err(CarrierCodecCertError::InvalidPostWitness {
                    stage_id: st.stage_id,
                    node: wn,
                    reason: "post witness node id out of bounds in post_zir",
                });
            };
            if post_idx.node_to_func.get(wn.0 as usize).copied().flatten() != Some(st.func) {
                return Err(CarrierCodecCertError::InvalidPostWitness {
                    stage_id: st.stage_id,
                    node: wn,
                    reason: "post witness node does not belong to claimed stage function",
                });
            }
            if matches!(node.kind, NodeKind::PortCall { .. }) || node_has_state_edge(post_zir, wn) {
                return Err(CarrierCodecCertError::InvalidPostWitness {
                    stage_id: st.stage_id,
                    node: wn,
                    reason: "post witness node is impure (PortCall or State token)",
                });
            }
            total_witnesses += 1;
        }
    }
    if total_witnesses == 0 {
        return Err(CarrierCodecCertError::InvalidPostWitness {
            stage_id: cert.stages[0].stage_id,
            node: NodeId(0),
            reason: "certificate must provide at least one valid post_zir witness node",
        });
    }
    for (&(fid, op), &elided_count) in elided_prim_counts {
        let f_idx = fid.0 as usize;
        let pre_count = pre_idx.func_prim_counts[f_idx]
            .get(&op)
            .copied()
            .unwrap_or(0);
        let post_count = post_idx.func_prim_counts[f_idx]
            .get(&op)
            .copied()
            .unwrap_or(0);
        if post_count > pre_count.saturating_sub(elided_count) {
            return Err(CarrierCodecCertError::ElidedAllocationStillPresent {
                func: fid,
                pre_count,
                post_count,
                elided_count,
            });
        }
    }
    Ok(total_witnesses)
}
