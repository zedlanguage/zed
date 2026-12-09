//! Independent post-replay Perceus RC, alias-provenance, signature, framing,
//! allocation, and `Theta` identity audits for Weld builder fusion steps.

use zed_ds::{DenseMap, Id};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_zir::{
    AliasClass, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule,
    alpha_hash_module_with_funcs, plan_module_rc, verify_rc_balance,
};

use crate::cert::{FusionCert, RewriteStep};

use super::FuseCheckError;
use super::audit_hash::{
    check_fused_theta_identity_linear, check_uninvolved_funcs_linear, map_regions_to_funcs,
};
use super::guards::first_impure_node;
use super::index::{collect_child_regions, node_outs};
use super::prune::find_multi_use_unique_values;
use super::replay::ReplayedFusion;

/// Validates producer, consumer, and `step.matched` node sets against `before`.
pub(crate) fn validate_fusion_step_sets(
    before: &ZirModule,
    step: &RewriteStep,
    fusion: &FusionCert,
) -> Result<(), FuseCheckError> {
    if fusion.producers.is_empty() || fusion.consumers.is_empty() {
        return Err(FuseCheckError::EmptyFusionSet);
    }
    if !strictly_ascending(&fusion.producers)
        || !strictly_ascending(&fusion.consumers)
        || !strictly_ascending(&step.matched)
    {
        return Err(FuseCheckError::UnsortedNodeSet);
    }
    let count = before.nodes.len();
    for &id in fusion.producers.iter().chain(fusion.consumers.iter()) {
        if (id as usize) >= count {
            return Err(FuseCheckError::NodeOutOfBounds { node: id, count });
        }
    }
    let mut union = Vec::with_capacity(fusion.producers.len() + fusion.consumers.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < fusion.producers.len() && j < fusion.consumers.len() {
        let (p, c) = (fusion.producers[i], fusion.consumers[j]);
        if p == c {
            return Err(FuseCheckError::OverlappingFusionSets { node: p });
        }
        if p < c {
            union.push(p);
            i += 1;
        } else {
            union.push(c);
            j += 1;
        }
    }
    union.extend_from_slice(&fusion.producers[i..]);
    union.extend_from_slice(&fusion.consumers[j..]);
    if step.matched != union {
        return Err(FuseCheckError::MatchedSetMismatch);
    }
    Ok(())
}

fn strictly_ascending(ids: &[u32]) -> bool {
    ids.windows(2).all(|w| w[0] < w[1])
}

/// Verifies that outer function signatures (`entry`, `exported`, parameter counts
/// and types, result counts and types) are preserved identically across fusion.
pub(crate) fn check_function_signatures(
    before: &ZirModule,
    after: &ZirModule,
) -> Result<(), FuseCheckError> {
    if before.entry != after.entry {
        return Err(FuseCheckError::SignatureMismatch {
            func: before.entry.or(after.entry).unwrap_or(FuncId(0)),
            reason: "module entry function changed",
        });
    }
    if before.funcs.len() != after.funcs.len() {
        return Err(FuseCheckError::SignatureMismatch {
            func: FuncId(0),
            reason: "module function count changed",
        });
    }
    for ((fid, bf), (_, af)) in before
        .funcs
        .iter_enumerated()
        .zip(after.funcs.iter_enumerated())
    {
        if bf.exported != af.exported {
            return Err(FuseCheckError::SignatureMismatch {
                func: fid,
                reason: "function exported flag changed",
            });
        }
        if let (Some(br), Some(ar)) = (before.regions.get(bf.body), after.regions.get(af.body)) {
            if br.params.len() != ar.params.len() || br.results.len() != ar.results.len() {
                return Err(FuseCheckError::SignatureMismatch {
                    func: fid,
                    reason: "function parameter or result arity changed",
                });
            }
            for (&bp, &ap) in br.params.iter().zip(ar.params.iter()) {
                if before.edge_fact(bp).map(|f| &f.ty) != after.edge_fact(ap).map(|f| &f.ty) {
                    return Err(FuseCheckError::SignatureMismatch {
                        func: fid,
                        reason: "function parameter type changed",
                    });
                }
            }
            for (&bv, &av) in br.results.iter().zip(ar.results.iter()) {
                if before.edge_fact(bv).map(|f| &f.ty) != after.edge_fact(av).map(|f| &f.ty) {
                    return Err(FuseCheckError::SignatureMismatch {
                        func: fid,
                        reason: "function result type changed",
                    });
                }
            }
        }
    }
    Ok(())
}

/// Verifies function signatures plus exact per-export identity-to-body binding
/// (`FuncId`, `exported`, resolved public name, and per-function body digest)
/// between `expected` and `after`.
pub(crate) fn check_export_bindings(
    expected: &ZirModule,
    after: &ZirModule,
    expected_funcs: &DenseMap<FuncId, Digest>,
    after_funcs: &DenseMap<FuncId, Digest>,
    interner: &Interner,
) -> Result<(), FuseCheckError> {
    check_function_signatures(expected, after)?;
    for ((fid, ef), (_, af)) in expected
        .funcs
        .iter_enumerated()
        .zip(after.funcs.iter_enumerated())
    {
        if !ef.exported && !af.exported {
            continue;
        }
        if interner.resolve(ef.name) != interner.resolve(af.name) {
            return Err(FuseCheckError::SignatureMismatch {
                func: fid,
                reason: "exported function name changed",
            });
        }
        if expected_funcs.get(fid) != after_funcs.get(fid) {
            return Err(FuseCheckError::SignatureMismatch {
                func: fid,
                reason: "exported function body digest mismatch",
            });
        }
    }
    Ok(())
}

/// Rejects any module containing conflicting multi-use `AliasClass::Unique` values.
pub(crate) fn check_no_multi_use_unique(module: &ZirModule) -> Result<(), FuseCheckError> {
    let mut multi_unique = find_multi_use_unique_values(module);
    multi_unique.sort_unstable();
    if let Some(&vid) = multi_unique.first() {
        return Err(FuseCheckError::ForgedUniqueAlias { value: vid });
    }
    Ok(())
}

/// Runs full Perceus RC planning and static ownership balance verification on `module`.
pub(crate) fn audit_rc_module(module: &ZirModule, after: bool) -> Result<(), FuseCheckError> {
    let plan = match plan_module_rc(module) {
        Ok(plan) => plan,
        Err(source) => return Err(FuseCheckError::RcImbalance { after, source }),
    };
    if let Err(source) = verify_rc_balance(module, &plan) {
        return Err(FuseCheckError::RcImbalance { after, source });
    }
    if after {
        check_no_multi_use_unique(module)?;
    }
    Ok(())
}

/// Audits `after` against `before`, `fusion`, and independent `replayed` result.
#[expect(
    clippy::too_many_arguments,
    reason = "post-replay fusion audit takes before/after modules, fusion cert, replayed result, step index, hashes, and interner"
)]
pub(crate) fn audit_after_module(
    before: &ZirModule,
    after: &ZirModule,
    fusion: &FusionCert,
    replayed: &ReplayedFusion,
    step_idx: usize,
    after_hash: Digest,
    after_funcs: Option<&DenseMap<FuncId, Digest>>,
    interner: &Interner,
) -> Result<(), FuseCheckError> {
    let fused_nid = NodeId(fusion.fused);
    let after_body = match after.nodes.get(fused_nid).map(|n| n.kind) {
        Some(NodeKind::Theta { body }) => body,
        Some(_) => {
            return Err(FuseCheckError::InvalidFusedNode {
                node: fusion.fused,
                reason: "fused node is not a Theta loop",
            });
        }
        None => {
            return Err(FuseCheckError::InvalidFusedNode {
                node: fusion.fused,
                reason: "fused node ID is out of bounds in after module",
            });
        }
    };
    if let Some(imp) = first_impure_node(after, fused_nid) {
        return Err(FuseCheckError::ImpureBarrier { node: imp });
    }
    let touched = compute_touched_funcs(before, fusion);
    check_uninvolved_funcs_linear(before, after, &touched, interner)?;
    check_forged_unique_aliases(after, replayed, fused_nid, after_body)?;

    let (replayed_hash, replayed_funcs) = alpha_hash_module_with_funcs(&replayed.module, interner)?;
    check_allocation_inflation(before, after, &replayed.module)?;

    if !replayed.is_affine_layout && replayed_hash != after_hash {
        check_non_affine_tampering(after, after_body, replayed, fused_nid)?;
    }
    check_fused_theta_identity_linear(
        after,
        after_body,
        fusion.fused,
        &touched,
        replayed,
        replayed_hash,
        after_hash,
        interner,
    )?;

    if replayed_hash != after_hash {
        return Err(FuseCheckError::ReplayMismatch {
            step: step_idx,
            reason: "after module does not match independent fusion replay",
        });
    }
    if let Some(af) = after_funcs {
        check_export_bindings(&replayed.module, after, &replayed_funcs, af, interner)?;
    }
    Ok(())
}

fn compute_touched_funcs(before: &ZirModule, fusion: &FusionCert) -> Vec<bool> {
    let reg_func = map_regions_to_funcs(before);
    let mut touched = vec![false; before.funcs.len()];
    for &id in fusion.producers.iter().chain(fusion.consumers.iter()) {
        if let Some(rid) = before.nodes.get(NodeId(id)).map(|n| n.region)
            && let Some(fid) = reg_func.get(rid.index()).copied().flatten()
        {
            touched[fid.index()] = true;
        }
    }
    touched
}

fn check_forged_unique_aliases(
    after: &ZirModule,
    replayed: &ReplayedFusion,
    fused_nid: NodeId,
    after_body: RegionId,
) -> Result<(), FuseCheckError> {
    let mut branch_gamma: Vec<Option<NodeId>> = vec![None; after.regions.len()];
    for (nid, node) in after.nodes.iter_enumerated() {
        if let NodeKind::Gamma { branches } = node.kind
            && let Some(brs) = after.gamma_branches(branches)
        {
            for &br in brs {
                if let Some(slot) = branch_gamma.get_mut(br.index()) {
                    *slot = Some(nid);
                }
            }
        }
    }
    if let Some((_, allowed_slots)) = replayed
        .expected_slot_unique
        .iter()
        .find(|(tn, _)| *tn == fused_nid)
        .or_else(|| replayed.expected_slot_unique.first())
    {
        check_theta_slot_aliases(after, fused_nid, after_body, allowed_slots, &branch_gamma)?;
    }
    for (tn, allowed_slots) in &replayed.expected_slot_unique {
        if *tn != fused_nid
            && let Some(NodeKind::Theta { body }) = after.nodes.get(*tn).map(|n| n.kind)
        {
            check_theta_slot_aliases(after, *tn, body, allowed_slots, &branch_gamma)?;
        }
    }
    for (fid, af) in after.funcs.iter_enumerated() {
        let Some(rf) = replayed.module.funcs.get(fid) else {
            continue;
        };
        let (Some(ar), Some(rr)) = (
            after.regions.get(af.body),
            replayed.module.regions.get(rf.body),
        ) else {
            continue;
        };
        for (&av, &rv) in ar.results.iter().zip(rr.results.iter()) {
            let a_unique = after
                .edge_fact(av)
                .is_some_and(|f| matches!(f.alias, AliasClass::Unique));
            let r_unique = replayed
                .module
                .edge_fact(rv)
                .is_some_and(|f| matches!(f.alias, AliasClass::Unique));
            if a_unique && !r_unique {
                return Err(FuseCheckError::ForgedUniqueAlias { value: av });
            }
        }
    }
    Ok(())
}

fn check_theta_slot_aliases(
    after: &ZirModule,
    fused_nid: NodeId,
    after_body: RegionId,
    allowed_slots: &[bool],
    branch_gamma: &[Option<NodeId>],
) -> Result<(), FuseCheckError> {
    let check_val = |vid: ValueId, allowed: bool| -> Result<(), FuseCheckError> {
        if !allowed
            && after
                .edge_fact(vid)
                .is_some_and(|f| matches!(f.alias, AliasClass::Unique))
        {
            return Err(FuseCheckError::ForgedUniqueAlias { value: vid });
        }
        Ok(())
    };
    if let Some(reg) = after.regions.get(after_body) {
        for (&p, &allowed) in reg.params.iter().skip(1).zip(allowed_slots.iter()) {
            check_val(p, allowed)?;
        }
    }
    for (&ov, &allowed) in node_outs(after, fused_nid)
        .iter()
        .skip(1)
        .zip(allowed_slots.iter())
    {
        check_val(ov, allowed)?;
    }
    if let Some(loop_br) = after.nodes.get(fused_nid).map(|n| n.region)
        && let Some(gamma_nid) = branch_gamma.get(loop_br.index()).copied().flatten()
    {
        for (&gv, &allowed) in node_outs(after, gamma_nid).iter().zip(allowed_slots.iter()) {
            check_val(gv, allowed)?;
        }
    }
    Ok(())
}

fn check_allocation_inflation(
    before: &ZirModule,
    after: &ZirModule,
    replayed: &ZirModule,
) -> Result<(), FuseCheckError> {
    let before_allocs = count_container_allocs(before);
    let after_allocs = count_container_allocs(after);
    let replayed_allocs = count_container_allocs(replayed);
    if after_allocs > replayed_allocs && after_allocs > before_allocs {
        return Err(FuseCheckError::AllocationInflation {
            before_allocs,
            after_allocs,
        });
    }
    Ok(())
}

fn count_container_allocs(module: &ZirModule) -> usize {
    module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| {
            matches!(
                n.kind,
                NodeKind::Prim(
                    PrimOp::ArrayMake | PrimOp::MapMake | PrimOp::SetMake | PrimOp::SeqMake
                )
            )
        })
        .count()
}

fn check_non_affine_tampering(
    after: &ZirModule,
    after_body: RegionId,
    replayed: &ReplayedFusion,
    fused_nid: NodeId,
) -> Result<(), FuseCheckError> {
    let rep_has_xor = replayed.fused_thetas.iter().any(|&tn| {
        matches!(replayed.module.nodes.get(tn).map(|n| n.kind), Some(NodeKind::Theta { body }) if region_has_non_affine_op(&replayed.module, body))
    });
    if rep_has_xor && !region_has_non_affine_op(after, after_body) {
        return Err(FuseCheckError::NonAffineLayoutViolation {
            node: fused_nid,
            reason: "Entry-10 non-affine XOR swizzle was replaced with linear stride arithmetic",
        });
    }
    Ok(())
}

fn region_has_non_affine_op(module: &ZirModule, root: RegionId) -> bool {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                if matches!(
                    module.nodes.get(nid).map(|n| n.kind),
                    Some(NodeKind::Prim(PrimOp::BitXor) | NodeKind::Apply { .. })
                ) {
                    return true;
                }
                collect_child_regions(module, nid, &mut stack);
            }
        }
    }
    false
}
