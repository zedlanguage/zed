//! Independent tiny-TCB certificate verifier for the Unified Memory Plan (UMP)
//! (`design/05-compilation-and-runtime/10-unified-memory-plan.md`).
//!
//! Strictly TCB-isolated: depends ONLY on Layer 0/1 primitives (`zed-ds`,
//! `zed-hash`, `zed-intern`, `zed-zir`) and NEVER on `zed-opt`, `zed-stage`,
//! or `zed-codegen`. Independently re-derives the authoritative static
//! ownership and placement plan from `(module, rc_plan)` and fails closed if
//! any claimed `Unique`, `KnownShared`, `StackLocal`, `RegionArena`, or Perceus
//! runtime-check elision exceeds what is independently provable.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_zir::{
    FuncId, ModuleRcPlan, NodeElisionPlan, NodeId, RcPlanError, RegionElisionPlan, RegionId,
    StaticCard, StaticMemoryPlan, StaticPlacement, ValueId, ZirError, ZirModule, alpha_hash_module,
    validate_module, verify_param_seeds_inductive, verify_rc_balance,
};

use crate::Grade;
use crate::fuse_check::find_multi_use_unique_values_with_rc;
use crate::memory_plan_arena_check::{
    verify_region_arena_placements, verify_stack_local_placements,
};

/// Domain-separation version tag for [`MemoryPlanCert`] BLAKE3 commitments.
pub const MEMORY_PLAN_CERT_HASH_TAG: &str = "zed.verify.memory_plan_cert.v1";

/// Cryptographically framed certificate binding a [`ZirModule`] to its verified
/// [`StaticMemoryPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemoryPlanCert {
    /// α-invariant BLAKE3 digest of the certified [`ZirModule`].
    pub module_digest: Digest,
    /// Framed BLAKE3 digest of the certified [`StaticMemoryPlan`].
    pub plan_digest: Digest,
    /// Framed commitment over `(module_digest, plan_digest)`.
    pub cert_digest: Digest,
}

/// Verified audit report returned by [`verify_memory_plan_cert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MemoryPlanAuditReport {
    /// Certified statically-`Unique` (`rc == 1`) values.
    pub unique_values_verified: usize,
    /// Certified non-escaping `StackLocal` allocations.
    pub stack_local_verified: usize,
    /// Certified non-escaping `RegionArena` allocations.
    pub region_arena_verified: usize,
    /// Certified elided CoW / `rc == 1` mutator checks.
    pub elided_cow_checks_verified: usize,
    /// Certified unconditional `TryReuse` sites.
    pub unconditional_reuses_verified: usize,
    /// Certified unconditional `DismantleTake` sites.
    pub unconditional_dismantles_verified: usize,
    /// Certified unconditional `rc == 1` drops.
    pub unique_drops_verified: usize,
    /// Certified non-freeing `rc >= 2` drops.
    pub shared_drops_verified: usize,
    /// Proof grade (`Grade::Proved` on successful verification).
    pub grade: Grade,
}

/// Fail-closed error taxonomy for independent [`MemoryPlanCert`] verification.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum MemoryPlanCertError {
    /// Underlying ZIR module failed structural validation.
    #[error("invalid ZIR module during memory-plan certification: {0}")]
    InvalidZir(#[from] ZirError),
    /// Underlying Perceus RC plan failed balance or soundness verification.
    #[error("RC plan failed balance verification during memory-plan check: {0}")]
    InvalidRcPlan(#[from] RcPlanError),
    /// Certificate digest commitment disagreed with the module or plan.
    #[error("memory-plan certificate commitment mismatch: {reason}")]
    CertMismatch {
        /// Specific commitment check that failed.
        reason: &'static str,
    },
    /// Module contained an unsound multi-use `AliasClass::Unique` conflict.
    #[error("multi-use AliasClass::Unique conflict detected on value {value}")]
    MultiUseUniqueConflict {
        /// Conflicting value identifier.
        value: ValueId,
    },
    /// Plan claimed a stronger static cardinality than independently provable.
    #[error("unsound cardinality claim on value {value}: claimed {claimed:?}, proved {proved:?}")]
    UnsoundCardClaim {
        /// Value carrying the forged or unsound cardinality.
        value: ValueId,
        /// Claimed cardinality in the candidate plan.
        claimed: StaticCard,
        /// Authoritative cardinality proved by the verifier.
        proved: StaticCard,
    },
    /// Plan claimed a stronger static placement than independently provable.
    #[error("unsound placement claim on value {value}: claimed {claimed:?}, proved {proved:?}")]
    UnsoundPlacementClaim {
        /// Value carrying the forged or unsound placement.
        value: ValueId,
        /// Claimed placement in the candidate plan.
        claimed: StaticPlacement,
        /// Authoritative placement proved by the verifier.
        proved: StaticPlacement,
    },
    /// Plan claimed an unproven Perceus elision flag on `node`.
    #[error("unsound node elision claim on node {node}: {reason}")]
    UnsoundNodeElision {
        /// Offending node identifier.
        node: NodeId,
        /// Specific elision flag rejected.
        reason: &'static str,
    },
    /// Plan claimed an unproven entry/exit drop elision on `region`.
    #[error("unsound region drop elision claim on region {region}: {reason}")]
    UnsoundRegionElision {
        /// Offending region identifier.
        region: RegionId,
        /// Specific region mask rejected.
        reason: &'static str,
    },
    /// Plan claimed an unproven or external-root function parameter seed.
    #[error("unsound param seed on {func}[{param_index}] ({claimed:?}): {reason}")]
    UnsoundParamSeed {
        /// Offending function identifier.
        func: FuncId,
        /// Zero-based parameter slot.
        param_index: usize,
        /// Claimed parameter cardinality.
        claimed: StaticCard,
        /// Rejection reason.
        reason: &'static str,
    },
    /// Plan claimed an unproven function return cardinality.
    #[error(
        "unsound return card on {func}[{result_index}]: claimed {claimed:?}, proved {proved:?}"
    )]
    UnsoundReturnCard {
        /// Offending function identifier.
        func: FuncId,
        /// Zero-based result slot.
        result_index: usize,
        /// Claimed return cardinality.
        claimed: StaticCard,
        /// Authoritative proved return cardinality.
        proved: StaticCard,
    },
}

/// Computes the framed `Domain::Zir` BLAKE3 commitment over `(module_digest, plan_digest)`.
#[must_use]
pub fn compute_memory_plan_cert_digest(module_digest: Digest, plan_digest: Digest) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(MEMORY_PLAN_CERT_HASH_TAG);
    h.write_bytes(module_digest.as_bytes());
    h.write_bytes(plan_digest.as_bytes());
    h.finish()
}

/// Builds a [`MemoryPlanCert`] committing to `(module, plan)`.
///
/// # Errors
/// Returns [`MemoryPlanCertError::InvalidZir`] if `module` cannot be α-hashed.
pub fn build_memory_plan_cert(
    module: &ZirModule,
    interner: &Interner,
    plan: &StaticMemoryPlan,
) -> Result<MemoryPlanCert, MemoryPlanCertError> {
    let module_digest = alpha_hash_module(module, interner)?;
    let plan_digest = plan.digest();
    let cert_digest = compute_memory_plan_cert_digest(module_digest, plan_digest);
    Ok(MemoryPlanCert {
        module_digest,
        plan_digest,
        cert_digest,
    })
}

/// Independently verifies `cert` and `plan` against `(module, rc_plan)` in `O(V + E)` time.
///
/// A candidate plan is accepted if and only if:
/// 1. `module` validates structurally and `rc_plan` passes [`verify_rc_balance`],
/// 2. `cert` matches `alpha_hash_module(module)` and `plan.digest()`,
/// 3. `find_multi_use_unique_values_with_rc(module, Some(rc_plan))` reports zero conflicts, and
/// 4. Every cardinality, placement, and node/region elision claim in `plan` passes independent
///    structural escape/containment checks and is equal to or strictly more conservative than
///    the independently re-derived authoritative plan.
///
/// # Errors
/// Returns [`MemoryPlanCertError`] fail-closed on any commitment or soundness mismatch.
pub fn verify_memory_plan_cert(
    module: &ZirModule,
    interner: &Interner,
    rc_plan: &ModuleRcPlan,
    plan: &StaticMemoryPlan,
    cert: &MemoryPlanCert,
) -> Result<MemoryPlanAuditReport, MemoryPlanCertError> {
    validate_module(module)?;
    verify_rc_balance(module, rc_plan)?;

    let expected_mod = alpha_hash_module(module, interner)?;
    if cert.module_digest != expected_mod {
        return Err(MemoryPlanCertError::CertMismatch {
            reason: "module_digest disagrees with alpha_hash_module(module)",
        });
    }
    let expected_plan = plan.digest();
    if cert.plan_digest != expected_plan {
        return Err(MemoryPlanCertError::CertMismatch {
            reason: "plan_digest disagrees with plan.digest()",
        });
    }
    let expected_cert = compute_memory_plan_cert_digest(expected_mod, expected_plan);
    if cert.cert_digest != expected_cert {
        return Err(MemoryPlanCertError::CertMismatch {
            reason: "cert_digest disagrees with framed commitment",
        });
    }

    let conflicts = find_multi_use_unique_values_with_rc(module, Some(rc_plan));
    if let Some(&vid) = conflicts.first() {
        return Err(MemoryPlanCertError::MultiUseUniqueConflict { value: vid });
    }

    let truth =
        verify_param_seeds_inductive(module, rc_plan, &plan.func_param_seeds).map_err(|v| {
            MemoryPlanCertError::UnsoundParamSeed {
                func: v.func,
                param_index: v.param_index,
                claimed: v.claimed,
                reason: v.reason,
            }
        })?;
    let _ = verify_stack_local_placements(module, rc_plan, plan)?;
    let arena_rep = verify_region_arena_placements(module, rc_plan, plan)?;
    let mut report = verify_value_claims(module, plan, &truth, arena_rep.verified_arena_values)?;
    verify_node_elisions(module, plan, &truth, &mut report)?;
    verify_region_elisions(module, plan, &truth, &mut report)?;
    verify_func_return_cards(module, plan, &truth)?;

    Ok(report)
}

fn card_is_sound_demotion(claimed: StaticCard, proved: StaticCard) -> bool {
    if claimed == proved {
        return true;
    }
    // Demoting any heap cardinality to conservative `Dynamic` is always sound.
    matches!(claimed, StaticCard::Dynamic) && !matches!(proved, StaticCard::Scalar)
}

fn placement_is_sound_demotion(claimed: StaticPlacement, proved: StaticPlacement) -> bool {
    if claimed == proved {
        return true;
    }
    matches!(
        claimed,
        StaticPlacement::Heap | StaticPlacement::RegionArena { .. }
    ) && !matches!(proved, StaticPlacement::Register)
}

fn verify_value_claims(
    module: &ZirModule,
    plan: &StaticMemoryPlan,
    truth: &StaticMemoryPlan,
    region_arena_verified: usize,
) -> Result<MemoryPlanAuditReport, MemoryPlanCertError> {
    if plan.value_card.len() != module.values.len()
        || plan.value_placement.len() != module.values.len()
    {
        return Err(MemoryPlanCertError::CertMismatch {
            reason: "plan value table length disagrees with module.values.len()",
        });
    }
    let mut report = MemoryPlanAuditReport {
        unique_values_verified: 0,
        stack_local_verified: 0,
        region_arena_verified,
        elided_cow_checks_verified: 0,
        unconditional_reuses_verified: 0,
        unconditional_dismantles_verified: 0,
        unique_drops_verified: 0,
        shared_drops_verified: 0,
        grade: Grade::Proved,
    };
    for idx in 0..module.values.len() {
        let Ok(raw) = u32::try_from(idx) else {
            break;
        };
        let vid = ValueId(raw);
        let claimed_c = plan.card(vid);
        let proved_c = truth.card(vid);
        if !card_is_sound_demotion(claimed_c, proved_c) {
            return Err(MemoryPlanCertError::UnsoundCardClaim {
                value: vid,
                claimed: claimed_c,
                proved: proved_c,
            });
        }
        let claimed_p = plan.placement(vid);
        let proved_p = truth.placement(vid);
        if !placement_is_sound_demotion(claimed_p, proved_p) {
            return Err(MemoryPlanCertError::UnsoundPlacementClaim {
                value: vid,
                claimed: claimed_p,
                proved: proved_p,
            });
        }
        if claimed_c == StaticCard::Unique {
            report.unique_values_verified += 1;
        }
        if matches!(claimed_p, StaticPlacement::StackLocal { .. }) {
            report.stack_local_verified += 1;
        }
    }
    Ok(report)
}

fn check_elision_subset(
    nid: NodeId,
    claimed: NodeElisionPlan,
    proved: NodeElisionPlan,
) -> Result<(), MemoryPlanCertError> {
    if claimed.elide_cow_check && !proved.elide_cow_check {
        return Err(MemoryPlanCertError::UnsoundNodeElision {
            node: nid,
            reason: "elide_cow_check claimed without static uniqueness proof",
        });
    }
    if claimed.unconditional_reuse && !proved.unconditional_reuse {
        return Err(MemoryPlanCertError::UnsoundNodeElision {
            node: nid,
            reason: "unconditional_reuse claimed without static uniqueness proof",
        });
    }
    if claimed.unconditional_dismantle && !proved.unconditional_dismantle {
        return Err(MemoryPlanCertError::UnsoundNodeElision {
            node: nid,
            reason: "unconditional_dismantle claimed without static uniqueness proof",
        });
    }
    if (claimed.unique_pre_drop_mask & !proved.unique_pre_drop_mask) != 0
        || (claimed.unique_post_drop_mask & !proved.unique_post_drop_mask) != 0
    {
        return Err(MemoryPlanCertError::UnsoundNodeElision {
            node: nid,
            reason: "unique drop mask bit set on non-unique Drop op",
        });
    }
    if (claimed.shared_pre_drop_mask & !proved.shared_pre_drop_mask) != 0
        || (claimed.shared_post_drop_mask & !proved.shared_post_drop_mask) != 0
    {
        return Err(MemoryPlanCertError::UnsoundNodeElision {
            node: nid,
            reason: "shared drop mask bit set on non-KnownShared Drop op",
        });
    }
    Ok(())
}

fn verify_node_elisions(
    module: &ZirModule,
    plan: &StaticMemoryPlan,
    truth: &StaticMemoryPlan,
    report: &mut MemoryPlanAuditReport,
) -> Result<(), MemoryPlanCertError> {
    if plan.node_elisions.len() != module.nodes.len() {
        return Err(MemoryPlanCertError::CertMismatch {
            reason: "plan node_elisions length disagrees with module.nodes.len()",
        });
    }
    for idx in 0..module.nodes.len() {
        let Ok(raw) = u32::try_from(idx) else {
            break;
        };
        let nid = NodeId(raw);
        let claimed = plan.node_elision(nid);
        check_elision_subset(nid, claimed, truth.node_elision(nid))?;
        report.elided_cow_checks_verified += usize::from(claimed.elide_cow_check);
        report.unconditional_reuses_verified += usize::from(claimed.unconditional_reuse);
        report.unconditional_dismantles_verified += usize::from(claimed.unconditional_dismantle);
        report.unique_drops_verified += (claimed.unique_pre_drop_mask.count_ones()
            + claimed.unique_post_drop_mask.count_ones())
            as usize;
        report.shared_drops_verified += (claimed.shared_pre_drop_mask.count_ones()
            + claimed.shared_post_drop_mask.count_ones())
            as usize;
    }
    Ok(())
}

fn check_region_subset(
    rid: RegionId,
    claimed: RegionElisionPlan,
    proved: RegionElisionPlan,
) -> Result<(), MemoryPlanCertError> {
    if (claimed.unique_entry_drop_mask & !proved.unique_entry_drop_mask) != 0
        || (claimed.unique_exit_drop_mask & !proved.unique_exit_drop_mask) != 0
    {
        return Err(MemoryPlanCertError::UnsoundRegionElision {
            region: rid,
            reason: "unique entry/exit drop mask bit set on non-unique Drop op",
        });
    }
    if (claimed.shared_entry_drop_mask & !proved.shared_entry_drop_mask) != 0
        || (claimed.shared_exit_drop_mask & !proved.shared_exit_drop_mask) != 0
    {
        return Err(MemoryPlanCertError::UnsoundRegionElision {
            region: rid,
            reason: "shared entry/exit drop mask bit set on non-KnownShared Drop op",
        });
    }
    Ok(())
}

fn verify_region_elisions(
    module: &ZirModule,
    plan: &StaticMemoryPlan,
    truth: &StaticMemoryPlan,
    report: &mut MemoryPlanAuditReport,
) -> Result<(), MemoryPlanCertError> {
    if plan.region_elisions.len() != module.regions.len() {
        return Err(MemoryPlanCertError::CertMismatch {
            reason: "plan region_elisions length disagrees with module.regions.len()",
        });
    }
    for idx in 0..module.regions.len() {
        let Ok(raw) = u32::try_from(idx) else {
            break;
        };
        let rid = RegionId(raw);
        let claimed = plan.region_elision(rid);
        check_region_subset(rid, claimed, truth.region_elision(rid))?;
        report.unique_drops_verified += (claimed.unique_entry_drop_mask.count_ones()
            + claimed.unique_exit_drop_mask.count_ones())
            as usize;
        report.shared_drops_verified += (claimed.shared_entry_drop_mask.count_ones()
            + claimed.shared_exit_drop_mask.count_ones())
            as usize;
    }
    Ok(())
}

fn verify_func_return_cards(
    module: &ZirModule,
    plan: &StaticMemoryPlan,
    truth: &StaticMemoryPlan,
) -> Result<(), MemoryPlanCertError> {
    if plan.func_return_cards.len() != module.funcs.len()
        || plan.func_param_seeds.len() != module.funcs.len()
    {
        return Err(MemoryPlanCertError::CertMismatch {
            reason: "plan function tables length disagrees with module.funcs.len()",
        });
    }
    for idx in 0..module.funcs.len() {
        let Ok(raw) = u32::try_from(idx) else {
            break;
        };
        let fid = FuncId(raw);
        let claimed = plan
            .func_return_cards
            .get(fid)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        let proved = truth
            .func_return_cards
            .get(fid)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        if claimed.len() != proved.len() {
            return Err(MemoryPlanCertError::CertMismatch {
                reason: "plan func_return_cards arity disagrees with function body results",
            });
        }
        for (ri, (&cc, &pc)) in claimed.iter().zip(proved.iter()).enumerate() {
            if !card_is_sound_demotion(cc, pc) {
                return Err(MemoryPlanCertError::UnsoundReturnCard {
                    func: fid,
                    result_index: ri,
                    claimed: cc,
                    proved: pc,
                });
            }
        }
    }
    Ok(())
}
