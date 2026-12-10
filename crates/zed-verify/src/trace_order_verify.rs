#![forbid(unsafe_code)]

//! Core `O(V + E)` implementation of [`crate::trace_order::verify_trace_order_cert`]
//! grounding DDG Tiers 1, 2, and 3 directly against untrusted [`zed_zir::ZirModule`].

use zed_ds::{BitSet, DenseMap, Id};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_zir::{
    ApplyTarget, DdgEdgeRank, FuncId, NodeKind, RegionKind, ValueDdgRank, ValueId, ValueOrigin,
    VersionRank, ZirModule, alpha_hash_module, validate_module,
};

use crate::Grade;
use crate::termination::{TerminationCert, TerminationVerifyError};
use crate::termination_zir_ctx::{VerifiedCalleeContext, ZirTerminationContext};
use crate::trace_order::{
    DisjointWriteWitness, GenLagWitness, HyperplaneWitness, TraceOrderCert, TraceOrderError,
    TraceOrderReport, WaveDelayWitness, check_version_rank_order,
};
use crate::trace_order_disjoint::{
    RegionWriteKeys, index_region_keyed_writes, verify_and_index_disjoint,
    verify_disjoint_write_grounding,
};
use crate::trace_order_scc::{verify_operand_rank_order, verify_recursive_scc_completeness};
use crate::trace_order_stream::verify_all_stream_plans;
use crate::trace_order_tier3::{
    index_gen_lag_witnesses, index_wave_delay_witnesses, verify_and_index_hyperplanes,
    verify_gen_lag_bound, verify_hyperplane_grounding, verify_wave_delay_bound,
};

struct VerifiedCertIndices<'a> {
    disjoint: FastHashMap<u32, &'a DisjointWriteWitness>,
    hyperplanes: FastHashMap<u32, &'a HyperplaneWitness>,
    gen_lags: FastHashMap<ValueId, GenLagWitness>,
    wave_delays: FastHashMap<ValueId, WaveDelayWitness>,
    term_sccs: FastHashMap<u32, &'a TerminationCert>,
    region_write_keys: RegionWriteKeys,
}

pub(crate) fn verify_trace_order_cert_impl(
    module: &ZirModule,
    cert: &TraceOrderCert,
    interner: &Interner,
) -> Result<TraceOrderReport, TraceOrderError> {
    if !cert.verify_digest() {
        return Err(TraceOrderError::DigestMismatch);
    }
    let actual_hash =
        alpha_hash_module(module, interner).map_err(|e| TraceOrderError::InvalidZirModule {
            detail: e.to_string(),
        })?;
    if actual_hash != cert.module_alpha_hash {
        return Err(TraceOrderError::ModuleAlphaHashMismatch {
            expected: cert.module_alpha_hash,
            found: actual_hash,
        });
    }

    let disjoint = verify_and_index_disjoint(module, &cert.disjoint_witnesses)?;
    let hyperplanes = verify_and_index_hyperplanes(module, &cert.hyperplane_witnesses)?;
    let gen_lags = index_gen_lag_witnesses(module, &cert.gen_lag_witnesses)?;
    let wave_delays = index_wave_delay_witnesses(module, &cert.wave_delay_witnesses)?;
    let term_sccs = index_termination_certs(&cert.termination_certs)?;
    verify_all_stream_plans(&module.stream_plans)?;
    let region_write_keys = index_region_keyed_writes(module);

    let indices = VerifiedCertIndices {
        disjoint,
        hyperplanes,
        gen_lags,
        wave_delays,
        term_sccs,
        region_write_keys,
    };
    let scan = verify_module_ddg_ranks(module, &indices)?;
    let (mut grade, scc_members) =
        verify_zir_and_terminations(module, &cert.termination_certs, interner)?;
    let scc_info = verify_recursive_scc_completeness(module, &scc_members)?;
    if scc_info.has_unresolved_indirect && grade > Grade::Checked {
        grade = Grade::Checked;
    }
    verify_rec_call_grounding(module, &scan.rec_calls, &scc_members)?;

    Ok(TraceOrderReport {
        grade,
        module_alpha_hash: actual_hash,
        cert_digest: cert.cert_digest,
        tier1_count: scan.counts.t1,
        tier2_count: scan.counts.t2,
        tier3_count: scan.counts.t3,
        verified_stream_plans: module.stream_plans.len(),
    })
}

fn index_termination_certs(
    certs: &[TerminationCert],
) -> Result<FastHashMap<u32, &TerminationCert>, TraceOrderError> {
    let mut map: FastHashMap<u32, &TerminationCert> =
        FastHashMap::with_capacity_and_hasher(certs.len(), Default::default());
    for tc in certs {
        if map.insert(tc.scc.scc_id, tc).is_some() {
            return Err(TraceOrderError::DuplicateTerminationCert {
                scc_id: tc.scc.scc_id,
            });
        }
    }
    Ok(map)
}

struct RankScanResult {
    counts: TierCounts,
    rec_calls: Vec<(ValueId, u32)>,
}

fn verify_module_ddg_ranks(
    module: &ZirModule,
    indices: &VerifiedCertIndices<'_>,
) -> Result<RankScanResult, TraceOrderError> {
    if module.ddg_ranks.is_empty() && !module.nodes.is_empty() {
        return Err(TraceOrderError::EmptyDdgRanks {
            node_count: module.nodes.len(),
        });
    }
    let val_count = module.values.len();
    let mut seen = BitSet::with_capacity(val_count);
    let mut rank_by_val: DenseMap<ValueId, VersionRank> =
        DenseMap::with_capacity(module.ddg_ranks.len());

    for entry in &module.ddg_ranks {
        if entry.value.index() >= val_count {
            return Err(TraceOrderError::OutOfBoundsValue {
                value: entry.value,
                count: val_count,
            });
        }
        if !seen.insert(entry.value.index()) {
            return Err(TraceOrderError::DuplicateValueRank { value: entry.value });
        }
        if let Some(src) = entry.source {
            if src.index() >= val_count {
                return Err(TraceOrderError::OutOfBoundsValue {
                    value: src,
                    count: val_count,
                });
            }
            if src == entry.value {
                return Err(TraceOrderError::SelfReferentialRank { value: entry.value });
            }
        }
        rank_by_val.insert(entry.value, entry.version_rank);
    }

    let mut counts = TierCounts::default();
    let mut rec_calls = Vec::new();
    for entry in &module.ddg_ranks {
        let src_rank = match entry.source {
            Some(src) => match rank_by_val.get(src).copied() {
                Some(sr) => {
                    if !check_version_rank_order(sr, entry.version_rank) {
                        return Err(TraceOrderError::NonIncreasingVersionRank {
                            value: entry.value,
                            upstream: src,
                        });
                    }
                    Some(sr)
                }
                None => {
                    if matches!(entry.edge_rank, DdgEdgeRank::Tier2VersionedRead { .. }) {
                        return Err(TraceOrderError::VersionedReadWithoutRankedSource {
                            value: entry.value,
                        });
                    }
                    return Err(TraceOrderError::UnrankedSource {
                        value: entry.value,
                        source_value: src,
                    });
                }
            },
            None => None,
        };
        verify_rank_entry(
            module,
            entry,
            src_rank,
            indices,
            &mut counts,
            &mut rec_calls,
        )?;
    }
    verify_operand_rank_order(module, &rank_by_val)?;
    Ok(RankScanResult { counts, rec_calls })
}

#[derive(Default)]
struct TierCounts {
    t1: usize,
    t2: usize,
    t3: usize,
}

fn verify_rank_entry(
    module: &ZirModule,
    entry: &ValueDdgRank,
    src_rank: Option<VersionRank>,
    indices: &VerifiedCertIndices<'_>,
    counts: &mut TierCounts,
    rec_calls: &mut Vec<(ValueId, u32)>,
) -> Result<(), TraceOrderError> {
    match entry.edge_rank {
        DdgEdgeRank::Tier1Static => counts.t1 += 1,
        DdgEdgeRank::Tier2BranchInduced => {
            if !is_branch_grounded(module, entry.value) {
                return Err(TraceOrderError::UngroundedBranchInduced { value: entry.value });
            }
            counts.t2 += 1;
        }
        DdgEdgeRank::Tier2VersionedRead { ver_epoch } => {
            verify_versioned_read(entry, src_rank, ver_epoch)?;
            counts.t2 += 1;
        }
        DdgEdgeRank::Tier2DisjointWrite { witness_id } => {
            let Some(&witness) = indices.disjoint.get(&witness_id) else {
                return Err(TraceOrderError::MissingDisjointWitness {
                    value: entry.value,
                    witness_id,
                });
            };
            verify_disjoint_write_grounding(
                module,
                entry.value,
                witness,
                &indices.region_write_keys,
            )?;
            counts.t2 += 1;
        }
        DdgEdgeRank::Tier3GenLag {
            min_lag,
            max_window,
        } => {
            let witness = indices.gen_lags.get(&entry.value).copied();
            verify_gen_lag_bound(module, entry.value, min_lag, max_window, witness)?;
            counts.t3 += 1;
        }
        DdgEdgeRank::Tier3Hyperplane { schedule_id } => {
            let Some(&witness) = indices.hyperplanes.get(&schedule_id) else {
                return Err(TraceOrderError::MissingHyperplaneWitness {
                    value: entry.value,
                    schedule_id,
                });
            };
            verify_hyperplane_grounding(module, entry.value, witness)?;
            counts.t3 += 1;
        }
        DdgEdgeRank::Tier3RecCall { scc_id } => {
            if !indices.term_sccs.contains_key(&scc_id) {
                return Err(TraceOrderError::MissingTerminationCert {
                    value: entry.value,
                    scc_id,
                });
            }
            rec_calls.push((entry.value, scc_id));
            counts.t3 += 1;
        }
        DdgEdgeRank::Tier3WaveDelay {
            delta_scope,
            min_delay,
        } => {
            let witness = indices.wave_delays.get(&entry.value).copied();
            verify_wave_delay_bound(module, entry.value, delta_scope, min_delay, witness)?;
            counts.t3 += 1;
        }
    }
    Ok(())
}

fn verify_versioned_read(
    entry: &ValueDdgRank,
    src_rank: Option<VersionRank>,
    ver_epoch: u64,
) -> Result<(), TraceOrderError> {
    if ver_epoch > entry.version_rank.epoch {
        return Err(TraceOrderError::FutureVersionedRead {
            value: entry.value,
            ver_epoch,
            value_epoch: entry.version_rank.epoch,
        });
    }
    let Some(sr) = src_rank else {
        return Err(TraceOrderError::VersionedReadWithoutRankedSource { value: entry.value });
    };
    if sr.epoch != ver_epoch {
        return Err(TraceOrderError::VersionedReadSourceEpochMismatch {
            value: entry.value,
            ver_epoch,
            source_epoch: sr.epoch,
        });
    }
    Ok(())
}

fn is_branch_grounded(module: &ZirModule, value: ValueId) -> bool {
    module.values.get(value).is_some_and(|def| {
        let in_branch_region = module.regions.get(def.region).is_some_and(|reg| {
            matches!(
                reg.kind,
                RegionKind::GammaBranch
                    | RegionKind::ParBoolBranch
                    | RegionKind::ElseBody
                    | RegionKind::ElseHandler
            )
        });
        let from_branch_node = matches!(
            def.origin,
            ValueOrigin::NodeOutput { node, .. }
                if module.nodes.get(node).is_some_and(|n| {
                    matches!(
                        n.kind,
                        NodeKind::Gamma { .. }
                            | NodeKind::ParBool { .. }
                            | NodeKind::ElseHandle { .. }
                    )
                })
        );
        in_branch_region || from_branch_node
    })
}

fn verify_rec_call_grounding(
    module: &ZirModule,
    rec_calls: &[(ValueId, u32)],
    scc_members: &FastHashMap<u32, FastHashSet<FuncId>>,
) -> Result<(), TraceOrderError> {
    for &(value, scc_id) in rec_calls {
        let grounded = matches!(
            module.values.get(value).map(|d| d.origin),
            Some(ValueOrigin::NodeOutput { node, .. })
                if matches!(
                    module.nodes.get(node).map(|n| n.kind),
                    Some(NodeKind::Apply {
                        target: ApplyTarget::Direct(callee)
                    }) if scc_members.get(&scc_id).is_some_and(|m| m.contains(&callee))
                )
        );
        if !grounded {
            return Err(TraceOrderError::UngroundedRecCall { value, scc_id });
        }
    }
    Ok(())
}

fn verify_zir_and_terminations(
    module: &ZirModule,
    term_certs: &[TerminationCert],
    interner: &Interner,
) -> Result<(Grade, FastHashMap<u32, FastHashSet<FuncId>>), TraceOrderError> {
    if term_certs.is_empty() {
        validate_module(module).map_err(|e| TraceOrderError::InvalidZirModule {
            detail: e.to_string(),
        })?;
        return Ok((Grade::Proved, FastHashMap::default()));
    }
    let ctx = ZirTerminationContext::new(module, interner).map_err(|e| {
        TraceOrderError::InvalidZirModule {
            detail: e.to_string(),
        }
    })?;
    let mut callees = VerifiedCalleeContext::new();
    let mut scc_members: FastHashMap<u32, FastHashSet<FuncId>> =
        FastHashMap::with_capacity_and_hasher(term_certs.len(), Default::default());
    let mut certified_fids: FastHashSet<FuncId> = FastHashSet::default();
    let mut fid_to_scc: FastHashMap<FuncId, u32> = FastHashMap::default();
    let mut grade = Grade::Proved;
    for tc in term_certs {
        let (rep, members) = ctx
            .verify_cert_with_callees_and_members(tc, &mut callees)
            .map_err(|err| TraceOrderError::TerminationVerificationFailed {
                scc_id: tc.scc.scc_id,
                source: err,
            })?;
        if rep.grade < grade {
            grade = rep.grade;
        }
        for &fid in &members {
            certified_fids.insert(fid);
            fid_to_scc.insert(fid, tc.scc.scc_id);
        }
        scc_members.insert(tc.scc.scc_id, members);
    }
    let violations = ctx.find_uncertified_caller_bound_violations(&certified_fids, &callees);
    if let Some(&bad_fid) = violations.iter().min_by_key(|f| f.0) {
        let scc_id = fid_to_scc.get(&bad_fid).copied().unwrap_or(0);
        return Err(TraceOrderError::TerminationVerificationFailed {
            scc_id,
            source: TerminationVerifyError::ZirBindingMismatch {
                detail: "uncertified caller violates verified callee parameter bounds",
            },
        });
    }
    Ok((grade, scc_members))
}
