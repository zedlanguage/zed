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
use crate::termination::TerminationCert;
use crate::termination_zir_ctx::{
    VerifiedCalleeContext, VerifiedCalleeInfo, ZirTerminationContext,
};
use crate::trace_order::{
    DisjointWriteWitness, HyperplaneWitness, TraceOrderCert, TraceOrderError, TraceOrderReport,
    check_version_rank_order,
};
use crate::trace_order_tier3::{
    GenRetentionSummary, summarize_gen_retention, verify_and_index_hyperplanes,
    verify_stream_plans_and_collect_delays,
};

struct VerifiedCertIndices<'a> {
    disjoint: FastHashMap<u32, &'a DisjointWriteWitness>,
    hyperplanes: FastHashMap<u32, &'a HyperplaneWitness>,
    term_sccs: FastHashMap<u32, &'a TerminationCert>,
    gen_retention: GenRetentionSummary,
    stream_delays: FastHashMap<u16, u32>,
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

    let disjoint = verify_and_index_disjoint(&cert.disjoint_witnesses)?;
    let hyperplanes = verify_and_index_hyperplanes(&cert.hyperplane_witnesses)?;
    let term_sccs = index_termination_certs(&cert.termination_certs)?;
    let stream_delays = verify_stream_plans_and_collect_delays(&module.stream_plans)?;
    let gen_retention = summarize_gen_retention(module);

    let indices = VerifiedCertIndices {
        disjoint,
        hyperplanes,
        term_sccs,
        gen_retention,
        stream_delays,
    };
    let scan = verify_module_ddg_ranks(module, &indices)?;
    let (grade, scc_members) =
        verify_zir_and_terminations(module, &cert.termination_certs, interner)?;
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

fn verify_and_index_disjoint(
    witnesses: &[DisjointWriteWitness],
) -> Result<FastHashMap<u32, &DisjointWriteWitness>, TraceOrderError> {
    let mut map: FastHashMap<u32, &DisjointWriteWitness> =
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
    }
    Ok(map)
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
        let src_rank = entry.source.and_then(|src| rank_by_val.get(src).copied());
        if let (Some(src), Some(sr)) = (entry.source, src_rank)
            && !check_version_rank_order(sr, entry.version_rank)
        {
            return Err(TraceOrderError::NonIncreasingVersionRank {
                value: entry.value,
                upstream: src,
            });
        }
        verify_rank_entry(
            module,
            entry,
            src_rank,
            indices,
            &mut counts,
            &mut rec_calls,
        )?;
    }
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
            if !indices.disjoint.contains_key(&witness_id) {
                return Err(TraceOrderError::MissingDisjointWitness {
                    value: entry.value,
                    witness_id,
                });
            }
            counts.t2 += 1;
        }
        DdgEdgeRank::Tier3GenLag {
            min_lag,
            max_window,
        } => {
            verify_gen_lag(entry.value, min_lag, max_window, indices.gen_retention)?;
            counts.t3 += 1;
        }
        DdgEdgeRank::Tier3Hyperplane { schedule_id } => {
            if !indices.hyperplanes.contains_key(&schedule_id) {
                return Err(TraceOrderError::MissingHyperplaneWitness {
                    value: entry.value,
                    schedule_id,
                });
            }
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
            verify_wave_delay(entry.value, delta_scope, min_delay, &indices.stream_delays)?;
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
    if let Some(sr) = src_rank
        && sr.epoch != ver_epoch
    {
        return Err(TraceOrderError::VersionedReadSourceEpochMismatch {
            value: entry.value,
            ver_epoch,
            source_epoch: sr.epoch,
        });
    }
    Ok(())
}

fn verify_gen_lag(
    value: ValueId,
    min_lag: u32,
    max_window: u32,
    retention: GenRetentionSummary,
) -> Result<(), TraceOrderError> {
    if min_lag == 0 || max_window < min_lag {
        return Err(TraceOrderError::InvalidGenLag {
            value,
            min_lag,
            max_window,
        });
    }
    if !retention.covers(max_window) {
        return Err(TraceOrderError::UngroundedGenLag {
            value,
            min_lag,
            max_window,
        });
    }
    Ok(())
}

fn verify_wave_delay(
    value: ValueId,
    delta_scope: u16,
    min_delay: u32,
    stream_delays: &FastHashMap<u16, u32>,
) -> Result<(), TraceOrderError> {
    if min_delay == 0 {
        return Err(TraceOrderError::InvalidWaveDelay {
            value,
            delta_scope,
            min_delay,
        });
    }
    let covered = stream_delays
        .get(&delta_scope)
        .is_some_and(|&max_d| max_d >= min_delay);
    if !covered {
        return Err(TraceOrderError::UngroundedWaveDelay {
            value,
            delta_scope,
            min_delay,
        });
    }
    Ok(())
}

fn is_branch_grounded(module: &ZirModule, value: ValueId) -> bool {
    module.values.get(value).is_some_and(|def| {
        let in_branch_region = module.regions.get(def.region).is_some_and(|reg| {
            matches!(
                reg.kind,
                RegionKind::GammaBranch | RegionKind::ElseBody | RegionKind::ElseHandler
            )
        });
        let from_branch_node = matches!(
            def.origin,
            ValueOrigin::NodeOutput { node, .. }
                if module.nodes.get(node).is_some_and(|n| {
                    matches!(n.kind, NodeKind::Gamma { .. } | NodeKind::ElseHandle { .. })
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
    let mut grade = Grade::Proved;
    for tc in term_certs {
        let (rep, members) = ctx
            .verify_cert_with_callees_and_members(tc, &callees)
            .map_err(|err| TraceOrderError::TerminationVerificationFailed {
                scc_id: tc.scc.scc_id,
                source: err,
            })?;
        if rep.grade < grade {
            grade = rep.grade;
        }
        let info = VerifiedCalleeInfo {
            is_proved_total: rep.verified_always_ends,
            static_bytes: rep.verified_static_bytes,
        };
        for m in &tc.scc.members {
            callees.insert_name(m.name.as_str(), info);
        }
        scc_members.insert(tc.scc.scc_id, members);
    }
    Ok((grade, scc_members))
}
