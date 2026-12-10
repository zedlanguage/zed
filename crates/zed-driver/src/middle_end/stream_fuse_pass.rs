//! Release middle-end `R5-02a/stream-fuse` optimization pass and independent
//! fail-closed `zed-verify::verify_stream_fuse_cert` checker.
//!
//! Runs `zed_opt::optimize_stream_plan` over every attached [`StreamPlan`] in
//! `module.stream_plans`, replays every emitted [`StreamFuseCert`] independently
//! in `zed-verify` requiring [`zed_verify::Grade::Proved`], and replaces
//! `module.stream_plans` atomically only after every plan and certificate passes.

#![forbid(unsafe_code)]

use zed_opt::{StreamFuseConfig, optimize_stream_plan};
use zed_verify::{StreamFuseAuditReport, StreamFuseCert, verify_stream_fuse_cert};
use zed_zir::{StreamPlan, ZirModule, validate_module, validate_stream_plan};

use crate::DriverError;
use crate::oracle_opt::ensure_proved_grade;

/// Summary counters returned by [`run_stream_fuse_pass`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StreamFusePassReport {
    /// Total `StreamPlan`s processed by `zed-opt::stream_fuse`.
    pub plans_optimized: usize,
    /// Total `StreamFuseCert`s independently verified to `Grade::Proved`.
    pub certs_verified: usize,
    /// Duplicate indexed `Arrangement` stages merged by CSE.
    pub arrangements_shared: usize,
    /// Ephemeral-left `StreamJoin`/`StreamSemijoin` stages lowered to one-sided probes.
    pub one_sided_joins: usize,
    /// Redundant `Distinct` stages statically elided via remap conservation witnesses.
    pub distincts_elided: usize,
    /// Push-pull `Map`/`Where`/`Fold` chains fused into `FusedPushPull`.
    pub chains_fused: usize,
    /// Total intermediate stages eliminated across all plans.
    pub stages_eliminated: usize,
}

/// Optimizes every [`StreamPlan`] in `module.stream_plans` using
/// [`zed_opt::optimize_stream_plan`] and independently verifies every emitted
/// [`StreamFuseCert`] fail-closed via [`zed_verify::verify_stream_fuse_cert`].
///
/// Leaves `module.stream_plans` untouched if any plan or certificate fails.
///
/// # Errors
/// Returns [`DriverError`] on any invalid stream plan, failed fusion, tampered or
/// unprovable certificate, or post-fusion ZIR validation error.
pub fn run_stream_fuse_pass(module: &mut ZirModule) -> Result<StreamFusePassReport, DriverError> {
    if module.stream_plans.is_empty() {
        return Ok(StreamFusePassReport::default());
    }
    let cfg = StreamFuseConfig {
        self_verify_cert: false,
        ..StreamFuseConfig::all()
    };
    let mut optimized_plans = Vec::with_capacity(module.stream_plans.len());
    let mut report = StreamFusePassReport::default();

    for before in &module.stream_plans {
        validate_stream_plan(before).map_err(stream_fuse_err)?;
        let res = optimize_stream_plan(before, &cfg).map_err(stream_fuse_err)?;
        validate_stream_plan(&res.optimized).map_err(stream_fuse_err)?;
        let audit = verify_stream_fuse_cert_strict(before, &res.optimized, &res.cert)?;
        report.plans_optimized += 1;
        report.certs_verified += 1;
        report.arrangements_shared += audit.arrangements_shared;
        report.one_sided_joins += audit.one_sided_joins;
        report.distincts_elided += audit.distincts_elided;
        report.chains_fused += audit.chains_fused;
        report.stages_eliminated += res.stats.stages_eliminated;
        optimized_plans.push(res.optimized);
    }

    let prev = std::mem::replace(&mut module.stream_plans, optimized_plans);
    if let Err(err) = validate_module(module) {
        module.stream_plans = prev;
        return Err(stream_fuse_err(err));
    }
    Ok(report)
}

/// Independently verifies `cert` connecting `before` to `after` in `zed-verify`
/// and requires [`zed_verify::Grade::Proved`].
///
/// # Errors
/// Returns [`DriverError`] when verification rejects `cert` or yields a sub-proof grade.
pub fn verify_stream_fuse_cert_strict(
    before: &StreamPlan,
    after: &StreamPlan,
    cert: &StreamFuseCert,
) -> Result<StreamFuseAuditReport, DriverError> {
    let audit = verify_stream_fuse_cert(before, after, cert).map_err(stream_fuse_err)?;
    ensure_proved_grade(audit.grade)?;
    Ok(audit)
}

fn stream_fuse_err(err: impl std::fmt::Display) -> DriverError {
    DriverError::Runtime(format!("stream-fuse pass failed: {err}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_hash::{Domain, Hasher};
    use zed_zir::{
        KeyExtractorOp, OrderTag, StreamEffect, StreamFoldOp, StreamInjectivityWitness,
        StreamMapOp, StreamPredOp, StreamStage, StreamStageId, StreamStageKind, WaveScopeDepth,
        ZirCatalogEntry, ZirEdgeInvertibility, ZirProofGrade,
    };

    fn mk_stage(id: u32, kind: StreamStageKind) -> StreamStage {
        StreamStage {
            id: StreamStageId(id),
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
            effect: StreamEffect::Pure,
            kind,
        }
    }

    fn sample_fusible_plan() -> StreamPlan {
        let mut h = Hasher::new(Domain::Cert);
        h.write_str("stream_fuse_pass.test.witness");
        let wit = StreamInjectivityWitness {
            catalog_entry: ZirCatalogEntry::StrictMonotone,
            invertibility: ZirEdgeInvertibility::Bijective,
            grade: ZirProofGrade::Proved,
            requires_collision_atom: false,
            cert_digest: h.finish(),
        };
        let sid = StreamStageId;
        StreamPlan {
            stages: vec![
                mk_stage(
                    0,
                    StreamStageKind::Source {
                        source_id: 0,
                        initially_distinct: true,
                    },
                ),
                mk_stage(
                    1,
                    StreamStageKind::Where {
                        input: sid(0),
                        pred: StreamPredOp::ValueGt(0),
                    },
                ),
                mk_stage(
                    2,
                    StreamStageKind::Map {
                        input: sid(1),
                        op: StreamMapOp::AddConst(1),
                        invertibility: ZirEdgeInvertibility::Bijective,
                        witness: Some(wit),
                    },
                ),
                mk_stage(3, StreamStageKind::Distinct { input: sid(2) }),
                mk_stage(
                    4,
                    StreamStageKind::Fold {
                        input: sid(3),
                        op: StreamFoldOp::CountWeighted,
                    },
                ),
                mk_stage(
                    5,
                    StreamStageKind::Source {
                        source_id: 1,
                        initially_distinct: false,
                    },
                ),
                mk_stage(
                    6,
                    StreamStageKind::Arrangement {
                        input: sid(5),
                        key_extractor: KeyExtractorOp::IdentityKey,
                        order: OrderTag::Lex,
                        scope: WaveScopeDepth(0),
                    },
                ),
                mk_stage(
                    7,
                    StreamStageKind::Arrangement {
                        input: sid(5),
                        key_extractor: KeyExtractorOp::IdentityKey,
                        order: OrderTag::Lex,
                        scope: WaveScopeDepth(0),
                    },
                ),
                mk_stage(
                    8,
                    StreamStageKind::StreamJoin {
                        left: sid(0),
                        right: sid(7),
                        one_sided_left_ephemeral: false,
                    },
                ),
            ],
            outputs: vec![sid(4), sid(8)],
        }
    }

    #[test]
    fn stream_fuse_pass_optimizes_verifies_and_rejects_tampered_cert_and_cycles() {
        let mut empty = ZirModule::new();
        let r0 = run_stream_fuse_pass(&mut empty).expect("empty module");
        assert_eq!(r0, StreamFusePassReport::default());

        let plan = sample_fusible_plan();
        let mut m = ZirModule::new();
        m.stream_plans.push(plan.clone());
        let rep = run_stream_fuse_pass(&mut m).expect("valid stream fuse pass");
        assert_eq!(rep.plans_optimized, 1);
        assert_eq!(rep.certs_verified, 1);
        assert!(rep.arrangements_shared >= 1);
        assert!(rep.distincts_elided >= 1);
        assert!(rep.chains_fused >= 1);
        assert!(rep.stages_eliminated >= 2);

        // Negative control 1: tampered certificate MUST fail closed!
        let opt_res = optimize_stream_plan(&plan, &StreamFuseConfig::all()).expect("opt");
        let mut bad_cert = opt_res.cert.clone();
        bad_cert.cert_digest.0[0] ^= 0x55;
        let err = verify_stream_fuse_cert_strict(&plan, &opt_res.optimized, &bad_cert)
            .expect_err("tampered stream fuse cert must fail closed");
        assert!(err.to_string().contains("stream-fuse pass failed"));

        // Negative control 2: zero-delay cycle MUST fail closed and leave module untouched!
        let bad_plan = StreamPlan {
            stages: vec![mk_stage(
                0,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::Identity,
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            )],
            outputs: vec![StreamStageId(0)],
        };
        let mut bad_mod = ZirModule::new();
        bad_mod.stream_plans.push(bad_plan.clone());
        assert!(run_stream_fuse_pass(&mut bad_mod).is_err());
        assert_eq!(bad_mod.stream_plans, vec![bad_plan]);
    }
}
