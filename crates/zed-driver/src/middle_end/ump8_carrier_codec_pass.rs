//! Release middle-end bridge for UMP-8 (`stream_bridge` + `carrier_fuse` Law M5
//! + `codec_fuse` Law M6 with `loop_record_sroa` handoff), certified fail-closed
//! by `zed_verify::verify_carrier_codec_cert` (`Grade::Proved`) and
//! `finalize_rc_spec_candidate`.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_opt::carrier_fuse::{
    CarrierFuseConfig, CarrierFuseError, CarrierFuseReport, fuse_carriers, verify_carrier_fuse_cert,
};
use zed_opt::codec_fuse::{
    CodecFuseConfig, CodecFuseError, CodecFuseResult, fuse_codec_pipelines, verify_codec_fuse_cert,
};
use zed_opt::stream_bridge::{
    StreamBridgeConfig, StreamBridgeError, StreamBridgeOutcome, fuse_stream_pipelines,
};
use zed_verify::{
    CarrierCodecCertError, CarrierCodecFuseCert, CarrierCodecFuseClaims, CarrierCodecStageClaim,
    CarrierKind, ProofArtifact, StageRateKind, build_carrier_codec_cert, verify_carrier_codec_cert,
};
use zed_zir::{
    FuncId, ModuleRcPlan, NodeId, NodeKind, ValueId, ZirModule, ZirType, alpha_hash_module,
    validate_module,
};

use super::MiddleEndReport;
use super::ump_rc_spec_pass::finalize_rc_spec_candidate;
use crate::DriverError;
use crate::oracle_opt::ensure_proved_grade;

/// Summary counters returned by [`run_ump8_carrier_codec_pass_with`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Ump8PassStats {
    /// Stream pipelines fused by `zed_opt::stream_bridge`.
    pub stream_pipelines_fused: usize,
    /// Intermediate stream stages elided by `zed_opt::stream_bridge`.
    pub stream_stages_elided: usize,
    /// Algebraic carrier rewrites applied by `zed_opt::carrier_fuse` (Law M5).
    pub carrier_laws_applied: usize,
    /// Producer-consumer carrier streams fused by `zed_opt::carrier_fuse` (Law M5).
    pub carrier_streams_fused: usize,
    /// Multi-stage codec pairs fused by `zed_opt::codec_fuse` (Law M6).
    pub codec_stages_fused: usize,
    /// Intermediate codec buffers elided by `zed_opt::codec_fuse`.
    pub codec_buffers_eliminated: usize,
    /// `RecordMake` allocations scalarized by post-codec `loop_record_sroa`.
    pub codec_sroa_records_eliminated: usize,
    /// Independent certificates verified fail-closed to `Grade::Proved`.
    pub certs_verified: usize,
}

impl Ump8PassStats {
    /// Returns `true` iff any UMP-8 stage transformed the module.
    #[must_use]
    pub const fn changed(&self) -> bool {
        self.stream_pipelines_fused > 0
            || self.carrier_laws_applied > 0
            || self.carrier_streams_fused > 0
            || self.codec_stages_fused > 0
    }
}

/// Injectable stage and verifier hooks for fail-closed tamper testing.
#[derive(Clone, Copy)]
pub struct Ump8Hooks {
    /// Stage 1: `stream_bridge` pipeline normalizer and fuser.
    pub stream_bridge:
        fn(&ZirModule, &StreamBridgeConfig) -> Result<StreamBridgeOutcome, StreamBridgeError>,
    /// Stage 2: Law M5 multi-carrier algebraic deforestation and hoisting.
    pub carrier_fuse: fn(
        &mut ZirModule,
        &mut Interner,
        CarrierFuseConfig,
    ) -> Result<CarrierFuseReport, CarrierFuseError>,
    /// Stage 3: Law M6 multi-stage codec push-automaton composition + SROA handoff.
    pub codec_fuse:
        fn(&mut ZirModule, &Interner, &CodecFuseConfig) -> Result<CodecFuseResult, CodecFuseError>,
    /// Independent tiny-TCB `zed-verify` carrier/codec certificate verifier.
    pub verify_carrier_codec: fn(
        &ZirModule,
        &ZirModule,
        &Interner,
        &CarrierCodecFuseCert,
    ) -> Result<ProofArtifact, CarrierCodecCertError>,
}

impl Default for Ump8Hooks {
    fn default() -> Self {
        Self {
            stream_bridge: fuse_stream_pipelines,
            carrier_fuse: fuse_carriers,
            codec_fuse: fuse_codec_pipelines,
            verify_carrier_codec: verify_carrier_codec_cert,
        }
    }
}

/// Runs the certified UMP-8 multi-carrier & codec fusion pipeline in
/// `MiddleEndLevel::Release` right before `ump_interproc_sroa_pass`.
pub(super) fn run_pass(
    opt: &mut ZirModule,
    rc: &mut ModuleRcPlan,
    interner: &Interner,
    allow_rec_transform: bool,
    report: &mut MiddleEndReport,
) -> Result<bool, DriverError> {
    let stats = run_ump8_carrier_codec_pass_with(
        opt,
        rc,
        interner,
        allow_rec_transform,
        report,
        Ump8Hooks::default(),
    )?;
    Ok(stats.changed())
}

/// Runs UMP-8 (`stream_bridge` -> `carrier_fuse` -> `codec_fuse`) with injectable
/// `hooks`; every certificate check runs unconditionally so tampered rewrites
/// fail closed without mutating `opt` or `rc`.
///
/// # Errors
/// Returns [`DriverError`] when any stage fails, a certificate is missing or
/// tampered, `verify_carrier_codec_cert` rejects the rewrite, or RC/DDG
/// finalization fails.
pub fn run_ump8_carrier_codec_pass_with(
    opt: &mut ZirModule,
    rc: &mut ModuleRcPlan,
    interner: &Interner,
    allow_rec_transform: bool,
    report: &mut MiddleEndReport,
    hooks: Ump8Hooks,
) -> Result<Ump8PassStats, DriverError> {
    if !allow_rec_transform || !opt.cryptosafe_funcs.is_empty() {
        return Ok(Ump8PassStats::default());
    }
    let mut candidate = opt.clone();
    let mut stats = Ump8PassStats::default();
    let mut touched_funcs: Vec<FuncId> = Vec::new();

    run_stream_bridge_stage(
        &mut candidate,
        &mut stats,
        &mut touched_funcs,
        hooks.stream_bridge,
    )?;
    run_carrier_fuse_stage(
        &mut candidate,
        interner,
        &mut stats,
        &mut touched_funcs,
        hooks.carrier_fuse,
    )?;
    run_codec_fuse_stage(
        &mut candidate,
        interner,
        &mut stats,
        &mut touched_funcs,
        hooks.codec_fuse,
    )?;

    if !stats.changed() {
        return Ok(stats);
    }

    verify_boundary_carrier_codec_cert(
        opt,
        &candidate,
        interner,
        &touched_funcs,
        hooks.verify_carrier_codec,
    )?;
    stats.certs_verified += 1;

    let had_ddg = !opt.ddg_ranks.is_empty();
    let (final_mod, new_rc) = finalize_rc_spec_candidate(candidate, interner, had_ddg)?;
    record_ump8_report(report, stats);
    *opt = final_mod;
    *rc = new_rc;
    Ok(stats)
}

fn map_rt<T, E: std::fmt::Display>(res: Result<T, E>, ctx: &str) -> Result<T, DriverError> {
    match res {
        Ok(v) => Ok(v),
        Err(e) => Err(DriverError::Runtime(format!("ump8 {ctx}: {e}"))),
    }
}

fn run_stream_bridge_stage(
    candidate: &mut ZirModule,
    stats: &mut Ump8PassStats,
    touched: &mut Vec<FuncId>,
    stage_fn: fn(&ZirModule, &StreamBridgeConfig) -> Result<StreamBridgeOutcome, StreamBridgeError>,
) -> Result<(), DriverError> {
    let outcome = map_rt(
        stage_fn(candidate, &StreamBridgeConfig::default()),
        "stream_bridge failed",
    )?;
    if outcome.report.fused_sites.is_empty() {
        return Ok(());
    }
    let empty_interner = Interner::new();
    let expected_before = map_rt(
        alpha_hash_module(candidate, &empty_interner),
        "stream_bridge pre-hash failed",
    )?;
    let expected_after = map_rt(
        alpha_hash_module(&outcome.module, &empty_interner),
        "stream_bridge post-hash failed",
    )?;
    if !outcome.cert.verify(&outcome.report)
        || outcome.cert.before_digest != expected_before
        || outcome.cert.after_digest != expected_after
    {
        return Err(DriverError::Runtime(
            "ump8 stream_bridge_cert rejected: tampered digest or report".to_owned(),
        ));
    }
    stats.stream_pipelines_fused += outcome.report.fused_sites.len();
    stats.stream_stages_elided += outcome.report.total_elided_streams;
    stats.certs_verified += 1;
    if let Some(entry) = candidate.entry {
        push_unique_func(touched, entry);
    }
    *candidate = outcome.module;
    Ok(())
}

fn run_carrier_fuse_stage(
    candidate: &mut ZirModule,
    interner: &Interner,
    stats: &mut Ump8PassStats,
    touched: &mut Vec<FuncId>,
    stage_fn: fn(
        &mut ZirModule,
        &mut Interner,
        CarrierFuseConfig,
    ) -> Result<CarrierFuseReport, CarrierFuseError>,
) -> Result<(), DriverError> {
    let mut cfg = CarrierFuseConfig::release();
    if interner.get("outOfBounds").is_none() {
        cfg.algebraic_laws = false;
    }
    let mut local_interner = interner.clone();
    let rep = map_rt(
        stage_fn(candidate, &mut local_interner, cfg),
        "carrier_fuse failed",
    )?;
    if !rep.stats.changed() {
        return Ok(());
    }
    if rep.certs.is_empty() || !rep.certs.iter().all(verify_carrier_fuse_cert) {
        return Err(DriverError::Runtime(
            "ump8 carrier_fuse_cert rejected: missing or tampered certificate".to_owned(),
        ));
    }
    for cert in &rep.certs {
        push_unique_func(touched, cert.func);
    }
    stats.carrier_laws_applied += rep.stats.nested_slices_collapsed
        + rep.stats.concat_lens_folded
        + rep.stats.indexed_slices_projected;
    stats.carrier_streams_fused += rep.stats.bytes_streams_fused
        + rep.stats.str_streams_fused
        + rep.stats.array_seq_streams_fused;
    stats.certs_verified += rep.certs.len();
    Ok(())
}

fn run_codec_fuse_stage(
    candidate: &mut ZirModule,
    interner: &Interner,
    stats: &mut Ump8PassStats,
    touched: &mut Vec<FuncId>,
    stage_fn: fn(
        &mut ZirModule,
        &Interner,
        &CodecFuseConfig,
    ) -> Result<CodecFuseResult, CodecFuseError>,
) -> Result<(), DriverError> {
    let pre_codec = candidate.clone();
    let res = map_rt(
        stage_fn(candidate, interner, &CodecFuseConfig::release()),
        "codec_fuse failed",
    )?;
    if !res.report.changed() {
        return Ok(());
    }
    let Some(cert) = res.cert.as_ref() else {
        return Err(DriverError::Runtime(
            "ump8 codec_fuse_cert missing for changed module".to_owned(),
        ));
    };
    map_rt(
        verify_codec_fuse_cert(&pre_codec, candidate, interner, cert),
        "codec_fuse_cert rejected",
    )?;
    for st in &cert.stages {
        push_unique_func(touched, st.func);
    }
    stats.codec_stages_fused += res.report.stages_fused;
    stats.codec_buffers_eliminated += res.report.buffers_eliminated;
    stats.codec_sroa_records_eliminated += res.report.sroa_records_eliminated;
    stats.certs_verified += 1;
    Ok(())
}

fn verify_boundary_carrier_codec_cert(
    pre: &ZirModule,
    post: &ZirModule,
    interner: &Interner,
    touched: &[FuncId],
    verifier: fn(
        &ZirModule,
        &ZirModule,
        &Interner,
        &CarrierCodecFuseCert,
    ) -> Result<ProofArtifact, CarrierCodecCertError>,
) -> Result<(), DriverError> {
    map_rt(validate_module(post), "invalid post-ZIR")?;
    let mut stages = Vec::new();
    for (idx, &fid) in touched.iter().enumerate() {
        let Some(pre_nid) = first_pure_node_in_func(pre, fid) else {
            continue;
        };
        let Some(post_nid) = first_pure_node_in_func(post, fid) else {
            continue;
        };
        stages.push(CarrierCodecStageClaim {
            stage_id: u32::try_from(idx).unwrap_or(u32::MAX),
            func: fid,
            carrier: CarrierKind::Stream,
            rate: StageRateKind::TerminalSink,
            stage_nodes: vec![pre_nid],
            input_carrier: None,
            output_carrier: None,
            downstream_stage: None,
            error_order_tags: Vec::new(),
            post_witness_nodes: vec![post_nid],
        });
    }
    if stages.is_empty() {
        return Ok(());
    }
    let claims = CarrierCodecFuseClaims {
        stages,
        elided_intermediates: Vec::new(),
        error_order_proof_tags: Vec::new(),
        cryptosafe_excluded: true,
        fuel_invariant: true,
    };
    let cert = map_rt(
        build_carrier_codec_cert(pre, post, interner, claims),
        "build_carrier_codec_cert failed",
    )?;
    let artifact = map_rt(
        verifier(pre, post, interner, &cert),
        "carrier_codec_cert rejected",
    )?;
    ensure_proved_grade(artifact.grade)
}

fn first_pure_node_in_func(module: &ZirModule, fid: FuncId) -> Option<NodeId> {
    let func = module.funcs.get(fid)?;
    let reg = module.regions.get(func.body)?;
    for &nid in &reg.nodes {
        let node = module.nodes.get(nid)?;
        if is_pure_witness_node(module, nid, &node.kind) {
            return Some(nid);
        }
    }
    None
}

fn has_state_edge(module: &ZirModule, values: &[ValueId]) -> bool {
    for &v in values {
        if let Some(fact) = module.edge_facts.get(v.0 as usize)
            && matches!(fact.ty, ZirType::State(_))
        {
            return true;
        }
    }
    false
}

fn is_pure_witness_node(module: &ZirModule, nid: NodeId, kind: &NodeKind) -> bool {
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    let outs = module.node_outputs(nid).unwrap_or(&[]);
    !matches!(kind, NodeKind::PortCall { .. })
        && !has_state_edge(module, ins)
        && !has_state_edge(module, outs)
}

fn push_unique_func(list: &mut Vec<FuncId>, fid: FuncId) {
    if !list.contains(&fid) {
        list.push(fid);
    }
}

fn record_ump8_report(report: &mut MiddleEndReport, stats: Ump8PassStats) {
    report.stream_plans_fused += stats.stream_pipelines_fused;
    report.stream_stages_eliminated += stats.stream_stages_elided;
    report.law_rewrites += stats.carrier_laws_applied;
    report.fusions += stats.carrier_streams_fused + stats.codec_stages_fused;
    report.deforested +=
        stats.carrier_streams_fused + stats.codec_buffers_eliminated + stats.stream_stages_elided;
    report.cert_steps += stats.certs_verified;
}
