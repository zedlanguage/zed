//! First Futamura projection (`project_rt_compile`) with content-addressed
//! caching, post-projection ZIR + Perceus RC verification, optional equivalence
//! certification, and non-security fallback handling (`R7-01/rt-compile`,
//! `design/05-02 §3.6`).

#![forbid(unsafe_code)]

use zed_hash::Digest;
use zed_intern::Interner;
use zed_zir::{FuncId, ZirModule, validate_module, verify_rc_balance};

use crate::StageError;
use crate::bta::{BtaError, BtaSeeds, BtaSummary};
use crate::memo::MixResidualCache;
use crate::mix::{
    EquivalenceCert, EquivalenceMismatch, MixError, MixOutput, MixStats, mix_function, mix_module,
    verify_rt_projection_equivalence,
};
use crate::residual::ResidualZir;
use crate::rt_compile::admit::{
    RtCompileError, RtCompileRefusal, collect_target_param_taints, validate_admission,
};
use crate::rt_compile::admit_facts::{
    has_transitive_secret_or_cryptosafe, hash_pre_spec_structural, validate_static_arg_facts,
};
use crate::rt_compile::cache::{
    CachedProjection, RtCompileCache, RtCompileKey, compute_rt_compile_key, estimate_residual_bytes,
};
use crate::rt_compile::policy::{
    CompileCapabilityGrant, FallbackPolicy, FallbackReason, InputTaint, RtCompileConfig,
    StaticInput,
};
use crate::spec::SpecArg;

/// Request descriptor for a runtime `compile` projection ([`project_rt_compile`]).
pub struct RtCompileRequest<'a> {
    /// Pre-specialization RVSDG `ZirModule` (e.g. an interpreter or staged function).
    pub pre_spec: &'a ZirModule,
    /// Optional specific function to specialize (`Some(fid)` -> `mix_function`, `None` -> `mix_module`).
    pub target: Option<FuncId>,
    /// Static inputs paired with explicit [`InputTaint`] tags.
    pub static_inputs: &'a [StaticInput],
    /// Security taint classification of `pre_spec` itself.
    pub source_taint: InputTaint,
    /// Semantic BTA seeds (`@cryptosafe`, `#untrusted`, `@hash` pinned ports, etc.).
    pub seeds: &'a BtaSeeds,
    /// Explicit runtime compiler capability grant (required — fail-closed if `None`).
    pub capability: Option<&'a CompileCapabilityGrant>,
    /// Resource limits, target spec, optimization policy, and fallback policy.
    pub config: RtCompileConfig,
}

/// Deterministic outcome of [`project_rt_compile`].
#[derive(Clone, Debug)]
pub enum RtCompileOutcome {
    /// Validated & RC-verified specialized `ResidualZir` keyed by `key`.
    Compiled {
        /// Content-addressed cache key.
        key: RtCompileKey,
        /// Validated & Perceus RC-verified residual ZIR.
        residual: Box<ResidualZir>,
        /// Canonical α-invariant digest of the pre-specialization module.
        pre_spec_hash: Digest,
        /// Canonical α-invariant digest of `residual.residual_module`.
        residual_hash: Digest,
        /// Specialized target function handle, if targeted.
        target_func: Option<FuncId>,
        /// Original target parameter indices surviving in the specialized residual function.
        surviving_params: Vec<usize>,
        /// Deterministic `mix` telemetry counters.
        stats: Box<MixStats>,
        /// Optional proof-backed equivalence certificate.
        equiv_cert: Option<Box<EquivalenceCert>>,
        /// `true` iff served directly from [`RtCompileCache`] without re-running `mix`.
        cache_hit: bool,
        /// `true` iff stored inside [`RtCompileCache`] (`false` when entry exceeded `max_bytes`).
        cached_in_table: bool,
    },
    /// Graceful non-security fallback to unspecialized execution (zero cache mutations).
    Fallback {
        /// Content-addressed key of the request that fell back.
        key: RtCompileKey,
        /// Exact deterministic budget or zero-progress fallback reason.
        reason: FallbackReason,
        /// Target function handle to execute unspecialized.
        unspecialized_target: Option<FuncId>,
        /// Canonical α-invariant digest of the pre-specialization module.
        pre_spec_hash: Digest,
    },
}

impl RtCompileOutcome {
    /// Returns the content-addressed [`RtCompileKey`] for either outcome variant.
    #[must_use]
    pub const fn key(&self) -> RtCompileKey {
        match self {
            Self::Compiled { key, .. } | Self::Fallback { key, .. } => *key,
        }
    }

    /// Returns `true` iff this outcome produced a specialized compiled residual.
    #[must_use]
    pub const fn is_compiled(&self) -> bool {
        matches!(self, Self::Compiled { .. })
    }
}

/// Runs a content-addressed runtime `compile` Futamura projection with strict
/// capability, `#untrusted` taint, `#secret`/`@cryptosafe`, `StageLimits(W, M)`,
/// ZIR validation, and Perceus RC balance checks.
pub fn project_rt_compile(
    req: &RtCompileRequest<'_>,
    cache: &mut RtCompileCache,
    mix_cache: &mut MixResidualCache,
    interner: &mut Interner,
) -> Result<RtCompileOutcome, RtCompileError> {
    let (clean_args, pre_spec_hash, key) = admit_and_key(req, interner)?;
    if cache
        .lookup(&key)
        .is_some_and(|e| e.key == key && e.pre_spec_hash == pre_spec_hash)
        && let Some(hit) = cache.touch_and_get(&key)
    {
        return Ok(compiled_from_cache_hit(key, hit));
    }

    cache.record_miss();
    let mix_out = match run_and_verify_mix(req, &clean_args, mix_cache, interner)? {
        MixAttempt::Projected(out) => *out,
        MixAttempt::Fallback(reason) => {
            return Ok(RtCompileOutcome::Fallback {
                key,
                reason,
                unspecialized_target: req.target,
                pre_spec_hash,
            });
        }
    };

    if req.config.require_specialization_progress
        && req.config.fallback_policy == FallbackPolicy::AllowInterpreterFallback
        && mix_out.residual_hash == pre_spec_hash
        && !has_specialization_progress(&mix_out.stats)
    {
        return Ok(RtCompileOutcome::Fallback {
            key,
            reason: FallbackReason::NoSpecializationProgress,
            unspecialized_target: req.target,
            pre_spec_hash,
        });
    }

    let equiv_cert =
        maybe_certify_equivalence(req, &clean_args, &mix_out, pre_spec_hash, interner)?;
    let surviving_params = compute_surviving_params(
        req.pre_spec,
        req.target,
        &clean_args,
        &mix_out.bta,
        req.seeds,
    );
    let remapped_target = req
        .target
        .and_then(|fid| mix_out.residual.tree_shake_stats.remapped_func(fid));
    Ok(cache_and_finalize(
        key,
        pre_spec_hash,
        remapped_target,
        surviving_params,
        mix_out,
        equiv_cert,
        cache,
    ))
}

fn admit_and_key(
    req: &RtCompileRequest<'_>,
    interner: &Interner,
) -> Result<(Vec<SpecArg>, Digest, RtCompileKey), RtCompileError> {
    validate_module(req.pre_spec).map_err(StageError::InvalidZir)?;
    let target_taints = match req.target {
        Some(fid) => Some((
            fid,
            collect_target_param_taints(req.pre_spec, fid, req.seeds)?,
        )),
        None => None,
    };
    let target_ref = target_taints
        .as_ref()
        .map(|(fid, taints)| (*fid, taints.as_slice()));
    let clean_args = validate_admission(
        req.capability,
        req.source_taint,
        target_ref,
        req.static_inputs,
        req.seeds,
        &req.config,
        false,
    )?;
    if let Some(fid) = req.target {
        if req.static_inputs.iter().any(|s| !s.arg.is_dynamic())
            && has_transitive_secret_or_cryptosafe(req.pre_spec, fid, req.seeds)
        {
            return Err(RtCompileRefusal::SecretInputForbidden { index: None }.into());
        }
        validate_static_arg_facts(req.pre_spec, fid, req.static_inputs)?;
    }
    let (pre_spec_hash, structural_hash) =
        hash_pre_spec_structural(req.pre_spec, interner).map_err(StageError::InvalidZir)?;
    let key = compute_rt_compile_key(
        structural_hash,
        req.target,
        &clean_args,
        req.seeds,
        &req.config,
        interner,
    );
    Ok((clean_args, pre_spec_hash, key))
}

fn compiled_from_cache_hit(key: RtCompileKey, hit: &CachedProjection) -> RtCompileOutcome {
    RtCompileOutcome::Compiled {
        key,
        residual: Box::new(hit.residual.clone()),
        pre_spec_hash: hit.pre_spec_hash,
        residual_hash: hit.residual_hash,
        target_func: hit.target_func,
        surviving_params: hit.surviving_params.clone(),
        stats: Box::new(hit.stats),
        equiv_cert: hit.equiv_cert.clone().map(Box::new),
        cache_hit: true,
        cached_in_table: true,
    }
}

fn cache_and_finalize(
    key: RtCompileKey,
    pre_spec_hash: Digest,
    target_func: Option<FuncId>,
    surviving_params: Vec<usize>,
    mix_out: MixOutput,
    equiv_cert: Option<EquivalenceCert>,
    cache: &mut RtCompileCache,
) -> RtCompileOutcome {
    let estimated_bytes = estimate_residual_bytes(&mix_out.residual);
    let cached_in_table = cache.insert(CachedProjection {
        key,
        residual: mix_out.residual.clone(),
        pre_spec_hash,
        residual_hash: mix_out.residual_hash,
        target_func,
        surviving_params: surviving_params.clone(),
        stats: mix_out.stats,
        equiv_cert: equiv_cert.clone(),
        estimated_bytes,
        hit_count: 0,
    });
    RtCompileOutcome::Compiled {
        key,
        residual: Box::new(mix_out.residual),
        pre_spec_hash,
        residual_hash: mix_out.residual_hash,
        target_func,
        surviving_params,
        stats: Box::new(mix_out.stats),
        equiv_cert: equiv_cert.map(Box::new),
        cache_hit: false,
        cached_in_table,
    }
}

enum MixAttempt {
    Projected(Box<MixOutput>),
    Fallback(FallbackReason),
}

fn run_and_verify_mix(
    req: &RtCompileRequest<'_>,
    clean_args: &[SpecArg],
    mix_cache: &mut MixResidualCache,
    interner: &mut Interner,
) -> Result<MixAttempt, RtCompileError> {
    let mix_cfg = req.config.synced_mix_config();
    let mix_res = match req.target {
        Some(fid) => mix_function(
            req.pre_spec,
            fid,
            clean_args,
            req.seeds,
            interner,
            mix_cfg,
            mix_cache,
        ),
        None => mix_module(req.pre_spec, req.seeds, interner, mix_cfg, mix_cache),
    };
    let mix_out = match mix_res {
        Ok(out) => out,
        Err(err) => {
            if let Some(reason) = classify_budget_fallback(&err, req.config.fallback_policy) {
                return Ok(MixAttempt::Fallback(reason));
            }
            return Err(RtCompileError::Mix(err));
        }
    };
    validate_module(&mix_out.residual.residual_module).map_err(StageError::InvalidZir)?;
    verify_rc_balance(
        &mix_out.residual.residual_module,
        &mix_out.residual.residual_rc_plan,
    )
    .map_err(StageError::RcPlan)?;
    Ok(MixAttempt::Projected(Box::new(mix_out)))
}

fn maybe_certify_equivalence(
    req: &RtCompileRequest<'_>,
    clean_args: &[SpecArg],
    mix_out: &MixOutput,
    pre_spec_hash: Digest,
    interner: &mut Interner,
) -> Result<Option<EquivalenceCert>, RtCompileError> {
    if !req.config.verify_equivalence {
        return Ok(None);
    }
    if req.target.is_none() || clean_args.iter().all(SpecArg::is_dynamic) {
        let mut eq_cfg = req.config.equiv_config.clone();
        eq_cfg.limits = req.config.limits;
        let cert = verify_rt_projection_equivalence(
            req.pre_spec,
            req.seeds,
            &mix_out.residual.residual_module,
            req.config.synced_mix_config(),
            interner,
            eq_cfg,
        )?;
        return Ok(Some(cert));
    }
    let func_name = req
        .target
        .and_then(|fid| req.pre_spec.funcs.get(fid))
        .and_then(|f| interner.resolve(f.name))
        .unwrap_or("<target>")
        .to_owned();
    Err(RtCompileError::EquivalenceFailed(
        EquivalenceMismatch::UncertifiableDivergence {
            func_name,
            before_hash: pre_spec_hash,
            after_hash: mix_out.residual_hash,
            reason: "partial static-argument specialization narrows input domain; certify whole-module entry or disable verify_equivalence".to_owned(),
        },
    ))
}

/// Computes the exact original parameter indices surviving in the specialized
/// residual function, mirroring `mix::env::build_root_func_params`.
fn compute_surviving_params(
    pre_spec: &ZirModule,
    target: Option<FuncId>,
    clean_args: &[SpecArg],
    bta: &BtaSummary,
    seeds: &BtaSeeds,
) -> Vec<usize> {
    let Some(fid) = target else {
        return Vec::new();
    };
    let Some(reg) = pre_spec
        .funcs
        .get(fid)
        .and_then(|f| pre_spec.regions.get(f.body))
    else {
        return Vec::new();
    };
    if clean_args.is_empty() {
        return (0..reg.params.len()).collect();
    }
    let mut surviving = Vec::with_capacity(reg.params.len());
    for (idx, &pvid) in reg.params.iter().enumerate() {
        let blocked = bta
            .value_bta(pvid)
            .is_some_and(|vb| vb.is_secret || vb.is_untrusted);
        let relevant = seeds
            .spec_masks
            .get(&fid)
            .is_none_or(|m| m.is_relevant(idx));
        let eliminated =
            !blocked && relevant && matches!(clean_args.get(idx), Some(SpecArg::Const(_)));
        if !eliminated {
            surviving.push(idx);
        }
    }
    surviving
}

const fn classify_budget_fallback(
    err: &MixError,
    policy: FallbackPolicy,
) -> Option<FallbackReason> {
    if !matches!(policy, FallbackPolicy::AllowInterpreterFallback) {
        return None;
    }
    match err {
        MixError::Stage(StageError::WorkLimitExceeded { limit })
        | MixError::Bta(BtaError::Stage(StageError::WorkLimitExceeded { limit })) => {
            Some(FallbackReason::WorkLimitExceeded { limit: *limit })
        }
        MixError::Stage(StageError::MemoryLimitExceeded { limit })
        | MixError::Bta(BtaError::Stage(StageError::MemoryLimitExceeded { limit })) => {
            Some(FallbackReason::MemoryLimitExceeded { limit: *limit })
        }
        _ => None,
    }
}

const fn has_specialization_progress(stats: &MixStats) -> bool {
    stats.folded_values > 0
        || stats.pruned_branches > 0
        || stats.loops_unrolled > 0
        || stats.specialized_funcs > 0
        || stats.tricks_applied > 0
        || stats.erased_proof_nodes > 0
}

#[cfg(test)]
mod tests {
    use super::{classify_budget_fallback, compute_surviving_params};
    use crate::SpecArg;
    use crate::bta::{BtaSeeds, analyze_bta};
    use crate::mix::MixError;
    use crate::rt_compile::FallbackPolicy;
    use crate::spec::SpecMask;
    use zed_intern::SymId;
    use zed_span::Span;
    use zed_zir::{EdgeFact, FuncId, ModuleBuilder, NodeId, ParamSpec, RegionKind, ZirType};

    #[test]
    fn surviving_params_respects_spec_mask_and_empty_args() {
        let mut mb = ModuleBuilder::new();
        let int_f = EdgeFact::typed(ZirType::Int);
        let (rid, params) = mb
            .create_region(
                RegionKind::Function,
                &[
                    ParamSpec {
                        name: None,
                        fact: int_f.clone(),
                    },
                    ParamSpec {
                        name: None,
                        fact: int_f,
                    },
                ],
            )
            .unwrap();
        mb.set_region_results(rid, &[params[0]]).unwrap();
        let fid = mb
            .add_function(SymId(1), rid, false, Span::synthetic())
            .unwrap();
        let module = mb.finish();
        let mut seeds = BtaSeeds::default();
        let mask = SpecMask::from_indices(2, vec![0]);
        seeds.spec_masks.insert(fid, mask);
        let bta = analyze_bta(
            &module,
            &seeds,
            &zed_intern::Interner::new(),
            crate::bta::BtaConfig::default(),
        )
        .unwrap();
        assert!(compute_surviving_params(&module, Some(FuncId(99)), &[], &bta, &seeds).is_empty());
        assert_eq!(
            compute_surviving_params(&module, Some(fid), &[], &bta, &seeds),
            vec![0, 1]
        );
        let args = vec![
            SpecArg::Const(zed_zir::ConstVal::Int(zed_num::Int::from(7))),
            SpecArg::Const(zed_zir::ConstVal::Int(zed_num::Int::from(9))),
        ];
        assert_eq!(
            compute_surviving_params(&module, Some(fid), &args, &bta, &seeds),
            vec![1]
        );
        assert!(
            classify_budget_fallback(
                &MixError::UnresolvedHintGuard {
                    node: NodeId(0),
                    func: fid
                },
                FallbackPolicy::AllowInterpreterFallback,
            )
            .is_none()
        );
    }
}
