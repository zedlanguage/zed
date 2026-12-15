//! Second and third Futamura projections (`StagedCompilerHandle` and
//! `CompilerGeneratorHandle`) built cleanly atop [`crate::rt_compile::project`]
//! (`R7-01/rt-compile`, `design/05-02 §3.6(2)`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_zir::{FuncId, ZirModule, validate_module};

use crate::StageError;
use crate::bta::{BtaSeeds, analyze_bta};
use crate::memo::MixResidualCache;
use crate::mix::MixError;
use crate::rt_compile::admit::{
    RtCompileError, RtCompileRefusal, check_taint, collect_target_param_taints, hash_bta_seeds,
    validate_admission,
};
use crate::rt_compile::admit_facts::{
    has_transitive_secret_or_cryptosafe, hash_pre_spec_structural,
};
use crate::rt_compile::cache::RtCompileCache;
use crate::rt_compile::policy::{CompileCapabilityGrant, InputTaint, RtCompileConfig, StaticInput};
use crate::rt_compile::project::{RtCompileOutcome, RtCompileRequest, project_rt_compile};
use crate::spec::SpecMask;

/// Explicit BLAKE3 domain tag for 2nd Futamura projection [`StagedCompilerHandle::compiler_digest`].
pub const DOM_FUTAMURA_2: &[u8] = b"zed.stage.rt_compile.futamura2.v1";

/// Explicit BLAKE3 domain tag for 3rd Futamura projection [`CompilerGeneratorHandle::generator_digest`].
pub const DOM_FUTAMURA_3: &[u8] = b"zed.stage.rt_compile.futamura3.v1";

/// Request descriptor for constructing a 2nd Futamura projection [`StagedCompilerHandle`].
pub struct SecondProjectionRequest<'a> {
    /// Pre-specialization interpreter RVSDG `ZirModule`.
    pub interp_zir: &'a ZirModule,
    /// Interpreter entry function handle inside `interp_zir`.
    pub interp_func: FuncId,
    /// Static-program parameter mask governing which parameters receive static programs.
    pub program_mask: SpecMask,
    /// Security taint classification of `interp_zir` itself.
    pub source_taint: InputTaint,
    /// Semantic BTA seeds governing interpreter analysis.
    pub seeds: &'a BtaSeeds,
    /// Explicit runtime compiler capability grant authorizing self-application.
    pub capability: Option<&'a CompileCapabilityGrant>,
    /// Resource limits, target spec, and optimization policy bound into the compiler.
    pub config: RtCompileConfig,
}

/// Second Futamura projection (`mix(mix, interp)`): a dedicated staged compiler
/// bound to a pre-validated interpreter module, target function, static-program
/// parameter mask, and explicit `StageLimits`/target configuration.
#[derive(Clone, Debug)]
pub struct StagedCompilerHandle {
    interp_zir: ZirModule,
    interp_func: FuncId,
    program_mask: SpecMask,
    seeds: BtaSeeds,
    config: RtCompileConfig,
    interp_alpha_digest: Digest,
    bta_digest: Digest,
    compiler_digest: Digest,
}

impl StagedCompilerHandle {
    /// Returns the content-addressed digest uniquely identifying this staged compiler.
    #[must_use]
    pub const fn compiler_digest(&self) -> Digest {
        self.compiler_digest
    }

    /// Returns the canonical α-invariant digest of the bound interpreter module.
    #[must_use]
    pub const fn interp_alpha_digest(&self) -> Digest {
        self.interp_alpha_digest
    }

    /// Returns the pre-analyzed BTA digest of the bound interpreter module.
    #[must_use]
    pub const fn bta_digest(&self) -> Digest {
        self.bta_digest
    }

    /// Returns the bound interpreter target function handle.
    #[must_use]
    pub const fn interp_func(&self) -> FuncId {
        self.interp_func
    }

    /// Returns the static-program parameter mask governing this dedicated compiler.
    #[must_use]
    pub const fn program_mask(&self) -> &SpecMask {
        &self.program_mask
    }

    /// Compiles a concrete static program through this dedicated interpreter
    /// compiler, re-verifying capability and `#untrusted`/`#secret` taint on every call.
    pub fn compile_program(
        &self,
        static_inputs: &[StaticInput],
        capability: Option<&CompileCapabilityGrant>,
        cache: &mut RtCompileCache,
        mix_cache: &mut MixResidualCache,
        interner: &mut Interner,
    ) -> Result<RtCompileOutcome, RtCompileError> {
        let cap = capability.ok_or(RtCompileRefusal::MissingCompilerCapability)?;
        cap.validate_for(self.config.limits, false)?;
        if static_inputs.len() > self.program_mask.arity {
            return Err(RtCompileRefusal::StaticArgArityMismatch {
                expected: self.program_mask.arity,
                got: static_inputs.len(),
            }
            .into());
        }
        let mut masked_inputs = Vec::with_capacity(self.program_mask.arity);
        for (idx, si) in static_inputs.iter().enumerate() {
            check_taint(si.taint, Some(idx))?;
            if self.program_mask.is_relevant(idx) {
                masked_inputs.push(si.clone());
            } else {
                masked_inputs.push(StaticInput::dynamic());
            }
        }
        while masked_inputs.len() < self.program_mask.arity {
            masked_inputs.push(StaticInput::dynamic());
        }
        let req = RtCompileRequest {
            pre_spec: &self.interp_zir,
            target: Some(self.interp_func),
            static_inputs: &masked_inputs,
            source_taint: InputTaint::Clean,
            seeds: &self.seeds,
            capability,
            config: self.config.clone(),
        };
        project_rt_compile(&req, cache, mix_cache, interner)
    }
}

/// Constructs a 2nd Futamura projection [`StagedCompilerHandle`] specialized to
/// `req` under an active capability authorizing self-application (`design/05-02 §3.6(2)`).
pub fn rt_compile_second_projection(
    req: &SecondProjectionRequest<'_>,
    interner: &Interner,
) -> Result<StagedCompilerHandle, RtCompileError> {
    validate_module(req.interp_zir).map_err(StageError::InvalidZir)?;
    let param_taints = collect_target_param_taints(req.interp_zir, req.interp_func, req.seeds)?;
    let param_count = param_taints.len();
    let _ = validate_admission(
        req.capability,
        req.source_taint,
        Some((req.interp_func, &param_taints)),
        &[],
        req.seeds,
        &req.config,
        true,
    )?;
    if req.program_mask.arity != param_count {
        return Err(RtCompileRefusal::StaticArgArityMismatch {
            expected: param_count,
            got: req.program_mask.arity,
        }
        .into());
    }
    for &p in &req.program_mask.params {
        if p >= param_count {
            return Err(RtCompileRefusal::StaticArgArityMismatch {
                expected: param_count,
                got: p.saturating_add(1),
            }
            .into());
        }
    }
    let canon_mask = SpecMask::from_indices(param_count, req.program_mask.params.clone());
    if has_transitive_secret_or_cryptosafe(req.interp_zir, req.interp_func, req.seeds) {
        return Err(RtCompileRefusal::SecretInputForbidden { index: None }.into());
    }
    for &p in &canon_mask.params {
        if let Some(&ptaint) = param_taints.get(p) {
            check_taint(ptaint, Some(p))?;
        }
    }
    let (interp_alpha_digest, interp_structural_digest) =
        hash_pre_spec_structural(req.interp_zir, interner).map_err(StageError::InvalidZir)?;
    let bta = analyze_bta(
        req.interp_zir,
        req.seeds,
        interner,
        req.config.synced_mix_config().bta,
    )
    .map_err(MixError::from)?;
    let bta_digest = bta.digest;
    let seeds_digest = hash_bta_seeds(req.seeds, interner);
    let compiler_digest = compute_compiler_digest(
        interp_structural_digest,
        bta_digest,
        seeds_digest,
        req.interp_func,
        &canon_mask,
        &req.config,
    );
    Ok(StagedCompilerHandle {
        interp_zir: req.interp_zir.clone(),
        interp_func: req.interp_func,
        program_mask: canon_mask,
        seeds: req.seeds.clone(),
        config: req.config.clone(),
        interp_alpha_digest,
        bta_digest,
        compiler_digest,
    })
}

fn compute_compiler_digest(
    interp_alpha_digest: Digest,
    bta_digest: Digest,
    seeds_digest: Digest,
    interp_func: FuncId,
    canon_mask: &SpecMask,
    config: &RtCompileConfig,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_bytes(DOM_FUTAMURA_2);
    h.write_digest(interp_alpha_digest);
    h.write_digest(bta_digest);
    h.write_digest(seeds_digest);
    h.write_u32(interp_func.0);
    h.write_u64(canon_mask.arity as u64);
    h.write_u64(canon_mask.params.len() as u64);
    for &p in &canon_mask.params {
        h.write_u64(p as u64);
    }
    h.write_digest(config.target.digest());
    h.write_digest(config.opt_policy_digest());
    h.write_u64(config.limits.work_limit);
    h.write_u64(config.limits.mem_limit_bytes as u64);
    h.finish()
}

/// Third Futamura projection (`mix(mix, mix)`): a dedicated compiler generator
/// (`coge`) bound to an explicit target, `StageLimits(W, M)`, and optimization policy.
#[derive(Clone, Debug)]
pub struct CompilerGeneratorHandle {
    config: RtCompileConfig,
    generator_digest: Digest,
}

impl CompilerGeneratorHandle {
    /// Returns the content-addressed digest uniquely identifying this compiler generator.
    #[must_use]
    pub const fn generator_digest(&self) -> Digest {
        self.generator_digest
    }

    /// Applies the compiler generator to an interpreter descriptor to synthesize
    /// a dedicated [`StagedCompilerHandle`] (2nd projection) bound to `self.config`.
    pub fn generate_compiler(
        &self,
        req: &SecondProjectionRequest<'_>,
        interner: &Interner,
    ) -> Result<StagedCompilerHandle, RtCompileError> {
        let bound = SecondProjectionRequest {
            interp_zir: req.interp_zir,
            interp_func: req.interp_func,
            program_mask: req.program_mask.clone(),
            source_taint: req.source_taint,
            seeds: req.seeds,
            capability: req.capability,
            config: self.config.clone(),
        };
        rt_compile_second_projection(&bound, interner)
    }
}

/// Constructs a 3rd Futamura projection [`CompilerGeneratorHandle`] under an
/// active capability authorizing self-application (`design/05-02 §3.6(2)`).
pub fn rt_compile_third_projection(
    capability: Option<&CompileCapabilityGrant>,
    config: RtCompileConfig,
) -> Result<CompilerGeneratorHandle, RtCompileError> {
    let cap = capability.ok_or(RtCompileRefusal::MissingCompilerCapability)?;
    config.validate()?;
    cap.validate_for(config.limits, true)?;
    let mut h = Hasher::new(Domain::Zir);
    h.write_bytes(DOM_FUTAMURA_3);
    h.write_digest(config.target.digest());
    h.write_digest(config.opt_policy_digest());
    h.write_u64(config.limits.work_limit);
    h.write_u64(config.limits.mem_limit_bytes as u64);
    Ok(CompilerGeneratorHandle {
        config,
        generator_digest: h.finish(),
    })
}
