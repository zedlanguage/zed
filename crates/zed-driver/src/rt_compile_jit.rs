//! Layer-4 live Cranelift JIT execution bridge for `R7-01/rt-compile`
//! (`design/05-02 §3.6(3)`).
//!
//! Connects content-addressed [`zed_stage::rt_compile`] Futamura projections to
//! cached native Cranelift [`JitModule`] code handles with synchronized bounded
//! eviction, strict host-target verification, graceful unspecialized fallback,
//! and single-point RC teardown (`live_objects() == 0`).

#![forbid(unsafe_code)]

mod host_bridge;
mod invoke;
mod surface;

use thiserror::Error;
use zed_codegen::{AtomTable, CodegenError, JitConfig, JitModule};
use zed_hash::{Digest, FastHashMap};
use zed_intern::Interner;
use zed_kernel::Value as KernelValue;
use zed_stage::rt_compile::{
    CompileTargetSpec, FallbackReason, RtCompileCache, RtCompileError, RtCompileKey,
    RtCompileOutcome, RtCompileRequest, project_rt_compile,
};
use zed_stage::{MixResidualCache, StageError};
use zed_zir::{FuncId, ZirModule, ZirType, plan_module_rc, validate_module};

use self::invoke::{
    extract_module_param_types, invoke_jit_module_inner, map_opt_level, project_surviving_args,
    splice_unspecialized_args, verify_host_target,
};
use crate::DriverError;
use crate::pipeline::{RunConfig, RunOutput};

/// Fail-closed errors returned by [`RtJitEngine`].
#[derive(Debug, Error)]
pub enum RtJitError {
    /// Layer-3 runtime `compile` admission, taint, capability, or staging error.
    #[error(transparent)]
    RtCompile(#[from] RtCompileError),
    /// Driver runtime, codec, or heap-leak error.
    #[error(transparent)]
    Driver(#[from] DriverError),
    /// Cranelift JIT compilation or invocation error.
    #[error(transparent)]
    Codegen(#[from] CodegenError),
    /// Underlying ZIR validation or Perceus RC planning error.
    #[error(transparent)]
    Stage(#[from] StageError),
    /// Target architecture/OS in [`CompileTargetSpec`] cannot execute natively on this host.
    #[error("runtime JIT refused: target `{target_id}` does not match host `{host_id}`")]
    TargetArchitectureMismatch {
        /// Requested target identifier.
        target_id: String,
        /// Active host target identifier.
        host_id: String,
    },
    /// Requested cached [`RtCompileKey`] is not resident in the native JIT table.
    #[error("no compiled JIT module resident for key {}", key.as_digest())]
    MissingCompiledHandle {
        /// Missing content-addressed key.
        key: RtCompileKey,
    },
}

/// Deterministic telemetry counters for [`RtJitEngine`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct RtJitTelemetry {
    /// Number of Layer-3 `RtCompileCache` hits.
    pub rt_cache_hits: u64,
    /// Number of Layer-3 `RtCompileCache` misses triggering `mix`.
    pub rt_cache_misses: u64,
    /// Number of fresh native Cranelift `JitModule::compile` compilations performed.
    pub jit_compiles: u64,
    /// Number of repeated requests served directly from cached native `JitModule`s.
    pub jit_cache_hits: u64,
    /// Number of native `JitModule`s dropped in lockstep with `RtCompileCache` evictions.
    pub jit_evictions: u64,
    /// Number of graceful non-security fallback invocations executed unspecialized.
    pub fallback_executions: u64,
    /// Current count of resident native `JitModule`s.
    pub active_jit_modules: usize,
}

/// Deterministic outcome of [`RtJitEngine::compile_or_fetch`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RtJitCompileOutcome {
    /// Specialized `ResidualZir` compiled to a resident native Cranelift `JitModule`.
    Compiled {
        /// Content-addressed projection key.
        key: RtCompileKey,
        /// Canonical α-invariant digest of the pre-specialization module.
        pre_spec_hash: Digest,
        /// Canonical α-invariant digest of the specialized residual module.
        residual_hash: Digest,
        /// Specialized target function handle, if targeted.
        target_func: Option<FuncId>,
        /// Original target parameter indices surviving in the specialized residual function.
        surviving_params: Vec<usize>,
        /// `true` iff Layer-3 `RtCompileCache` hit without re-running `mix`.
        rt_cache_hit: bool,
        /// `true` iff native Cranelift `JitModule` was reused without re-compiling.
        jit_cache_hit: bool,
        /// `true` iff stored inside the bounded JIT cache (`false` when oversized).
        cached_in_table: bool,
    },
    /// Non-security budget or zero-progress fallback; execute unspecialized instead.
    Fallback {
        /// Content-addressed projection key.
        key: RtCompileKey,
        /// Exact deterministic fallback reason.
        reason: FallbackReason,
        /// Target function handle to run unspecialized.
        unspecialized_target: Option<FuncId>,
        /// Canonical α-invariant digest of the pre-specialization module.
        pre_spec_hash: Digest,
    },
}

struct CompiledJitEntry {
    jit: JitModule,
    func_param_types: Vec<Vec<ZirType>>,
}

/// Layer-4 runtime Futamura JIT engine pairing a bounded [`RtCompileCache`]
/// with lockstep-evicted native Cranelift [`JitModule`] handles.
pub struct RtJitEngine {
    rt_cache: RtCompileCache,
    mix_cache: MixResidualCache,
    jit_modules: FastHashMap<RtCompileKey, CompiledJitEntry>,
    atoms: AtomTable,
    telemetry: RtJitTelemetry,
}

impl RtJitEngine {
    /// Creates an empty [`RtJitEngine`] backed by bounded `rt_cache` and `mix_cache`.
    #[must_use]
    pub fn new(rt_cache: RtCompileCache, mix_cache: MixResidualCache, atoms: AtomTable) -> Self {
        Self {
            rt_cache,
            mix_cache,
            jit_modules: FastHashMap::default(),
            atoms,
            telemetry: RtJitTelemetry::default(),
        }
    }

    /// Returns deterministic runtime compilation and JIT reuse telemetry.
    #[inline]
    #[must_use]
    pub const fn telemetry(&self) -> RtJitTelemetry {
        self.telemetry
    }

    /// Returns a read-only reference to the underlying Layer-3 [`RtCompileCache`].
    #[inline]
    #[must_use]
    pub const fn rt_cache(&self) -> &RtCompileCache {
        &self.rt_cache
    }

    /// Returns `true` iff a compiled native [`JitModule`] is resident for `key`.
    #[inline]
    #[must_use]
    pub fn has_compiled_jit(&self, key: &RtCompileKey) -> bool {
        self.jit_modules.contains_key(key)
    }

    /// Projects `req` via Layer-3 `rt_compile` and compiles (or reuses from
    /// cache) a native Cranelift [`JitModule`] keyed by [`RtCompileKey`].
    ///
    /// Security, capability, taint, secret, host-arch, and invalid-ZIR checks
    /// ALWAYS fail closed without caching or compiling native code.
    pub fn compile_or_fetch(
        &mut self,
        req: &RtCompileRequest<'_>,
        interner: &mut Interner,
    ) -> Result<RtJitCompileOutcome, RtJitError> {
        self.compile_or_fetch_inner(req, interner)
            .map(|(outcome, _)| outcome)
    }

    fn compile_or_fetch_inner(
        &mut self,
        req: &RtCompileRequest<'_>,
        interner: &mut Interner,
    ) -> Result<(RtJitCompileOutcome, Option<CompiledJitEntry>), RtJitError> {
        verify_host_target(&req.config.target)?;
        let projected = project_rt_compile(req, &mut self.rt_cache, &mut self.mix_cache, interner)?;
        self.sync_evictions();
        self.materialize_projected(projected, &req.config.target)
    }

    fn materialize_projected(
        &mut self,
        projected: RtCompileOutcome,
        target: &CompileTargetSpec,
    ) -> Result<(RtJitCompileOutcome, Option<CompiledJitEntry>), RtJitError> {
        match projected {
            RtCompileOutcome::Fallback {
                key,
                reason,
                unspecialized_target,
                pre_spec_hash,
            } => Ok((
                RtJitCompileOutcome::Fallback {
                    key,
                    reason,
                    unspecialized_target,
                    pre_spec_hash,
                },
                None,
            )),
            RtCompileOutcome::Compiled {
                key,
                residual,
                pre_spec_hash,
                residual_hash,
                target_func,
                surviving_params,
                cache_hit,
                cached_in_table,
                ..
            } => self.compile_or_reuse_jit(
                CompiledProjectionMeta {
                    key,
                    pre_spec_hash,
                    residual_hash,
                    target_func,
                    surviving_params,
                    cache_hit,
                    cached_in_table,
                },
                &residual,
                target,
            ),
        }
    }

    fn compile_or_reuse_jit(
        &mut self,
        meta: CompiledProjectionMeta,
        residual: &zed_stage::ResidualZir,
        target: &CompileTargetSpec,
    ) -> Result<(RtJitCompileOutcome, Option<CompiledJitEntry>), RtJitError> {
        if meta.cache_hit {
            self.telemetry.rt_cache_hits = self.telemetry.rt_cache_hits.saturating_add(1);
        } else {
            self.telemetry.rt_cache_misses = self.telemetry.rt_cache_misses.saturating_add(1);
        }
        if self.jit_modules.contains_key(&meta.key) {
            self.telemetry.jit_cache_hits = self.telemetry.jit_cache_hits.saturating_add(1);
            return Ok((meta.into_outcome(true), None));
        }
        let jit = JitModule::compile(
            &residual.residual_module,
            &residual.residual_rc_plan,
            JitConfig {
                opt_level: map_opt_level(target.opt_level),
                enable_proof_opts: target.enable_proof_opts,
                atoms: self.atoms,
            },
        )?;
        let entry = CompiledJitEntry {
            jit,
            func_param_types: extract_module_param_types(&residual.residual_module),
        };
        self.telemetry.jit_compiles = self.telemetry.jit_compiles.saturating_add(1);
        let transient = if meta.cached_in_table {
            let _ = self.jit_modules.insert(meta.key, entry);
            self.telemetry.active_jit_modules = self.jit_modules.len();
            None
        } else {
            Some(entry)
        };
        Ok((meta.into_outcome(false), transient))
    }

    /// Invokes the designated entry function of the resident [`JitModule`] for
    /// `key`, enforcing deterministic `live_objects() == 0` RC teardown.
    pub fn invoke_cached_entry(
        &self,
        key: RtCompileKey,
        interner: &Interner,
        run_cfg: &RunConfig,
    ) -> Result<RunOutput, RtJitError> {
        let entry = self
            .jit_modules
            .get(&key)
            .ok_or(RtJitError::MissingCompiledHandle { key })?;
        invoke_jit_module_inner(&entry.jit, None, &[], None, interner, run_cfg)
            .map_err(RtJitError::Driver)
    }

    /// Invokes `func` inside the resident [`JitModule`] for `key` with
    /// [`KernelValue`] arguments, releasing every `OwnedWord` on both success
    /// and failure (`live_objects() == 0`).
    pub fn invoke_cached_func(
        &self,
        key: RtCompileKey,
        func: FuncId,
        args: &[KernelValue],
        interner: &Interner,
        run_cfg: &RunConfig,
    ) -> Result<RunOutput, RtJitError> {
        let entry = self
            .jit_modules
            .get(&key)
            .ok_or(RtJitError::MissingCompiledHandle { key })?;
        let param_tys = entry
            .func_param_types
            .get(func.0 as usize)
            .map(Vec::as_slice);
        invoke_jit_module_inner(&entry.jit, Some(func), args, param_tys, interner, run_cfg)
            .map_err(RtJitError::Driver)
    }

    /// Executes an unspecialized `pre_spec` module via native fallback JIT when
    /// [`RtJitCompileOutcome::Fallback`] occurred, preserving identical semantics
    /// and `live_objects() == 0`.
    pub fn invoke_unspecialized_fallback(
        &mut self,
        pre_spec: &ZirModule,
        func: Option<FuncId>,
        args: &[KernelValue],
        interner: &Interner,
        run_cfg: &RunConfig,
    ) -> Result<RunOutput, RtJitError> {
        validate_module(pre_spec).map_err(StageError::InvalidZir)?;
        let rc_plan = plan_module_rc(pre_spec).map_err(StageError::RcPlan)?;
        let jit = JitModule::compile(
            pre_spec,
            &rc_plan,
            JitConfig {
                opt_level: run_cfg.opt_level,
                enable_proof_opts: run_cfg.enable_proof_opts,
                atoms: self.atoms,
            },
        )?;
        let all_param_tys = extract_module_param_types(pre_spec);
        let param_tys = func.and_then(|f| all_param_tys.get(f.0 as usize).map(Vec::as_slice));
        self.telemetry.fallback_executions = self.telemetry.fallback_executions.saturating_add(1);
        invoke_jit_module_inner(&jit, func, args, param_tys, interner, run_cfg)
            .map_err(RtJitError::Driver)
    }

    /// Projects `req` and executes either the cached specialized JIT handle,
    /// the transient specialized handle (when oversized for cache retention),
    /// or the unspecialized fallback path, guaranteeing identical semantic output
    /// and `live_objects() == 0`.
    ///
    /// For targeted specialization (`req.target == Some(fid)`), `dynamic_args`
    /// supplies runtime arguments for non-constant slots of `req.static_inputs`;
    /// constant slots are automatically spliced for fallback and projected onto
    /// `surviving_params` for compiled execution (preserving identical ABI even
    /// when `seeds.spec_masks` retains a static slot). For whole-module entry
    /// execution (`req.target == None`), `dynamic_args` MUST be empty.
    pub fn compile_and_run(
        &mut self,
        req: &RtCompileRequest<'_>,
        dynamic_args: &[KernelValue],
        interner: &mut Interner,
        run_cfg: &RunConfig,
    ) -> Result<(RtJitCompileOutcome, RunOutput), RtJitError> {
        let (outcome, transient_jit) = self.compile_or_fetch_inner(req, interner)?;
        let run_out = match (&outcome, transient_jit) {
            (
                RtJitCompileOutcome::Compiled {
                    key,
                    target_func,
                    surviving_params,
                    cached_in_table: true,
                    ..
                },
                _,
            ) => self.run_cached_compiled(
                *key,
                *target_func,
                surviving_params,
                (req, dynamic_args),
                interner,
                run_cfg,
            )?,
            (
                RtJitCompileOutcome::Compiled {
                    target_func,
                    surviving_params,
                    cached_in_table: false,
                    ..
                },
                Some(entry),
            ) => {
                let args = if target_func.is_some() {
                    project_surviving_args(req.static_inputs, dynamic_args, surviving_params)
                } else {
                    dynamic_args.to_vec()
                };
                let param_tys = target_func
                    .and_then(|f| entry.func_param_types.get(f.0 as usize).map(Vec::as_slice));
                invoke_jit_module_inner(
                    &entry.jit,
                    *target_func,
                    &args,
                    param_tys,
                    interner,
                    run_cfg,
                )
                .map_err(RtJitError::Driver)?
            }
            (
                RtJitCompileOutcome::Fallback {
                    unspecialized_target: target_func,
                    ..
                }
                | RtJitCompileOutcome::Compiled { target_func, .. },
                _,
            ) => {
                let full_args = splice_unspecialized_args(req.static_inputs, dynamic_args);
                self.invoke_unspecialized_fallback(
                    req.pre_spec,
                    *target_func,
                    &full_args,
                    interner,
                    run_cfg,
                )?
            }
        };
        Ok((outcome, run_out))
    }

    fn run_cached_compiled(
        &mut self,
        key: RtCompileKey,
        target_func: Option<FuncId>,
        surviving_params: &[usize],
        inputs: (&RtCompileRequest<'_>, &[KernelValue]),
        interner: &Interner,
        run_cfg: &RunConfig,
    ) -> Result<RunOutput, RtJitError> {
        let (req, dynamic_args) = inputs;
        match target_func {
            Some(fid) => {
                let args =
                    project_surviving_args(req.static_inputs, dynamic_args, surviving_params);
                self.invoke_cached_func(key, fid, &args, interner, run_cfg)
            }
            None => {
                if !dynamic_args.is_empty() {
                    return Err(RtJitError::Codegen(CodegenError::ArityMismatch {
                        func: req.pre_spec.entry.unwrap_or(FuncId(0)),
                        expected: 0,
                        got: dynamic_args.len(),
                    }));
                }
                self.invoke_cached_entry(key, interner, run_cfg)
            }
        }
    }

    fn sync_evictions(&mut self) {
        for evicted in self.rt_cache.drain_evicted() {
            if self.jit_modules.remove(&evicted).is_some() {
                self.telemetry.jit_evictions = self.telemetry.jit_evictions.saturating_add(1);
            }
        }
        self.telemetry.active_jit_modules = self.jit_modules.len();
    }
}

struct CompiledProjectionMeta {
    key: RtCompileKey,
    pre_spec_hash: Digest,
    residual_hash: Digest,
    target_func: Option<FuncId>,
    surviving_params: Vec<usize>,
    cache_hit: bool,
    cached_in_table: bool,
}

impl CompiledProjectionMeta {
    fn into_outcome(self, jit_cache_hit: bool) -> RtJitCompileOutcome {
        RtJitCompileOutcome::Compiled {
            key: self.key,
            pre_spec_hash: self.pre_spec_hash,
            residual_hash: self.residual_hash,
            target_func: self.target_func,
            surviving_params: self.surviving_params,
            rt_cache_hit: self.cache_hit,
            jit_cache_hit,
            cached_in_table: self.cached_in_table,
        }
    }
}
