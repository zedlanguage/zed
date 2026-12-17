//! Layer-4 live [`zed_rt::RtCompileHost`] bridge connecting in-language `.zed`
//! `compile(target, static_args...)` expressions directly to [`RtJitEngine`]
//! (`RtCompileCache`, `mix` Futamura projection, Cranelift JIT, capability
//! grants, `StageLimits(W, M)`, and zero-leak RC teardown) (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use std::any::Any;

use zed_codegen::{JitConfig, JitModule};
use zed_intern::Interner;
use zed_rt::{
    OwnedWord, RtCompileHookResult, RtCompileHost, RtContext, RtHeap, WordRef, builtin_atom,
};
use zed_stage::bta::{BtaSeeds, extract_staged_bta_seeds};
use zed_stage::rt_compile::{
    CompileCapabilityGrant, InputTaint, RtCompileCache, RtCompileConfig, RtCompileError,
    RtCompileKey, RtCompileRefusal, RtCompileRequest, StaticInput,
};
use zed_stage::{MixResidualCache, SpecArg, StageLimits};
use zed_zir::{ConstVal, FuncId, ZirModule};

use super::invoke::project_surviving_args;
use super::{RtJitCompileOutcome, RtJitEngine, RtJitError};
use crate::pipeline::{CompiledUnit, RunConfig, RunOutput};
use crate::value_codec::{format_word_canonical, format_word_surface, word_to_kernel};
use crate::{DiagFormat, DriverError, check_zero_leaks, rt_err};

struct CompiledHandleRecord {
    key: RtCompileKey,
    target_func: FuncId,
    surviving_params: Vec<usize>,
    static_inputs: Vec<StaticInput>,
}

struct RtJitCompileHost {
    engine: RtJitEngine,
    pre_spec: ZirModule,
    seeds: BtaSeeds,
    grant: Option<CompileCapabilityGrant>,
    config: RtCompileConfig,
    interner: Interner,
    handles: Vec<CompiledHandleRecord>,
    param_counts: Vec<usize>,
}

impl RtCompileHost for RtJitCompileHost {
    fn compile_target(
        &mut self,
        heap: &RtHeap,
        target_func_id: i64,
        work_limit: u64,
        mem_limit: usize,
        static_args: &[WordRef<'_>],
    ) -> RtCompileHookResult {
        let Ok(fid_u32) = u32::try_from(target_func_id) else {
            return RtCompileHookResult::Fallback;
        };
        let fid = FuncId(fid_u32);
        let Some(&total_params) = self.param_counts.get(fid.0 as usize) else {
            return RtCompileHookResult::Fallback;
        };
        let mut static_inputs = Vec::with_capacity(total_params);
        for &wref in static_args {
            let Some(cv) = word_to_const_with_heap(heap, wref) else {
                return RtCompileHookResult::Fallback;
            };
            static_inputs.push(StaticInput::clean(SpecArg::Const(cv)));
        }
        while static_inputs.len() < total_params {
            static_inputs.push(StaticInput::dynamic());
        }
        let eff_cfg = self.config.clone().with_limits(StageLimits {
            work_limit,
            mem_limit_bytes: mem_limit,
        });
        let req = RtCompileRequest {
            pre_spec: &self.pre_spec,
            target: Some(fid),
            static_inputs: &static_inputs,
            source_taint: InputTaint::Clean,
            seeds: &self.seeds,
            capability: self.grant.as_ref(),
            config: eff_cfg,
        };
        match self.engine.compile_or_fetch(&req, &mut self.interner) {
            Ok(RtJitCompileOutcome::Compiled {
                key,
                target_func: Some(tfid),
                surviving_params,
                cached_in_table: true,
                ..
            }) => {
                let remaining_arity =
                    u16::try_from(total_params.saturating_sub(static_args.len())).unwrap_or(0);
                let handle_id = self.handles.len() as u64;
                self.handles.push(CompiledHandleRecord {
                    key,
                    target_func: tfid,
                    surviving_params,
                    static_inputs,
                });
                RtCompileHookResult::CompiledHandle {
                    handle_id,
                    remaining_arity,
                }
            }
            Ok(RtJitCompileOutcome::Fallback { .. } | RtJitCompileOutcome::Compiled { .. }) => {
                self.engine.telemetry.fallback_executions =
                    self.engine.telemetry.fallback_executions.saturating_add(1);
                RtCompileHookResult::Fallback
            }
            Err(RtJitError::RtCompile(RtCompileError::Refused(refusal))) => {
                RtCompileHookResult::Refused(map_refusal(&refusal))
            }
            Err(_) => RtCompileHookResult::Refused(builtin_atom::TYPE_MISMATCH),
        }
    }

    fn invoke_handle(
        &mut self,
        ctx: &mut RtContext,
        handle_id: u64,
        args: &[OwnedWord],
    ) -> Result<OwnedWord, u32> {
        let Some(rec) = usize::try_from(handle_id)
            .ok()
            .and_then(|i| self.handles.get(i))
        else {
            return Err(builtin_atom::TYPE_MISMATCH);
        };
        let Some(entry) = self.engine.jit_modules.get(&rec.key) else {
            return Err(builtin_atom::PERMISSION_DENIED);
        };
        let needs_splice = rec.surviving_params.len() != args.len();
        if !needs_splice {
            let refs: Vec<&OwnedWord> = args.iter().collect();
            return entry
                .jit
                .call_func_owned(rec.target_func, ctx, &refs)
                .ok()
                .ok_or(builtin_atom::TYPE_MISMATCH);
        }
        let mut dyn_kvals = Vec::with_capacity(args.len());
        for ow in args {
            let wref = ow
                .as_ref(&ctx.heap)
                .ok()
                .ok_or(builtin_atom::TYPE_MISMATCH)?;
            let kv = word_to_kernel(ctx, wref)
                .ok()
                .ok_or(builtin_atom::TYPE_MISMATCH)?;
            dyn_kvals.push(kv);
        }
        let projected =
            project_surviving_args(&rec.static_inputs, &dyn_kvals, &rec.surviving_params);
        let mut temp_owned = Vec::with_capacity(projected.len());
        for kv in &projected {
            match crate::value_codec::kernel_to_word(ctx, kv) {
                Ok(w) => temp_owned.push(w),
                Err(_) => {
                    for tw in temp_owned {
                        let _ = ctx.heap.release(tw);
                    }
                    return Err(builtin_atom::ALLOC_FAILED);
                }
            }
        }
        let refs: Vec<&OwnedWord> = temp_owned.iter().collect();
        let res = entry
            .jit
            .call_func_owned(rec.target_func, ctx, &refs)
            .ok()
            .ok_or(builtin_atom::TYPE_MISMATCH);
        for tw in temp_owned {
            let _ = ctx.heap.release(tw);
        }
        res
    }

    fn into_any(self: Box<Self>) -> Box<dyn Any> {
        self
    }
}

fn word_to_const_with_heap(heap: &RtHeap, wref: WordRef<'_>) -> Option<ConstVal> {
    if let Some(n) = wref.as_int() {
        return Some(ConstVal::Int(zed_num::Int::from(n)));
    }
    if let Some(b) = wref.as_bool() {
        return Some(ConstVal::Bool(b));
    }
    if let Some(f) = wref.as_f64() {
        return Some(ConstVal::F64(zed_num::CanonF64::new(f)));
    }
    if wref.is_unit() {
        return Some(ConstVal::Unit);
    }
    if let Ok(s) = heap.inspect_rope_to_string(wref) {
        return Some(ConstVal::Str(s));
    }
    if let Ok(b) = heap.inspect_bytes(wref) {
        return Some(ConstVal::Bytes(b.to_vec()));
    }
    None
}

const fn map_refusal(r: &RtCompileRefusal) -> u32 {
    match r {
        RtCompileRefusal::MissingCompilerCapability
        | RtCompileRefusal::RevokedCompilerCapability { .. }
        | RtCompileRefusal::CapabilityLimitsExceeded { .. }
        | RtCompileRefusal::SelfApplicationNotGranted
        | RtCompileRefusal::TaintedStaticInput { .. }
        | RtCompileRefusal::SecretInputForbidden { .. } => builtin_atom::PERMISSION_DENIED,
        RtCompileRefusal::InvalidLimits { .. } | RtCompileRefusal::InvalidCacheBounds { .. } => {
            builtin_atom::INVALID_LIMIT
        }
        RtCompileRefusal::StaticArgArityMismatch { .. } => builtin_atom::ARITY_MISMATCH,
        RtCompileRefusal::InvalidTarget { .. } => builtin_atom::TYPE_MISMATCH,
    }
}

fn compile_unit_jit_for_host(
    unit: &CompiledUnit,
    run_cfg: &RunConfig,
) -> Result<(JitModule, ZirModule), RtJitError> {
    if unit.has_errors() {
        return Err(DriverError::CompileFailed {
            error_count: unit.diagnostics.error_count(),
            rendered: unit.render_diagnostics(DiagFormat::Plain),
        }
        .into());
    }
    let elab = unit.elaborated().ok_or(DriverError::MissingEntry)?;
    let (module, rc_plan) = if run_cfg.use_residual {
        let res = unit.residual().ok_or(DriverError::MissingEntry)?;
        (&res.residual_module, &res.residual_rc_plan)
    } else {
        (&elab.module, &elab.rc_plan)
    };
    let jit = JitModule::compile(
        module,
        rc_plan,
        JitConfig {
            opt_level: run_cfg.opt_level,
            enable_proof_opts: run_cfg.enable_proof_opts,
            atoms: unit.atoms,
        },
    )?;
    Ok((jit, elab.module.clone()))
}

impl RtJitEngine {
    /// Executes a compiled `.zed` [`CompiledUnit`] with this [`RtJitEngine`]
    /// attached directly as the live [`zed_rt::RtCompileHost`] on [`RtContext`].
    ///
    /// In-language `compile(target, static_args...)` expressions inside the `.zed`
    /// program execute real `project_rt_compile` Futamura specialization + cached
    /// Cranelift JIT codegen under `grant` and `config`, enforcing fail-closed
    /// capability/taint/limit rules and `live_objects() == 0`.
    pub fn run_unit_with_rt_compile(
        &mut self,
        unit: &mut CompiledUnit,
        grant: Option<CompileCapabilityGrant>,
        config: RtCompileConfig,
        run_cfg: &RunConfig,
    ) -> Result<RunOutput, RtJitError> {
        let (jit, pre_spec) = compile_unit_jit_for_host(unit, run_cfg)?;
        let param_counts: Vec<usize> = pre_spec
            .funcs
            .iter_enumerated()
            .map(|(_, fd)| pre_spec.regions.get(fd.body).map_or(0, |r| r.params.len()))
            .collect();
        let seeds = extract_staged_bta_seeds(&unit.staged, &unit.interner);
        let placeholder = RtJitEngine::new(
            RtCompileCache::default(),
            MixResidualCache::default(),
            self.atoms,
        );
        let owned_engine = std::mem::replace(self, placeholder);
        let owned_interner = std::mem::take(&mut unit.interner);
        let host = RtJitCompileHost {
            engine: owned_engine,
            pre_spec,
            seeds,
            grant,
            config,
            interner: owned_interner,
            handles: Vec::new(),
            param_counts,
        };
        let mut rt = RtContext::new(run_cfg.stack_limit);
        rt.set_rt_compile_host(Box::new(host));
        let call_res = jit.call_entry_owned(&mut rt);
        if let Some(host_box) = rt.take_rt_compile_host()
            && let Ok(reclaimed) = host_box.into_any().downcast::<RtJitCompileHost>()
        {
            *self = reclaimed.engine;
            unit.interner = reclaimed.interner;
        }
        let word = call_res.map_err(RtJitError::Codegen)?;
        let wref = word.as_ref(&rt.heap).map_err(rt_err)?;
        let canonical = format_word_canonical(&rt, wref);
        let surface = format_word_surface(&rt, wref, &unit.interner);
        rt.heap.release(word).map_err(rt_err)?;
        let live_objects = check_zero_leaks(&rt)?;
        Ok(RunOutput {
            canonical,
            surface,
            opt_stats: jit.opt_stats(),
            live_objects,
        })
    }
}

#[cfg(test)]
#[path = "host_bridge_tests.rs"]
mod tests;
