//! Cranelift [`JITModule`] compilation and native entrypoint execution (`R1-08a` `jit-module`).
//!
//! Compiles RC-verified [`ZirModule`]s against standalone [`zed_rt`] symbols,
//! isolates `unsafe` strictly to the finalized C-ABI entrypoint pointer call,
//! and preserves exact ownership accounting on parameters and return [`Word`]s.

use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::default_libcall_names;
use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_rt::{OwnedWord, RtContext, Word, tag};
use zed_zir::{FuncId, ModuleRcPlan, OwnershipMode, SharePlan, ShareRoots, ShareStats, ZirModule};

use crate::abi_map::{AtomTable, ConstBlobPool, ValRepr, declare_rt_symbols, register_rt_symbols};
use crate::proof_opts::{OptStats, analyze_module_opts};
use crate::rt_owned::{
    FUNC_MAY_INDIRECT, FUNC_MAY_LAMBDA, compute_func_closure_flags, contains_closure,
};
use crate::ssa_lower::{LowerOpts, lower_module_inner};
use crate::ssa_lower_fuel::{FuelLimits, widen_zir_for_fuel};
use crate::tail_call::prepare_module_for_codegen_opts;
use crate::tail_call::tree_shake_cg::{
    ParamExpectation, build_param_expectations, invert_func_remap, remap_backend_bundle_opt,
    remap_jit_overrides, share_roots_has_raw_ids,
};
use crate::{CodegenError, OptLevel};

/// Configuration for [`JitModule::compile`].
#[derive(Clone, Copy, Debug)]
pub struct JitConfig {
    /// Cranelift backend optimization level (`Fast` or `Speed`).
    pub opt_level: OptLevel,
    /// Enables proof-driven lowering optimizations (`proof-opts`).
    pub enable_proof_opts: bool,
    /// Built-in failure atom IDs used when raising runtime errors.
    pub atoms: AtomTable,
}

impl Default for JitConfig {
    fn default() -> Self {
        Self {
            opt_level: OptLevel::Fast,
            enable_proof_opts: true,
            atoms: AtomTable::default(),
        }
    }
}

/// Compiled native Cranelift JIT module ready for repeated zero-overhead calls.
///
/// Field drop order is significant: `jit` is dropped before `_atoms` and `_blobs`
/// so all pointers embedded in JIT machine code stay valid throughout its lifetime.
pub struct JitModule {
    jit: Box<JITModule>,
    entry: Option<FuncId>,
    wrappers: DenseMap<FuncId, *const u8>,
    param_modes: DenseMap<FuncId, Vec<OwnershipMode>>,
    param_specs: DenseMap<FuncId, Vec<ParamExpectation>>,
    names: FastHashMap<SymId, Option<FuncId>>,
    func_closure_flags: DenseMap<FuncId, u8>,
    frame_callables_lowered: usize,
    loop_gen_thetas_lowered: usize,
    stats: OptStats,
    share_plan: SharePlan,
    share_stats: ShareStats,
    pub(crate) vec_backends: crate::ssa_vec_backends::VecBackendSummary,
    _atoms: Box<AtomTable>,
    _blobs: ConstBlobPool,
}

impl JitModule {
    /// Verifies `rc_plan` against `module`, runs `proof-opts` + `SharePlan` analysis,
    /// lowers all ZIR functions and closures to Cranelift SSA registers, and finalizes code.
    pub fn compile(
        module: &ZirModule,
        rc_plan: &ModuleRcPlan,
        config: JitConfig,
    ) -> Result<Self, CodegenError> {
        Self::compile_inner(module, rc_plan, config, None, None, None)
    }

    /// Compiles `module` with explicit [`ShareRoots`] overriding auto-derived parallel roots.
    pub fn compile_with_share_roots(
        module: &ZirModule,
        rc_plan: &ModuleRcPlan,
        config: JitConfig,
        share_roots: &ShareRoots,
    ) -> Result<Self, CodegenError> {
        Self::compile_inner(module, rc_plan, config, Some(share_roots), None, None)
    }

    /// Compiles `module` with per-function runtime `@fuel(n)` budgets lowered into
    /// zero-allocation stack counters (`#fuelExhausted` on exhaustion).
    pub fn compile_with_fuel(
        module: &ZirModule,
        rc_plan: &ModuleRcPlan,
        config: JitConfig,
        fuel_limits: &FuelLimits,
    ) -> Result<Self, CodegenError> {
        Self::compile_inner(module, rc_plan, config, None, Some(fuel_limits), None)
    }

    pub(crate) fn compile_inner(
        module: &ZirModule,
        rc_plan: &ModuleRcPlan,
        config: JitConfig,
        share_roots: Option<&ShareRoots>,
        fuel_limits: Option<&FuelLimits>,
        backends: Option<&crate::ssa_vec_backends::BackendKernelBundle>,
    ) -> Result<Self, CodegenError> {
        let mut prep =
            prepare_jit_inputs(module, rc_plan, config, share_roots, fuel_limits, backends)?;
        let eff_share = prep.remapped_share.as_ref().or(share_roots);
        let eff_fuel = prep.remapped_fuel.as_ref().or(fuel_limits);
        let remapped_b = remap_backend_bundle_opt(prep.prepared.shake_remap(), backends);
        let opts = LowerOpts {
            atoms_ptr: (&raw const *prep.boxed_atoms) as usize as i64,
            share_roots: eff_share,
            strict_share: true,
            fuel_limits: eff_fuel,
            backends: remapped_b.as_ref().or(backends),
            ..LowerOpts::default()
        };
        let zir = prep
            .widened_zir
            .as_ref()
            .unwrap_or_else(|| prep.prepared.zir());
        let rc = prep.prepared.rc();
        let (lowered, _, _) = lower_module_inner(
            zir,
            rc,
            &prep.opt_plan,
            &mut *prep.jit,
            prep.rt,
            config.atoms,
            opts,
        )?;
        prep.opt_plan.stats.contified_lambdas = prep.prepared.contify_stats().lambdas_contified;
        prep.opt_plan.stats.tail_calls_lowered = lowered.tail_calls_lowered;
        prep.opt_plan.stats.linalg_kernels_lowered = lowered.linalg_kernels_lowered;
        prep.jit.finalize_definitions()?;
        Ok(finalize_jit_module(prep, lowered))
    }

    /// Returns the optimization statistics collected while compiling this module.
    #[must_use]
    pub const fn opt_stats(&self) -> OptStats {
        self.stats
    }
    /// Returns the count of non-escaping lambdas lowered as zero-alloc stack `FrameCallable`s.
    #[must_use]
    pub const fn frame_callables_lowered(&self) -> usize {
        self.frame_callables_lowered
    }
    /// Returns the count of scalar `Theta` loop bodies lowered via `loop_gen` fast path.
    #[must_use]
    pub const fn loop_gen_thetas_lowered(&self) -> usize {
        self.loop_gen_thetas_lowered
    }
    /// Returns the verified [`SharePlan`] lowered during compilation.
    #[must_use]
    pub const fn share_plan(&self) -> &SharePlan {
        &self.share_plan
    }
    /// Returns summary counters for [`Self::share_plan`].
    #[must_use]
    pub const fn share_stats(&self) -> ShareStats {
        self.share_stats
    }
    /// Resolves a unique top-level function's [`FuncId`] by its interned [`SymId`].
    /// Returns `None` if the name is absent or ambiguous across multiple overloads.
    #[must_use]
    pub fn func_by_name(&self, name: SymId) -> Option<FuncId> {
        self.names.get(&name).copied().flatten()
    }

    /// Invokes the module's designated entry function (`module.entry`) with zero arguments.
    #[expect(
        unsafe_code,
        reason = "delegating zero-argument entry call to call_func"
    )]
    pub fn call_entry(&self, ctx: &mut RtContext) -> Result<Word, CodegenError> {
        let fid = self.entry.ok_or(CodegenError::MissingEntry)?;
        // SAFETY: No raw Word arguments are passed (`&[]`).
        unsafe { self.call_func(fid, ctx, &[]) }
    }

    /// Safely invokes `module.entry` returning a heap-bound [`OwnedWord`].
    pub fn call_entry_owned(&self, ctx: &mut RtContext) -> Result<OwnedWord, CodegenError> {
        let fid = self.entry.ok_or(CodegenError::MissingEntry)?;
        self.call_func_owned(fid, ctx, &[])
    }

    /// Safely invokes a named top-level function with heap-verified [`OwnedWord`] arguments.
    pub fn call_by_name_owned(
        &self,
        name: SymId,
        ctx: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, CodegenError> {
        let fid = self.resolve_unique_func(name)?;
        self.call_func_owned(fid, ctx, args)
    }

    /// Safely invokes compiled top-level function `func` with heap-verified [`OwnedWord`]
    /// arguments, rejecting any cross-heap handles before entering native code.
    #[expect(
        unsafe_code,
        reason = "heap-verified OwnedWord bridge to raw JitModule::call_func"
    )]
    pub fn call_func_owned(
        &self,
        func: FuncId,
        ctx: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, CodegenError> {
        for &arg in args {
            if !ctx.heap.owns_word(arg) {
                return Err(CodegenError::Runtime(
                    "argument OwnedWord does not belong to this RtHeap".to_owned(),
                ));
            }
        }
        let mut stack_buf = [Word::unit(); 8];
        let heap_buf: Vec<Word>;
        let raw: &[Word] = if args.len() <= stack_buf.len() {
            for (slot, &arg) in stack_buf.iter_mut().zip(args.iter()) {
                *slot = arg.as_raw_word();
            }
            &stack_buf[..args.len()]
        } else {
            heap_buf = args.iter().map(|a| a.as_raw_word()).collect();
            &heap_buf
        };
        // SAFETY: Every argument in `raw` was verified to belong to `ctx.heap` and stays
        // borrowed for the call; `call_func` returns one owned Word in `ctx.heap`.
        unsafe {
            let res = self.call_func(func, ctx, raw)?;
            OwnedWord::from_raw_word(&ctx.heap, res)
                .map_err(|e| CodegenError::Runtime(e.to_string()))
        }
    }

    fn resolve_unique_func(&self, name: SymId) -> Result<FuncId, CodegenError> {
        match self.names.get(&name).copied() {
            Some(Some(fid)) => Ok(fid),
            Some(None) => Err(CodegenError::Backend(format!(
                "ambiguous top-level function symbol {name:?}"
            ))),
            None => Err(CodegenError::MissingFunction { name }),
        }
    }

    /// Invokes a named top-level function with raw [`Word`] arguments against `ctx`.
    ///
    /// # Safety
    /// Every heap pointer in `args` must point to a live object owned by `ctx.heap`.
    #[expect(unsafe_code, reason = "unsafe-contract raw Word JIT invocation")]
    pub unsafe fn call_by_name(
        &self,
        name: SymId,
        ctx: &mut RtContext,
        args: &[Word],
    ) -> Result<Word, CodegenError> {
        let fid = self.resolve_unique_func(name)?;
        // SAFETY: Caller guarantees every heap pointer in `args` belongs to `ctx.heap`.
        unsafe { self.call_func(fid, ctx, args) }
    }

    /// Invokes compiled top-level function `func` with raw [`Word`] arguments against `ctx`.
    ///
    /// Validates argument tags, proof-assumed parameter domains, and closure lifetime
    /// boundaries; preserves caller ownership of every element in `args` (rolling back
    /// partial retains on error) and returns one owned [`Word`] that the caller should
    /// release with `ctx.heap.dec_rc(ret)` when finished.
    ///
    /// # Safety
    /// Every heap pointer in `args` (and any nested heap object reachable from `args`)
    /// must point to a live [`zed_rt::RcHeader`] owned by `ctx.heap`.
    #[expect(
        unsafe_code,
        reason = "unsafe-contract raw Word JIT invocation and finalized entrypoint cast"
    )]
    pub unsafe fn call_func(
        &self,
        func: FuncId,
        ctx: &mut RtContext,
        args: &[Word],
    ) -> Result<Word, CodegenError> {
        let Some(&code_ptr) = self.wrappers.get(func) else {
            return Err(CodegenError::InvalidFuncId(func));
        };
        let modes = self.param_modes.get(func).map_or(&[][..], Vec::as_slice);
        let specs = self.param_specs.get(func).map_or(&[][..], Vec::as_slice);
        let cflags = self.func_closure_flags.get(func).copied().unwrap_or(0);
        if args.len() != modes.len() {
            let (expected, got) = (modes.len(), args.len());
            return Err(CodegenError::ArityMismatch {
                func,
                expected,
                got,
            });
        }
        // Validate arguments and retain Owned parameters in one pass, rolling back
        // any prior retains on validation, closure-boundary, or retain failure.
        // SAFETY: Caller guarantees all heap words in `args` are live and owned by `ctx.heap`.
        unsafe {
            for (idx, ((&arg, &spec), &mode)) in
                args.iter().zip(specs.iter()).zip(modes.iter()).enumerate()
            {
                let step = match validate_arg_word(ctx, arg, spec) {
                    Err(err) => Err(err),
                    Ok(()) if (cflags & FUNC_MAY_INDIRECT) != 0 && contains_closure(ctx, arg) => {
                        let msg = "closure argument cannot cross safe JitModule boundary";
                        Err(CodegenError::Runtime(msg.to_owned()))
                    }
                    Ok(()) if mode == OwnershipMode::Owned => ctx
                        .heap
                        .inc_rc(arg)
                        .map_err(|e| CodegenError::Runtime(e.to_string())),
                    Ok(()) => Ok(()),
                };
                if let Err(err) = step {
                    for (&prev, &pmode) in args[..idx].iter().zip(modes[..idx].iter()) {
                        if pmode == OwnershipMode::Owned {
                            let _ = ctx.heap.dec_rc(prev);
                        }
                    }
                    return Err(err);
                }
            }
        }

        let (ctx_ptr, args_ptr, args_len) = (&raw mut *ctx, args.as_ptr(), args.len());
        // SAFETY: `code_ptr` was produced by `self.jit.get_finalized_function` for
        // a wrapper compiled with `entry_wrapper_sig` (`(*mut RtContext, *const Word, usize) -> Word`);
        // `self.jit`, `self._atoms`, and `self._blobs` remain alive until after the call returns,
        // and `ctx_ptr` exclusively borrows `ctx` for the call duration.
        let result = unsafe {
            let entry: unsafe extern "C" fn(*mut RtContext, *const Word, usize) -> Word =
                std::mem::transmute(code_ptr);
            entry(ctx_ptr, args_ptr, args_len)
        };
        let _ = &self.jit;
        // SAFETY: `result` was just returned by JIT code operating exclusively on `ctx.heap`.
        unsafe {
            if (cflags & FUNC_MAY_LAMBDA) != 0 && contains_closure(ctx, result) {
                let _ = ctx.heap.dec_rc(result);
                let msg = "closure value cannot escape JitModule lifetime";
                return Err(CodegenError::Runtime(msg.to_owned()));
            }
        }
        Ok(result)
    }
}

/// Validates that an incoming FFI/JIT `Word` argument satisfies `spec`.
///
/// # Safety
/// For `tag::HEAP_PTR`, `arg` must be a live heap pointer in `ctx.heap`.
#[expect(unsafe_code, reason = "validating raw Word tag and heap header")]
unsafe fn validate_arg_word(
    ctx: &RtContext,
    arg: Word,
    spec: ParamExpectation,
) -> Result<(), CodegenError> {
    let bad = |w| CodegenError::Runtime(format!("expected {w} argument, got tag {}", arg.tag()));
    match spec.repr {
        ValRepr::UnboxedUnit if !arg.is_unit() => Err(bad("unit")),
        ValRepr::UnboxedBool if arg.tag() != tag::BOOL || arg.payload_bits() > 1 => {
            Err(bad("bool"))
        }
        ValRepr::UnboxedI64 if arg.tag() != tag::INT => Err(bad("int")),
        ValRepr::UnboxedI64 => {
            if let Some((lo, hi)) = spec.bounds {
                let v = i128::from(arg.payload_bits() as i64);
                if v < lo || v > hi {
                    let msg = format!("int argument {v} outside compiled domain [{lo}..={hi}]");
                    return Err(CodegenError::Runtime(msg));
                }
            }
            Ok(())
        }
        ValRepr::UnboxedF32 | ValRepr::UnboxedF64 if arg.tag() != tag::F64 => Err(bad("float")),
        ValRepr::UnboxedAtom if arg.tag() != tag::ATOM => Err(bad("bare atom")),
        ValRepr::BoxedWord if arg.tag() == tag::HEAP_PTR => {
            // SAFETY: Caller guarantees `arg` belongs to `ctx.heap`.
            unsafe { ctx.heap.header(arg) }
                .map(|_| ())
                .map_err(|e| CodegenError::Runtime(e.to_string()))
        }
        _ => Ok(()),
    }
}

struct JitPrep<'a> {
    prepared: crate::tail_call::PreparedModule<'a>,
    remapped_fuel: Option<FuelLimits>,
    remapped_share: Option<ShareRoots>,
    widened_zir: Option<ZirModule>,
    opt_plan: crate::proof_opts::ModuleOptPlan,
    jit: Box<JITModule>,
    rt: crate::abi_map::RtSymbols,
    boxed_atoms: Box<AtomTable>,
}

#[inline(never)]
fn prepare_jit_inputs<'a>(
    module: &'a ZirModule,
    rc_plan: &'a ModuleRcPlan,
    config: JitConfig,
    share_roots: Option<&ShareRoots>,
    fuel_limits: Option<&FuelLimits>,
    backends: Option<&crate::ssa_vec_backends::BackendKernelBundle>,
) -> Result<Box<JitPrep<'a>>, CodegenError> {
    let allow_shake = !share_roots.is_some_and(share_roots_has_raw_ids);
    let prepared = prepare_module_for_codegen_opts(module, rc_plan, allow_shake)?;
    let (remapped_fuel, remapped_share) =
        remap_jit_overrides(prepared.shake_remap(), fuel_limits, share_roots);
    let eff_fuel = remapped_fuel.as_ref().or(fuel_limits);
    let widened_zir = eff_fuel
        .filter(|f| !f.is_empty())
        .map(|f| widen_zir_for_fuel(prepared.zir(), f, config.atoms.fuel_exhausted));
    let zir = widened_zir.as_ref().unwrap_or_else(|| prepared.zir());
    let opt_plan = analyze_module_opts(zir, prepared.rc(), config.enable_proof_opts);
    let opt = config.opt_level;
    let isa = crate::ssa_vec_backends::isa_for_module_with_backends(opt, false, zir, backends)?;
    let mut builder = JITBuilder::with_isa(isa, default_libcall_names());
    register_rt_symbols(&mut builder);
    crate::ffi_call::lower_ssa::register_ffi_rt_symbols(&mut builder);
    let mut jit = Box::new(JITModule::new(builder));
    let rt = declare_rt_symbols(&mut *jit)?;
    Ok(Box::new(JitPrep {
        prepared,
        remapped_fuel,
        remapped_share,
        widened_zir,
        opt_plan,
        jit,
        rt,
        boxed_atoms: Box::new(config.atoms),
    }))
}

#[inline(never)]
fn finalize_jit_module(
    prep: Box<JitPrep<'_>>,
    lowered: crate::ssa_lower::LoweredModule,
) -> JitModule {
    let zir = prep
        .widened_zir
        .as_ref()
        .unwrap_or_else(|| prep.prepared.zir());
    let rc = prep.prepared.rc();
    let inv = prep
        .prepared
        .shake_remap()
        .map(|m| invert_func_remap(m, zir.funcs.len()));
    let ext_id = |fid: FuncId| inv.as_ref().map_or(fid, |v| v[fid.0 as usize]);
    let entry = zir.entry.map(ext_id);
    let (n, raw_flags) = (zir.funcs.len(), compute_func_closure_flags(zir));
    let mut wrappers = DenseMap::with_capacity(n);
    let mut param_modes = DenseMap::with_capacity(n);
    let mut param_specs = DenseMap::with_capacity(n);
    let mut func_closure_flags = DenseMap::with_capacity(n);
    let mut names: FastHashMap<SymId, Option<FuncId>> = FastHashMap::default();
    for (fid, &meta) in lowered.funcs.iter() {
        let ext = ext_id(fid);
        wrappers.insert(ext, prep.jit.get_finalized_function(meta.wrapper_id));
        param_modes.insert(ext, rc.func_params(fid).to_vec());
        param_specs.insert(
            ext,
            build_param_expectations(zir, &prep.opt_plan, meta.body),
        );
        func_closure_flags.insert(ext, raw_flags[fid.0 as usize]);
        names
            .entry(meta.name)
            .and_modify(|s| *s = None)
            .or_insert(Some(ext));
    }
    JitModule {
        jit: prep.jit,
        entry,
        wrappers,
        param_modes,
        param_specs,
        names,
        func_closure_flags,
        frame_callables_lowered: lowered.frame_callables_lowered,
        loop_gen_thetas_lowered: lowered.loop_gen_thetas_lowered,
        stats: prep.opt_plan.stats,
        share_plan: lowered.share_plan,
        share_stats: lowered.share_stats,
        vec_backends: lowered.vec_backends,
        _atoms: prep.boxed_atoms,
        _blobs: lowered.blobs,
    }
}
