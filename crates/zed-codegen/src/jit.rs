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
use zed_rt::{RtContext, Word};
use zed_zir::{FuncId, ModuleRcPlan, OwnershipMode, ZirModule};

use crate::abi_map::{AtomTable, ConstBlobPool, declare_rt_symbols, register_rt_symbols};
use crate::proof_opts::{OptStats, analyze_module_opts};
use crate::ssa_lower::lower_module;
use crate::tail_call::prepare_module_for_codegen;
use crate::{CodegenError, OptLevel, host_isa};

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
    jit: JITModule,
    entry: Option<FuncId>,
    wrappers: DenseMap<FuncId, *const u8>,
    param_modes: DenseMap<FuncId, Vec<OwnershipMode>>,
    names: FastHashMap<SymId, FuncId>,
    stats: OptStats,
    _atoms: Box<AtomTable>,
    _blobs: ConstBlobPool,
}

impl JitModule {
    /// Verifies `rc_plan` against `module`, runs `proof-opts`, lowers all ZIR
    /// functions and closures to Cranelift SSA registers, and finalizes native code.
    pub fn compile(
        module: &ZirModule,
        rc_plan: &ModuleRcPlan,
        config: JitConfig,
    ) -> Result<Self, CodegenError> {
        let prepared = prepare_module_for_codegen(module, rc_plan)?;
        let zir = prepared.zir();
        let rc = prepared.rc();
        let mut opt_plan = analyze_module_opts(zir, rc, config.enable_proof_opts);

        let isa = host_isa(config.opt_level)?;
        let mut builder = JITBuilder::with_isa(isa, default_libcall_names());
        register_rt_symbols(&mut builder);
        let mut jit = JITModule::new(builder);
        let rt = declare_rt_symbols(&mut jit)?;

        let boxed_atoms = Box::new(config.atoms);
        let atoms_ptr = (&raw const *boxed_atoms) as usize as i64;
        let lowered = lower_module(zir, rc, &opt_plan, &mut jit, rt, config.atoms, atoms_ptr)?;
        opt_plan.stats.contified_lambdas = prepared.contify_stats().lambdas_contified;
        opt_plan.stats.tail_calls_lowered = lowered.tail_calls_lowered;
        jit.finalize_definitions()?;

        let mut wrappers = DenseMap::with_capacity(zir.funcs.len());
        let mut param_modes = DenseMap::with_capacity(zir.funcs.len());
        let mut names = FastHashMap::default();
        for (fid, &meta) in lowered.funcs.iter() {
            wrappers.insert(fid, jit.get_finalized_function(meta.wrapper_id));
            param_modes.insert(fid, rc.func_params(fid).to_vec());
            names.entry(meta.name).or_insert(fid);
        }

        Ok(Self {
            jit,
            entry: zir.entry,
            wrappers,
            param_modes,
            names,
            stats: opt_plan.stats,
            _atoms: boxed_atoms,
            _blobs: lowered.blobs,
        })
    }

    /// Returns the optimization statistics collected while compiling this module.
    #[must_use]
    pub const fn opt_stats(&self) -> OptStats {
        self.stats
    }

    /// Resolves a top-level function's [`FuncId`] by its interned [`SymId`].
    #[must_use]
    pub fn func_by_name(&self, name: SymId) -> Option<FuncId> {
        self.names.get(&name).copied()
    }

    /// Invokes the module's designated entry function (`module.entry`) with zero arguments.
    pub fn call_entry(&self, ctx: &mut RtContext) -> Result<Word, CodegenError> {
        let fid = self.entry.ok_or(CodegenError::MissingEntry)?;
        self.call_func(fid, ctx, &[])
    }

    /// Invokes a named top-level function with `args` against `ctx`.
    pub fn call_by_name(
        &self,
        name: SymId,
        ctx: &mut RtContext,
        args: &[Word],
    ) -> Result<Word, CodegenError> {
        let fid = self
            .func_by_name(name)
            .ok_or(CodegenError::MissingFunction { name })?;
        self.call_func(fid, ctx, args)
    }

    /// Invokes compiled top-level function `func` with `args` against `ctx`.
    ///
    /// Preserves caller ownership of every element in `args` (retaining owned
    /// parameter slots before handoff) and returns one owned [`Word`] that the
    /// caller should release with `ctx.heap.dec_rc(ret)` when finished.
    pub fn call_func(
        &self,
        func: FuncId,
        ctx: &mut RtContext,
        args: &[Word],
    ) -> Result<Word, CodegenError> {
        let code_ptr = *self
            .wrappers
            .get(func)
            .ok_or(CodegenError::InvalidFuncId(func))?;
        let modes = self.param_modes.get(func).map_or(&[][..], Vec::as_slice);
        if args.len() != modes.len() {
            return Err(CodegenError::ArityMismatch {
                func,
                expected: modes.len(),
                got: args.len(),
            });
        }

        // Retain every Owned parameter so the caller retains ownership of `args`
        // while the callee consumes its own owned reference cleanly.
        for (&arg, &mode) in args.iter().zip(modes.iter()) {
            if mode == OwnershipMode::Owned {
                ctx.heap
                    .inc_rc(arg)
                    .map_err(|e| CodegenError::Runtime(e.to_string()))?;
            }
        }

        let ctx_ptr: *mut RtContext = &raw mut *ctx;
        let args_ptr: *const Word = args.as_ptr();
        let args_len = args.len();

        #[expect(
            unsafe_code,
            reason = "invoking finalized Cranelift JIT entrypoint with uniform C-ABI signature"
        )]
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
        Ok(result)
    }
}
