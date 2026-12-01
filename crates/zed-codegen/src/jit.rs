//! Cranelift [`JITModule`] compilation and native entrypoint execution (`R1-08a` `jit-module`).
//!
//! Compiles RC-verified [`ZirModule`]s against standalone [`zed_rt`] symbols,
//! isolates `unsafe` strictly to the finalized C-ABI entrypoint pointer call,
//! and preserves exact ownership accounting on parameters and return [`Word`]s.

use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::default_libcall_names;
use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_rt::{ObjTag, RtContext, Word, tag};
use zed_zir::{FuncId, ModuleRcPlan, OwnershipMode, ZirModule};

use crate::abi_map::{AtomTable, ConstBlobPool, ValRepr, declare_rt_symbols, register_rt_symbols};
use crate::proof_fold::domain_i128_bounds;
use crate::proof_opts::{OptStats, analyze_module_opts};
use crate::ssa_lower::lower_module;
use crate::tail_call::prepare_module_for_codegen;
use crate::{CodegenError, OptLevel, host_isa};

#[derive(Clone, Copy, Debug)]
struct ParamExpectation {
    repr: ValRepr,
    bounds: Option<(i128, i128)>,
}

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
    param_specs: DenseMap<FuncId, Vec<ParamExpectation>>,
    names: FastHashMap<SymId, Option<FuncId>>,
    has_lambdas: bool,
    has_indirect_apply: bool,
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
        let mut param_specs = DenseMap::with_capacity(zir.funcs.len());
        let mut names: FastHashMap<SymId, Option<FuncId>> = FastHashMap::default();
        for (fid, &meta) in lowered.funcs.iter() {
            wrappers.insert(fid, jit.get_finalized_function(meta.wrapper_id));
            param_modes.insert(fid, rc.func_params(fid).to_vec());
            let specs = zir
                .regions
                .get(meta.body)
                .map_or(&[][..], |r| &r.params)
                .iter()
                .map(|&pvid| {
                    let repr = opt_plan.repr(pvid);
                    let bounds = if repr == ValRepr::UnboxedI64 {
                        zir.edge_fact(pvid)
                            .and_then(|f| f.domain.as_ref())
                            .and_then(domain_i128_bounds)
                    } else {
                        None
                    };
                    ParamExpectation { repr, bounds }
                })
                .collect();
            param_specs.insert(fid, specs);
            names
                .entry(meta.name)
                .and_modify(|slot| *slot = None)
                .or_insert(Some(fid));
        }

        Ok(Self {
            jit,
            entry: zir.entry,
            wrappers,
            param_modes,
            param_specs,
            names,
            has_lambdas: lowered.has_lambdas,
            has_indirect_apply: lowered.has_indirect_apply,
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

    /// Resolves a unique top-level function's [`FuncId`] by its interned [`SymId`].
    /// Returns `None` if the name is absent or ambiguous across multiple overloads.
    #[must_use]
    pub fn func_by_name(&self, name: SymId) -> Option<FuncId> {
        self.names.get(&name).copied().flatten()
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
        match self.names.get(&name).copied() {
            Some(Some(fid)) => self.call_func(fid, ctx, args),
            Some(None) => Err(CodegenError::Backend(format!(
                "ambiguous top-level function symbol {name:?}"
            ))),
            None => Err(CodegenError::MissingFunction { name }),
        }
    }

    /// Invokes compiled top-level function `func` with `args` against `ctx`.
    ///
    /// Validates argument tags, proof-assumed parameter domains, and closure lifetime
    /// boundaries; preserves caller ownership of every element in `args` (rolling back
    /// partial retains on error) and returns one owned [`Word`] that the caller should
    /// release with `ctx.heap.dec_rc(ret)` when finished.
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
        let specs = self.param_specs.get(func).map_or(&[][..], Vec::as_slice);
        if args.len() != modes.len() {
            return Err(CodegenError::ArityMismatch {
                func,
                expected: modes.len(),
                got: args.len(),
            });
        }
        // Validate arguments and retain Owned parameters in one pass, rolling back
        // any prior retains on validation, closure-boundary, or retain failure.
        for (idx, ((&arg, &spec), &mode)) in
            args.iter().zip(specs.iter()).zip(modes.iter()).enumerate()
        {
            let step = match validate_arg_word(ctx, arg, spec) {
                Err(err) => Err(err),
                Ok(()) if self.has_indirect_apply && contains_closure(ctx, arg) => {
                    Err(CodegenError::Runtime(
                        "closure argument cannot cross safe JitModule boundary".to_owned(),
                    ))
                }
                Ok(()) if mode == OwnershipMode::Owned => match ctx.heap.inc_rc(arg) {
                    Ok(()) => Ok(()),
                    Err(e) => Err(CodegenError::Runtime(e.to_string())),
                },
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
        if self.has_lambdas && contains_closure(ctx, result) {
            let _ = ctx.heap.dec_rc(result);
            return Err(CodegenError::Runtime(
                "closure value cannot escape JitModule lifetime".to_owned(),
            ));
        }
        Ok(result)
    }
}

fn validate_arg_word(
    ctx: &RtContext,
    arg: Word,
    spec: ParamExpectation,
) -> Result<(), CodegenError> {
    match spec.repr {
        ValRepr::UnboxedUnit if !arg.is_unit() => Err(CodegenError::Runtime(format!(
            "expected unit argument, got tag {}",
            arg.tag
        ))),
        ValRepr::UnboxedBool if arg.tag != tag::BOOL || arg.payload > 1 => Err(
            CodegenError::Runtime(format!("expected bool argument, got tag {}", arg.tag)),
        ),
        ValRepr::UnboxedI64 => {
            if arg.tag != tag::INT {
                return Err(CodegenError::Runtime(format!(
                    "expected int argument, got tag {}",
                    arg.tag
                )));
            }
            if let Some((lo, hi)) = spec.bounds {
                let v = i128::from(arg.payload as i64);
                if v < lo || v > hi {
                    return Err(CodegenError::Runtime(format!(
                        "int argument {v} outside compiled domain [{lo}..={hi}]"
                    )));
                }
            }
            Ok(())
        }
        ValRepr::UnboxedF32 | ValRepr::UnboxedF64 if arg.tag != tag::F64 => Err(
            CodegenError::Runtime(format!("expected float argument, got tag {}", arg.tag)),
        ),
        ValRepr::UnboxedAtom if arg.tag != tag::ATOM => Err(CodegenError::Runtime(format!(
            "expected bare atom argument, got tag {}",
            arg.tag
        ))),
        ValRepr::BoxedWord if arg.tag == tag::HEAP_PTR => ctx
            .heap
            .header(arg)
            .map(|_| ())
            .map_err(|e| CodegenError::Runtime(e.to_string())),
        _ => Ok(()),
    }
}

fn contains_closure(ctx: &RtContext, root: Word) -> bool {
    if root.tag != tag::HEAP_PTR {
        return false;
    }
    let Ok(hdr) = ctx.heap.header(root) else {
        return false;
    };
    if hdr.tag == ObjTag::Closure {
        return true;
    }
    if matches!(
        hdr.tag,
        ObjTag::RopeLeaf | ObjTag::RopeConcat | ObjTag::BigInt | ObjTag::BytesSlice | ObjTag::Range
    ) {
        return false;
    }
    let mut visited: FastHashSet<u64> = FastHashSet::default();
    let mut stack = vec![root];
    while let Some(w) = stack.pop() {
        if w.tag != tag::HEAP_PTR || !visited.insert(w.payload) {
            continue;
        }
        let Ok(h) = ctx.heap.header(w) else {
            continue;
        };
        match h.tag {
            ObjTag::Closure => return true,
            ObjTag::Tuple => push_heap_words(ctx.heap.tuple_items(w).unwrap_or(&[]), &mut stack),
            ObjTag::Array => push_heap_words(ctx.heap.array_items(w).unwrap_or(&[]), &mut stack),
            ObjTag::PVecRoot => {
                let _ = ctx.heap.pvec_for_each(w, |elem| {
                    if elem.tag == tag::HEAP_PTR {
                        stack.push(elem);
                    }
                });
            }
            ObjTag::Record => {
                for f in ctx.heap.record_fields(w).unwrap_or(&[]) {
                    if f.value.tag == tag::HEAP_PTR {
                        stack.push(f.value);
                    }
                }
            }
            ObjTag::PMap => {
                for (k, v) in ctx.heap.pmap_entries(w).unwrap_or_default() {
                    if k.tag == tag::HEAP_PTR {
                        stack.push(k);
                    }
                    if v.tag == tag::HEAP_PTR {
                        stack.push(v);
                    }
                }
            }
            ObjTag::PSet => {
                push_heap_words(&ctx.heap.pset_to_vec(w).unwrap_or_default(), &mut stack);
            }
            ObjTag::AtomPayload => {
                if let Ok((_, pay)) = ctx.heap.atom_payload_parts(w)
                    && pay.tag == tag::HEAP_PTR
                {
                    stack.push(pay);
                }
            }
            _ => {}
        }
    }
    false
}

fn push_heap_words(words: &[Word], stack: &mut Vec<Word>) {
    for &w in words {
        if w.tag == tag::HEAP_PTR {
            stack.push(w);
        }
    }
}
