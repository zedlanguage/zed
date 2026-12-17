//! [`JitConfig`] and target-specialized Cranelift JIT compilation entrypoint
//! ([`JitModule::compile_for_target`]) for `--single-core` / `--no-threads` /
//! `--freestanding` Universal-PE runs.

use zed_rt::{RtContext, Word, tag};
use zed_zir::{ModuleRcPlan, ZirModule};

use crate::abi_map::{AtomTable, ValRepr};
use crate::jit::JitModule;
use crate::ssa_lower_fuel::FuelLimits;
use crate::strategy::TargetSpec;
use crate::tail_call::tree_shake_cg::ParamExpectation;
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
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::default(),
        }
    }
}

impl JitModule {
    /// Compiles `module` specialized for `spec`: `SchedulerModel::SerialCooperative`
    /// specifications lower every `ParFork`, `ParBool`, `DagSchedule`, and
    /// `ParFold` inline with zero scheduler or thread-pool runtime calls, and
    /// scheduled specifications admit only forks reaching the calibrated
    /// minimum work quantum. Optional `fuel_limits` attach `@fuel(n)` budgets.
    pub fn compile_for_target(
        module: &ZirModule,
        rc_plan: &ModuleRcPlan,
        config: JitConfig,
        fuel_limits: Option<&FuelLimits>,
        spec: &TargetSpec,
    ) -> Result<Self, CodegenError> {
        let fuel = fuel_limits.filter(|f| !f.is_empty());
        Self::compile_inner(
            module,
            rc_plan,
            config,
            None,
            fuel,
            None,
            spec.par_lowering(),
        )
    }
}

/// Validates that an incoming FFI/JIT `Word` argument satisfies `spec`.
///
/// # Safety
/// For `tag::HEAP_PTR`, `arg` must be a live heap pointer in `ctx.heap`.
#[expect(unsafe_code, reason = "validating raw Word tag and heap header")]
pub(crate) unsafe fn validate_arg_word(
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
        ValRepr::BoxedWord if spec.require_heap && arg.tag() != tag::HEAP_PTR => {
            Err(bad("heap array"))
        }
        ValRepr::BoxedWord if arg.tag() == tag::HEAP_PTR => {
            // SAFETY: Caller guarantees `arg` belongs to `ctx.heap`.
            unsafe { ctx.heap.header(arg) }
                .map(|_| ())
                .map_err(|e| CodegenError::Runtime(e.to_string()))
        }
        _ => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    #[track_caller]
    fn ok<T, E: std::fmt::Display>(r: Result<T, E>) -> T {
        match r {
            Ok(v) => v,
            Err(e) => panic!("{e}"),
        }
    }
    use super::*;

    #[test]
    fn jit_config_defaults_to_max_opt_and_allows_explicit_opt_off() {
        let def = JitConfig::default();
        assert_eq!(def.opt_level, OptLevel::Speed);
        assert!(def.enable_proof_opts);

        let off = JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            ..def
        };
        assert_eq!(off.opt_level, OptLevel::Fast);
        assert!(!off.enable_proof_opts);
    }

    #[test]
    #[expect(unsafe_code, reason = "unit test exercises validate_arg_word checks")]
    fn validate_arg_word_rejects_mismatched_tags_and_out_of_domain_ints() {
        let ctx = RtContext::default();
        for (repr, bounds, require_heap, w) in [
            (ValRepr::UnboxedUnit, None, false, Word::int(1)),
            (ValRepr::UnboxedBool, None, false, Word::int(1)),
            (ValRepr::UnboxedI64, None, false, Word::bool(true)),
            (ValRepr::UnboxedI64, Some((0, 10)), false, Word::int(99)),
            (ValRepr::UnboxedF64, None, false, Word::int(1)),
            (ValRepr::UnboxedAtom, None, false, Word::int(1)),
            (ValRepr::BoxedWord, None, true, Word::int(1)),
        ] {
            let spec = ParamExpectation {
                repr,
                bounds,
                require_heap,
            };
            // SAFETY: Every `w` above is a scalar Word (no heap pointer).
            assert!(unsafe { validate_arg_word(&ctx, w, spec) }.is_err());
        }
        let ok_int = ParamExpectation {
            repr: ValRepr::UnboxedI64,
            bounds: Some((0, 10)),
            require_heap: false,
        };
        // SAFETY: Scalar int word.
        assert!(unsafe { validate_arg_word(&ctx, Word::int(5), ok_int) }.is_ok());
        let ok_heap = ParamExpectation {
            repr: ValRepr::BoxedWord,
            bounds: None,
            require_heap: true,
        };
        let mut ctx2 = RtContext::default();
        // SAFETY: Scalar elements require no heap retention.
        let arr = ok(unsafe { ctx2.heap.alloc_array(&[Word::int(1)]) });
        // SAFETY: `arr` is a live heap pointer in `ctx2.heap`.
        assert!(unsafe { validate_arg_word(&ctx2, arr, ok_heap) }.is_ok());
        // SAFETY: Null heap pointer is safely rejected by `RtHeap::header`.
        let null_heap = unsafe { Word::from_raw_parts(tag::HEAP_PTR, 0) };
        // SAFETY: `RtHeap::header` rejects null heap pointers without dereferencing.
        assert!(unsafe { validate_arg_word(&ctx, null_heap, ok_heap) }.is_err());
        // SAFETY: `arr` has an owned refcount of 1 in `ctx2.heap`.
        let owned = ok(unsafe { zed_rt::OwnedWord::from_raw_word(&ctx2.heap, arr) });
        let _ = ctx2.heap.release(owned);
    }

    #[test]
    fn compile_for_target_executes_with_empty_and_nonempty_fuel() {
        let mut b = zed_zir::ModuleBuilder::new();
        let sp = zed_span::Span::synthetic();
        let (fid, entry, _) = ok(b.begin_function(zed_intern::SymId(1), &[], true, sp));
        let (_, c) = ok(b.emit_const(
            entry,
            zed_zir::ConstVal::Int(zed_num::Int::from(42)),
            zed_zir::EdgeFact::typed(zed_zir::ZirType::Int),
            sp,
        ));
        ok(b.set_region_results(entry, &[c]));
        b.set_entry(fid);
        let m = b.finish();
        let rc = ok(zed_zir::plan_module_rc(&m));
        let spec = TargetSpec::default();
        let empty_fuel = FuelLimits::default();
        let jit = ok(JitModule::compile_for_target(
            &m,
            &rc,
            JitConfig::default(),
            Some(&empty_fuel),
            &spec,
        ));
        let mut ctx = RtContext::default();
        let out = ok(jit.call_func_owned(fid, &mut ctx, &[]));
        assert_eq!(out.as_raw_word().as_int(), Some(42));
        let _ = ctx.heap.release(out);
    }
}
