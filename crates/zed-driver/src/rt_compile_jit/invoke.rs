//! Host-target validation, argument projection/splicing, and zero-leak native
//! JIT invocation helpers for [`crate::rt_compile_jit`].

#![forbid(unsafe_code)]

use zed_codegen::{CodegenError, JitModule, OptLevel};
use zed_intern::Interner;
use zed_kernel::Value as KernelValue;
use zed_rt::{OwnedWord, RtContext};
use zed_stage::rt_compile::{CompileTargetSpec, RtOptLevel, StaticInput};
use zed_stage::{SpecArg, const_to_kernel_value};
use zed_zir::FuncId;

use crate::pipeline::{RunConfig, RunOutput};
use crate::rt_compile_jit::RtJitError;
use crate::value_codec::{format_word_canonical, format_word_surface, kernel_to_word};
use crate::{DriverError, check_zero_leaks, rt_err};

pub(super) fn verify_host_target(target: &CompileTargetSpec) -> Result<(), RtJitError> {
    let host = CompileTargetSpec::host_default();
    if target.arch != host.arch || target.os != host.os {
        return Err(RtJitError::TargetArchitectureMismatch {
            target_id: target.target_id.clone(),
            host_id: host.target_id,
        });
    }
    Ok(())
}

pub(super) const fn map_opt_level(level: RtOptLevel) -> OptLevel {
    match level {
        RtOptLevel::Fast => OptLevel::Fast,
        RtOptLevel::Speed => OptLevel::Speed,
    }
}

/// Aligns `static_inputs` 1:1 with `Option<KernelValue>` slots (keeping missing
/// dynamic inputs as `None` so subsequent constants never shift left) and
/// collects any remaining `dynamic_args` in `trailing`.
fn splice_slot_args(
    static_inputs: &[StaticInput],
    dynamic_args: &[KernelValue],
) -> (Vec<Option<KernelValue>>, Vec<KernelValue>) {
    let mut slots = Vec::with_capacity(static_inputs.len());
    let mut dyn_iter = dynamic_args.iter();
    for si in static_inputs {
        match &si.arg {
            SpecArg::Const(c) => slots.push(Some(const_to_kernel_value(c))),
            SpecArg::Dynamic | SpecArg::Refined(_) | SpecArg::Closure(_) => {
                slots.push(dyn_iter.next().cloned());
            }
        }
    }
    (slots, dyn_iter.cloned().collect())
}

/// Reconstructs the full unspecialized argument list by splicing `SpecArg::Const`
/// values back into static slots and filling non-constant slots from `dynamic_args`.
pub(super) fn splice_unspecialized_args(
    static_inputs: &[StaticInput],
    dynamic_args: &[KernelValue],
) -> Vec<KernelValue> {
    let (slots, trailing) = splice_slot_args(static_inputs, dynamic_args);
    slots.into_iter().flatten().chain(trailing).collect()
}

/// Projects aligned slots onto the exact `surviving_params` retained by
/// `mix_function`, keeping missing dynamic slots absent and preserving trailing
/// excess arguments so arity mismatches always fail closed.
pub(super) fn project_surviving_args(
    static_inputs: &[StaticInput],
    dynamic_args: &[KernelValue],
    surviving_params: &[usize],
) -> Vec<KernelValue> {
    let (slots, trailing) = splice_slot_args(static_inputs, dynamic_args);
    let mut projected = Vec::with_capacity(surviving_params.len());
    for &idx in surviving_params {
        let val = if idx < slots.len() {
            slots[idx].as_ref()
        } else {
            trailing.get(idx - slots.len())
        };
        if let Some(v) = val {
            projected.push(v.clone());
        }
    }
    let declared_end = static_inputs
        .len()
        .max(surviving_params.iter().copied().max().map_or(0, |m| m + 1));
    let trailing_skip = declared_end.saturating_sub(static_inputs.len());
    if let Some(extra) = trailing.get(trailing_skip..) {
        projected.extend(extra.iter().cloned());
    }
    projected
}

/// Invokes either a targeted function or the module entry inside `jit`,
/// failing closed on non-empty arguments to zero-arg entry calls and enforcing
/// `live_objects() == 0` on both success and failure paths.
pub(super) fn invoke_jit_module_inner(
    jit: &JitModule,
    func: Option<FuncId>,
    args: &[KernelValue],
    interner: &Interner,
    run_cfg: &RunConfig,
) -> Result<RunOutput, DriverError> {
    if func.is_none() && !args.is_empty() {
        return Err(DriverError::Codegen(CodegenError::ArityMismatch {
            func: FuncId(0),
            expected: 0,
            got: args.len(),
        }));
    }
    let mut rt = RtContext::new(run_cfg.stack_limit);
    let mut owned_args = Vec::with_capacity(args.len());
    let mut pending_err: Option<DriverError> = None;
    for arg in args {
        match kernel_to_word(&mut rt, arg) {
            Ok(w) => owned_args.push(w),
            Err(err) => {
                pending_err = Some(err);
                break;
            }
        }
    }
    let formatted = if let Some(err) = pending_err {
        Err(err)
    } else {
        let call_res = match func {
            Some(fid) => {
                let refs: Vec<&_> = owned_args.iter().collect();
                jit.call_func_owned(fid, &mut rt, &refs)
            }
            None => jit.call_entry_owned(&mut rt),
        };
        match call_res {
            Ok(word) => {
                let out = match word.as_ref(&rt.heap) {
                    Ok(wref) => Ok((
                        format_word_canonical(&rt, wref),
                        format_word_surface(&rt, wref, interner),
                    )),
                    Err(e) => Err(rt_err(e)),
                };
                owned_args.push(word);
                out
            }
            Err(err) => Err(DriverError::Codegen(err)),
        }
    };
    let live_objects = release_all_and_check_leaks(&mut rt, owned_args)?;
    let (canonical, surface) = formatted?;
    Ok(RunOutput {
        canonical,
        surface,
        opt_stats: jit.opt_stats(),
        live_objects,
    })
}

fn release_all_and_check_leaks(
    rt: &mut RtContext,
    words: Vec<OwnedWord>,
) -> Result<u64, DriverError> {
    for w in words {
        rt.heap.release(w).map_err(rt_err)?;
    }
    check_zero_leaks(rt)
}
