//! `@foreign` import call-lowering planner and marshaling validation atop
//! [`crate::c_abi::classify_call_abi`] (`design/05-06 §§1, 2.2, 3, 6, 8`,
//! `R7-03a/foreign-call`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_hash::Digest;

use crate::c_abi::{CType, CTypeArena, LayoutCache, classify_call_abi, compute_call_abi_digest};

use super::error::FfiCallError;
pub use super::plan_digest::{
    FOREIGN_CALL_HASH_DOMAIN, ForeignCallPlanCache, compute_foreign_call_digest,
};
pub use super::plan_types::{
    CallDispatchKind, CallEpilogueOp, CallPrologueOp, ForeignCallLoweringPlan,
    ForeignExecutionModel, ForeignImportDecl, ForeignParamMarshaling, ForeignReturnMarshaling,
    FpControlReg,
};

/// Lowers and validates a `@foreign` import declaration into a deterministic
/// [`ForeignCallLoweringPlan`] atop [`classify_call_abi`].
pub fn lower_foreign_call(
    arena: &CTypeArena,
    cache: &mut LayoutCache,
    decl: &ForeignImportDecl,
) -> Result<ForeignCallLoweringPlan, FfiCallError> {
    validate_import_decl(arena, decl)?;
    let abi = classify_call_abi(arena, cache, &decl.sig)?;
    let abi_digest = compute_call_abi_digest(arena, cache, decl.sig.ret, &abi)?;

    let dispatch = match &decl.execution {
        ForeignExecutionModel::CallerThread => CallDispatchKind::DirectNativeCall,
        ForeignExecutionModel::DedicatedThread { thread_tag } => {
            CallDispatchKind::DedicatedThreadDispatch {
                thread_tag: thread_tag.clone(),
            }
        }
        ForeignExecutionModel::MainThread => CallDispatchKind::MainThreadDispatch,
        ForeignExecutionModel::IsolatedChild => CallDispatchKind::IsolatedChildRpc,
    };

    let fp_reg = FpControlReg::for_target(abi.target);
    let fp_isolation_reg = (fp_reg != FpControlReg::CanonicalNone).then_some(fp_reg);

    let mut prologue = Vec::with_capacity(decl.param_marshaling.len() + 1);
    let mut epilogue = Vec::with_capacity(decl.param_marshaling.len() + 3);
    if let Some(reg) = fp_isolation_reg {
        epilogue.push(CallEpilogueOp::RestoreZedFpEnv(reg));
    }
    if decl.includes_lost_atom {
        epilogue.push(CallEpilogueOp::PropagateLostAtom);
    }
    build_param_ops(&decl.param_marshaling, &mut prologue, &mut epilogue);
    if let Some(reg) = fp_isolation_reg {
        prologue.push(CallPrologueOp::SaveZedFpEnv(reg));
    }
    build_return_ops(&decl.return_marshaling, &mut epilogue);

    let mut plan = ForeignCallLoweringPlan {
        library: decl.library.clone(),
        symbol: decl.symbol.clone(),
        abi,
        abi_digest,
        dispatch,
        commutes_all: decl.commutes_all,
        includes_lost_atom: decl.includes_lost_atom,
        fp_isolation_reg,
        prologue,
        epilogue,
        plan_digest: Digest::ZERO,
    };
    plan.plan_digest = compute_foreign_call_digest(decl, &plan);
    Ok(plan)
}

fn validate_import_decl(arena: &CTypeArena, decl: &ForeignImportDecl) -> Result<(), FfiCallError> {
    if !is_valid_c_ident(&decl.library, true) {
        return Err(FfiCallError::InvalidIdentifier {
            field: "library",
            value: decl.library.clone(),
        });
    }
    if !is_valid_c_ident(&decl.symbol, false) {
        return Err(FfiCallError::InvalidIdentifier {
            field: "symbol",
            value: decl.symbol.clone(),
        });
    }
    if let ForeignExecutionModel::DedicatedThread { ref thread_tag } = decl.execution
        && !is_valid_c_ident(thread_tag, true)
    {
        return Err(FfiCallError::InvalidIdentifier {
            field: "thread_tag",
            value: thread_tag.clone(),
        });
    }
    let param_count = decl.sig.params.len();
    if decl.param_marshaling.len() != param_count {
        return Err(FfiCallError::ParamMarshalingArityMismatch {
            symbol: decl.symbol.clone(),
            expected: param_count,
            got: decl.param_marshaling.len(),
        });
    }
    let mut crosses_handle = decl.return_marshaling.involves_handle()
        || decl
            .sig
            .params
            .iter()
            .any(|&pid| matches!(arena.get(pid), Some(CType::FnPtr(_))));
    for (idx, pm) in decl.param_marshaling.iter().enumerate() {
        if pm.involves_handle() {
            crosses_handle = true;
        }
        validate_param_marshaling(&decl.symbol, idx, param_count, pm)?;
    }
    validate_return_marshaling(&decl.symbol, param_count, &decl.return_marshaling)?;
    if matches!(decl.execution, ForeignExecutionModel::IsolatedChild) && !decl.includes_lost_atom {
        return Err(FfiCallError::MissingLostAtom {
            symbol: decl.symbol.clone(),
            reason: "isolated child-process calls must include `#lost`",
        });
    }
    if crosses_handle && !decl.includes_lost_atom {
        return Err(FfiCallError::MissingLostAtom {
            symbol: decl.symbol.clone(),
            reason: "handle-crossing foreign signatures must include `#lost`",
        });
    }
    Ok(())
}

fn validate_param_marshaling(
    symbol: &str,
    idx: usize,
    param_count: usize,
    pm: &ForeignParamMarshaling,
) -> Result<(), FfiCallError> {
    match pm {
        ForeignParamMarshaling::BorrowedPtr { required_align, .. } => {
            if *required_align == 0 || !required_align.is_power_of_two() {
                return Err(FfiCallError::InvalidAlignment {
                    symbol: symbol.to_owned(),
                    align: *required_align,
                });
            }
        }
        ForeignParamMarshaling::HeldByParam {
            holder_param_idx,
            aligned,
        } => {
            if *holder_param_idx >= param_count || *holder_param_idx == idx {
                return Err(FfiCallError::InvalidParamRef {
                    symbol: symbol.to_owned(),
                    index: *holder_param_idx,
                    param_count,
                });
            }
            if *aligned == 0 || !aligned.is_power_of_two() {
                return Err(FfiCallError::InvalidAlignment {
                    symbol: symbol.to_owned(),
                    align: *aligned,
                });
            }
        }
        ForeignParamMarshaling::TransferArena { arena_name } => {
            if !is_valid_c_ident(arena_name, true) {
                return Err(FfiCallError::InvalidIdentifier {
                    field: "arena_name",
                    value: arena_name.clone(),
                });
            }
        }
        ForeignParamMarshaling::ByValue
        | ForeignParamMarshaling::ConsumesHandle { .. }
        | ForeignParamMarshaling::DropsHeld
        | ForeignParamMarshaling::NotPassedDuringStop => {}
    }
    Ok(())
}

fn validate_return_marshaling(
    symbol: &str,
    param_count: usize,
    rm: &ForeignReturnMarshaling,
) -> Result<(), FfiCallError> {
    match rm {
        ForeignReturnMarshaling::PlainValue => Ok(()),
        ForeignReturnMarshaling::OwnedHandle {
            release_fn,
            must_consume_by,
            on_abort,
            keeps_param_indices,
            required_align,
        } => validate_owned_handle_return(
            symbol,
            param_count,
            release_fn.as_deref(),
            must_consume_by,
            on_abort.as_deref(),
            keeps_param_indices,
            *required_align,
        ),
        ForeignReturnMarshaling::FallibleStatus { failure_atom, .. } => {
            if !is_valid_c_ident(failure_atom, false) {
                return Err(FfiCallError::InvalidIdentifier {
                    field: "failure_atom",
                    value: failure_atom.clone(),
                });
            }
            Ok(())
        }
        ForeignReturnMarshaling::HandedBackFromArg { arg_index } => {
            if *arg_index >= param_count {
                return Err(FfiCallError::InvalidParamRef {
                    symbol: symbol.to_owned(),
                    index: *arg_index,
                    param_count,
                });
            }
            Ok(())
        }
    }
}

fn validate_owned_handle_return(
    symbol: &str,
    param_count: usize,
    release_fn: Option<&str>,
    must_consume_by: &[String],
    on_abort: Option<&str>,
    keeps_param_indices: &[usize],
    required_align: u32,
) -> Result<(), FfiCallError> {
    if required_align == 0 || !required_align.is_power_of_two() {
        return Err(FfiCallError::InvalidAlignment {
            symbol: symbol.to_owned(),
            align: required_align,
        });
    }
    match (release_fn.is_some(), !must_consume_by.is_empty()) {
        (true, true) => {
            return Err(FfiCallError::InvalidOwnedHandlePolicy {
                symbol: symbol.to_owned(),
                reason: "`release(...)` and `mustConsume(by: [...])` are mutually exclusive",
            });
        }
        (false, false) => {
            return Err(FfiCallError::InvalidOwnedHandlePolicy {
                symbol: symbol.to_owned(),
                reason: concat!(
                    "owned handle return must specify either `release(...)` ",
                    "or non-empty `mustConsume(by: [...])`",
                ),
            });
        }
        (true, false) if on_abort.is_some() => {
            return Err(FfiCallError::InvalidOwnedHandlePolicy {
                symbol: symbol.to_owned(),
                reason: concat!(
                    "`onAbort(...)` requires `mustConsume(by: [...])` ",
                    "and cannot combine with `release(...)`",
                ),
            });
        }
        _ => {}
    }
    if let Some(rf) = release_fn
        && !is_valid_c_ident(rf, false)
    {
        return Err(FfiCallError::InvalidIdentifier {
            field: "release_fn",
            value: rf.to_owned(),
        });
    }
    if let Some(ab) = on_abort
        && !is_valid_c_ident(ab, false)
    {
        return Err(FfiCallError::InvalidIdentifier {
            field: "on_abort",
            value: ab.to_owned(),
        });
    }
    let mut seen = BTreeSet::new();
    for c in must_consume_by {
        if !is_valid_c_ident(c, false) {
            return Err(FfiCallError::InvalidIdentifier {
                field: "must_consume_by",
                value: c.clone(),
            });
        }
        if !seen.insert(c.as_str()) {
            return Err(FfiCallError::DuplicateMustConsumeConsumer {
                symbol: symbol.to_owned(),
                consumer: c.clone(),
            });
        }
    }
    for &ki in keeps_param_indices {
        if ki >= param_count {
            return Err(FfiCallError::InvalidParamRef {
                symbol: symbol.to_owned(),
                index: ki,
                param_count,
            });
        }
    }
    Ok(())
}

fn build_param_ops(
    params: &[ForeignParamMarshaling],
    prologue: &mut Vec<CallPrologueOp>,
    epilogue: &mut Vec<CallEpilogueOp>,
) {
    for (idx, pm) in params.iter().enumerate() {
        match pm {
            ForeignParamMarshaling::BorrowedPtr {
                required_align,
                nullable,
            } => prologue.push(CallPrologueOp::CheckPtrAligned {
                param_idx: idx,
                align: *required_align,
                nullable: *nullable,
            }),
            ForeignParamMarshaling::ConsumesHandle {
                unless_return_code,
                is_must_consume,
            } => {
                prologue.push(CallPrologueOp::ValidateLiveHandle {
                    param_idx: idx,
                    is_must_consume: *is_must_consume,
                });
                epilogue.push(CallEpilogueOp::CommitConsumeHandle {
                    param_idx: idx,
                    unless_return_code: *unless_return_code,
                    is_must_consume: *is_must_consume,
                });
            }
            ForeignParamMarshaling::HeldByParam {
                holder_param_idx,
                aligned,
            } => prologue.push(CallPrologueOp::PinHeldBuffer {
                param_idx: idx,
                holder_param_idx: *holder_param_idx,
                aligned: *aligned,
            }),
            ForeignParamMarshaling::DropsHeld => {
                prologue.push(CallPrologueOp::ValidateLiveHandle {
                    param_idx: idx,
                    is_must_consume: false,
                });
                epilogue.push(CallEpilogueOp::DropHeldForHolder { param_idx: idx });
            }
            ForeignParamMarshaling::TransferArena { arena_name } => {
                prologue.push(CallPrologueOp::TransferToForeignArena {
                    param_idx: idx,
                    arena_name: arena_name.clone(),
                });
            }
            ForeignParamMarshaling::ByValue | ForeignParamMarshaling::NotPassedDuringStop => {}
        }
    }
}

fn build_return_ops(rm: &ForeignReturnMarshaling, epilogue: &mut Vec<CallEpilogueOp>) {
    match rm {
        ForeignReturnMarshaling::PlainValue => {}
        ForeignReturnMarshaling::OwnedHandle {
            release_fn,
            must_consume_by,
            on_abort,
            keeps_param_indices,
            required_align,
        } => {
            let mut keeps = keeps_param_indices.clone();
            keeps.sort_unstable();
            keeps.dedup();
            epilogue.push(CallEpilogueOp::RegisterReturnedHandle {
                release_fn: release_fn.clone(),
                must_consume_by: must_consume_by.clone(),
                on_abort: on_abort.clone(),
                keeps_param_indices: keeps,
                required_align: *required_align,
            });
        }
        ForeignReturnMarshaling::FallibleStatus {
            ok_codes,
            failure_atom,
        } => epilogue.push(CallEpilogueOp::MapFallibleReturnStatus {
            ok_codes: ok_codes.clone(),
            failure_atom: failure_atom.clone(),
        }),
        ForeignReturnMarshaling::HandedBackFromArg { arg_index } => {
            epilogue.push(CallEpilogueOp::HandBackHeldBuffer {
                arg_index: *arg_index,
            });
        }
    }
}

pub(crate) fn is_valid_c_ident(raw: &str, allow_hyphen: bool) -> bool {
    let bytes = raw.as_bytes();
    if bytes.is_empty() {
        return false;
    }
    let first = bytes[0];
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return false;
    }
    bytes.iter().all(|&b| {
        b.is_ascii_alphanumeric() || b == b'_' || (allow_hyphen && (b == b'-' || b == b'.'))
    })
}
