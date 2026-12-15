//! Inverse-Futamura compiler-as-interpreter, dynamic W^X code splicing, and
//! reactive live runtime evolution (`R9-00b/eval-splice-core`,
//! `design/05-compilation-and-runtime/08-inverse-futamura-and-live-evolution.md`).
//!
//! Unifies all four runtime execution modes on top of Zed's single shared
//! compiler front-end (`parse -> resolve -> check -> elab -> ZirModule`) with
//! mandatory pre-splice verification (`validate_module`, `rc_verify`, capability
//! grant containment, `TraceOrderCert`, and `#untrusted`/`#secret`/`@cryptosafe`
//! isolation) and W^X epoch-reclaimed [`LiveCodeTable`] evolution.

#![forbid(unsafe_code)]

mod cap;
mod interp;
mod interp_cast_str;
mod interp_ctrl;
mod interp_prim;
mod interp_topo;
mod sig_hash;
mod table;
mod types;
pub(crate) mod verify;
mod wx_page;

#[cfg(test)]
mod interp_tests;
#[cfg(test)]
mod r2_regression_tests;
#[cfg(test)]
mod revoke_tests;
#[cfg(test)]
mod tests_a15;
#[cfg(test)]
mod unit_tests;

use zed_intern::Interner;
use zed_kernel::Value;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_stage::rt_compile::InputTaint;
use zed_verify::TraceOrderCert;
use zed_zir::{FuncId, ModuleRcPlan, ZirModule};

pub use self::cap::{
    EpochPin, EvalCap, ExecutionTier, FnSlotId, LivePatchCap, LiveTableConfig, ReactivityProfile,
    WxPageId,
};
pub use self::table::LiveCodeTable;
pub use self::types::{LiveEvalError, LiveSlotSnapshot, LiveTableStats, VerifiedZirArtifact};
pub use self::wx_page::{LiveFnHandle, WxCodePage};

/// Mode M2 (Source -> ZIR): compiles `src` through Zed's single shared front-end
/// into a verified, α-hashed, RC-balanced, `TraceOrderCert`-certified
/// [`VerifiedZirArtifact`].
pub fn compile_source_to_zir(
    cap: &EvalCap,
    src: &str,
) -> Result<VerifiedZirArtifact, LiveEvalError> {
    verify::compile_verified_artifact(cap, src, None)
}

/// Mode M2 (Source -> ZIR, named entry): compiles `src` and binds `entry_name`
/// as the callable entry function of the resulting [`VerifiedZirArtifact`].
pub fn compile_source_to_zir_named(
    cap: &EvalCap,
    src: &str,
    entry_name: &str,
) -> Result<VerifiedZirArtifact, LiveEvalError> {
    verify::compile_verified_artifact(cap, src, Some(entry_name))
}

/// Verifies an externally constructed, `mix`-specialized, or runtime-assembled
/// `ZirModule` fail-closed before interpretation or native W^X splicing.
pub fn verify_external_zir(
    cap: &EvalCap,
    module: ZirModule,
    rc_plan: Option<ModuleRcPlan>,
    cert: Option<TraceOrderCert>,
    interner: Interner,
    entry_func: Option<FuncId>,
    source_taint: InputTaint,
) -> Result<VerifiedZirArtifact, LiveEvalError> {
    verify::build_external_artifact(
        cap,
        module,
        rc_plan,
        cert,
        interner,
        entry_func,
        source_taint,
    )
}

/// Decodes a `codec_bin`-serialized ZIR payload and verifies it fail-closed
/// (`validate_module`, `rc_verify`, `TraceOrderCert`, port containment, and
/// taint/secret isolation).
pub fn verify_zir_binary(
    cap: &EvalCap,
    bytes: &[u8],
    interner: Interner,
    cert: Option<TraceOrderCert>,
    source_taint: InputTaint,
) -> Result<VerifiedZirArtifact, LiveEvalError> {
    verify::build_binary_artifact(cap, bytes, interner, cert, source_taint)
}

/// Mode M3 (Interpret ZIR): re-verifies `zir` against `cap` and evaluates its
/// canonical `ZirModule` directly via Zed's iterative kernel-semantic evaluator
/// without invoking native codegen.
pub fn interpret_zir(
    cap: &EvalCap,
    zir: &VerifiedZirArtifact,
    args: &[Value],
) -> Result<Value, LiveEvalError> {
    verify::reverify_artifact_for_cap(cap, zir)?;
    if zir.uses_secret_or_cryptosafe {
        return Err(LiveEvalError::CapDenied {
            reason: "constant-time: interpreted tier forbidden for #secret/@cryptosafe".to_owned(),
        });
    }
    interp::eval_zir_artifact(zir, args, cap.max_limits, DEFAULT_STACK_LIMIT)
}

/// Mode M1 (Interpret Source): compiles `src` through Zed's shared front-end
/// (`compile_source_to_zir`) and directly evaluates the resulting verified ZIR
/// without native codegen.
pub fn interpret_source(cap: &EvalCap, src: &str, args: &[Value]) -> Result<Value, LiveEvalError> {
    let zir = compile_source_to_zir(cap, src)?;
    interpret_zir(cap, &zir, args)
}

/// Mode M1 (Interpret Source, named entry): compiles `src` targeting
/// `entry_name` and evaluates directly without native codegen.
pub fn interpret_source_named(
    cap: &EvalCap,
    src: &str,
    entry_name: &str,
    args: &[Value],
) -> Result<Value, LiveEvalError> {
    let zir = compile_source_to_zir_named(cap, src, entry_name)?;
    interpret_zir(cap, &zir, args)
}

/// Mode M4 (Compile ZIR -> Native): verifies `zir` against `cap`, lowers it via
/// `zed-codegen` into an immutable sealed W^X `JITModule` code page, splices it
/// into `table`, and returns a callable [`LiveFnHandle`].
pub fn compile_zir_to_native(
    cap: &LivePatchCap,
    zir: &VerifiedZirArtifact,
    table: &mut LiveCodeTable,
) -> Result<LiveFnHandle, LiveEvalError> {
    table.add_native_with_handle(cap, zir.clone())
}

/// Mode M2+M4 (Compile Source -> Native): compiles `src` through Zed's shared
/// front-end, verifies the resulting ZIR, lowers directly into a sealed W^X
/// native code page, and splices it into `table`.
pub fn compile_source_to_native(
    cap: &LivePatchCap,
    src: &str,
    table: &mut LiveCodeTable,
) -> Result<LiveFnHandle, LiveEvalError> {
    cap.validate_native()?;
    cap.validate_table_mutation()?;
    let zir = compile_source_to_zir(cap.eval_cap(), src)?;
    compile_zir_to_native(cap, &zir, table)
}

/// Mode M2+M4 (Compile Source -> Native, named entry): compiles `src` targeting
/// `entry_name`, lowers into a sealed W^X native code page, and splices into `table`.
pub fn compile_source_to_native_named(
    cap: &LivePatchCap,
    src: &str,
    entry_name: &str,
    table: &mut LiveCodeTable,
) -> Result<LiveFnHandle, LiveEvalError> {
    cap.validate_native()?;
    cap.validate_table_mutation()?;
    let zir = compile_source_to_zir_named(cap.eval_cap(), src, entry_name)?;
    compile_zir_to_native(cap, &zir, table)
}

/// Executes a spliced native [`LiveFnHandle`] in `table` with `args`,
/// guaranteeing exact Perceus zero-leak balance (`live_objects() == 0`).
pub fn run_native_handle(
    table: &LiveCodeTable,
    handle: &LiveFnHandle,
    args: &[Value],
) -> Result<Value, LiveEvalError> {
    table.invoke_handle(handle, args)
}

/// Zero-allocation scalar `i64 -> i64` execution on a spliced [`LiveFnHandle`].
pub fn run_native_handle_i64_zero_alloc(
    table: &LiveCodeTable,
    handle: &LiveFnHandle,
    rt: &mut RtContext,
    arg: &OwnedWord,
) -> Result<i64, LiveEvalError> {
    table.invoke_handle_i64_zero_alloc(handle, rt, arg)
}
