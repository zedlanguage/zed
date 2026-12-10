//! Static `@foreign` and `@export("c")` FFI signature verification, C-ABI
//! representability checking, `@erased` zero-byte ghost field stripping, linear
//! `mustConsume` handle and fallible C finalizer enforcement, `@cryptosafe`
//! secret-leak refusal, and alignment/overflow diagnostics (`R7-03a/c-layout`,
//! `design/05-06 §§1-4, 9`, `design/04-04 §7.2`, `design/04-06 §5`).

#![forbid(unsafe_code)]

/// Structured fail-closed FFI diagnostics and verified repair synthesis.
pub mod diag;
/// Linear `mustConsume` handle flow verifier.
pub mod handle_flow;
/// Linear `mustConsume` handle contracts and fallible C finalizer rules.
pub mod handles;
/// Core FFI model types, target ABI metrics, and structured `DiagDoc` + `RepairOption` synthesis.
pub mod model;
/// Iterative C-ABI representability analysis over [`zed_types::TypeArena`].
pub mod represent;
mod represent_agg;
/// Typed `@foreign` and `@export("c")` signature verifier with `#lost` and `@cryptosafe` checks.
pub mod sig;
/// Post-erasure `@foreign struct` C ABI layout verifier (`@erased` -> 0 runtime bytes).
pub mod struct_layout;
/// Strictly iterative `O(|AST|)` parsed-module FFI unit auditor (`@foreign`, `@export("c")`).
pub mod unit;
mod unit_decls;
mod unit_fields;
mod unit_helpers;
/// Production type-checker and `zed-stage` FFI wiring hooks.
pub mod wire;
mod wire_handles;
mod wire_handles_flow;

pub use handles::{
    FfiFinalizerSpec, FfiHandleContract, HandleFlowOp, verify_ffi_handle_contract,
    verify_handle_flow,
};
pub use model::{
    FfiDirection, FfiExportMode, FfiFieldSpec, FfiOwnershipFacet, FfiParamSpec, FfiReturnSpec,
    FfiSigSpec, FfiStructSpec, FfiTargetAbi, FfiViolation,
};
pub use represent::{
    CReprKind, CReprSummary, align_up_checked, check_type_c_representable, classify_int_domain,
    is_c_abi_scalar_prim,
};
pub use sig::{VerifiedFfiSig, verify_ffi_signature};
pub use struct_layout::{FfiRuntimeField, FfiStructLayoutReport, verify_ffi_struct};
pub use unit::{FfiUnitReport, VerifiedAstFfiStruct, check_unit_ffi};

/// Permanent diagnostic code for non-FFI-safe / unrepresentable Zed types crossing C FFI.
pub const E_FFI_UNREPRESENTABLE_TYPE: &str = "E_FFI_UNREPRESENTABLE_TYPE";
/// Permanent diagnostic code for `@foreign` handle/resource/isolated signatures missing `#lost`.
pub const E_FFI_MISSING_LOST_ATOM: &str = "E_FFI_MISSING_LOST_ATOM";
/// Permanent diagnostic code for invalid `@align`/`@packed` or misaligned/overlapping `at(...)`.
pub const E_FFI_ALIGNMENT_MISMATCH: &str = "E_FFI_ALIGNMENT_MISMATCH";
/// Permanent diagnostic code for checked `u64` size/offset overflow at FFI layout boundaries.
pub const E_FFI_SIZE_OVERFLOW: &str = "E_FFI_SIZE_OVERFLOW";
/// Permanent diagnostic code for linear `mustConsume` handle or fallible C finalizer violations.
pub const E_FFI_MUST_CONSUME_HANDLE: &str = "E_FFI_MUST_CONSUME_HANDLE";
/// Permanent diagnostic code for `#secret` / `@cryptosafe` data crossing FFI without declassification.
pub const E_FFI_SECRET_LEAK: &str = "E_FFI_SECRET_LEAK";
/// Permanent diagnostic code for malformed `@foreign`/`@export` attributes or opaque by-value misuse.
pub const E_FFI_INVALID_ATTR: &str = "E_FFI_INVALID_ATTR";

/// Framed `Domain::Type` BLAKE3 tag for [`VerifiedFfiSig::sig_digest`].
pub const FFI_SIG_HASH_DOMAIN: &str = "zed.check.ffi.sig.v1";
/// Framed `Domain::Type` BLAKE3 tag for [`FfiStructLayoutReport::ffi_layout_digest`].
pub const FFI_STRUCT_HASH_DOMAIN: &str = "zed.check.ffi.struct.v1";
