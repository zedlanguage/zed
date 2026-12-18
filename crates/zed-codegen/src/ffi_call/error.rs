//! Fail-closed error types for [`super`].

#![forbid(unsafe_code)]

use thiserror::Error;

use crate::c_abi::CLayoutError;

/// Fail-closed error produced by `@foreign` lowering, Sealed Object Boundary
/// auditing, native-bundle closure verification, `.note.zed.native` decoding,
/// or `variants = "..."` target-directory resolution.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum FfiCallError {
    /// Underlying `c_abi` layout or calling-convention classification failed.
    #[error("C ABI classification error: {0}")]
    CAbi(#[from] CLayoutError),
    /// Invalid or empty identifier in a foreign declaration, lockfile, or variant spec.
    #[error("invalid identifier for `{field}`: `{value}`")]
    InvalidIdentifier {
        /// Logical field name.
        field: &'static str,
        /// Rejected raw identifier string.
        value: String,
    },
    /// Parameter marshaling count did not match `sig.params.len()`.
    #[error("foreign call `{symbol}` expected {expected} parameter marshaling specs, got {got}")]
    ParamMarshalingArityMismatch {
        /// Foreign C symbol name.
        symbol: String,
        /// Number of parameters in `CFnPtrSig`.
        expected: usize,
        /// Number of provided marshaling descriptors.
        got: usize,
    },
    /// Foreign declaration omitted mandatory `#lost` return atom (`design/05-06 §1.1(3)`).
    #[error("foreign call `{symbol}` must include `#lost` in its return type: {reason}")]
    MissingLostAtom {
        /// Foreign C symbol name.
        symbol: String,
        /// Normative reason `#lost` is required.
        reason: &'static str,
    },
    /// Invalid parameter index referenced by `held(by:)`, `keeps(...)`, or `arg(k)`.
    #[error(
        "foreign call `{symbol}` references invalid parameter index {index} (param count {param_count})"
    )]
    InvalidParamRef {
        /// Foreign C symbol name.
        symbol: String,
        /// Out-of-bounds or self-referential parameter index.
        index: usize,
        /// Total parameter count.
        param_count: usize,
    },
    /// Alignment attribute is zero or not a power of two.
    #[error("foreign call `{symbol}` specifies invalid alignment `{align}` (must be power of two)")]
    InvalidAlignment {
        /// Foreign C symbol name.
        symbol: String,
        /// Rejected alignment value.
        align: u32,
    },
    /// `mustConsume(by: [...])` listed a duplicate consumer name.
    #[error("foreign call `{symbol}` lists duplicate mustConsume consumer `{consumer}`")]
    DuplicateMustConsumeConsumer {
        /// Foreign C symbol name.
        symbol: String,
        /// Duplicated consumer name.
        consumer: String,
    },
    /// Owned handle return violated mutual exclusion between `release(...)` and `mustConsume(by: ...)`.
    #[error("foreign call `{symbol}` has invalid owned-handle lifecycle policy: {reason}")]
    InvalidOwnedHandlePolicy {
        /// Foreign C symbol name.
        symbol: String,
        /// Normative lifecycle policy violation detail.
        reason: &'static str,
    },
    /// Duplicate `(library, symbol)` plan inserted into [`super::ForeignCallPlanCache`].
    #[error("duplicate foreign call plan for `{library}::{symbol}`")]
    DuplicateForeignCallPlan {
        /// Foreign library name.
        library: String,
        /// Foreign C symbol name.
        symbol: String,
    },
    /// Sealed Object Boundary detected an unexpected defined global symbol.
    #[error("sealed object boundary violation: unexpected global export `{symbol}`")]
    UnexpectedGlobalExport {
        /// Unexpected globally exported symbol name.
        symbol: String,
    },
    /// Sealed Object Boundary detected a missing required `@export("c")` symbol.
    #[error("sealed object boundary violation: missing required export `{symbol}`")]
    MissingRequiredExport {
        /// Required export absent from defined globals.
        symbol: String,
    },
    /// Sealed Object Boundary detected an unlocalized runtime/compiler-owned symbol.
    #[error("sealed object boundary violation: runtime symbol `{symbol}` must have local binding")]
    UnlocalizedRuntimeSymbol {
        /// Unlocalized `zed_rt_*` / `zed_aot_*` symbol.
        symbol: String,
    },
    /// Sealed Object Boundary rejected `STB_GLOBAL + STV_HIDDEN` where `STB_LOCAL` is mandatory.
    #[error(
        "sealed object boundary violation: symbol `{symbol}` is global hidden instead of local"
    )]
    InsufficientLocalization {
        /// Symbol with insufficient localization.
        symbol: String,
    },
    /// Sealed Object Boundary detected a forbidden compiler crate symbol.
    #[error("sealed object boundary violation: compiler symbol `{symbol}` leaked into object")]
    CompilerSymbolLeak {
        /// Disallowed compiler symbol.
        symbol: String,
    },
    /// Sealed Object Boundary rejected a weak or interposable symbol override.
    #[error("sealed object boundary violation: weak/interposable symbol `{symbol}` rejected")]
    WeakSymbolOverride {
        /// Weak symbol name.
        symbol: String,
    },
    /// Sealed Object Boundary detected an undeclared undefined global import.
    #[error("sealed object boundary violation: undeclared undefined import `{symbol}`")]
    UndeclaredImportSymbol {
        /// Undeclared undefined symbol.
        symbol: String,
    },
    /// Host filesystem path leaked into linker arguments or ELF `DT_RPATH`/`DT_RUNPATH`.
    #[error("host path leak detected in `{arg}`: {reason}")]
    HostPathLeak {
        /// Offending linker flag or rpath string.
        arg: String,
        /// Reason the path is rejected.
        reason: &'static str,
    },
    /// Malformed line or syntax in native-bundle lockfile (`zed.pins`).
    #[error("malformed native lock entry at line {line}: {reason}")]
    MalformedNativePin {
        /// One-based line number.
        line: usize,
        /// Failure detail.
        reason: String,
    },
    /// Duplicate `(target, library)` native pin entry in `zed.pins`.
    #[error("duplicate native pin for target `{target}` library `{library}`")]
    DuplicateNativePin {
        /// Target triple/slug.
        target: String,
        /// Foreign library soname/identifier.
        library: String,
    },
    /// Referenced root or transitive `DT_NEEDED` library was not found in provider.
    #[error("missing native library `{library}` required for target `{target}`")]
    MissingNativeLibrary {
        /// Target triple/slug.
        target: String,
        /// Missing library soname.
        library: String,
    },
    /// Non-libc root or transitive `DT_NEEDED` library lacked a pin under `--strict`.
    #[error("unpinned native library `{library}` in transitive closure for target `{target}`")]
    UnpinnedNativeLibrary {
        /// Target triple/slug.
        target: String,
        /// Unpinned library soname.
        library: String,
    },
    /// Native library BLAKE3 digest did not match its `zed.pins` lock entry.
    #[error(
        "BLAKE3 mismatch for `{library}` on `{target}`: expected {expected_hex}, got {actual_hex}"
    )]
    NativeHashMismatch {
        /// Target triple/slug.
        target: String,
        /// Library soname whose digest mismatched.
        library: String,
        /// Pinned 64-hex BLAKE3 digest.
        expected_hex: String,
        /// Actual computed 64-hex BLAKE3 digest.
        actual_hex: String,
    },
    /// ELF parsing, note emission, or `.note.zed.native` validation failed.
    #[error("ELF audit error: {0}")]
    ElfFormat(String),
    /// `.note.zed.native` section was missing, writable/executable, or digest-mismatched.
    #[error("invalid `.note.zed.native` section: {0}")]
    InvalidNativeNote(String),
    /// Malformed `variants = "..."` specification syntax.
    #[error("malformed variants specification: {0}")]
    MalformedVariantsSpec(String),
    /// Duplicate target key inside `variants = "..."`.
    #[error("duplicate variant mapping for target `{target}`")]
    DuplicateTargetVariant {
        /// Duplicated target key.
        target: String,
    },
    /// Requested target has no mapping in `variants = "..."`.
    #[error("no variant directory mapped for target `{target}`")]
    UnknownTargetVariant {
        /// Missing target key.
        target: String,
    },
    /// Variant path attempted absolute path, drive prefix, `..`, backslash, or NUL traversal.
    #[error("variant path `{path}` rejected for path traversal: {reason}")]
    PathTraversal {
        /// Rejected path string.
        path: String,
        /// Specific traversal rule violated.
        reason: &'static str,
    },
    /// Variant directory contained a symlink or resolved outside the package root.
    #[error("variant directory `{path}` escaped package root via symlink")]
    SymlinkEscape {
        /// Offending path string.
        path: String,
    },
    /// Variant directory did not exist or was not a directory on disk.
    #[error("variant directory `{path}` is missing or not a directory")]
    InvalidVariantDirectory {
        /// Offending path string.
        path: String,
    },
    /// Variant directory failed typed export interface parity against the root package.
    #[error("variant `{variant}` interface parity failure for `{symbol}`: {detail}")]
    VariantInterfaceMismatch {
        /// Variant directory label.
        variant: String,
        /// Missing or mismatched export symbol.
        symbol: String,
        /// Detailed mismatch description.
        detail: String,
    },
    /// Native library contains forbidden non-empty static constructor/destructor hooks.
    #[error(
        "FFI static constructor/destructor ban violation in `{library}`: {findings} \
        (declare `isolate: true` or waive in `zed.manifest`)"
    )]
    StaticCtorViolation {
        /// Offending library name or path.
        library: String,
        /// Formatted summary of detected static constructor/destructor hooks.
        findings: String,
    },
    /// Binary-level FFI static constructor audit failed closed on unreadable or malformed input.
    #[error("FFI static constructor audit failed closed: {0}")]
    StaticCtorAuditError(String),
}
