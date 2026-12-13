//! `@foreign` import call-lowering plans atop [`crate::c_abi`], Sealed Object
//! Boundary local-binding symbol allowlist auditing, cryptographic native-bundle
//! lockfiles with ELF `.note.zed.native` / `DT_NEEDED` closure verification, and
//! zero-preprocessor `variants = "..."` target-directory resolution
//! (`R7-03a/foreign-call`, `design/05-04 §1.4`, `design/05-06 §§1, 3, 8, 9.1, 10`).
//!
//! Strictly `#![forbid(unsafe_code)]`, strictly iterative `O(V + E)` transitive
//! loader-closure traversal, and fail-closed on every boundary violation.

#![forbid(unsafe_code)]

/// Fail-closed ELF64/Mach-O 64/PE-COFF/ar static constructor/destructor auditor.
pub mod ctor_audit;
/// ELF `.note.zed.native` section codec and `DT_NEEDED` / `DT_RPATH` extractor.
pub mod elf_note;
/// Fail-closed error types for `@foreign` lowering, sealing, locking, and variants.
pub mod error;
/// Native Cranelift JIT/AOT SSA lowering for `@foreign` direct and isolated call stubs.
pub mod lower_ssa;
/// Cryptographic native-bundle lockfile parser and iterative `DT_NEEDED` closure auditor.
pub mod native_lock;
/// `@foreign` import call-lowering plans and FP/handle marshaling schedules atop `c_abi`.
pub mod plan;
mod plan_digest;
mod plan_types;
/// Sealed Object Boundary symbol-binding allowlist and host-path leak auditor.
pub mod seal;
mod seal_paths;
/// Zero-`#ifdef` `variants = "..."` target-directory resolver and interface parity checker.
pub mod variants;

pub use object::{Architecture as ElfArchitecture, Endianness as ElfEndianness};

pub use ctor_audit::{
    BinaryFormat, CtorAuditPolicy, CtorAuditReport, CtorFinding, CtorHookKind,
    audit_ffi_library_bytes, audit_ffi_library_path,
};
pub use elf_note::{
    NATIVE_NOTE_FLAG_STRICT, NATIVE_NOTE_MAGIC, NATIVE_NOTE_OWNER, NATIVE_NOTE_SECTION,
    NATIVE_NOTE_TYPE, NATIVE_NOTE_VERSION, NativeNotePayload, build_native_note_elf_object,
    decode_native_note, encode_native_note, extract_and_verify_native_note, extract_elf_dt_needed,
    extract_elf_rpaths,
};
pub use error::FfiCallError;
pub use native_lock::{
    NATIVE_CLOSURE_HASH_DOMAIN, NativeAuditMode, NativeBundleLock, NativeClosureEntry,
    NativeClosureReport, NativeLibraryArtifact, NativePinEntry, SYSTEM_LIBC_ALLOWLIST,
    audit_dt_needed_closure, compute_native_closure_digest, format_native_bundle_lock,
    hash_native_bytes, is_system_libc, parse_native_bundle_lock,
};
pub use plan::{
    CallDispatchKind, CallEpilogueOp, CallPrologueOp, FOREIGN_CALL_HASH_DOMAIN,
    ForeignCallLoweringPlan, ForeignCallPlanCache, ForeignExecutionModel, ForeignImportDecl,
    ForeignParamMarshaling, ForeignReturnMarshaling, FpControlReg, compute_foreign_call_digest,
    lower_foreign_call,
};
pub use seal::{
    ObjectSymbolRecord, SEALED_BOUNDARY_HASH_DOMAIN, SealedBoundaryPolicy, SealedBoundaryReport,
    SymbolBinding, SymbolVisibility, audit_link_plan_paths, audit_sealed_elf_bytes,
    audit_sealed_object_symbols, compute_sealed_boundary_digest, extract_elf_symbol_records,
};
pub use variants::{
    ResolvedVariant, VARIANT_MANIFEST_HASH_DOMAIN, VariantExportSig, VariantMapping, VariantTable,
    compute_variant_manifest_digest, format_variants_spec, parse_variants_spec,
    resolve_variant_dir, verify_variant_interface_parity,
};
