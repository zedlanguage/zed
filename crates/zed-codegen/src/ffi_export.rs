//! Symmetric `O(N)` DAG-preserving `@export("c")` and `@export("dlpack")` ABI
//! trampoline planning, canonical `TypeNamePlan`, deterministic BLAKE3 export
//! manifests, JSON ABI schema dumps, and ISO C11/C++11 `<prefix>.h` header
//! generation (`R7-03a/dag-export`, `design/05-06 §9`).
//!
//! Strictly `#![forbid(unsafe_code)]`, strictly iterative `O(V + E)` planning
//! built directly atop [`crate::c_abi`] and [`zed_rt::ffi_arena`].

#![forbid(unsafe_code)]

mod c_lib_bridge;
/// End-to-end `@export("c")` `.so`/`.a` + `.h` + `.abi.json` native library builder.
pub mod c_lib_build;
mod emit_helpers;
/// Self-contained ISO C11 entry-trampoline and canonical helper emitter.
pub mod emit_wrapper;
/// Self-contained ISO C11/C++11 `<prefix>.h` header and JSON ABI schema emitter.
pub mod header;
mod header_layout;
/// Export ABI planning, boundary check synthesis, FP isolation, and BLAKE3 manifests.
pub mod plan;
mod plan_wrapper;
/// Declarative `@export("c")` / `@export("dlpack")` IR.
pub mod spec;
pub(crate) mod spec_validate;

pub use c_lib_build::{CLibraryArtifact, CLibraryConfig, build_c_library};
pub use emit_wrapper::emit_c_wrappers;
pub use header::{emit_abi_dump_json, emit_c_header};
pub use plan::{
    BoundaryCheckKind, BoundaryCheckStep, EXPORT_MANIFEST_HASH_DOMAIN, ExportManifest,
    ExportedFnPlan, FpIsolationPlan, TypeNameEntry, TypeNamePlan, plan_c_exports,
};
pub use spec::{
    ExportFnSpec, ExportKind, ExportModuleSpec, ExportParam, ExportParamContract, ExportReturnMode,
    FfiExportError, MAX_DLPACK_RANK, is_valid_c_ident,
};
