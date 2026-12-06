//! `@erased` ghost fields, `@erased` abstract interface predicates, strict
//! specification-only read discipline, and zero-byte runtime layout erasure
//! (`R6-03/proof-replay`, `design/04-01 §4.2(6)-(7)`, `design/04-06 §5`).
//!
//! Strictly iterative `O(V + E)` AST audit with zero native recursion, zero
//! global caches, and deterministic BLAKE3 layout digests invariant under adding
//! or editing `@erased` ghost fields.

#![forbid(unsafe_code)]

pub mod check;
pub mod layout;
pub mod model;
mod purity;
mod recv;
mod walk;
mod walk_step;

pub use check::{ErasedUnitReport, check_unit_erased};
pub use layout::{
    build_erased_layout_plan, check_erased_interface_conformance, filter_runtime_fields,
};
pub use model::{
    ErasedFieldSpec, ErasedInterfacePredicate, ErasedInterfaceSpec, ErasedLayoutField,
    ErasedLayoutPlan, ErasedProviderSpec, ErasedRefusal, SpecContext,
};

/// Permanent diagnostic code for reading an `@erased` field or declaration in runtime code.
pub const E_ERASED_RUNTIME_READ: &str = "E_ERASED_RUNTIME_READ";
/// Permanent diagnostic code for effectful/impure operations inside an `@erased` expression.
pub const E_ERASED_IMPURE_EXPR: &str = "E_ERASED_IMPURE_EXPR";
/// Permanent diagnostic code for malformed `@erased(...)` annotations or unknown fields.
pub const E_ERASED_INVALID_ANNOT: &str = "E_ERASED_INVALID_ANNOT";
/// Permanent diagnostic code for provider violations of `@erased` interface predicates or laws.
pub const E_ERASED_INTERFACE_VIOLATION: &str = "E_ERASED_INTERFACE_VIOLATION";
/// Framed `Domain::Type` BLAKE3 tag for [`ErasedLayoutPlan::runtime_layout_digest`].
pub const ERASED_LAYOUT_HASH_TAG: &str = "zed.check.erased.layout.v1";
/// Framed `Domain::Type` BLAKE3 tag for [`ErasedInterfaceSpec::interface_digest`].
pub const ERASED_INTERFACE_HASH_TAG: &str = "zed.check.erased.interface.v1";
