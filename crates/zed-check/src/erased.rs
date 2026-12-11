//! `@erased` ghost fields, `@erased` abstract interface predicates, strict
//! specification-only read discipline, and zero-byte runtime layout erasure
//! (`R6-03/proof-replay`, `design/04-01 §4.2(6)-(7)`, `design/04-06 §5`).
//!
//! Strictly iterative `O(V + E)` AST audit with zero native recursion, zero
//! global caches, and deterministic BLAKE3 layout digests invariant under adding
//! or editing `@erased` ghost fields.

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_syntax::ast::CallArg;

use crate::effects::is_builtin_write_sink_name;

mod arrow;
pub mod check;
mod index;
pub mod layout;
pub mod model;
mod nested_decls;
mod purity;
mod recv;
mod recv_block;
mod struct_coerce;
mod type_scope;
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

/// Returns `true` iff `sym` names an external-effect built-in (`readsExternal`
/// or `writesExternal`) forbidden inside `@erased` specification expressions
/// and non-erasable inside `@diagnostic` regions.
pub(crate) fn is_builtin_impure_name(interner: &Interner, sym: SymId) -> bool {
    let name = interner.resolve(sym).unwrap_or("");
    if is_builtin_write_sink_name(name) {
        return true;
    }
    matches!(
        name,
        "readPort"
            | "writePort"
            | "send"
            | "recv"
            | "randomBytes"
            | "rand"
            | "random"
            | "envVar"
            | "getEnv"
            | "now"
            | "wallTime"
            | "systemZone"
            | "clock"
            | "monoTime"
            | "instant"
            | "readFile"
            | "readBytes"
            | "readFileBytes"
            | "readLine"
            | "readDir"
            | "storeRead"
            | "storeGet"
            | "spawn"
            | "run"
            | "osSpawn"
            | "osWrite"
            | "osEntropy"
            | "osMonotonicTime"
            | "sleep"
            | "connect"
            | "listen"
    )
}

/// Returns the set of struct fields explicitly supplied by `args`, applying
/// canonical named-before-positional slot assignment against `field_order`.
pub(crate) fn supplied_struct_fields(
    field_order: &[SymId],
    args: &[CallArg],
) -> FastHashSet<SymId> {
    let mut supplied = FastHashSet::default();
    let mut positional_count = 0usize;
    for a in args {
        if let Some(lbl) = a.label {
            supplied.insert(lbl);
        } else {
            positional_count += 1;
        }
    }
    if positional_count > 0 {
        for &fname in field_order {
            if positional_count == 0 {
                break;
            }
            if !supplied.contains(&fname) {
                supplied.insert(fname);
                positional_count -= 1;
            }
        }
    }
    supplied
}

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
