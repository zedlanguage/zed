//! Typed `with store(...)` persistent schema validator, unique-index/key-type
//! constraint checker, bidirectional read/write subtyping checker, AST facet
//! extractor, and versioned schema evolution / lossless migration verifier
//! (`design/03-06 §6.8`, `R7-03b/persist-store`).
//!
//! All passes are strictly iterative `O(|cols| + |indexes| + |steps|)` using
//! `zed_hash::FastHashMap`/`FastHashSet` for lookup tables and canonical sorted
//! ordering for all order-sensitive outputs and fingerprints.

#![forbid(unsafe_code)]

mod ast_extract;
mod binding;
mod migration;
mod migration_checks;
mod migration_plan;
mod types;
mod validate;

pub use ast_extract::{ParsedStoreFacet, extract_store_facet_from_ast};
pub use binding::{check_store_binding, check_store_no_propagation};
pub use migration::{
    MigrationChange, MigrationChangeKind, MigrationMode, MigrationPlan, MigrationReport,
    MigrationStep, MigrationTransformKind, check_migration_chain, check_schema_migration,
    check_validated_migration,
};
pub use types::{
    CheckedStoreBinding, StoreAccessMode, StoreBackendKind, StoreBindingSpec, StoreBoundaryMeta,
    StoreColumnSpec, StoreCommitMode, StoreDriftCheckMode, StoreFieldType, UniqueIndexSpec,
    ValidatedStoreSchema, VersionedStoreSchema,
};
pub use validate::validate_store_schema;

/// Stable diagnostic code for malformed pinned `store(...)` schemas or invalid key types.
pub const E_STORE_SCHEMA_INVALID: &str = "E_STORE_SCHEMA_INVALID";
/// Stable diagnostic code for `with store(...)` binding contract violations
/// (missing lossless codec, live DB URI at compile time, invalid propagation).
pub const E_STORE_BINDING_CONTRACT: &str = "E_STORE_BINDING_CONTRACT";
/// Stable diagnostic code for bidirectional read/write schema subtyping mismatches.
pub const E_STORE_SUBTYPE_MISMATCH: &str = "E_STORE_SUBTYPE_MISMATCH";
/// Stable diagnostic code for disallowed `#collision` discharge on non-transactional stores.
pub const E_STORE_COLLISION_DISALLOWED: &str = "E_STORE_COLLISION_DISALLOWED";
/// Stable diagnostic code for silent or unauthorized lossy schema evolution
/// (field drops, type narrowings, or `NULL -> NOT NULL` narrowings without transform).
pub const E_STORE_MIGRATION_LOSSY: &str = "E_STORE_MIGRATION_LOSSY";
/// Stable diagnostic code for breaking schema evolution (version rollback, store kind
/// change, commit downgrade, PK change, required column add, or new unique index
/// without an explicit verified migration transform).
pub const E_STORE_MIGRATION_BREAKING: &str = "E_STORE_MIGRATION_BREAKING";
