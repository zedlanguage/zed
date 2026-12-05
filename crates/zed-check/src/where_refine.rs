//! Transparent and opaque `where` type refinements, conservative outer domain
//! bounds, refined subtyping with repair menus, and structural interface
//! contracts (`design/04-01 §1, §4.2.7`, `design/04-02 §1.2, §3.4`,
//! `design/04-06 §9`).

#![forbid(unsafe_code)]

mod contract;
mod normalize;
mod normalize_cmp;
mod normalize_float;
mod opaque;
mod opaque_hash;
mod predicate;
mod subtype;

pub use self::contract::{
    InterfaceContract, InterfaceFieldContract, ProviderField, ProviderModel,
    check_provider_conformance, validate_interface_defaults,
};
pub use self::normalize::{
    RefineCoercionOutcome, RefinedType, check_refine_coercion, normalize_where_refinement,
};
pub use self::opaque::{ImplicationStore, OpaqueAtom, OpaqueAtomId, OpaqueFormula};
pub use self::opaque_hash::{compute_opaque_atom_id, derive_outer_bound};
pub use self::predicate::{
    RefinementScope, WhereBinOp, WhereExpr, WhereUnaryOp, validate_refinement_scope,
};
pub use self::subtype::{
    RefinementFailure, RepairKind, RepairOption, are_refined_disjoint, check_refined_subtype,
    refined_cover_base,
};

/// Permanent diagnostic code for forward references in parameter/struct/interface
/// refinement lists (`design/04-02 §1.2.3`).
pub const E_WHERE_FORWARD_REF: &str = "E_WHERE_FORWARD_REF";
/// Permanent diagnostic code for unproved refined subtyping (always paired with
/// runtime guard / `.refine(p)` repair options alongside proof options, `design/04-06 §9`).
pub const E_WHERE_REFINEMENT_UNPROVED: &str = "E_WHERE_REFINEMENT_UNPROVED";
/// Permanent diagnostic code for statically refuted `x.refine(p)` coercions (`design/04-02 §1.2`).
pub const E_WHERE_ALWAYS_FAILING: &str = "E_WHERE_ALWAYS_FAILING";
/// Permanent diagnostic code for invalid refinement predicates (e.g. non-positive modulus).
pub const E_WHERE_INVALID_PREDICATE: &str = "E_WHERE_INVALID_PREDICATE";
/// Permanent diagnostic code for violated structural interface contracts (`design/04-01 §4.2.7`).
pub const E_INTERFACE_CONTRACT_VIOLATION: &str = "E_INTERFACE_CONTRACT_VIOLATION";
