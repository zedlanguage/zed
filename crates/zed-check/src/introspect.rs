//! On-demand compile-time introspection (`::` reads), 12-constructor `Shape`,
//! `Constraints` cell extraction and shorthands, hash-consed `ZirView` DAG API,
//! and monomorphic introspective generic finite-subterm checking
//! (`design/04-04 §3`, `design/04-02 §5.2`, `design/04-06 §8`).

#![forbid(unsafe_code)]

mod constraints;
mod generic;
mod queries;
mod shape;
mod zir_view;
mod zir_view_hash;

pub use self::constraints::{
    ConstraintsCell, EntailmentVerdict, EvalStage, extract_constraints_cell,
    read_constraints_checked,
};
pub use self::generic::{
    ArmCheckResult, IntrospectiveGenericDef, IntrospectiveInstantiation,
    check_introspective_generic, collect_regular_subterms,
};
pub use self::queries::{
    CallableOperand, DoubleColonCategory, EnumValue, IntrospectStage, MemberAccessKind,
    classify_double_colon_read, read_callable_residual, read_callable_zir, read_decl_name,
    read_level_names, read_type_fields, read_type_members, read_type_values,
    validate_callable_introspect_operand,
};
pub use self::shape::{
    FieldDesc, IntrospectMeta, IntrospectShape, ParamDesc, ParamKind, read_type_shape,
};
pub use self::zir_view::{
    DeclRefMeta, NotReadableReason, ZirNodeKindView, ZirRef, ZirRefReadability, ZirView,
};

/// Permanent diagnostic code for `T::values` on a non-finite / unbounded type (`design/04-06 §8.1`).
pub const E_INTROSPECT_UNENUMERABLE: &str = "E_INTROSPECT_UNENUMERABLE";
/// Permanent diagnostic code for `f::zir`/`f::residual`/`f::shape` on a local function variable (`design/04-06 §8.1`).
pub const E_INTROSPECT_DECL_REQUIRED: &str = "E_INTROSPECT_DECL_REQUIRED";
/// Permanent diagnostic code for compile-time-only introspection reads used at runtime (`design/04-06 §8.1`–`§8.2`).
pub const E_INTROSPECT_STAGE_VIOLATION: &str = "E_INTROSPECT_STAGE_VIOLATION";
/// Permanent diagnostic code for cyclic `x::constraints` cell dependencies (`design/04-02 §5.2`).
pub const E_INTROSPECT_CYCLIC_CELL: &str = "E_INTROSPECT_CYCLIC_CELL";
/// Permanent diagnostic code for introspective generics missing an explicit signature (`design/04-06 §8.3.1`).
pub const E_INTROSPECT_GENERIC_SIGNATURE: &str = "E_INTROSPECT_GENERIC_SIGNATURE";
/// Permanent diagnostic code for per-instance arm failures in introspective generics (`design/04-06 §8.3.2`).
pub const E_INTROSPECT_GENERIC_ARM_ERROR: &str = "E_INTROSPECT_GENERIC_ARM_ERROR";
/// Permanent diagnostic code for non-subterm recursive instantiation in introspective generics (`design/04-06 §8.3.3`).
pub const E_INTROSPECT_NON_SUBTERM_REC: &str = "E_INTROSPECT_NON_SUBTERM_REC";
