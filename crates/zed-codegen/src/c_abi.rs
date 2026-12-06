//! Target-parameterized C11/C++11 ABI layout solver, parameter and return
//! classification, `_Static_assert` header emitter, and canonical BLAKE3 ABI
//! digests (`R7-03a/c-layout`, `design/05-06 §§2, 9`).
//!
//! Strictly `#![forbid(unsafe_code)]`, strictly iterative `O(V + E)` DAG layout
//! solving with checked arithmetic overflow protection across **System V AMD64**,
//! **AArch64 AAPCS64**, **Win64**, **Wasm32**, **RV32IM**, and **Cortex-M**.

#![forbid(unsafe_code)]

/// Parameter and return value ABI classification across all supported targets.
pub mod classify;
mod classify_targets;
/// C11/C++11 `_Static_assert` and explicit-padding declaration emitter plus BLAKE3 digests.
pub mod emit;
mod emit_decl;
mod emit_declarator;
/// Fail-closed layout and ABI error definitions.
pub mod error;
/// Strictly iterative `O(V + E)` C11/C++11 struct/union/enum/array layout solver.
pub mod layout;
mod layout_struct;
mod layout_union;
/// C11/C++11 primitive scalar types.
pub mod prim;
/// Target psABI metric profiles, alignment checks, and checked rounding helpers.
pub mod target;
/// Arena-backed C ABI type IR and declarative layout attributes.
pub mod types;

pub use classify::{
    AbiRegClass, CallAbiPlan, ParamAbiPlan, ParamPassing, ReturnPassing, classify_call_abi,
};
pub use emit::{
    C_ABI_CALL_HASH_DOMAIN, C_ABI_LAYOUT_HASH_DOMAIN, compute_call_abi_digest,
    compute_type_abi_digest, emit_abi_hash_define, emit_c_declarator, emit_c_type_decl,
    emit_static_asserts,
};
pub use layout::{
    BitFieldPlacement, FieldLayout, HfaBase, HfaSummary, LayoutCache, PaddingGap, TypeLayout,
    solve_all_layouts, solve_type_layout,
};
pub use target::{
    ALL_C_ABI_TARGETS, AbiStandard, CAbiTarget, Endianness, FieldEndian, TargetAbiSpec,
    align_up_checked, check_pointer_alignment, is_valid_alignment, target_abi_spec,
};
pub use types::{
    CEnumDef, CEnumVariant, CFieldDef, CFnPtrSig, CLayoutError, CPrim, CStructDef, CTaggedUnionDef,
    CTaggedVariant, CType, CTypeArena, CTypeId, CUnionDef, LayoutAttr,
};
