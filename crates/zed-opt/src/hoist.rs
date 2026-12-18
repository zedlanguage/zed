//! Soft-Reactive Trap-Safe RVSDG Hoisting Pass (`design/05-07 §§4–5`).
//!
//! Strictly iterative `O(V + E)` RVSDG loop-invariant and `InitOnce` hoisting
//! over canonical [`zed_zir::ZirModule`]:
//! - Lifts pure, invariant subgraphs (`Const`, `Prim`, including multi-node
//!   pure chains, invariant lengths, row offsets, and statically total
//!   `RecordGet`/`TupleGet`) out of nested `Theta` loops into dominating
//!   ancestor regions while preserving `validate_module`, `plan_module_rc`,
//!   and Cranelift JIT / AOT execution semantics.
//! - Independently re-verifies purity, linear state tokens, `@cryptosafe` /
//!   `#secret` ceilings, conditional region guards, and trap-safety before
//!   moving any node.
//! - Never unguardedly hoists fallible operations (`Div`/`Mod`/`ArrayGet`/...)
//!   out of unproven zero-trip loops (refusing fail-closed or retaining behind
//!   lazy-init guard semantics when `lazy_guarded` is requested).

#![forbid(unsafe_code)]

mod discover;
mod model;
mod pass;
mod region;
pub(crate) use region::is_fallible_kind;

pub use discover::{discover_theta_invariant_plan, hoist_theta_invariants};
pub use model::{
    DOM_HOIST_REPORT_V1, HoistDirective, HoistError, HoistKind, HoistOutcome, HoistPlan,
    HoistRefusal, HoistRefusalReason, HoistReport, HoistWitness,
};
pub use pass::{
    build_hoist_cert, discover_pure_hoist_plan, hoist_invariant_subgraphs, hoist_pure_invariants,
};
