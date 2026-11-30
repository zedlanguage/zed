//! Local bidirectional R1 type checker, occurrence narrowing, failure-atom
//! bubbling, overload/UFCS resolution, and verified surface repair synthesis.
//!
//! All state is passed explicitly through [`TypeEnv`] with an `O(edits)`
//! undo-log [`TrialTx`]—zero global caches, zero interior mutability, zero
//! native AST recursion, and zero Unicode diagnostic sentinels.

#![forbid(unsafe_code)]

pub mod calls;
mod calls_match;
mod coll_methods;
mod coll_ops;
mod coll_seq;
pub mod compat;
pub mod cone;
pub mod diag;
pub mod elab;
pub mod env;
pub mod failure;
pub mod infer;
mod infer_call;
mod infer_ctrl;
pub mod infer_decl;
mod infer_else;
mod infer_step;
pub mod lit;
mod match_bind;
mod match_check;
mod match_or;
mod match_pat;
mod match_repairs;
mod match_sound;
mod match_sound_rec;
pub mod narrow;
mod narrow_arith;
pub mod ops;
mod ops_num;
pub mod record;
mod record_ctor;
mod record_expr;
pub mod repairs;
pub mod tx;
pub mod ty_lower;
pub mod ufcs;
mod ufcs_buckets;
mod ufcs_coherence;
pub mod witness;

use zed_intern::Interner;
use zed_resolve::{PreludeConfig, ResolveError, ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};

pub use compat::{CheckError, CheckSession, CheckedExpr};
pub use cone::{
    CheckStepOutput, DiscoveredPe, DynamicDemand, GuardDecision, KnownFacts, PePromotionKind,
    PendingPeBarrier, check_expr_frontier, check_guard_frontier, const_val_to_type,
    extract_singleton_const, find_pending_barriers,
};
pub use elab::{
    ElabError, ElaboratedUnit, KernelOracle, elaborate_checked, elaborate_module_source,
    elaborate_unit_checked, lower_type_to_edge_fact,
};
pub use env::{FnSig, ParamSig, TypeEnv, TypedUnit};
pub use infer::{CheckInputs, CheckMode, FnContext, check_expr_iter};
pub use infer_decl::check_unit;
pub use record::{
    StructFieldInfo, StructInfo, check_struct_defaults, lower_all_structs, register_struct_decl,
    resolve_named_receiver_ty,
};
pub use tx::{TrialTx, TxMark, UndoEntry};
pub use ty_lower::{lower_builtin_type_name, lower_type};
pub use ufcs::index_ufcs_candidates;
pub use ufcs_coherence::check_unit_overload_coherence;
pub use witness::{
    E_REMAP_COLLISION, E_REMAP_UNPROVED_INJECTIVE, InjectiveFnInfo, InjectivityCertificate,
    KeyMapCheckResult, LambdaCheckInputs, UniqueFieldInfo, WitnessContext, check_key_lambda,
    check_key_map_expr, collect_injective_annots, hash_witness_certificate, type_to_key_domain,
};

/// Builds the standard prelude augmented with built-in collection type names
/// (`Map`, `Set`, `Range`, `Vec`) and constructors (`Map`, `Set`, `Bytes`).
#[must_use]
pub fn standard_prelude_with_collections(interner: &mut Interner) -> PreludeConfig {
    let mut prelude = PreludeConfig::standard(interner);
    for name in ["Map", "Set", "Range", "Vec", "NaN"] {
        prelude.types.push(interner.intern(name));
    }
    for name in ["Map", "Set", "Bytes"] {
        prelude.funcs.push(interner.intern(name));
    }
    prelude
}

/// End-to-end pure convenience pipeline: parses `source`, resolves names against
/// the standard Zed prelude, and runs [`check_unit`], returning all three
/// immutable outputs.
#[must_use]
pub fn check_module_source(
    file: FileId,
    source: &str,
    interner: &mut Interner,
) -> (ParseOutput, ResolvedUnit, TypedUnit) {
    let parsed = parse_module(file, source, interner);
    let prelude = standard_prelude_with_collections(interner);
    let mut resolved = resolve_unit(&parsed.arena, &parsed.top_decls, interner, &prelude);
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        interner,
        Some(source),
    );
    resolved.errors.retain(|err| {
        !matches!(
            err,
            ResolveError::UnresolvedName { span, .. }
                if typed.resolved_builtin_spans.contains(span)
        )
    });
    (parsed, resolved, typed)
}
