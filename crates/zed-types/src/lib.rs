//! Arena-backed hash-consed set-theoretic types, sound polynomial semantic
//! emptiness and subtyping (`design/04-01 §2.3.2`), failure-atom
//! stripping/extraction, and canonical printing.
//!
//! Types are immutable values stored once in a flat [`TypeArena`] (`zed-ds`
//! arena + `hashbrown::HashTable` with deterministic `FxBuildHasher`) and
//! referenced by `Copy` [`TypeId`] handles—zero `thread_local!` caches, zero
//! `Rc`/`Arc`, zero `async` recursion trampolines, and `#![forbid(unsafe_code)]`.

/// Hash-consed type arena, `Copy` [`TypeId`], and canonical [`TypeNode`].
pub mod arena;
mod arena_ops;
mod arena_repr;
/// Failure-atom stripping (`without_atoms`, `without_atom_tag`) and extraction.
pub mod atoms;
/// Wide disjoint value [`Carrier`], [`CarrierMask`], and [`ValueRepr`] classification.
pub mod carrier;
mod coll_lookup;
/// Collection constructors, key validity (NaN exclusion), `finite()`, and lookup miss-atom rules.
pub mod coll_rules;
/// Carrier-partitioned DNF normalizer over scalar and compound types.
pub mod dnf;
/// Closed `O(N + M)` Boolean algebra over `Carrier::Atom`.
pub mod dnf_atom;
/// Factored compound-carrier DNF clauses.
pub mod dnf_compound;
mod dnf_eval;
/// Closed `O(n log n)` scalar-carrier float and integer sets for DNF.
pub mod dnf_scalar;
/// Iterative semantic emptiness decision engine ([`EmptyEngine`]).
pub mod empty;
mod empty_coll;
mod empty_fast;
mod empty_fn;
mod empty_fn_fast;
mod empty_fn_multi;
mod empty_map;
mod empty_mu;
mod empty_mu_steps;
mod empty_record;
mod empty_set;
mod empty_tuple;
/// Typed errors and deterministic structural [`TypeRefusal`] diagnostics.
pub mod error;
/// Unified compile-time facet algebra, finite lattices, prelude catalog, and content-addressed reduction registry.
pub mod facet;
/// Unified IEEE 754 `totalOrder` floating-point interval domain across `f16`/`bf16`/`f32`/`f64`.
pub mod float_domain;
/// Exact `O(n log n)` integer-domain set algebra with divisor-chain modular coverage.
pub mod int_set;
mod int_set_cong;
mod int_set_cover;
mod int_set_index;
/// Canonical sorted disjoint `i64` interval sets (`design/04-01 §1.2`, `design/05-04 §5c`).
pub mod interval_set;
/// Contractive regular recursive `mu`-types, unfolding, validation, and polarity analyses.
pub mod mu;
mod mu_analysis;
mod mu_check;
mod mu_group;
mod mu_subst;
/// Unified full GPU/CPU floating-point and fixed-width/sub-byte integer type family.
pub mod numeric_family;
/// Structured [`TyDoc`] canonical type printer and subtype diff renderer.
pub mod print;
mod print_doc;
mod print_mu;
mod print_sort;
mod print_tydoc;
/// Canonical fixed-point (`Fixed`/`UFixed`) and quantization (`Quant`) type descriptors.
pub mod quant;
/// Canonical structural record types, width subtyping, projection, and `with` updates.
pub mod record;
mod record_ops;
/// Memoized semantic subtyping (`sub <: sup ⇔ is_empty(sub \ sup)`).
pub mod subtype;
/// Set-theoretic union narrowing, pattern acceptance, and incremental `match` coverage.
pub mod union;
mod union_project;
mod union_tracker;
mod union_tracker_cover;
mod union_tracker_fast;
mod union_tracker_spans;
/// Concrete missing-case witness synthesis from non-empty residual types.
pub mod union_witness;
mod union_witness_compound;
mod union_witness_scalar;
mod union_witness_synth;

pub use arena::{TypeArena, TypeId, TypeNode};
pub use atoms::{atom_tags, extract_atoms, has_atoms, without_atom_tag, without_atoms};
pub use carrier::{ALL_CARRIERS, CARRIER_COUNT, Carrier, CarrierIter, CarrierMask, ValueRepr};
pub use coll_rules::{
    KeyValidity, LookupOutcome, MissAtomKind, classify_lookup, is_finite_collection,
    is_finite_type, is_provably_infinite_domain, is_valid_key_type,
};
pub use dnf::{Dnf, FloatSet, IntClause, IntSet, normalize_diff_dnf, normalize_dnf};
pub use dnf_atom::{AtomSet, PayloadExpr};
pub use dnf_compound::{CompoundClause, CompoundDnf};
pub use empty::{EmptyEngine, is_empty};
pub use error::{MuError, TypeRefusal, TypeRefusalKind};
pub use facet::{
    AttachOutcome, FacetArg, FacetAttachment, FacetDef, FacetDefInput, FacetError, FacetId,
    FacetKind, FacetOpBinary, FacetOpUnary, FacetOrigin, FacetRegistry, FacetSet, FacetTarget,
    FiniteLattice, LangFactCategory, LangFactDef, LatticeLawKind, PRELUDE_FACET_COUNT, PrintedForm,
    ReductionDef, ReductionDefInput, ReductionId, RepeatablePairValidator, TransferClass,
    TypeChangeKind, language_defined_facts, prelude_facet_defs,
};
pub use float_domain::{FloatDomain, FloatKind, float_diff_is_empty, merge_float_domains};
pub use interval_set::{
    BITMASK64_MAX_SPAN, CanonicalIntervalSet, ClosedInterval, DENSE_PREFIX_MIN_GAP,
    DENSE_PREFIX_MIN_INTERVALS, LINEAR_MAX_INTERVALS, RODATA_BITSET_MAX_SPAN,
    extract_i64_interval_set, interval_set_to_type,
};
pub use mu::{
    RecursiveApp, RecursiveParamDef, has_negative_recursive_occurrence, is_fold_eligible,
    shift_mu_vars, substitute_mu_var, unfold_head, unfold_mu, validate_mu, validate_mu_group,
    validate_regular_def, validate_regular_group,
};
pub use numeric_family::{
    FloatConversionKind, NumericFamilyError, NumericFloatSpec, NumericIntLayout, ad_tangent_format,
    check_direct_float_arith, classify_float_conversion, default_overflow_mode,
    infer_int_width_from_type, int_width_abi_summary, intern_float_format_type, intern_int_width,
    physical_unit_compatible, promote_mixed_accumulator,
};
pub use print::{TyDoc, TypeDiffDoc, build_ty_doc, format_type, format_type_diff};
pub use record::{
    RecordField, RecordType, record_field_type, record_fields, record_with_field,
    record_with_fields,
};
pub use subtype::{SubtypeChecker, is_disjoint, is_equiv, is_subtype};
pub use union::{
    ArmCheckOutcome, MatchTracker, PatArena, PatIdx, PatNode, narrow_union_type,
    project_atom_payload, project_record_field, project_tuple_elem,
};
pub use union_tracker::ArmResidueSnapshot;
pub use union_witness::{
    TypeWitness, WitnessHints, find_witness, find_witnesses, find_witnesses_with_hints,
    format_witness,
};
