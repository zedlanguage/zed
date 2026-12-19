//! Lexical name resolution, overload and UFCS candidate resolution, acyclic
//! multi-unit import graph verification, manifest capability grants, and framed
//! BLAKE3 content-address pinning for Zed (`R1-05` + `R2-03`).
//!
//! # Architecture
//!
//! - [`model`]: Typed `Copy` `u32` arena handles ([`DefId`], [`ScopeId`],
//!   [`UnitId`], [`OverloadSetId`]) implementing [`zed_ds::Id`], [`DefInfo`],
//!   [`Scope`], [`OverloadSet`], [`Resolution`], and [`ResolveError`].
//! - [`units`] & [`cycles`]: Multi-unit [`UnitGraph`], selective/qualified
//!   imports, strict public/local [`UnitExports`] isolation, and `O(V + E)`
//!   Tarjan SCC canonical shortest-cycle diagnostics.
//! - [`manifest`] & [`grants`]: `zed.manifest` parser and `O(V + E)` transitive
//!   capability-grant verification across the unit import and call DAG.
//! - [`pins`] & [`export_hash`]: Canonical `zed.pins` lockfile parser/serializer,
//!   framed BLAKE3 dependency byte-tree hashing, and alpha-normalized unit export
//!   content addressing.
//! - [`scopes`] & [`lookup`]: `O(1)`-depth per-symbol undo-trail [`LexicalEnv`],
//!   iterative worklist single-unit ([`resolve_unit`]) and multi-unit
//!   ([`resolve_workspace`]) resolution with zero native recursion.

#![forbid(unsafe_code)]

pub mod cycles;
pub mod export_hash;
mod export_hash_ctx;
mod export_hash_expr;
mod export_hash_gen;
mod export_hash_local;
pub mod export_hash_queries;
mod export_hash_refs;
pub mod export_hash_symbol;
mod export_hash_ty;
pub mod ffi_scope_graph;
pub mod grants;
mod grants_caps;
mod grants_dp;
mod grants_graph;
mod grants_scan;
mod imports;
mod imports_walk;
pub mod lookup;
pub mod manifest;
pub mod manifest_parse;
pub mod model;
pub mod numeric_types;
mod overload;
pub mod pins;
pub mod prelude;
pub mod prelude_interface;
mod prelude_interface_codec;
mod prelude_interface_verify;
pub mod prelude_load;
pub mod prelude_scan;
pub mod prelude_tables;
pub mod scope_graph;
mod scope_graph_build;
mod scope_graph_capture;
pub mod scope_graph_foreign;
mod scope_stack;
pub mod scopes;
mod suggest;
pub mod units;
mod walk;
mod walk_aux;
mod walk_dot;
mod walk_expr;
mod walk_gen;
mod walk_r7;
mod walk_remap;
mod walk_spec;
mod walk_unused;

pub use cycles::{ImportCycleReport, canonical_import_cycles, format_dotted_path};
pub use export_hash::{
    ExportSummary, compute_export_summaries, compute_unit_export_address, diff_export_summaries,
};
pub use export_hash_queries::extract_unit_symbol_queries;
pub use export_hash_symbol::{
    DefFingerprint, SymbolQueryEntry, SymbolQueryKey, UnitExportFingerprints, UnitSymbolQueries,
    compute_closed_export_summaries,
};
pub use ffi_scope_graph::{
    FfiAbiEntry, FfiDefinitionTarget, FfiEdgeKind, FfiHeaderScope, FfiHeaderScopeId, FfiHoverCard,
    FfiRenameDecision, FfiScopeEdge, FfiScopeGraph, FfiSymbolNode, FfiSymbolNodeId,
    canonical_header_uri,
};
pub use grants::{
    DirectCapabilityUse, GrantPolicy, GrantViolation, UnitGrantInput, check_package_grants,
    scan_unit_direct_capabilities,
};
pub use grants_caps::builtin_call_capability;
pub use imports::{extract_all_imports_from_ast, extract_imports_from_ast, verify_acyclic_imports};
pub use lookup::{
    ResolvedUnit, ResolvedWorkspace, UnitResolution, WorkspaceUnitInput, resolve_unit,
    resolve_unit_with_graph, resolve_workspace, resolve_workspace_with_prelude,
};
pub use manifest::{
    Capability, CapabilityParseError, GrantEntry, LibraryEntry, MANIFEST_KEYS, ManifestError,
    PackageManifest, parse_manifest,
};
pub use manifest_parse::{
    GrantsParseError, PathParseError, is_valid_zed_name, parse_dotted_name, parse_grants_str,
    unescape_zed_string,
};
pub use model::{
    BindingId, CandidateSlice, DefId, DefInfo, DefKind, Namespace, OverloadSet, OverloadSetId,
    Resolution, ResolveError, Scope, ScopeId, ScopeKind, TypoSuggestion, UnitId, Visibility,
};
pub use pins::{
    ByteEntryKind, InvalidPinKind, PackageByteEntry, PinEntry, PinFile, PinIndex, PinKind,
    PinMismatch, PinParseError, PinSource, hash_package_byte_entries, parse_strict_lowercase_hex,
};
pub use prelude::{
    EMBEDDED_PRELUDE_TYPE_NAMES, OverloadInterner, PreludeConfig, STANDARD_PRELUDE_FUNCS,
    STANDARD_PRELUDE_TYPES, ScopeStack,
};
pub use prelude_interface::{
    PRELUDE_INTERFACE_INTEGRITY_DOMAIN, PRELUDE_INTERFACE_MAGIC, PRELUDE_INTERFACE_VERSION,
    PreludeDeclInterface, PreludeDeclKind, PreludeInterface, PreludeInterfaceError,
    PreludeUnitInterface, build_embedded_prelude_interface, compute_interface_integrity_digest,
};
pub use prelude_load::{
    EMBEDDED_PRELUDE_ALGEBRAS_SOURCE, EMBEDDED_PRELUDE_CODEC_BIN_SOURCE,
    EMBEDDED_PRELUDE_CODEC_SOURCE, EMBEDDED_PRELUDE_CODEC_TEXT_SOURCE,
    EMBEDDED_PRELUDE_CORE_SOURCE, EMBEDDED_PRELUDE_EXPORT_NAMES, EMBEDDED_PRELUDE_MATH_SOURCE,
    EMBEDDED_PRELUDE_STRUCT_NAMES, EMBEDDED_PRELUDE_TEXT_SOURCE, EMBEDDED_PRELUDE_UNITS,
    EmbeddedPreludeUnit, LoadedPrelude, PreludeUnitData, compute_embedded_prelude_hash,
    compute_prelude_bundle_hash, load_embedded_prelude, load_prelude_units,
};
pub use prelude_scan::visit_code_ident_tokens;
pub use prelude_tables::{
    EMBEDDED_PRELUDE_UNARY_FUNCS, EMBEDDED_PRELUDE_UNIT_DEP_MASKS, EMBEDDED_PRELUDE_UNIT_EXPORTS,
    embedded_prelude_unit_mask, is_decl_unary_callable, is_embedded_prelude_export,
    is_embedded_prelude_unary_func,
};
pub use scope_graph::{
    CaptureConflictKind, RenameCaptureConflict, ScopeEdgeKind, ScopeGraph, ScopeGraphView,
    VisibleDef,
};
pub use scope_graph_build::resolve_unit_in_env;
pub use scope_graph_foreign::{ForeignAbiKind, ForeignAbiSig, ForeignScopeNode};
pub use scopes::LexicalEnv;
pub use units::{
    ImportItem, ImportSpec, ImportTarget, PublicLookup, UnitExports, UnitGraph, UnitInfo,
};
