//! Lexical name resolution, overload and UFCS candidate resolution, and acyclic
//! multi-unit import graph verification for Zed.
//!
//! # Architecture
//!
//! - [`model`]: Typed `Copy` `u32` arena handles ([`DefId`], [`ScopeId`],
//!   [`UnitId`], [`OverloadSetId`]) implementing [`zed_ds::Id`], [`DefInfo`],
//!   [`Scope`], [`OverloadSet`], [`Resolution`], and [`ResolveError`].
//! - [`units`]: Multi-unit [`UnitGraph`], selective/qualified imports,
//!   capability grants, strict public/local [`UnitExports`] isolation, and
//!   `O(V + E)` cycle/SCC checks built on [`zed_ds::DiGraph`], `topo_sort`, and
//!   `tarjan_scc`.
//! - [`scopes`]: `O(1)`-depth per-symbol undo-trail [`LexicalEnv`], prelude +
//!   import + local overload merging, unified UFCS candidate lookup, and lazy
//!   `O(L)` [`zed_intern::SpellingIndex`] typo suggestions.
//! - [`lookup`]: Pure value-to-value single-unit ([`resolve_unit`]) and
//!   workspace ([`resolve_workspace`]) resolvers using an explicit iterative
//!   worklist with zero native recursion and zero `zed-kernel` dependency.

mod imports;
pub mod lookup;
pub mod model;
pub mod prelude;
pub mod scopes;
mod suggest;
pub mod units;
mod walk;
mod walk_aux;
mod walk_expr;

pub use imports::{extract_imports_from_ast, verify_acyclic_imports};
pub use lookup::{
    ResolvedUnit, ResolvedWorkspace, UnitResolution, WorkspaceUnitInput, resolve_unit,
    resolve_unit_with_graph, resolve_workspace,
};
pub use model::{
    BindingId, DefId, DefInfo, DefKind, Namespace, OverloadSet, OverloadSetId, Resolution,
    ResolveError, Scope, ScopeId, ScopeKind, TypoSuggestion, UnitId, Visibility,
};
pub use prelude::{
    OverloadInterner, PreludeConfig, STANDARD_PRELUDE_FUNCS, STANDARD_PRELUDE_TYPES, ScopeStack,
};
pub use scopes::LexicalEnv;
pub use units::{
    ImportItem, ImportSpec, ImportTarget, PublicLookup, UnitExports, UnitGraph, UnitInfo,
};
