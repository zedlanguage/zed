//! Core arena handle types, definitions, scopes, overload sets, resolutions,
//! and structured resolution errors for `zed-resolve`.

use std::fmt;

use thiserror::Error;
use zed_ds::Id;
use zed_intern::SymId;
use zed_span::Span;

pub use crate::overload::CandidateSlice;

macro_rules! define_u32_id {
    ($(#[$meta:meta])* $name:ident, $prefix:literal) => {
        $(#[$meta])*
        #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(pub u32);

        impl $name {
            /// Returns the zero-based `usize` index for dense table indexing.
            #[must_use]
            pub const fn index(self) -> usize {
                self.0 as usize
            }

            /// Constructs an identifier from a `usize` when it fits in `u32`.
            #[must_use]
            pub fn from_index(idx: usize) -> Option<Self> {
                u32::try_from(idx).ok().map(Self)
            }
        }

        impl Id for $name {
            #[inline]
            fn from_u32(raw: u32) -> Self {
                Self(raw)
            }

            #[inline]
            fn to_u32(self) -> u32 {
                self.0
            }
        }

        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "{}{}", $prefix, self.0)
            }
        }
    };
}

define_u32_id!(
    /// Unique identifier for a resolved binding in legacy [`crate::ScopeStack`].
    BindingId,
    "bind#"
);

define_u32_id!(
    /// Compact `Copy` handle for a definition stored in [`zed_ds::Arena<DefId, DefInfo>`].
    DefId,
    "def#"
);

define_u32_id!(
    /// Compact `Copy` handle for a lexical scope stored in [`zed_ds::Arena<ScopeId, Scope>`].
    ScopeId,
    "scope#"
);

define_u32_id!(
    /// Compact `Copy` handle for a compilation unit in [`crate::UnitGraph`].
    UnitId,
    "unit#"
);

define_u32_id!(
    /// Compact `Copy` handle for a canonical deduplicated [`OverloadSet`].
    OverloadSetId,
    "overload#"
);

/// Visibility of a declaration within its defining unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Visibility {
    /// Exported to importing units and external/documentation lookups.
    Public,
    /// Restricted to the defining unit (`local`); never exported or leaked.
    Local,
}

/// Separate symbol namespaces resolved independently by Zed's one-meaning-per-category rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Namespace {
    /// Values, functions, methods, parameters, and local bindings.
    Value,
    /// Named types, structs, type aliases, and type parameters.
    Type,
    /// Imported unit qualifiers (`import a.b as alias`).
    Unit,
}

impl fmt::Display for Namespace {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Value => f.write_str("value"),
            Self::Type => f.write_str("type"),
            Self::Unit => f.write_str("unit"),
        }
    }
}

/// Semantic kind of a resolved definition.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DefKind {
    /// Top-level immutable value binding or type signature.
    Value,
    /// Named function declaration (overloadable).
    Func,
    /// Method declaration attached to a receiver type (overloadable / UFCS-eligible).
    Method {
        /// Receiver type name written on the declaration.
        receiver: SymId,
    },
    /// Function, method, or lambda parameter.
    Param,
    /// Block-local binding, pattern variable, or `for` generator binder.
    Local,
    /// Type alias or built-in primitive type.
    Type,
    /// Generic type parameter on a `struct` or `type` declaration.
    TypeParam,
    /// Struct declaration.
    Struct,
    /// Named field belonging to a struct declaration.
    Field {
        /// Owning struct definition handle.
        owner: DefId,
    },
    /// Item or unit alias brought into scope by an `import` declaration.
    Import {
        /// Imported source unit.
        target_unit: UnitId,
        /// Original exported definition in `target_unit`, if importing an item.
        target_def: Option<DefId>,
    },
    /// Standard prelude symbol (function or primitive type).
    Prelude {
        /// True when this prelude symbol is an overloadable function.
        is_func: bool,
    },
}

impl DefKind {
    /// Returns `true` when multiple declarations of this kind under the same
    /// name merge into an [`OverloadSet`] rather than colliding or shadowing.
    #[must_use]
    pub const fn is_overloadable(self) -> bool {
        match self {
            Self::Func | Self::Method { .. } => true,
            Self::Prelude { is_func } => is_func,
            Self::Value
            | Self::Param
            | Self::Local
            | Self::Type
            | Self::TypeParam
            | Self::Struct
            | Self::Field { .. }
            | Self::Import { .. } => false,
        }
    }
}

/// Metadata for a single definition allocated in the resolver's definition arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DefInfo {
    /// Interned identifier name.
    pub name: SymId,
    /// Semantic kind of this definition.
    pub kind: DefKind,
    /// Visibility (`Public` or `Local`).
    pub visibility: Visibility,
    /// Compilation unit owning this definition.
    pub unit: UnitId,
    /// Enclosing lexical scope where this definition was introduced.
    pub scope: ScopeId,
    /// Source span of the declaration or binding site.
    pub span: Span,
    /// True when declared at unit top level (preserved across `@annot` wrappers).
    pub is_top: bool,
}

/// Lexical scope category.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ScopeKind {
    /// Root prelude scope shared across units.
    Prelude,
    /// Unit top-level scope.
    Unit,
    /// Function body scope (holds parameters).
    Function,
    /// Method body scope (holds parameters and allows `this`).
    Method,
    /// Nested `{ ... }` block scope.
    Block,
    /// Lambda expression scope.
    Lambda,
    /// `match` or `else` arm scope.
    MatchArm,
    /// `for` comprehension scope.
    ForLoop,
    /// `struct` type-parameter scope.
    Struct,
    /// `type` alias type-parameter scope.
    TypeAlias,
}

/// Single node in the lexical scope tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Scope {
    /// Parent lexical scope, or `None` for the root prelude scope.
    pub parent: Option<ScopeId>,
    /// Category of this scope.
    pub kind: ScopeKind,
    /// Unit owning this scope.
    pub unit: UnitId,
    /// Source span covering this scope.
    pub span: Span,
    /// Definitions directly declared in this scope in source order.
    pub defs: Vec<DefId>,
}

/// Canonical deduplicated set of overload candidates sharing a name.
///
/// Always retains every candidate arm so downstream typechecking and call-graph
/// construction never drop undecided overload edges.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct OverloadSet {
    /// Shared overload name.
    pub name: SymId,
    /// Sorted, deduplicated candidate definitions sharing chain storage.
    pub candidates: CandidateSlice,
}

/// Resolved target recorded for an expression, type, or pattern node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Resolution {
    /// Uniquely resolved definition handle.
    Single(DefId),
    /// Multi-candidate overload set preserving every candidate arm.
    Overload(OverloadSetId),
    /// UFCS method call `x.f(y)` referencing an interned [`OverloadSetId`].
    Ufcs {
        /// Method or function name written after `.`.
        method_name: SymId,
        /// Interned handle to the sorted, deduplicated candidate set.
        candidates: OverloadSetId,
    },
    /// Qualified unit prefix (`unit.item`).
    UnitQual(UnitId),
    /// Unresolved placeholder recorded alongside a [`ResolveError`].
    Error,
}

/// Deterministic typo suggestion computed via [`zed_intern::SpellingIndex`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypoSuggestion {
    /// Suggested symbol handle in scope.
    pub name: SymId,
    /// Edit distance (`1` for one-slip edit or case/underscore fold).
    pub distance: u8,
}

/// Structured errors detected during lexical, overload, or unit-import resolution.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ResolveError {
    /// Two declarations in the same scope share the same name (legacy `ScopeStack`).
    #[error("duplicate binding `{0:?}` in scope")]
    DuplicateBinding(SymId),
    /// Referenced a name that is not bound in any enclosing scope (legacy `ScopeStack`).
    #[error("unbound identifier `{0:?}`")]
    UnboundName(SymId),
    /// Detected a cycle in a legacy `SymId` module import map.
    #[error("cyclic unit imports detected involving `{0:?}`")]
    ImportCycle(SymId),
    /// Identifier could not be resolved in `namespace`, with deterministic typo suggestions.
    #[error("unresolved {namespace} name `{name:?}`")]
    UnresolvedName {
        /// Unresolved identifier symbol.
        name: SymId,
        /// Namespace in which lookup failed.
        namespace: Namespace,
        /// Source span of the reference.
        span: Span,
        /// Deterministic spelling suggestions ranked by `(distance, text)`.
        suggestions: Vec<TypoSuggestion>,
    },
    /// Conflicting non-overloadable definitions in the same lexical scope.
    #[error("duplicate {namespace} definition `{name:?}` in the same scope")]
    DuplicateDef {
        /// Conflicting symbol name.
        name: SymId,
        /// Namespace of the conflict.
        namespace: Namespace,
        /// Span of the first definition.
        first: Span,
        /// Span of the duplicate definition.
        second: Span,
    },
    /// Attempted to import or access a `local` (non-exported) item from another unit.
    #[error("item `{name:?}` in unit `{unit:?}` is `local` and cannot be imported")]
    PrivateItem {
        /// Private item name.
        name: SymId,
        /// Owning unit name.
        unit: SymId,
        /// Source span of the import or qualified access.
        span: Span,
    },
    /// Imported unit path does not exist in the unit graph.
    #[error("unknown imported unit `{path:?}`")]
    UnknownUnit {
        /// Dotted unit path segments.
        path: Vec<SymId>,
        /// Source span of the import declaration.
        span: Span,
    },
    /// Requested item does not exist in the target unit's public exports.
    #[error("unit `{unit:?}` has no exported item `{item:?}`")]
    UnknownImportItem {
        /// Target unit name.
        unit: SymId,
        /// Missing item name.
        item: SymId,
        /// Source span of the selective import or qualified reference.
        span: Span,
        /// Deterministic typo suggestions from the target unit's public exports.
        suggestions: Vec<TypoSuggestion>,
    },
    /// Unqualified name collides ambiguously across multiple imports.
    #[error("ambiguous name `{name:?}`")]
    AmbiguousName {
        /// Ambiguous symbol name.
        name: SymId,
        /// Source span of the conflicting import or reference.
        span: Span,
        /// Conflicting candidate definitions in deterministic order.
        candidates: Vec<DefId>,
    },
    /// Directed cycle detected in the multi-unit import graph.
    #[error("cyclic unit imports detected: {names:?}")]
    UnitImportCycle {
        /// Elementary directed cycle of unit handles `[u0, ..., uk, u0]`.
        cycle: Vec<UnitId>,
        /// Interned unit names corresponding to `cycle`.
        names: Vec<SymId>,
    },
    /// Unit imported another unit requiring a capability not granted to the importer.
    #[error("unit {unit} lacks required capability `{capability:?}`")]
    MissingCapability {
        /// Required capability symbol.
        capability: SymId,
        /// Importing unit missing the grant.
        unit: UnitId,
        /// Source span of the import declaration.
        span: Span,
    },
    /// `this` used outside a method declaration body.
    #[error("`this` may only be referenced inside a method body")]
    InvalidThis {
        /// Source span of the `this` expression.
        span: Span,
    },
    /// Block or `local` binding was never read in its scope (Invariant 18).
    #[error("unused binding `{name:?}`")]
    UnusedBinding {
        /// Unused binding symbol.
        name: SymId,
        /// Source span of the binding site.
        span: Span,
    },
}

impl ResolveError {
    /// Returns the primary source [`Span`] associated with this error.
    #[must_use]
    pub const fn span(&self) -> Span {
        match self {
            Self::DuplicateBinding(_) | Self::UnboundName(_) | Self::ImportCycle(_) => {
                Span::synthetic()
            }
            Self::UnresolvedName { span, .. }
            | Self::PrivateItem { span, .. }
            | Self::UnknownUnit { span, .. }
            | Self::UnknownImportItem { span, .. }
            | Self::AmbiguousName { span, .. }
            | Self::MissingCapability { span, .. }
            | Self::InvalidThis { span }
            | Self::UnusedBinding { span, .. } => *span,
            Self::DuplicateDef { second, .. } => *second,
            Self::UnitImportCycle { .. } => Span::synthetic(),
        }
    }

    /// Returns a stable deterministic sort key `(span, variant_rank, primary_sym)`
    /// for canonical diagnostic ordering.
    #[must_use]
    pub fn sort_key(&self) -> (Span, u8, u32) {
        let (rank, sym) = match self {
            Self::DuplicateBinding(s) => (0, s.0),
            Self::UnboundName(s) => (1, s.0),
            Self::ImportCycle(s) => (2, s.0),
            Self::UnresolvedName { name, .. } => (3, name.0),
            Self::DuplicateDef { name, .. } => (4, name.0),
            Self::PrivateItem { name, .. } => (5, name.0),
            Self::UnknownUnit { path, .. } => (6, path.first().map_or(u32::MAX, |s| s.0)),
            Self::UnknownImportItem { item, .. } => (7, item.0),
            Self::AmbiguousName { name, .. } => (8, name.0),
            Self::UnitImportCycle { names, .. } => (9, names.first().map_or(u32::MAX, |s| s.0)),
            Self::MissingCapability { capability, .. } => (10, capability.0),
            Self::InvalidThis { .. } => (11, 0),
            Self::UnusedBinding { name, .. } => (12, name.0),
        };
        (self.span(), rank, sym)
    }
}
