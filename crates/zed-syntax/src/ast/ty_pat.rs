//! Surface type and pattern AST nodes stored in [`super::AstArena`].

use zed_intern::SymId;
use zed_span::Span;

use super::{CallArg, ExprId, PatId, RangeKind, TypeId};

/// Named field inside a record type `{ x: int, y: f64 }`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TypeField {
    /// Field name.
    pub name: SymId,
    /// Field type handle.
    pub ty: TypeId,
    /// Span covering the field.
    pub span: Span,
}

/// Parameter inside an arrow type `(positional x: int, f64) -> bool`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArrowParam {
    /// Whether marked `positional`.
    pub positional: bool,
    /// Optional parameter label.
    pub name: Option<SymId>,
    /// Parameter type handle.
    pub ty: TypeId,
}

/// Type argument in a type application `Cell(X: int)` or `Box(int)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TypeArg {
    /// Optional parameter name.
    pub name: Option<SymId>,
    /// Argument type handle.
    pub ty: TypeId,
}

/// Dimension specifier inside a fixed-shape array type `[T; 2]` or `[f64; m: 3, n: _]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShapeDim {
    /// Optional dimension label (`m:` in `[f64; m: 3]`).
    pub name: Option<SymId>,
    /// Dimension extent expression (`None` for wildcard `_`).
    pub extent: Option<ExprId>,
    /// Span covering the dimension specifier.
    pub span: Span,
}

/// Type variable bound inside a `TypeBounds` trailer (`T for A in U, B in V`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TypeBound {
    /// Bound type variable name.
    pub name: SymId,
    /// Upper/domain bound type (`TypeUnion`).
    pub bound: TypeId,
    /// Span covering `Name 'in' TypeUnion`.
    pub span: Span,
}

/// Type facet clause attached to a type (`T with facet(args...)`, `syntax.peg:285`, `L7`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeFacet {
    /// Facet name (`reducer`, `units`, `taint`, `bound`, ...).
    pub facet: SymId,
    /// Facet call argument list.
    pub args: Vec<CallArg>,
    /// Span covering `'with' FacetCall`.
    pub span: Span,
}

/// Surface type expression stored in [`super::AstArena`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Type {
    /// Named or qualified type path (`int`, `geo.Point`).
    Name(Vec<SymId>),
    /// Applied generic type (`Box(int)`, `Cell(X: int)`).
    Apply {
        /// Type constructor path.
        path: Vec<SymId>,
        /// Type arguments.
        args: Vec<TypeArg>,
    },
    /// Bare atom singleton type `#ok`.
    Atom(SymId),
    /// Atom with payload type `#err(String)`.
    AtomApply {
        /// Atom name.
        name: SymId,
        /// Payload type arguments.
        args: Vec<TypeArg>,
    },
    /// Wildcard atom type `#_`.
    AnyAtom,
    /// Inferred wildcard type `_`.
    Infer,
    /// Signed integer literal singleton type (`0`, `-1`).
    LitInt {
        /// True when preceded by `-`.
        neg: bool,
        /// Interned literal text.
        text: SymId,
    },
    /// Signed rational literal singleton type (`0.5r`, `-1r`).
    LitRat {
        /// True when preceded by `-`.
        neg: bool,
        /// Interned literal text.
        text: SymId,
    },
    /// Signed float literal singleton type (`1.5`, `-0.0f32`).
    LitFloat {
        /// True when preceded by `-`.
        neg: bool,
        /// Interned literal text.
        text: SymId,
    },
    /// Boolean literal singleton type.
    LitBool(bool),
    /// String literal singleton type.
    LitString(SymId),
    /// Range refinement type `int[0..=255]`, `int[0..<n]`, `int[_..=10]`.
    Range {
        /// Base type (`int`, `f64`, etc.).
        base: TypeId,
        /// Lower bound expression (`None` for `_`).
        low: Option<ExprId>,
        /// Range bound exclusivity.
        kind: RangeKind,
        /// Upper bound expression (`None` for `_` or open `..`).
        high: Option<ExprId>,
    },
    /// Array type `[T]`.
    Array(TypeId),
    /// Tuple type `()`, `(A, B)`.
    Tuple(Vec<TypeId>),
    /// Record type `{ x: int, y: int }`.
    Record(Vec<TypeField>),
    /// Type negation `!T`.
    Not(TypeId),
    /// Type intersection `A & B`.
    And(Vec<TypeId>),
    /// Type union `A | B`.
    Or(Vec<TypeId>),
    /// Type difference `A \ B`.
    Diff {
        /// Left type.
        base: TypeId,
        /// Subtracted type.
        without: TypeId,
    },
    /// Function type `(A, B) -> C` or `A ->? B`.
    Arrow {
        /// Parameter list.
        params: Vec<ArrowParam>,
        /// True for partial arrow `->?`.
        partial: bool,
        /// Return type.
        ret: TypeId,
    },
    /// Recovery placeholder emitted when type parsing fails.
    Error,
}

/// Named field pattern inside a record, constructor, or atom pattern.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PatField {
    /// Field name.
    pub name: SymId,
    /// Optional sub-pattern (`None` for shorthand `name:`).
    pub pat: Option<PatId>,
    /// Span covering the field pattern.
    pub span: Span,
}

/// Surface pattern stored in [`super::AstArena`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Pat {
    /// Wildcard `_`.
    Wild,
    /// Variable binding `x`.
    Name(SymId),
    /// Boolean literal pattern.
    Bool(bool),
    /// Signed integer literal pattern.
    Int {
        /// True when negated.
        neg: bool,
        /// Interned digits.
        text: SymId,
    },
    /// Signed rational literal pattern.
    Rat {
        /// True when negated.
        neg: bool,
        /// Interned digits.
        text: SymId,
    },
    /// Signed float literal pattern.
    Float {
        /// True when negated.
        neg: bool,
        /// Interned digits.
        text: SymId,
    },
    /// String literal pattern.
    String(SymId),
    /// Atom pattern `#ok`, `#err(msg)`, `#syntaxError(pos: p)`.
    Atom {
        /// Atom tag name.
        name: SymId,
        /// Named payload fields.
        fields: Vec<PatField>,
        /// Positional payload patterns.
        positional: Vec<PatId>,
    },
    /// Struct/constructor pattern `Point(x: a, y:)`.
    Ctor {
        /// Constructor path.
        path: Vec<SymId>,
        /// Field patterns.
        fields: Vec<PatField>,
    },
    /// Tuple pattern `(a, b)`.
    Tuple(Vec<PatId>),
    /// List pattern `[a, b, ..rest]`.
    List {
        /// Fixed prefix patterns.
        items: Vec<PatId>,
        /// Optional `..rest` binder.
        rest: Option<SymId>,
    },
    /// Record pattern `{ x: p, y: }`.
    Record(Vec<PatField>),
    /// Parenthesized or-pattern `(p1 | p2)`.
    Or(Vec<PatId>),
    /// Type test pattern `(n is T)` or `(is T)`.
    Is {
        /// Optional bound name.
        binder: Option<SymId>,
        /// Matched type.
        ty: TypeId,
    },
    /// Range pattern `(0..=9)` or `(0..<10)` or `(0..)`.
    Range {
        /// Lower bound literal pattern.
        low: PatId,
        /// Range exclusivity.
        kind: RangeKind,
        /// Optional upper bound literal pattern.
        high: Option<PatId>,
    },
    /// Recovery placeholder emitted when pattern parsing fails.
    Error,
}
