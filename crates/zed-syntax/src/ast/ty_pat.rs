//! Surface type and pattern AST nodes stored in [`super::AstArena`].

use zed_intern::SymId;
use zed_span::Span;

use super::{AstArena, CallArg, ExprId, PatId, RangeKind, TypeId, insert_sorted_kv};

/// Comparison operator permitted inside bracket type refinements
/// (`f64[> 0.0]`, `int[<= 5]`, `int[x <= 5]`, `Utf8String[len > 0]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RefineCmpOp {
    /// Strict less-than (`<`).
    Lt,
    /// Less-or-equal (`<=`).
    Le,
    /// Strict greater-than (`>`).
    Gt,
    /// Greater-or-equal (`>=`).
    Ge,
    /// Equality (`==`).
    Eq,
}

impl RefineCmpOp {
    /// Returns the canonical surface operator lexeme.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
            Self::Eq => "==",
        }
    }
}

/// Dedicated semantic IEEE-754 floating-point class refinement (`f64[finite]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FloatClass {
    /// Finite IEEE-754 values (excludes `NaN`, `-Inf`, and `+Inf`).
    Finite,
}

impl FloatClass {
    /// Returns the canonical surface class keyword.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Finite => "finite",
        }
    }
}

/// Closed vocabulary of bracket refinement measure keywords (`design/04-01 §1.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RefineMeasure {
    /// Sequence/string/bytes length (`len`).
    Len,
    /// Set/map cardinality (`card`).
    Card,
    /// Rational numerator (`num`).
    Num,
    /// Rational denominator (`den`).
    Den,
}

impl RefineMeasure {
    /// Recognizes one of the closed bracket measure keywords.
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "len" => Some(Self::Len),
            "card" => Some(Self::Card),
            "num" => Some(Self::Num),
            "den" => Some(Self::Den),
            _ => None,
        }
    }

    /// Returns the canonical surface measure keyword.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Len => "len",
            Self::Card => "card",
            Self::Num => "num",
            Self::Den => "den",
        }
    }
}

/// Range or comparison constraint paired with a [`RefineMeasure`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MeasureConstraint {
    /// Range bound (`len 1..=80`, `num 0..`).
    Range {
        /// Optional lower bound expression (`None` for `_`).
        low: Option<ExprId>,
        /// Range exclusivity.
        kind: RangeKind,
        /// Optional upper bound expression (`None` for `_` or open `..`).
        high: Option<ExprId>,
    },
    /// Comparison bound (`len > 0`, `den <= 16`).
    Cmp {
        /// Comparison operator.
        op: RefineCmpOp,
        /// Bound expression.
        rhs: ExprId,
    },
}

/// Single semantic item inside a bracket refinement group `T[r1, r2, ...]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BracketRefineItem {
    /// Open or named-binder comparison bound (`f64[> 0.0]`, `int[x <= 5]`).
    Cmp {
        /// Optional value binder (`x` in `int[x <= 5]`).
        binder: Option<SymId>,
        /// Comparison operator.
        op: RefineCmpOp,
        /// Bound expression.
        rhs: ExprId,
        /// Source span of the item.
        span: Span,
    },
    /// Semantic float-class refinement (`f64[finite]`, `f32[finite]`).
    FloatClass {
        /// Float class keyword.
        class: FloatClass,
        /// Source span of the item.
        span: Span,
    },
    /// Closed-vocabulary measure refinement (`Utf8String[len 1..=80]`, `rat[num 0.., den 1..=16]`).
    Measure {
        /// Measure keyword (`len`, `card`, `num`, `den`).
        measure: RefineMeasure,
        /// Paired range or comparison constraint.
        constraint: MeasureConstraint,
        /// Source span of the item.
        span: Span,
    },
    /// Plain numeric range item when mixed into a semantic bracket refinement group.
    Range {
        /// Optional lower bound expression.
        low: Option<ExprId>,
        /// Range exclusivity.
        kind: RangeKind,
        /// Optional upper bound expression.
        high: Option<ExprId>,
        /// Source span of the item.
        span: Span,
    },
    /// Unrecognized bare identifier inside `[...]` diagnosed during checking.
    UnknownWord {
        /// Interned unknown word.
        name: SymId,
        /// Source span of the identifier.
        span: Span,
    },
}

/// Predicate refinement attached to a type: `(s: Utf8String where !s.contains("\n"))`
/// or `T where pred`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TypeWhereRefine {
    /// Bound value name (`Some(s)` for parenthesized `(s: T where p)`).
    pub binder: Option<SymId>,
    /// Predicate expression checked as `bool`.
    pub pred: ExprId,
    /// Full span covering the refinement.
    pub span: Span,
}

/// Compact side tables on [`AstArena`] storing semantic bracket and `where`
/// refinements without disturbing downstream `Type` enum exhaustiveness.
#[derive(Clone, Debug, Default)]
pub(crate) struct TypeRefineTables {
    bracket_groups: Vec<(TypeId, Vec<Vec<BracketRefineItem>>)>,
    where_refines: Vec<(TypeId, Vec<TypeWhereRefine>)>,
}

impl TypeRefineTables {
    pub(crate) const fn new() -> Self {
        Self {
            bracket_groups: Vec::new(),
            where_refines: Vec::new(),
        }
    }
}

impl AstArena {
    /// Updates the recorded source span of a [`Type`] node (used when postfix
    /// or enclosing refinement syntax extends a base type).
    pub fn set_type_span(&mut self, id: TypeId, span: Span) {
        if let Some(slot) = self.type_spans.get_mut(id.0 as usize) {
            *slot = span;
        }
    }

    /// Appends a bracket refinement group (`[...]`) onto `id`.
    pub fn push_type_bracket_refine(&mut self, id: TypeId, items: Vec<BracketRefineItem>) {
        if let Ok(idx) = self
            .type_refines
            .bracket_groups
            .binary_search_by_key(&id, |&(tid, _)| tid)
        {
            self.type_refines.bracket_groups[idx].1.push(items);
        } else {
            insert_sorted_kv(&mut self.type_refines.bracket_groups, id, vec![items]);
        }
    }

    /// Returns all bracket refinement groups attached to `id`, in source order.
    #[must_use]
    pub fn type_bracket_refines(&self, id: TypeId) -> Option<&[Vec<BracketRefineItem>]> {
        self.type_refines
            .bracket_groups
            .binary_search_by_key(&id, |&(tid, _)| tid)
            .ok()
            .map(|idx| self.type_refines.bracket_groups[idx].1.as_slice())
    }

    /// Appends a `where` predicate refinement onto `id` (innermost first).
    pub fn push_type_where_refine(&mut self, id: TypeId, refine: TypeWhereRefine) {
        if let Ok(idx) = self
            .type_refines
            .where_refines
            .binary_search_by_key(&id, |&(tid, _)| tid)
        {
            self.type_refines.where_refines[idx].1.push(refine);
        } else {
            insert_sorted_kv(&mut self.type_refines.where_refines, id, vec![refine]);
        }
    }

    /// Returns all `where` predicate refinements attached to `id` (innermost first).
    #[must_use]
    pub fn type_where_refines(&self, id: TypeId) -> Option<&[TypeWhereRefine]> {
        self.type_refines
            .where_refines
            .binary_search_by_key(&id, |&(tid, _)| tid)
            .ok()
            .map(|idx| self.type_refines.where_refines[idx].1.as_slice())
    }
}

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

/// Parameter inside an arrow type (`(x: int, y: f64) -> bool` or `(int, f64) -> bool`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArrowParam {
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
    /// Typed hole `?` in type position (`syntax.peg:417`, `design/04-01 §1.1`).
    Hole,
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
    /// First-class bijective map type `K <-> V`.
    BiMap {
        /// Key domain type.
        key: TypeId,
        /// Value codomain type.
        val: TypeId,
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
