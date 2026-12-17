//! Expression AST nodes and operator enums stored in [`super::AstArena`].

use zed_intern::SymId;
use zed_span::Span;

use super::{Annot, BindTarget, ExprId, PatId, RemapClause, StmtId, TypeId};

/// Unary prefix operator.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnaryOp {
    /// `-`
    Neg,
    /// `!`
    Not,
}

/// Binary operator on expressions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp {
    /// `||`
    Or,
    /// `&&`
    And,
    /// `|||` (operator function)
    ParOr,
    /// `&&&` (operator function)
    ParAnd,
    /// `==`
    Eq,
    /// `!=`
    Ne,
    /// `<`
    Lt,
    /// `<=`
    Le,
    /// `>`
    Gt,
    /// `>=`
    Ge,
    /// `in`
    In,
    /// `not in`
    NotIn,
    /// `><`
    Reduce,
    /// `+`
    Add,
    /// `-`
    Sub,
    /// `++`
    Concat,
    /// `*`
    Mul,
    /// `/`
    Div,
    /// `div`
    IntDiv,
    /// `mod`
    Mod,
    /// `^`
    Pow,
}

impl BinOp {
    /// Returns the canonical Zed source spelling of this operator.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Or => "||",
            Self::And => "&&",
            Self::ParOr => "|||",
            Self::ParAnd => "&&&",
            Self::Eq => "==",
            Self::Ne => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
            Self::In => "in",
            Self::NotIn => "not in",
            Self::Reduce => "><",
            Self::Add => "+",
            Self::Sub => "-",
            Self::Concat => "++",
            Self::Mul => "*",
            Self::Div => "/",
            Self::IntDiv => "div",
            Self::Mod => "mod",
            Self::Pow => "^",
        }
    }
}
/// Parallel short-circuit boolean operator (`&&&` or `|||`, `design/03-02 §2.6`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ParBoolOp {
    /// Parallel logical AND (`&&&`).
    And,
    /// Parallel logical OR (`|||`).
    Or,
}
impl ParBoolOp {
    /// Returns the canonical ASCII spelling of this parallel boolean operator.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::And => "&&&",
            Self::Or => "|||",
        }
    }
    /// Returns the corresponding sequential boolean operator spelling (`&&` or `||`).
    #[must_use]
    pub const fn seq_str(self) -> &'static str {
        match self {
            Self::And => "&&",
            Self::Or => "||",
        }
    }
}
/// Range endpoint exclusivity.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RangeKind {
    /// Half-open `a..<b`.
    Below,
    /// Closed `a..=b`.
    Through,
    /// Open upper bound `a..`.
    Open,
}
impl RangeKind {
    /// Returns the canonical range operator spelling.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Below => "..<",
            Self::Through => "..=",
            Self::Open => "..",
        }
    }
}
/// Sort-key direction modifier on a positional call argument (`asc`/`desc`, `syntax.peg:194`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SortDir {
    /// Ascending sort order (`asc` / `asc expr`).
    Asc,
    /// Descending sort order (`desc` / `desc expr`).
    Desc,
}
impl SortDir {
    /// Returns the canonical Zed source spelling of this sort direction.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Asc => "asc",
            Self::Desc => "desc",
        }
    }
}
/// Positional, named, or trailing rest (`...`) argument in a call expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CallArg {
    /// Optional argument label (`name: value` or shorthand `name:`).
    pub label: Option<SymId>,
    /// Argument expression (`None` for `name:` shorthand, bare `asc`/`desc`, or `...`).
    pub value: Option<ExprId>,
    /// Span covering the argument.
    pub span: Span,
}
impl CallArg {
    /// Returns `true` when this argument carries neither a label nor a value expression.
    #[must_use]
    pub const fn is_rest(&self) -> bool {
        self.label.is_none() && self.value.is_none()
    }
}

/// Field entry inside a record display `{ x: 1, y: }`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecordField {
    /// Field name.
    pub name: SymId,
    /// Field value expression (`None` for punned `name:`).
    pub value: Option<ExprId>,
    /// Span covering the entry.
    pub span: Span,
}

/// Collection or empty morphism display literal (`{}`, `{ 1, 2 }`, `{ k -> v }`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DisplayExpr {
    /// Empty morphism display `{}`.
    Empty,
    /// Set display `{ e1, e2, ... }`.
    Set(Vec<ExprId>),
    /// Map display `{ k1 -> v1, k2 -> v2, ... }`.
    Map(Vec<(ExprId, ExprId)>),
    /// Bijective map display `{ k1 <-> v1, k2 <-> v2, ... }`.
    BiMap(Vec<(ExprId, ExprId)>),
}

/// Field update entry inside `base with { path = value }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldUpdate {
    /// Dotted field path (`x` or `c.x`).
    pub path: Vec<SymId>,
    /// Replacement expression.
    pub value: ExprId,
    /// Span covering the update.
    pub span: Span,
}

/// Single `else` failure handler tail attached to an expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ElseArm {
    /// Failure-atom pattern (`None` only on error-recovered bare `else`).
    pub pat: Option<PatId>,
    /// Fallback expression.
    pub body: ExprId,
    /// Span covering this `else` tail.
    pub span: Span,
}

/// Single arm of a `match` expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MatchArm {
    /// Arm pattern.
    pub pat: PatId,
    /// Optional `where` guard expression.
    pub guard: Option<ExprId>,
    /// Arm body expression.
    pub body: ExprId,
    /// Span covering the arm.
    pub span: Span,
}

/// Single generator clause inside a `for` comprehension (`i -> d in xs` or `x in 1..=n`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ForGen {
    /// One or more key/value binders separated by `->`.
    pub binders: Vec<BindTarget>,
    /// Source collection/range expression.
    pub iter: ExprId,
    /// Span covering the generator.
    pub span: Span,
}

/// Function or lambda parameter declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Param {
    /// Parameter name.
    pub name: SymId,
    /// Optional type annotation.
    pub ty: Option<TypeId>,
    /// Optional default expression.
    pub default: Option<ExprId>,
    /// Span covering the parameter.
    pub span: Span,
}

/// Single segment inside an interpolated string literal (`"a${e1}b"`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StringPart {
    /// Decoded literal text segment (after canonical triple-string dedent and escape decoding).
    Literal(SymId),
    /// Parsed interpolation hole expression (`${expr}`) preserving original source spans.
    Hole(ExprId),
}

/// Surface expression stored in [`super::AstArena`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    /// Integer literal stored as interned lexeme text.
    Int(SymId),
    /// Exact rational literal stored as interned lexeme text (`3r`, `0.5r`).
    Rat(SymId),
    /// Floating-point literal stored as interned lexeme text (`1.5f32`).
    Float(SymId),
    /// String literal stored as interned raw token text.
    String(SymId),
    /// Interpolated string literal retaining raw token spelling for formatting
    /// alongside decoded literal segments and parsed hole expressions (`design/02-01 §6.4`).
    StringInterp {
        /// Original raw token spelling for lossless formatting round-trip.
        raw: SymId,
        /// Ordered literal and hole segments (`>= 1` hole).
        parts: Vec<StringPart>,
    },
    /// Boolean literal.
    Bool(bool),
    /// Identifier reference.
    Name(SymId),
    /// Receiver keyword `this`.
    This,
    /// Atom literal `#name`.
    Atom(SymId),
    /// Prefix unary expression (`-x`, `!flag`).
    Unary {
        /// Prefix operator.
        op: UnaryOp,
        /// Operand expression handle.
        operand: ExprId,
    },
    /// Binary expression (`lhs op rhs`).
    Binary {
        /// Binary operator.
        op: BinOp,
        /// Left operand handle.
        lhs: ExprId,
        /// Right operand handle.
        rhs: ExprId,
    },
    /// Type test `expr is [not] ty`.
    Is {
        /// Tested expression.
        expr: ExprId,
        /// True for `is not`.
        negated: bool,
        /// Target type.
        ty: TypeId,
    },
    /// Range expression `start..<end`, `start..=end`, or `start..`.
    Range {
        /// Lower bound expression.
        start: ExprId,
        /// Exclusivity kind.
        kind: RangeKind,
        /// Upper bound expression (`None` for open `start..`).
        end: Option<ExprId>,
    },
    /// Function call `callee(args...)`.
    Call {
        /// Called expression.
        callee: ExprId,
        /// Call arguments.
        args: Vec<CallArg>,
    },
    /// Dedicated infix call `lhs ~op~ rhs` (never a boolean flag on `Call`).
    InfixCall {
        /// Infix function name.
        op: SymId,
        /// Left operand.
        lhs: ExprId,
        /// Right operand.
        rhs: ExprId,
    },
    /// UFCS method call `receiver.method(args...)`.
    MethodCall {
        /// Receiver expression.
        receiver: ExprId,
        /// Method name.
        method: SymId,
        /// Arguments after receiver.
        args: Vec<CallArg>,
    },
    /// Mutating generation method call `x*.m(...)`, `p.field*.m(...)`, `grid[i]*.relax()`.
    MutMethodCall {
        /// Receiver expression.
        receiver: ExprId,
        /// Method name.
        method: SymId,
        /// Call arguments.
        args: Vec<CallArg>,
    },
    /// Field access `receiver.field`.
    Field {
        /// Receiver expression.
        receiver: ExprId,
        /// Field name.
        field: SymId,
    },
    /// Safe field access `receiver?.field`.
    SafeField {
        /// Receiver expression.
        receiver: ExprId,
        /// Field name.
        field: SymId,
    },
    /// Facet/introspection read `receiver::facet`.
    ReadFacet {
        /// Receiver expression.
        receiver: ExprId,
        /// Facet name.
        facet: SymId,
    },
    /// Indexing expression `receiver[index]`.
    Index {
        /// Indexed expression.
        receiver: ExprId,
        /// Index expression.
        index: ExprId,
    },
    /// Tuple expression `()`, `(a,)`, `(a, b)`.
    Tuple(Vec<ExprId>),
    /// Array literal `[a, b, c]`.
    Array(Vec<ExprId>),
    /// Record display `{ x: 1, y: 2 }`.
    Record(Vec<RecordField>),
    /// Collection or empty morphism display (`{}`, `{ 1, 2 }`, `{ "a" -> 1 }`).
    Display(DisplayExpr),
    /// Block `{ stmt; ... tail? }`.
    Block {
        /// Statements in source order.
        stmts: Vec<StmtId>,
        /// Optional trailing result expression.
        tail: Option<ExprId>,
    },
    /// Lambda expression `x -> body` or `(a, b) -> body`.
    Lambda {
        /// Lambda parameters.
        params: Vec<Param>,
        /// Lambda body.
        body: ExprId,
    },
    /// Conditional `if cond { ... } else { ... }`.
    If {
        /// Condition expression.
        cond: ExprId,
        /// Then branch expression (block).
        then_branch: ExprId,
        /// Optional else branch (`If` or `Block`).
        else_branch: Option<ExprId>,
    },
    /// Failure handling chain `expr else #atom -> fallback ...`.
    Else {
        /// Fallible base expression.
        expr: ExprId,
        /// Chained `else` handler arms.
        arms: Vec<ElseArm>,
    },
    /// Pattern match `match scrutinee { arms... }`.
    Match {
        /// Matched expression.
        scrutinee: ExprId,
        /// Match arms.
        arms: Vec<MatchArm>,
    },
    /// Functional struct update `base with { field = value, ... }`.
    With {
        /// Base value expression.
        base: ExprId,
        /// Field updates.
        updates: Vec<FieldUpdate>,
    },
    /// Facet modifier `base with bound(4)` or `base with reducer((+))` (`syntax.peg:146`).
    WithFacet {
        /// Base value or facet expression.
        base: ExprId,
        /// Facet modifier name.
        facet: SymId,
        /// Facet call arguments.
        args: Vec<CallArg>,
    },
    /// Facet/unit removal `base without units("m")` or `base without taint` (`syntax.peg:195`).
    Without {
        /// Base value expression.
        base: ExprId,
        /// Removed facet name.
        facet: SymId,
        /// Optional parenthesized facet arguments (`None` for bare `without facet`).
        args: Option<Vec<CallArg>>,
    },
    /// Comprehension `for x in xs, y -> z in ys [where guard] { body }`.
    For {
        /// One or more generator clauses.
        gens: Vec<ForGen>,
        /// Optional `where` filter guard.
        guard: Option<ExprId>,
        /// Loop body block expression.
        body: ExprId,
    },
    /// Generation loop `loop { ... }` or `loop t { ... }` (`syntax.peg:236`).
    Loop {
        /// Optional explicit step index variable `t`.
        step_var: Option<SymId>,
        /// Loop body block expression.
        body: ExprId,
    },
    /// Flat N-ary parallel short-circuit boolean expression (`a &&& b &&& c` or `a ||| b ||| c`).
    ParBool {
        /// Parallel operator (`&&&` or `|||`).
        op: ParBoolOp,
        /// Flat ordered list of operands (`len >= 2`).
        operands: Vec<ExprId>,
    },
    /// Annotated prefix expression (`@after(x) readPort()`, `@after(y) (a &&& b)`).
    Annotated {
        /// Leading annotations applied to `expr`.
        annots: Vec<Annot>,
        /// Annotated expression.
        expr: ExprId,
    },
    /// Calculus-register collection remap `m as k1 -> k2 -> v into e1 -> e2 -> v' [>< op]`.
    Remap(RemapClause),
    /// Operator-as-function value such as `(+)`, `(*)`, `(==)`.
    OpFunc(BinOp),
    /// Typed expression hole `?` (`syntax.peg:266`, `design/04-01 §1.1`).
    Hole,
    /// Recovery placeholder emitted when expression parsing fails.
    Error,
}
