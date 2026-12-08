//! Declaration and block-statement AST nodes stored in [`super::AstArena`].

use zed_intern::SymId;
use zed_span::Span;

use super::gen_ast::{BoundaryItem, IndexKey, InitTarget};
use super::{CallArg, DeclId, ExprId, Param, TypeArg, TypeId};

/// Surface annotation `@checked`, `@ensure(x > 0)`, `@invariant(a <= b)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Annot {
    /// Annotation name without leading `@`.
    pub name: SymId,
    /// Optional parenthesized arguments.
    pub args: Vec<CallArg>,
    /// Whether parentheses were explicitly written (`@foo()` vs `@foo`).
    pub has_parens: bool,
    /// Span covering the annotation.
    pub span: Span,
}

/// Binding target in `a, b = expr;` or `_ = expr;`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindTarget {
    /// Named variable binder.
    Name(SymId),
    /// Discarded wildcard `_`.
    Wild,
}

/// Push target `m.stdout`, `main::out`, or keyed `x'[i + 1]` / `moves[t][p]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PushTarget {
    /// Dotted path segments (`m`, `stdout`).
    pub path: Vec<SymId>,
    /// Optional `::port` suffix.
    pub port: Option<SymId>,
    /// Optional chained `[key]` expressions (`syntax.peg:99-100`).
    pub keys: Vec<ExprId>,
}

/// Statement inside a block `{ ... }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    /// Local binding `[local] x = e;`, `[local] x: T = e;`, `[local] a, b = e;`, or `let x: T = e;`.
    Bind {
        /// Whether marked `local` (hides loop frame fields / step-locals per §4.1).
        local: bool,
        /// Bound targets.
        targets: Vec<BindTarget>,
        /// Optional declared type (for single-target typed binding).
        ty: Option<TypeId>,
        /// Initializer expression.
        value: ExprId,
    },
    /// Loop boundary / sentinel initializer `initial target = value [with carryForward];`.
    Initial {
        /// Initialized target (`x: T`, `x`, `pos, vel`, `walk::frames[-2].p`, `a[0]`).
        target: InitTarget,
        /// Sentinel / boundary value expression.
        value: ExprId,
        /// True when contextual `with carryForward` is attached (valid on unkeyed targets only).
        carry_forward: bool,
    },
    /// Pre-step loop/for guard `while cond;`.
    While(ExprId),
    /// Post-step loop/for guard `until cond;`.
    Until(ExprId),
    /// Deterministic loop/for checkpoint `break;`.
    Break,
    /// Indexed family definition `a[i in 0..<n] = expr [with a[-1] = 0];`.
    IndexedDef {
        /// Defined family name.
        name: SymId,
        /// One or more bracketed index keys.
        keys: Vec<IndexKey>,
        /// Element expression.
        value: ExprId,
        /// Optional `with` boundary items.
        boundaries: Vec<BoundaryItem>,
    },
    /// Explicit `return e1, e2;`.
    Return(Vec<ExprId>),
    /// Port or generation push `m.stdout <- expr;` or `x'[i + 1] <- expr;`.
    Push {
        /// Output port or keyed push target.
        target: PushTarget,
        /// Pushed value.
        value: ExprId,
    },
    /// Stream or port emission `emit expr;` or `emit port <- expr;` (`syntax.peg:75`).
    Emit {
        /// Optional output port target (`None` for bare `emit expr;`).
        target: Option<PushTarget>,
        /// Emitted value expression.
        value: ExprId,
    },
    /// Expression statement `expr;`.
    Expr(ExprId),
    /// Nested declaration inside a block.
    Decl(DeclId),
    /// Recovery placeholder emitted when a statement fails to parse.
    Error,
}

/// Type parameter on a `struct` or `type` declaration (`positional A` or `A`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TypeParamDecl {
    /// Preserves `positional` modifier.
    pub positional: bool,
    /// Type parameter name.
    pub name: SymId,
    /// Span covering the type parameter.
    pub span: Span,
}

/// Field entry inside a `struct` declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StructField {
    /// Typed field `[local] name: Type [= default]`.
    Typed {
        /// True when marked `local`.
        local: bool,
        /// Field name.
        name: SymId,
        /// Field type.
        ty: TypeId,
        /// Optional default value.
        default: Option<ExprId>,
        /// Span covering the field.
        span: Span,
    },
    /// Struct field import `import Base` or `import Pair(A, B)`.
    Import {
        /// Imported struct path.
        path: Vec<SymId>,
        /// Optional type arguments.
        args: Vec<TypeArg>,
        /// Span covering the import field.
        span: Span,
    },
}

/// Member entry inside an `interface` declaration (`syntax.peg:99-102`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InterfaceMember {
    /// Required field `name: Type`.
    Field {
        /// Field name.
        name: SymId,
        /// Field type.
        ty: TypeId,
        /// Span covering the field.
        span: Span,
    },
    /// Embedded interface import `import Path[(TypeArgs)]`.
    Import {
        /// Imported interface path.
        path: Vec<SymId>,
        /// Optional type arguments.
        args: Vec<TypeArg>,
        /// Span covering the import.
        span: Span,
    },
    /// Algebraic law `law name(params) = expr`.
    Law {
        /// Law name.
        name: SymId,
        /// Quantified law parameters.
        params: Vec<Param>,
        /// Boolean law predicate expression.
        body: ExprId,
        /// Span covering the law member.
        span: Span,
    },
}

/// Import selector form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ImportKind {
    /// Whole-unit import `import a.b [as alias];`.
    Unit {
        /// Optional qualifier alias.
        alias: Option<SymId>,
    },
    /// Selective import `import a.b.{x, y};`.
    Selective {
        /// Imported item names.
        names: Vec<SymId>,
    },
}

/// Single `input -> expected` case in a `test { ... }` table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TestCase {
    /// Input expression.
    pub input: ExprId,
    /// Expected result expression.
    pub expected: ExprId,
    /// Span covering the case.
    pub span: Span,
}

/// Top-level or nested declaration stored in [`super::AstArena`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Decl {
    /// Function declaration `[local] name(params) [-> ret_ty] (= expr; | { ... }) [test { ... }]`.
    Function {
        /// Whether marked `local`.
        local: bool,
        /// Function name.
        name: SymId,
        /// Parameters.
        params: Vec<Param>,
        /// Optional return type (`f(x: int) -> u8`).
        ret_ty: Option<TypeId>,
        /// Body expression (either equation expr or block expr).
        body: ExprId,
        /// Inline `test { ... }` rows.
        tests: Vec<TestCase>,
    },
    /// Method declaration `[local] Type.name[(params)] [-> ret_ty] (= expr; | { ... })`.
    Method {
        /// Whether marked `local`.
        local: bool,
        /// Receiver type name.
        receiver: SymId,
        /// Method name.
        name: SymId,
        /// Optional parameter list.
        params: Vec<Param>,
        /// Optional return type.
        ret_ty: Option<TypeId>,
        /// Method body expression.
        body: ExprId,
        /// Inline `test { ... }` rows.
        tests: Vec<TestCase>,
    },
    /// Struct declaration `[local] struct Name[(type_params)] { fields... }`.
    Struct {
        /// Whether marked `local`.
        local: bool,
        /// Struct name.
        name: SymId,
        /// Optional type parameters.
        type_params: Vec<TypeParamDecl>,
        /// Struct fields.
        fields: Vec<StructField>,
    },
    /// Type alias / union declaration `[local] type Name[(type_params)] = Type;`.
    TypeAlias {
        /// Whether marked `local`.
        local: bool,
        /// Type name.
        name: SymId,
        /// Optional type parameters.
        type_params: Vec<TypeParamDecl>,
        /// Underlying type expression.
        ty: TypeId,
    },
    /// Interface declaration `[local] interface Name[(type_params)] { members... }` (`syntax.peg:99`).
    Interface {
        /// Whether marked `local`.
        local: bool,
        /// Interface name.
        name: SymId,
        /// Optional type parameters.
        type_params: Vec<TypeParamDecl>,
        /// Interface members (fields, imports, and laws).
        members: Vec<InterfaceMember>,
    },
    /// Algebraic law declaration `[local] law Name(params) = expr (';' | proof { ... })` (`syntax.peg:103`).
    Law {
        /// Whether marked `local`.
        local: bool,
        /// Law name.
        name: SymId,
        /// Quantified law parameters.
        params: Vec<Param>,
        /// Boolean law predicate expression.
        body: ExprId,
        /// Optional inline `proof { ... }` witness block.
        proof: Option<ExprId>,
    },
    /// Proof declaration `[local] proof [Name[(params)]] { ... }` (`design/04-06 §4`).
    Proof {
        /// Whether marked `local`.
        local: bool,
        /// Optional proof name.
        name: Option<SymId>,
        /// Optional proof parameters.
        params: Vec<Param>,
        /// Proof body block expression.
        body: ExprId,
    },
    /// Import declaration `import path[. { names } | as alias] [@hash("...")];`.
    Import {
        /// Dotted unit path.
        path: Vec<SymId>,
        /// Whole-unit or selective form.
        kind: ImportKind,
        /// Optional `@hash("...")` pin literal.
        pin: Option<SymId>,
    },
    /// Top-level binding `[local] x [: T] = expr;`.
    Bind {
        /// Whether marked `local`.
        local: bool,
        /// Bound targets.
        targets: Vec<BindTarget>,
        /// Optional declared type.
        ty: Option<TypeId>,
        /// Initializer expression.
        value: ExprId,
    },
    /// Top-level or `local` indexed family definition `[local] a[i in 0..<n] = expr [with ...];`.
    IndexedDef {
        /// Whether marked `local`.
        local: bool,
        /// Defined family name.
        name: SymId,
        /// One or more bracketed index keys.
        keys: Vec<IndexKey>,
        /// Element expression.
        value: ExprId,
        /// Optional `with` boundary items.
        boundaries: Vec<BoundaryItem>,
    },
    /// Top-level push statement.
    Push {
        /// Output port target.
        target: PushTarget,
        /// Pushed expression.
        value: ExprId,
    },
    /// Annotated declaration `@checked @ensure(...) decl`.
    Annotated {
        /// Attached annotations in source order.
        annots: Vec<Annot>,
        /// Inner declaration.
        decl: DeclId,
    },
    /// Standalone unit annotation `@annot;`.
    UnitAnnot(Annot),
    /// Type signature declaration `[local] name: Type;`.
    Signature {
        /// Whether marked `local`.
        local: bool,
        /// Declared item name.
        name: SymId,
        /// Declared type.
        ty: TypeId,
    },
    /// Top-level expression statement.
    Expr(ExprId),
    /// Recovery placeholder for a malformed declaration.
    Error,
}
