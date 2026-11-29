//! Declaration and block-statement AST nodes stored in [`super::AstArena`].

use zed_intern::SymId;
use zed_span::Span;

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

/// Push target `m.stdout` or `main::out`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PushTarget {
    /// Dotted path segments (`m`, `stdout`).
    pub path: Vec<SymId>,
    /// Optional `::port` suffix.
    pub port: Option<SymId>,
}

/// Statement inside a block `{ ... }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    /// Local binding `x = e;`, `x: T = e;`, `a, b = e;`, or `let x: T = e;`.
    Bind {
        /// Bound targets.
        targets: Vec<BindTarget>,
        /// Optional declared type (for single-target typed binding).
        ty: Option<TypeId>,
        /// Initializer expression.
        value: ExprId,
    },
    /// Explicit `return e1, e2;`.
    Return(Vec<ExprId>),
    /// Port push `m.stdout <- expr;`.
    Push {
        /// Output port target.
        target: PushTarget,
        /// Pushed value.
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
