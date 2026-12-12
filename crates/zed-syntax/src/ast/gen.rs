//! Generation, loop, indexed-definition, and `initial` AST nodes plus
//! structural loop syntax summary types for `zed-syntax`.

use zed_intern::{Interner, SymId};
use zed_span::Span;

use super::{AstArena, Expr, ExprId, StmtId, TypeId};

pub use super::gen_walk::{analyze_loop_body_syntax, analyze_loop_syntax};

/// Index key inside `a[i in 0..<n]`, `a[-1]`, or `walk::frames[i in -k..<-1].x`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IndexKey {
    /// Quantified key `name in iter`.
    Bound {
        /// Bound index variable name.
        name: SymId,
        /// Domain/range expression.
        iter: ExprId,
        /// Span covering `name in iter`.
        span: Span,
    },
    /// Point expression key (e.g. `0`, `-1`, `t - 2`).
    Expr {
        /// Key expression.
        expr: ExprId,
        /// Span covering the key expression.
        span: Span,
    },
}

impl IndexKey {
    /// Returns the source [`Span`] covering this index key.
    #[must_use]
    pub const fn span(self) -> Span {
        match self {
            Self::Bound { span, .. } | Self::Expr { span, .. } => span,
        }
    }
}

/// Boundary clause item `name[k1][k2]... = value` attached to an indexed definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryItem {
    /// Target family name.
    pub name: SymId,
    /// One or more bracketed index keys.
    pub keys: Vec<IndexKey>,
    /// Boundary value expression.
    pub value: ExprId,
    /// Span covering the boundary item.
    pub span: Span,
}

/// Target of an `initial` statement inside a `loop` body (`design/03-04 §4.1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InitTarget {
    /// Typed scalar/state initializer `initial x: T = e;`.
    Typed {
        /// Variable name.
        name: SymId,
        /// Declared type.
        ty: TypeId,
    },
    /// One or more untyped variable names `initial x = e;` or `initial pos, vel = (p0, v0);`.
    Names(Vec<SymId>),
    /// Deeper negative-frame boundary `initial walk::frames[-2].p = -1;` or
    /// ranged `initial walk::frames[i in -k..<-1].x = f(i);`.
    FrameBoundary {
        /// Enclosing loop binding name (e.g. `walk`).
        loop_name: SymId,
        /// Facet name (canonically `frames`).
        facet: SymId,
        /// One or more bracketed frame index keys.
        keys: Vec<IndexKey>,
        /// Generation variable field name (e.g. `p`).
        field: SymId,
    },
    /// Indexed boundary `initial a[0] = e;` or `initial u[0][i in 0..<n] = init[i];`.
    Indexed {
        /// Target variable name.
        name: SymId,
        /// One or more bracketed index keys.
        keys: Vec<IndexKey>,
    },
}

impl InitTarget {
    /// Returns `true` when this target is unkeyed (`Typed` or `Names`) and may
    /// carry `with carryForward`.
    #[must_use]
    pub const fn is_unkeyed(&self) -> bool {
        matches!(self, Self::Typed { .. } | Self::Names(_))
    }

    /// Returns `true` when this target is keyed (`FrameBoundary` or `Indexed`).
    #[must_use]
    pub const fn is_keyed(&self) -> bool {
        !self.is_unkeyed()
    }
}

/// Returns the unprimed base spelling of `sym` if it ends with `'` and has a
/// non-empty base, without allocating or mutating the interner.
#[must_use]
pub fn primed_base_name(interner: &Interner, sym: SymId) -> Option<&str> {
    let name = interner.resolve(sym)?;
    let base = name.strip_suffix('\'')?;
    (!base.is_empty()).then_some(base)
}

/// Strips a trailing `'` from a primed identifier `x'` and returns the already
/// interned base symbol `x` from `interner`, if present.
///
/// Returns `None` when `sym` is not primed or when the unprimed base name has
/// not been interned yet; pair with [`primed_base_name`] when checking primed
/// identifiers whose base was never mentioned.
#[must_use]
pub fn is_primed_name(interner: &Interner, sym: SymId) -> Option<SymId> {
    let base = primed_base_name(interner, sym)?;
    interner.get(base)
}

/// Extracts the root variable symbol targeted by a mutating call receiver such as
/// `x`, `p.field`, or `grid[i]` in `O(chain)` iterative steps.
#[must_use]
pub fn extract_mut_root_var(arena: &AstArena, mut receiver: ExprId) -> Option<SymId> {
    loop {
        match arena.expr(receiver) {
            Some(Expr::Name(sym)) => return Some(*sym),
            Some(
                Expr::Field { receiver: r, .. }
                | Expr::SafeField { receiver: r, .. }
                | Expr::Index { receiver: r, .. },
            ) => receiver = *r,
            _ => return None,
        }
    }
}

/// Form of the loop expression inspected by [`analyze_loop_syntax`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoopKind {
    /// `loop { ... }` or `loop t { ... }`.
    Loop {
        /// Optional explicit step index variable `t`.
        step_var: Option<SymId>,
    },
    /// `for ... { ... }` comprehension / loop with optional stops.
    For,
}

/// Syntactic mechanism by which a generation variable is updated in a step.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GenVarUpdateKind {
    /// Primed binding `x' = expr;` or indexed primed definition `x'[...] = expr;`.
    PrimedBind,
    /// Whole primed push `x' <- expr;`.
    PrimedPush,
    /// Keyed primed push `x'[k] <- expr;`.
    PrimedKeyedPush,
    /// Mutating method call `x*.m(...)`, `p.field*.m(...)`, or `grid[i]*.relax()`.
    MutMethodCall,
}

/// One generation-variable update site inside a loop body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GenVarUpdate {
    /// Identifier written at the update site (`x'` for primed forms, root `x` for `*.`).
    pub sym: SymId,
    /// Resolved unprimed base symbol (`Some(x)` when interned or for `*.`).
    pub base_sym: Option<SymId>,
    /// Update mechanism.
    pub kind: GenVarUpdateKind,
    /// True when declared with `local` (hidden from frame and loop result).
    pub local: bool,
    /// True when the update occurs directly at the top level of the loop body.
    pub top_level: bool,
    /// Source span of the update statement or mutating call expression.
    pub span: Span,
    /// Enclosing statement handle for binding/push updates.
    pub stmt: Option<StmtId>,
    /// Expression handle for `*.` mutating call updates.
    pub expr: Option<ExprId>,
}

/// Top-level non-primed step-local binding inside a loop body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StepLocalInfo {
    /// Bound variable name.
    pub name: SymId,
    /// True when hidden from the loop frame and result by `local`.
    pub local: bool,
    /// Statement handle.
    pub stmt: StmtId,
    /// Source span of the statement.
    pub span: Span,
}

/// Summary record for a single `initial` statement inside a loop body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InitialInfo {
    /// Statement handle (inspect [`AstArena::stmt`] for full [`InitTarget`] and value).
    pub stmt: StmtId,
    /// Whether `with carryForward` was specified.
    pub carry_forward: bool,
    /// Source span of the `initial` statement.
    pub span: Span,
}

/// Kind of loop/for termination statement.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StopKind {
    /// Pre-step `while cond;` guard.
    While,
    /// Post-step `until cond;` guard.
    Until,
    /// Deterministic `break;` checkpoint.
    Break,
}

/// Single `while`, `until`, or `break;` stop site owned by an inspected loop or `for`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StopSite {
    /// Stop form (`While`, `Until`, or `Break`).
    pub kind: StopKind,
    /// Statement handle.
    pub stmt: StmtId,
    /// Guard condition expression (`None` for `Break`).
    pub cond: Option<ExprId>,
    /// Source span of the stop statement.
    pub span: Span,
    /// True iff this stop statement sits directly at the top level of the
    /// loop/`for` body block outside any `if`, `match`, `else`, or nested branch.
    pub unconditional: bool,
}

/// Reference to a `::frames` history read (`sim::frames`, `sim::frames[idx]`,
/// or `sim::frames with bound(n)`) inside a loop body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrameLookbackSite {
    /// Outermost expression handle (`Index`, `WithFacet`, or `ReadFacet`).
    pub expr: ExprId,
    /// Named receiver immediately before `::frames`, when it is an [`Expr::Name`].
    pub loop_name: Option<SymId>,
    /// Index expression when immediately indexed as `sim::frames[idx]`.
    pub index: Option<ExprId>,
    /// Enclosing `with bound(...)` / `with facet(...)` expression handle, if present.
    pub bound_facet: Option<ExprId>,
    /// Source span of the outermost lookback expression.
    pub span: Span,
}

/// Structural syntactic summary of a `loop` or `for` expression, produced
/// iteratively in `O(V + E)` time without recursing into nested loops or lambdas.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LoopSyntaxSummary {
    /// Loop kind (`None` when the inspected expression is neither `Expr::Loop` nor `Expr::For`).
    pub kind: Option<LoopKind>,
    /// All generation-variable update sites in source order.
    pub gen_updates: Vec<GenVarUpdate>,
    /// Deduplicated interned base generation-variable symbols in first-seen order.
    pub gen_vars: Vec<SymId>,
    /// Top-level non-primed step-local bindings (both exposed and `local`-hidden).
    pub step_locals: Vec<StepLocalInfo>,
    /// Deduplicated symbols hidden from frame/result by `local` in first-seen order.
    pub local_hidden: Vec<SymId>,
    /// All `initial` statements in the loop body in source order.
    pub initials: Vec<InitialInfo>,
    /// All `while`, `until`, and `break;` stops belonging directly to this loop or `for`.
    pub stops: Vec<StopSite>,
    /// All `::frames` lookback sites inside the loop body in source order.
    pub frame_lookbacks: Vec<FrameLookbackSite>,
}

impl LoopSyntaxSummary {
    /// Returns `true` if this loop or `for` contains any `while`, `until`, or `break;` stop.
    #[must_use]
    pub fn has_stops(&self) -> bool {
        !self.stops.is_empty()
    }

    /// Returns `true` if `sym` is classified as a base generation variable.
    #[must_use]
    pub fn has_gen_var(&self, sym: SymId) -> bool {
        self.gen_vars.contains(&sym)
    }

    /// Returns `true` if `sym` is hidden from the loop frame by `local`.
    #[must_use]
    pub fn is_local_hidden(&self, sym: SymId) -> bool {
        self.local_hidden.contains(&sym)
    }

    /// Iterates over all `while` stop sites in source order.
    pub fn while_stops(&self) -> impl Iterator<Item = &StopSite> {
        self.stops.iter().filter(|s| s.kind == StopKind::While)
    }

    /// Iterates over all `until` stop sites in source order.
    pub fn until_stops(&self) -> impl Iterator<Item = &StopSite> {
        self.stops.iter().filter(|s| s.kind == StopKind::Until)
    }

    /// Iterates over all `break;` stop sites in source order.
    pub fn break_stops(&self) -> impl Iterator<Item = &StopSite> {
        self.stops.iter().filter(|s| s.kind == StopKind::Break)
    }
}

/// Collects every primed variable symbol (`x'`) owned by a `loop` body together
/// with whether its base `x` is declared by an `initial` in that same loop.
#[must_use]
pub fn collect_loop_primed_targets(
    arena: &AstArena,
    interner: &Interner,
    body: ExprId,
) -> Vec<(SymId, bool)> {
    let summary = analyze_loop_body_syntax(arena, interner, body);
    let mut init_bases = zed_intern::SymSet::new();
    for init in &summary.initials {
        if let Some(super::Stmt::Initial { target, .. }) = arena.stmt(init.stmt) {
            match target {
                InitTarget::Typed { name, .. }
                | InitTarget::FrameBoundary { field: name, .. }
                | InitTarget::Indexed { name, .. } => {
                    init_bases.insert(*name);
                }
                InitTarget::Names(ns) => ns.iter().for_each(|&s| {
                    init_bases.insert(s);
                }),
            }
        }
    }
    let mut seen = zed_intern::SymSet::new();
    let mut out = Vec::new();
    for upd in &summary.gen_updates {
        if primed_base_name(interner, upd.sym).is_some() && seen.insert(upd.sym) {
            let owned = upd.base_sym.is_some_and(|b| init_bases.contains(b));
            out.push((upd.sym, owned));
        }
    }
    for &gv in &summary.gen_vars {
        if let Some(text) = interner.resolve(gv)
            && let Some(psym) = interner.get(&format!("{text}'"))
            && seen.insert(psym)
        {
            out.push((psym, init_bases.contains(gv)));
        }
    }
    out
}
