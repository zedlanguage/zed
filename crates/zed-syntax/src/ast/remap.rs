//! AST nodes for calculus-register `as`/`into` collection remapping
//! (`R3-02a/group-check` + `R3-02a/remap-zir`, `design/03-03`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;

use super::ExprId;

/// Single key or value binder inside a calculus-register `as` pattern.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RemapBinder {
    /// Bound identifier (`None` for wildcard `_`).
    pub name: Option<SymId>,
    /// Span covering this binder.
    pub span: Span,
}

/// Single output key level inside a calculus-register `into` target pattern.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RemapOutLevel {
    /// Optional explicit surface level name (`label: expr`).
    pub label: Option<SymId>,
    /// Output key coordinate expression.
    pub expr: ExprId,
    /// Span covering this output key level.
    pub span: Span,
}

/// Calculus-register collection remap `source as k1 -> k2 -> v into e1 -> e2 -> v' [>< op]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RemapClause {
    /// Source collection expression.
    pub source: ExprId,
    /// Ordered input key binders (`k1, k2, ...`).
    pub key_binders: Vec<RemapBinder>,
    /// `true` when input keys were written as a single tuple `(k1, k2)`.
    pub input_tupled: bool,
    /// Input leaf value binder (`v`).
    pub val_binder: RemapBinder,
    /// Ordered output key level expressions (`e1, e2, ...`).
    pub out_keys: Vec<RemapOutLevel>,
    /// `true` when output keys were written as a single tuple `(e1, e2)`.
    pub output_tupled: bool,
    /// Optional explicit surface label on the output leaf value (`label: v'`).
    pub val_label: Option<SymId>,
    /// Output leaf value expression (`v'`).
    pub out_val: ExprId,
    /// Optional reduction operator expression (`>< (+)` / `>< +` / `>< f`).
    pub reducer: Option<ExprId>,
}

impl RemapClause {
    /// Invokes `f` on every child [`ExprId`] of this remap clause in evaluation order
    /// (`source`, `out_keys`, `out_val`, `reducer`).
    pub fn for_each_child_expr(&self, mut f: impl FnMut(ExprId)) {
        f(self.source);
        for k in &self.out_keys {
            f(k.expr);
        }
        f(self.out_val);
        if let Some(r) = self.reducer {
            f(r);
        }
    }

    /// Invokes `f` on every child [`ExprId`] in reverse order (for LIFO work stacks).
    pub fn for_each_child_expr_rev(&self, mut f: impl FnMut(ExprId)) {
        if let Some(r) = self.reducer {
            f(r);
        }
        f(self.out_val);
        for k in self.out_keys.iter().rev() {
            f(k.expr);
        }
        f(self.source);
    }
}
