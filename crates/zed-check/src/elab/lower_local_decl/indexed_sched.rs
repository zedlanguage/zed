//! Certified signed-axis nested-loop wavefront schedule extraction for
//! block-local `Decl::IndexedDef` lowering (`ZirLowerer` and `KernelLowerer`).

use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId, IndexKey};

use crate::elab::ElabError;
use crate::env::TypedUnit;
use crate::gen_check::boundary::boundary_sym::{
    extract_index_key_sym_interval, extract_sym_endpoint,
};
use crate::gen_check::boundary::hyperplane::{SignedAxisStep, solve_signed_axis_schedule};
use crate::gen_check::boundary_expr::{
    RelativeOffset, SymAxisInterval, SymEndpoint, classify_relative_offset_in_arena,
    expr_mentions_sym, push_expr_children,
};

const MSG_OBLIQUE: &str = "oblique multi-dimensional indexed wavefront";

/// Derives a certified causal signed-axis loop schedule for an `IndexedDef`
/// clause shared by ZIR and Kernel lowering, failing closed on oblique cones.
pub(in crate::elab::lower_local_decl) fn derive_indexed_axis_schedule(
    ast: &AstArena,
    interner: &Interner,
    typed: &TypedUnit,
    family: SymId,
    keys: &[IndexKey],
    value: ExprId,
    span: Span,
) -> Result<Vec<SignedAxisStep>, ElabError> {
    let dims = keys.len();
    let bound_names: Vec<Option<SymId>> = keys
        .iter()
        .map(|k| match *k {
            IndexKey::Bound { name, .. } => Some(name),
            IndexKey::Expr { .. } => None,
        })
        .collect();
    let dom_axes: Vec<Option<SymAxisInterval>> = keys
        .iter()
        .map(|&k| extract_index_key_sym_interval(ast, interner, k))
        .collect();
    let mut must_precede = Vec::new();
    for (b, key) in keys.iter().enumerate() {
        let key_expr = match *key {
            IndexKey::Bound { iter, .. } => iter,
            IndexKey::Expr { expr, .. } => expr,
        };
        for (a, &a_sym) in bound_names.iter().enumerate() {
            if a != b
                && let Some(sym) = a_sym
                && expr_mentions_sym(ast, key_expr, sym)
            {
                must_precede.push((a, b));
            }
        }
    }
    let dep_vecs = collect_clause_dep_vecs(
        ast,
        interner,
        typed,
        family,
        &bound_names,
        &dom_axes,
        value,
        span,
    )?;
    solve_signed_axis_schedule(dims, &dep_vecs, &must_precede).ok_or(ElabError::UnsupportedExpr {
        kind: MSG_OBLIQUE,
        span,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "clause dependence extractor threads AST, typing, family metadata, and domain intervals"
)]
fn collect_clause_dep_vecs(
    ast: &AstArena,
    interner: &Interner,
    typed: &TypedUnit,
    family: SymId,
    bound_names: &[Option<SymId>],
    dom_axes: &[Option<SymAxisInterval>],
    root: ExprId,
    span: Span,
) -> Result<Vec<Vec<i64>>, ElabError> {
    let dims = bound_names.len();
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        if let Some(indices) = match_nested_family_read(ast, eid, family, dims) {
            for &idx_expr in &indices {
                stack.push(idx_expr);
            }
            push_read_dep_vecs(
                ast,
                interner,
                typed,
                ReadDepMeta {
                    indices: &indices,
                    bound_names,
                    dom_axes,
                    span,
                },
                &mut out,
            )?;
            continue;
        }
        push_expr_children(ast, expr, &mut stack);
    }
    Ok(out)
}

struct ReadDepMeta<'a> {
    indices: &'a [ExprId],
    bound_names: &'a [Option<SymId>],
    dom_axes: &'a [Option<SymAxisInterval>],
    span: Span,
}

fn push_dep_col(deps: &mut [Vec<i64>], val: i64) {
    for v in deps {
        v.push(val);
    }
}

fn push_read_dep_vecs(
    ast: &AstArena,
    interner: &Interner,
    typed: &TypedUnit,
    meta: ReadDepMeta<'_>,
    out: &mut Vec<Vec<i64>>,
) -> Result<(), ElabError> {
    let ReadDepMeta {
        indices,
        bound_names,
        dom_axes,
        span,
    } = meta;
    let mut deps: Vec<Vec<i64>> = vec![Vec::with_capacity(indices.len())];
    let mut strict_boundary = false;
    for ax in 0..indices.len() {
        let Some(k_sym) = bound_names[ax] else {
            push_dep_col(&mut deps, 0);
            continue;
        };
        let rel = classify_relative_offset_in_arena(
            ast,
            interner,
            &typed.arena,
            |e| typed.expr_type(e),
            indices[ax],
            Some(k_sym),
        );
        match rel {
            RelativeOffset::ZeroOffset => push_dep_col(&mut deps, 0),
            RelativeOffset::NegativeLookback(k) => push_dep_col(&mut deps, k),
            RelativeOffset::ForwardRead(k) => push_dep_col(&mut deps, k.saturating_neg()),
            RelativeOffset::BoundedDynamicLookback { upper } => {
                expand_bounded_dyn_dep(&mut deps, upper, span)?;
            }
            _ if extract_sym_endpoint(ast, interner, indices[ax])
                .is_some_and(|ep| is_strict_boundary_ep(ep, dom_axes[ax])) =>
            {
                strict_boundary = true;
                push_dep_col(&mut deps, 0);
            }
            _ => {
                return Err(ElabError::UnsupportedExpr {
                    kind: MSG_OBLIQUE,
                    span,
                });
            }
        }
    }
    if !strict_boundary {
        out.extend(deps);
    }
    Ok(())
}

fn expand_bounded_dyn_dep(
    deps: &mut Vec<Vec<i64>>,
    upper: i64,
    span: Span,
) -> Result<(), ElabError> {
    if upper <= 1 {
        push_dep_col(deps, 1);
        return Ok(());
    }
    if deps.len() > 8 {
        return Err(ElabError::UnsupportedExpr {
            kind: MSG_OBLIQUE,
            span,
        });
    }
    let mut hi_copies = deps.clone();
    push_dep_col(deps, 1);
    push_dep_col(&mut hi_copies, upper);
    deps.extend(hi_copies);
    Ok(())
}

fn is_strict_boundary_ep(ep: SymEndpoint, dom: Option<SymAxisInterval>) -> bool {
    dom.is_some_and(|iv| {
        (ep.sym == iv.lo.sym && ep.off < iv.lo.off) || (ep.sym == iv.hi.sym && ep.off > iv.hi.off)
    })
}

fn match_nested_family_read(
    arena: &AstArena,
    root: ExprId,
    family: SymId,
    dims: usize,
) -> Option<Vec<ExprId>> {
    let (mut cur, mut rev_indices) = (root, Vec::with_capacity(dims));
    for _ in 0..dims {
        let Expr::Index { receiver, index } = arena.expr(cur)? else {
            return None;
        };
        rev_indices.push(*index);
        cur = *receiver;
    }
    matches!(arena.expr(cur), Some(Expr::Name(s)) if *s == family).then(|| {
        rev_indices.reverse();
        rev_indices
    })
}
