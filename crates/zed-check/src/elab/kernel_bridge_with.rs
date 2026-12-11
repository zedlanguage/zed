//! Iterative `zed-kernel` lowering for functional `with` record updates
//! backed by [`zed_kernel::Term::RecordWith`] (exact open width-subtyping and
//! union-of-records preservation).

use zed_intern::SymId;
use zed_kernel::{MatchArm as KMatchArm, Pattern as KPattern, Term, TermId};
use zed_span::Span;
use zed_syntax::ast::{ExprId, FieldUpdate};
use zed_types::has_atoms;

use crate::elab::ElabError;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_step::{KStep, drain_terms, pop_term};
use crate::ports_consume::{parse_must_consume_facet, unwrap_facet_chain};
use crate::record::WithNode;
use crate::record_ctor::build_with_tree;

pub(crate) fn enter_kmust_consume(
    ctx: &KernelLowerer<'_>,
    eid: ExprId,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    if matches!(
        parse_must_consume_facet(ctx.ast, eid, SymId(0), ctx.interner),
        Ok(Some(_))
    ) {
        let mut ignored = Vec::new();
        let base = unwrap_facet_chain(ctx.ast, eid, &mut ignored);
        work.push(KStep::EnterExpr(base));
        return Ok(());
    }
    if let Some(zed_syntax::ast::Expr::WithFacet { base, facet, .. }) = ctx.ast.expr(eid)
        && (matches!(
            ctx.interner.resolve(*facet),
            Some(
                "units"
                    | "assumedUnits"
                    | "names"
                    | "order"
                    | "taint"
                    | "secret"
                    | "inexact"
                    | "precision"
                    | "approx"
                    | "layout"
                    | "nonblocking"
                    | "store"
                    | "commit"
                    | "commitMode"
                    | "check"
            )
        ) || ctx.typed.user_facets.contains(facet))
    {
        work.push(KStep::EnterExpr(*base));
        return Ok(());
    }
    Err(ElabError::UnsupportedExpr {
        kind: "non-R1 kernel expression",
        span,
    })
}

pub(crate) fn finish_kwith(
    ctx: &mut KernelLowerer<'_>,
    base_expr: ExprId,
    updates: &[FieldUpdate],
    span: Span,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let rhs_terms = drain_terms(vals, updates.len());
    let base_term = pop_term(vals);
    let tree = build_with_tree(updates, ctx.interner).unwrap_or_default();
    let base_ty = ctx.typed.expr_type(base_expr);

    let base_sym = ctx.fresh_sym();
    let rhs_syms: Vec<SymId> = (0..rhs_terms.len()).map(|_| ctx.fresh_sym()).collect();
    let rebuilt = rebuild_kwith_iter(ctx, base_sym, &tree, &rhs_syms, span);

    let mut body = if base_ty.is_some_and(|t| has_atoms(&ctx.typed.arena, t)) {
        wrap_atom_passthrough(ctx, base_sym, rebuilt, span)
    } else {
        rebuilt
    };

    for (&sym, &term) in rhs_syms.iter().zip(rhs_terms.iter()).rev() {
        let lt = Term::Let {
            name: sym,
            value: term,
            body,
        };
        body = ctx.arena.alloc_spanned(lt, span);
    }
    body = ctx.arena.alloc_spanned(
        Term::Let {
            name: base_sym,
            value: base_term,
            body,
        },
        span,
    );
    vals.push(body);
    Ok(())
}

pub(crate) fn wrap_atom_passthrough(
    ctx: &mut KernelLowerer<'_>,
    base_sym: SymId,
    rebuilt: TermId,
    span: Span,
) -> TermId {
    let atom_sym = ctx.fresh_sym();
    let scrut = ctx.arena.alloc_spanned(Term::Var(base_sym), span);
    let atom_body = ctx.arena.alloc_spanned(Term::Var(atom_sym), span);
    let arms = vec![
        KMatchArm {
            pattern: KPattern::AnyAtom(Some(atom_sym)),
            body: atom_body,
        },
        KMatchArm {
            pattern: KPattern::Wildcard,
            body: rebuilt,
        },
    ];
    ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: scrut,
            arms,
        },
        span,
    )
}

struct KWithFrame<'a> {
    rec_sym: SymId,
    nodes: &'a [(SymId, WithNode)],
    updates: Vec<(SymId, TermId)>,
    next_idx: usize,
    parent_field: Option<(SymId, SymId, TermId)>,
}

fn rebuild_kwith_iter(
    ctx: &mut KernelLowerer<'_>,
    root_sym: SymId,
    root_nodes: &[(SymId, WithNode)],
    rhs_syms: &[SymId],
    span: Span,
) -> TermId {
    let mut frames = vec![KWithFrame {
        rec_sym: root_sym,
        nodes: root_nodes,
        updates: Vec::with_capacity(root_nodes.len()),
        next_idx: 0,
        parent_field: None,
    }];

    while let Some(mut done) = frames.pop() {
        if done.next_idx < done.nodes.len() {
            let (fname, node) = &done.nodes[done.next_idx];
            done.next_idx += 1;
            let rec_sym = done.rec_sym;
            match node {
                WithNode::Leaf { val_idx, .. } => {
                    let vsym = rhs_syms.get(*val_idx).copied().unwrap_or(root_sym);
                    let val_ref = ctx.arena.alloc_spanned(Term::Var(vsym), span);
                    done.updates.push((*fname, val_ref));
                    frames.push(done);
                }
                WithNode::Branch { children, .. } => {
                    let sub_sym = ctx.fresh_sym();
                    let target = ctx.arena.alloc_spanned(Term::Var(rec_sym), span);
                    let proj = ctx.arena.alloc_spanned(
                        Term::Field {
                            target,
                            field: *fname,
                        },
                        span,
                    );
                    frames.push(done);
                    frames.push(KWithFrame {
                        rec_sym: sub_sym,
                        nodes: children,
                        updates: Vec::with_capacity(children.len()),
                        next_idx: 0,
                        parent_field: Some((*fname, sub_sym, proj)),
                    });
                }
            }
            continue;
        }
        let target = ctx.arena.alloc_spanned(Term::Var(done.rec_sym), span);
        let rec_term = ctx.arena.alloc_spanned(
            Term::RecordWith {
                target,
                updates: done.updates,
            },
            span,
        );
        let Some((pfield, sub_sym, sub_proj)) = done.parent_field else {
            return rec_term;
        };
        let wrapped = ctx.arena.alloc_spanned(
            Term::Let {
                name: sub_sym,
                value: sub_proj,
                body: rec_term,
            },
            span,
        );
        if let Some(parent) = frames.last_mut() {
            parent.updates.push((pfield, wrapped));
        }
    }
    ctx.arena.alloc_spanned(Term::Var(root_sym), span)
}
