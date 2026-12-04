//! Block-local `Decl::IndexedDef` lowering for [`KernelLowerer`].
//!
//! Lowers 1D and multi-dimensional indexed definitions into canonical `Map`
//! terms via call-by-value Z-combinator loops matching [`super::indexed`].

use zed_intern::SymId;
use zed_kernel::{Prim, Term, TermId, Value};
use zed_num::Int;
use zed_resolve::{DefId, DefKind};
use zed_span::Span;
use zed_syntax::ast::{BoundaryItem, Decl, DeclId, Expr, ExprId, IndexKey, RangeKind};

use super::indexed::{derive_indexed_axis_schedule, first_scope_def};
use super::order::visit_expr_def_refs;
use crate::elab::kernel_bridge::{KFuncInfo, KernelLowerer, def_sym};
use crate::elab::kernel_bridge_rec::wrap_z_combinator;
use crate::elab::kernel_bridge_step::{KBlockItem, KStep};
use crate::elab::{ElabError, unwrap_annotated};
use crate::gen_check::boundary::hyperplane::SignedAxisStep;

/// Lowers a block-local `Decl::IndexedDef` inside [`KernelLowerer`], storing
/// the synthesized `TermId` in `ctx.def_terms` for `wrap_kdef_let`.
#[expect(
    clippy::too_many_arguments,
    reason = "kernel local indexed-def lowering threads family metadata, AST parts, and block vectors"
)]
pub(super) fn lower_kernel_local_indexed_def(
    ctx: &mut KernelLowerer<'_>,
    def_id: DefId,
    name: SymId,
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    span: Span,
    items: &mut Vec<KBlockItem>,
    stmt_chunks: &mut Vec<Vec<KStep>>,
) -> Result<(), ElabError> {
    if keys.is_empty() {
        return Err(ElabError::UnsupportedExpr {
            kind: "empty indexed definition",
            span,
        });
    }
    ensure_local_fn_infos_registered(ctx, keys, value, boundaries);
    let fn_sym = def_sym(def_id);
    let cur_scope = ctx.resolved.def(def_id).map(|info| info.scope);
    let pre_mark = ctx.sym_undo.len();
    bind_prior_kblock_items(ctx, items);
    let (prior_root, mut acc) = if let Some(&prior_sym) = ctx.scope_syms.get(&name)
        && prior_sym.0 & 0x8000_0000 != 0
        && cur_scope.is_some()
        && ctx
            .resolved
            .def(DefId(prior_sym.0 & 0x7FFF_FFFF))
            .map(|info| info.scope)
            == cur_scope
    {
        let root_sym = first_scope_def(ctx.resolved, cur_scope, name)
            .filter(|&r| r != def_id)
            .map(def_sym);
        (
            root_sym,
            ctx.arena.alloc_spanned(Term::Var(prior_sym), span),
        )
    } else {
        (None, kprim(ctx, Prim::MapMake, Vec::new(), span))
    };
    let fam = (fn_sym, prior_root, name);
    for b in boundaries {
        let res = lower_kernel_indexed_clause(ctx, fam, &b.keys, b.value, acc, b.span);
        match res {
            Ok(v) => acc = v,
            Err(e) => {
                ctx.rollback_scope(pre_mark);
                return Err(e);
            }
        }
    }
    let body_res = lower_kernel_indexed_clause(ctx, fam, keys, value, acc, span);
    ctx.rollback_scope(pre_mark);
    acc = body_res?;
    let _ = ctx.def_terms.insert(def_id, acc);
    ctx.bind_scope(name, fn_sym);
    stmt_chunks.push(vec![
        KStep::BindLocalSym {
            name,
            synth: fn_sym,
        },
        KStep::FinishTuple { count: 0, span },
    ]);
    items.push(KBlockItem::BindDef { sym: fn_sym, span });
    Ok(())
}

fn ensure_local_fn_infos_registered(
    ctx: &mut KernelLowerer<'_>,
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
) {
    let mut needs_scan = false;
    let mut check_expr = |root: ExprId| {
        if needs_scan {
            return;
        }
        visit_expr_def_refs(ctx.ast, ctx.resolved, ctx.typed, root, &mut |d| {
            if !ctx.func_infos.contains_key(&d)
                && ctx
                    .resolved
                    .def(d)
                    .is_some_and(|info| matches!(info.kind, DefKind::Func) && !info.is_top)
            {
                needs_scan = true;
                return false;
            }
            true
        });
    };
    for k in keys {
        match *k {
            IndexKey::Bound { iter, .. } => check_expr(iter),
            IndexKey::Expr { expr, .. } => check_expr(expr),
        }
    }
    check_expr(value);
    for b in boundaries {
        for k in &b.keys {
            match *k {
                IndexKey::Bound { iter, .. } => check_expr(iter),
                IndexKey::Expr { expr, .. } => check_expr(expr),
            }
        }
        check_expr(b.value);
    }
    if !needs_scan {
        return;
    }
    for raw in 0..ctx.ast.decl_count() {
        let raw_id = DeclId(u32::try_from(raw).unwrap_or(u32::MAX));
        let decl_id = unwrap_annotated(ctx.ast, raw_id);
        if let Some(Decl::Function {
            name, params, body, ..
        }) = ctx.ast.decl(decl_id)
            && let Some(def_id) = ctx.resolved.decl_def(decl_id)
            && !ctx.func_infos.contains_key(&def_id)
            && ctx.resolved.def(def_id).is_some_and(|info| !info.is_top)
        {
            let span = ctx.ast.decl_span(decl_id).unwrap_or_else(Span::synthetic);
            ctx.func_infos.insert(
                def_id,
                KFuncInfo {
                    name: *name,
                    params: params.clone(),
                    is_method: false,
                    body: *body,
                    span,
                },
            );
        }
    }
}

fn bind_prior_kblock_items(ctx: &mut KernelLowerer<'_>, items: &[KBlockItem]) {
    for item in items {
        match item {
            KBlockItem::Bind { targets, span } | KBlockItem::BindGuard { targets, span, .. } => {
                for target in targets {
                    if let zed_syntax::ast::BindTarget::Name(sym) = *target
                        && let Some(&d) = ctx.binder_defs.get(&(sym, *span))
                    {
                        ctx.bind_scope(sym, def_sym(d));
                    }
                }
            }
            KBlockItem::BindDef { sym, .. } if sym.0 & 0x8000_0000 != 0 => {
                let d = DefId(sym.0 & 0x7FFF_FFFF);
                if let Some(info) = ctx.resolved.defs.get(d) {
                    ctx.bind_scope(info.name, *sym);
                }
            }
            _ => {}
        }
    }
}

/// Wraps `body` in `Let sym = pre_term` plus a same-scope family root alias
/// when `def_id` is a subsequent piecewise `Decl::IndexedDef`.
pub(super) fn wrap_kindexed_let(
    ctx: &mut KernelLowerer<'_>,
    def_id: DefId,
    sym: SymId,
    pre_term: TermId,
    body: TermId,
    span: Span,
) -> TermId {
    let mut inner = body;
    if let Some(info) = ctx.resolved.def(def_id)
        && let Some(root_def) = first_scope_def(ctx.resolved, Some(info.scope), info.name)
        && root_def != def_id
    {
        let alias_val = ctx.arena.alloc_spanned(Term::Var(sym), span);
        inner = ctx.arena.alloc_spanned(
            Term::Let {
                name: def_sym(root_def),
                value: alias_val,
                body: inner,
            },
            span,
        );
    }
    ctx.arena.alloc_spanned(
        Term::Let {
            name: sym,
            value: pre_term,
            body: inner,
        },
        span,
    )
}

fn lower_kernel_indexed_clause(
    ctx: &mut KernelLowerer<'_>,
    fam: (SymId, Option<SymId>, SymId),
    keys: &[IndexKey],
    value: ExprId,
    acc: TermId,
    span: Span,
) -> Result<TermId, ElabError> {
    let schedule =
        derive_indexed_axis_schedule(ctx.ast, ctx.interner, ctx.typed, fam.2, keys, value, span)?;
    let mut key_terms = vec![TermId(0); keys.len()];
    lower_kernel_axis(
        ctx,
        fam,
        (keys, &schedule, 0, value),
        &mut key_terms,
        acc,
        span,
    )
}

fn lower_kernel_axis(
    ctx: &mut KernelLowerer<'_>,
    fam: (SymId, Option<SymId>, SymId),
    plan: (&[IndexKey], &[SignedAxisStep], usize, ExprId),
    key_terms: &mut [TermId],
    acc: TermId,
    span: Span,
) -> Result<TermId, ElabError> {
    let (keys, schedule, step_idx, value) = plan;
    if step_idx >= schedule.len() {
        let rhs = ctx.lower_expr_iter(value)?;
        let fam_var = ctx.arena.alloc_spanned(Term::Var(fam.0), span);
        let mut set_term = emit_kernel_nested_map_set(ctx, fam_var, key_terms, rhs, span);
        if let Some(root_sym) = fam.1
            && root_sym != fam.0
        {
            let alias_var = ctx.arena.alloc_spanned(Term::Var(fam.0), span);
            set_term = ctx.arena.alloc_spanned(
                Term::Let {
                    name: root_sym,
                    value: alias_var,
                    body: set_term,
                },
                span,
            );
        }
        return Ok(ctx.arena.alloc_spanned(
            Term::Let {
                name: fam.0,
                value: acc,
                body: set_term,
            },
            span,
        ));
    }
    let step = schedule[step_idx];
    match keys[step.axis] {
        IndexKey::Expr { expr, .. } => {
            key_terms[step.axis] = ctx.lower_expr_iter(expr)?;
            lower_kernel_axis(
                ctx,
                fam,
                (keys, schedule, step_idx + 1, value),
                key_terms,
                acc,
                span,
            )
        }
        IndexKey::Bound {
            name: k_sym,
            iter,
            span: k_span,
        } => lower_kernel_bound_axis(
            ctx,
            fam,
            (k_sym, iter, k_span, step),
            (keys, schedule, step_idx, value),
            key_terms,
            acc,
            span,
        ),
    }
}

fn lower_kernel_bound_axis(
    ctx: &mut KernelLowerer<'_>,
    fam: (SymId, Option<SymId>, SymId),
    bound: (SymId, ExprId, Span, SignedAxisStep),
    rest: (&[IndexKey], &[SignedAxisStep], usize, ExprId),
    key_terms: &mut [TermId],
    acc: TermId,
    span: Span,
) -> Result<TermId, ElabError> {
    let (fam_sym, _, name) = fam;
    let (k_sym, iter, k_span, step) = bound;
    let (keys, schedule, step_idx, value) = rest;
    let (lo_t, hi_t) = lower_kernel_range_bounds(ctx, iter, k_span)?;
    let (step_fn_sym, bound_sym, acc_sym) = (ctx.fresh_sym(), ctx.fresh_sym(), ctx.fresh_sym());
    let i_sym = ctx.binder_or_fresh(k_sym, k_span);

    let mark = ctx.sym_undo.len();
    ctx.bind_scope(k_sym, i_sym);
    ctx.bind_scope(name, fam_sym);

    let (init_t, bound_t, cond_prim, step_prim) = if step.descending {
        (hi_t, lo_t, Prim::Ge, Prim::Sub)
    } else {
        (lo_t, hi_t, Prim::Le, Prim::Add)
    };
    let i_var = ctx.arena.alloc_spanned(Term::Var(i_sym), span);
    let bound_var = ctx.arena.alloc_spanned(Term::Var(bound_sym), span);
    let acc_var = ctx.arena.alloc_spanned(Term::Var(acc_sym), span);
    let cond = kprim(ctx, cond_prim, vec![i_var, bound_var], span);

    key_terms[step.axis] = i_var;
    let next_acc = lower_kernel_axis(
        ctx,
        fam,
        (keys, schedule, step_idx + 1, value),
        key_terms,
        acc_var,
        span,
    )?;
    ctx.rollback_scope(mark);
    Ok(finish_kbound_loop(
        ctx,
        (step_fn_sym, i_sym, bound_sym, acc_sym),
        (init_t, bound_t, cond, next_acc, acc),
        step_prim,
        span,
    ))
}

fn finish_kbound_loop(
    ctx: &mut KernelLowerer<'_>,
    syms: (SymId, SymId, SymId, SymId),
    terms: (TermId, TermId, TermId, TermId, TermId),
    step_prim: Prim,
    span: Span,
) -> TermId {
    let (step_fn_sym, i_sym, bound_sym, acc_sym) = syms;
    let (init_t, bound_t, cond, next_acc, acc) = terms;
    let one = ctx
        .arena
        .alloc_spanned(Term::Lit(Value::Int(Int::from(1))), span);
    let i_var2 = ctx.arena.alloc_spanned(Term::Var(i_sym), span);
    let next_i = kprim(ctx, step_prim, vec![i_var2, one], span);
    let rec_ref = ctx.arena.alloc_spanned(Term::Var(step_fn_sym), span);
    let rec_call = ctx.arena.alloc_spanned(
        Term::App {
            callee: rec_ref,
            args: vec![next_i, next_acc],
        },
        span,
    );
    let acc_var2 = ctx.arena.alloc_spanned(Term::Var(acc_sym), span);
    let body = ctx.arena.alloc_spanned(
        Term::If {
            cond,
            then_br: rec_call,
            else_br: acc_var2,
        },
        span,
    );
    let lam = ctx.arena.alloc_spanned(
        Term::Lambda {
            params: vec![i_sym, acc_sym],
            body,
        },
        span,
    );
    let fixed = wrap_z_combinator(ctx, step_fn_sym, lam, 2, span);
    let call = ctx.arena.alloc_spanned(
        Term::App {
            callee: fixed,
            args: vec![init_t, acc],
        },
        span,
    );
    ctx.arena.alloc_spanned(
        Term::Let {
            name: bound_sym,
            value: bound_t,
            body: call,
        },
        span,
    )
}

fn lower_kernel_range_bounds(
    ctx: &mut KernelLowerer<'_>,
    iter: ExprId,
    span: Span,
) -> Result<(TermId, TermId), ElabError> {
    let Some(Expr::Range { start, kind, end }) = ctx.ast.expr(iter) else {
        return Err(ElabError::UnsupportedExpr {
            kind: "non-range indexed definition key domain",
            span,
        });
    };
    let Some(end_e) = *end else {
        return Err(ElabError::UnsupportedExpr {
            kind: "open range indexed definition key domain",
            span,
        });
    };
    let lo_t = ctx.lower_expr_iter(*start)?;
    let raw_hi = ctx.lower_expr_iter(end_e)?;
    let hi_t = match kind {
        RangeKind::Through | RangeKind::Open => raw_hi,
        RangeKind::Below => {
            let one = ctx
                .arena
                .alloc_spanned(Term::Lit(Value::Int(Int::from(1))), span);
            kprim(ctx, Prim::Sub, vec![raw_hi, one], span)
        }
    };
    Ok((lo_t, hi_t))
}

fn emit_kernel_nested_map_set(
    ctx: &mut KernelLowerer<'_>,
    root_map: TermId,
    keys: &[TermId],
    val: TermId,
    span: Span,
) -> TermId {
    if keys.len() == 1 {
        return kprim(ctx, Prim::MapSet, vec![root_map, keys[0], val], span);
    }
    let mut map_syms = Vec::with_capacity(keys.len());
    let mut bindings = Vec::with_capacity(keys.len());
    let root_sym = ctx.fresh_sym();
    bindings.push((root_sym, root_map));
    map_syms.push(root_sym);
    for &k in &keys[..keys.len() - 1] {
        let cur_sym = *map_syms.last().unwrap_or(&root_sym);
        let cur_v1 = ctx.arena.alloc_spanned(Term::Var(cur_sym), span);
        let cur_v2 = ctx.arena.alloc_spanned(Term::Var(cur_sym), span);
        let has = kprim(ctx, Prim::ContainsKey, vec![k, cur_v1], span);
        let got = kprim(ctx, Prim::MapGet, vec![cur_v2, k], span);
        let empty = kprim(ctx, Prim::MapMake, Vec::new(), span);
        let sub = ctx.arena.alloc_spanned(
            Term::If {
                cond: has,
                then_br: got,
                else_br: empty,
            },
            span,
        );
        let sub_sym = ctx.fresh_sym();
        bindings.push((sub_sym, sub));
        map_syms.push(sub_sym);
    }
    let mut updated = val;
    for level in (0..keys.len()).rev() {
        let m_var = ctx.arena.alloc_spanned(Term::Var(map_syms[level]), span);
        updated = kprim(ctx, Prim::MapSet, vec![m_var, keys[level], updated], span);
    }
    for (sym, expr) in bindings.into_iter().rev() {
        updated = ctx.arena.alloc_spanned(
            Term::Let {
                name: sym,
                value: expr,
                body: updated,
            },
            span,
        );
    }
    updated
}

fn kprim(ctx: &mut KernelLowerer<'_>, prim: Prim, args: Vec<TermId>, span: Span) -> TermId {
    ctx.arena.alloc_spanned(Term::Prim { prim, args }, span)
}
