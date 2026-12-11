//! Extended `zed-kernel` pattern lowering for R2 patterns (`Record`, `Ctor`,
//! `Range`, `Is`, `Rat`, named-field `Atom`, nested `Or`, and binder-carrying
//! `Or`) using existing `Term::If`, `Term::Match`, `Term::Field`, and `Term::Let`.

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_kernel::{Term, TermId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Pat, PatField, PatId};
use zed_types::TypeId;

use crate::TypedUnit;
use crate::elab::ElabError;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_pat_cond::{
    WrapFrame, apply_wrap_frames, check_kpat_guard_plan, emit_kis_pat_cond, emit_krange_cond,
    push_kfield_obligations, push_ktuple_obligations, scalar_pat_kvalue,
};
use crate::elab::kernel_bridge_pat_or::{
    collect_kpat_binders, flatten_top_or, lower_nested_kor_obligation, resolve_ksym,
};
use crate::elab::pat_ty::PatType;

/// Returns `true` when `root` uses any R2 pattern feature not natively
/// representable in a single flat [`zed_kernel::Pattern`].
#[must_use]
pub(crate) fn pat_needs_decision_lowering(ast: &AstArena, typed: &TypedUnit, root: PatId) -> bool {
    let mut stack = vec![(root, false)];
    while let Some((pid, under_compound)) = stack.pop() {
        if typed.pat_guard_plan(pid).is_some_and(|p| p.undiscriminated) {
            return true;
        }
        let Some(pat) = ast.pat(pid) else {
            continue;
        };
        match pat {
            Pat::Record(_)
            | Pat::Ctor { .. }
            | Pat::Range { .. }
            | Pat::Is { .. }
            | Pat::Rat { .. } => return true,
            Pat::Atom {
                fields, positional, ..
            } => {
                if !fields.is_empty() {
                    return true;
                }
                for &p in positional {
                    stack.push((p, true));
                }
            }
            Pat::Tuple(items) => {
                for &p in items {
                    stack.push((p, true));
                }
            }
            Pat::Or(alts) => {
                if under_compound {
                    return true;
                }
                for &a in alts {
                    stack.push((a, false));
                }
            }
            _ => {}
        }
    }
    false
}

fn make_nullary_thunk(
    ctx: &mut KernelLowerer<'_>,
    body: TermId,
    span: Span,
) -> (SymId, TermId, TermId) {
    let sym = ctx.fresh_sym();
    let thunk = ctx.arena.alloc_spanned(
        Term::Lambda {
            params: Vec::new(),
            body,
        },
        span,
    );
    let var = ctx.arena.alloc_spanned(Term::Var(sym), span);
    let call = ctx.arena.alloc_spanned(
        Term::App {
            callee: var,
            args: Vec::new(),
        },
        span,
    );
    (sym, thunk, call)
}

/// Lowers one `match` arm into a decision term over `s_sym`, evaluating
/// `guard_opt` (if any) and `body` on match, or falling through to `rest`.
#[expect(
    clippy::too_many_arguments,
    reason = "match arm decision lowering passes scrutinee sym/type, pattern, optional guard, body, fallback, and span"
)]
pub(crate) fn lower_karm_decision(
    ctx: &mut KernelLowerer<'_>,
    s_sym: SymId,
    pat_pid: PatId,
    scrut_ty: TypeId,
    guard_opt: Option<TermId>,
    body: TermId,
    rest: TermId,
    span: Span,
) -> Result<TermId, ElabError> {
    let (fail_sym, fail_thunk, fail_call) = make_nullary_thunk(ctx, rest, span);
    let success_body = match guard_opt {
        Some(g_term) => ctx.arena.alloc_spanned(
            Term::If {
                cond: g_term,
                then_br: body,
                else_br: fail_call,
            },
            span,
        ),
        None => body,
    };

    let binders = collect_kpat_binders(ctx, pat_pid);
    let sym_map: FastHashMap<SymId, SymId> = binders.iter().copied().collect();
    let s_var = ctx.arena.alloc_spanned(Term::Var(s_sym), span);
    let top_leaves = flatten_top_or(ctx.ast, pat_pid);
    let root_pat_ty = PatType::single(scrut_ty);
    let decision = if top_leaves.len() == 1 {
        compile_pat_obligations(
            ctx,
            s_var,
            top_leaves[0],
            root_pat_ty,
            success_body,
            fail_call,
            &sym_map,
            span,
        )?
    } else if let Some(cond) =
        crate::interval_set::try_lower_kor_interval_set(ctx, pat_pid, &top_leaves, s_var, span)
    {
        ctx.arena.alloc_spanned(
            Term::If {
                cond,
                then_br: success_body,
                else_br: fail_call,
            },
            span,
        )
    } else {
        lower_multi_leaf_or(
            ctx,
            s_var,
            &top_leaves,
            &root_pat_ty,
            &binders,
            &sym_map,
            success_body,
            fail_call,
            span,
        )?
    };
    Ok(ctx.arena.alloc_spanned(
        Term::Let {
            name: fail_sym,
            value: fail_thunk,
            body: decision,
        },
        span,
    ))
}

#[expect(
    clippy::too_many_arguments,
    reason = "multi-alternative or-pattern lowers shared ok-continuation across flattened leaves"
)]
fn lower_multi_leaf_or(
    ctx: &mut KernelLowerer<'_>,
    s_var: TermId,
    top_leaves: &[PatId],
    scrut_ty: &PatType,
    binders: &[(SymId, SymId)],
    sym_map: &FastHashMap<SymId, SymId>,
    success_body: TermId,
    fail_call: TermId,
    span: Span,
) -> Result<TermId, ElabError> {
    let ok_params: Vec<SymId> = binders.iter().map(|&(_, dsym)| dsym).collect();
    let ok_sym = ctx.fresh_sym();
    let ok_lam = ctx.arena.alloc_spanned(
        Term::Lambda {
            params: ok_params.clone(),
            body: success_body,
        },
        span,
    );
    let ok_var = ctx.arena.alloc_spanned(Term::Var(ok_sym), span);
    let ok_args: Vec<TermId> = ok_params
        .iter()
        .map(|&p| ctx.arena.alloc_spanned(Term::Var(p), span))
        .collect();
    let ok_call = ctx.arena.alloc_spanned(
        Term::App {
            callee: ok_var,
            args: ok_args,
        },
        span,
    );
    let mut next_alt = fail_call;
    for &leaf in top_leaves.iter().rev() {
        let (alt_fail_sym, alt_thunk, af_call) = make_nullary_thunk(ctx, next_alt, span);
        let tried = compile_pat_obligations(
            ctx,
            s_var,
            leaf,
            scrut_ty.clone(),
            ok_call,
            af_call,
            sym_map,
            span,
        )?;
        next_alt = ctx.arena.alloc_spanned(
            Term::Let {
                name: alt_fail_sym,
                value: alt_thunk,
                body: tried,
            },
            span,
        );
    }
    Ok(ctx.arena.alloc_spanned(
        Term::Let {
            name: ok_sym,
            value: ok_lam,
            body: next_alt,
        },
        span,
    ))
}

pub(crate) enum PatObligation {
    Sub(PatId, TermId, PatType),
    Bind(SymId, TermId),
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative obligation queue lowering a single pattern into nested kernel Let/If/Match frames"
)]
pub(crate) fn compile_pat_obligations(
    ctx: &mut KernelLowerer<'_>,
    root_val: TermId,
    root_pat: PatId,
    root_ty: PatType,
    on_ok: TermId,
    fail_call: TermId,
    sym_map: &FastHashMap<SymId, SymId>,
    span: Span,
) -> Result<TermId, ElabError> {
    let mut queue = vec![PatObligation::Sub(root_pat, root_val, root_ty)];
    let mut wraps: Vec<WrapFrame> = Vec::new();
    while let Some(ob) = queue.pop() {
        match ob {
            PatObligation::Bind(dsym, val) => {
                wraps.push(WrapFrame::Let {
                    name: dsym,
                    value: val,
                });
            }
            PatObligation::Sub(pid, val, ty) => {
                step_pat_obligation(
                    ctx, pid, val, &ty, fail_call, sym_map, span, &mut queue, &mut wraps,
                )?;
            }
        }
    }
    Ok(apply_wrap_frames(ctx, wraps, on_ok, span))
}

#[expect(
    clippy::too_many_arguments,
    reason = "single-step obligation dispatcher sharing lowerer, queues, and wrap frame stack"
)]
fn step_pat_obligation(
    ctx: &mut KernelLowerer<'_>,
    pid: PatId,
    val: TermId,
    ty: &PatType,
    fail_call: TermId,
    sym_map: &FastHashMap<SymId, SymId>,
    span: Span,
    queue: &mut Vec<PatObligation>,
    wraps: &mut Vec<WrapFrame>,
) -> Result<(), ElabError> {
    let pat = ctx
        .ast
        .pat(pid)
        .cloned()
        .ok_or(ElabError::UnsupportedExpr {
            kind: "missing match pattern",
            span,
        })?;
    check_kpat_guard_plan(ctx, pid, &pat, val, fail_call, span, wraps)?;
    match pat {
        Pat::Wild => Ok(()),
        Pat::Name(sym) => {
            if let Some(dsym) = resolve_ksym(ctx, pid, sym, sym_map) {
                wraps.push(WrapFrame::Let {
                    name: dsym,
                    value: val,
                });
            }
            Ok(())
        }
        Pat::Range { low, kind, high } => {
            let cond = emit_krange_cond(ctx, val, low, kind, high, span)?;
            wraps.push(WrapFrame::If {
                cond,
                fail: fail_call,
            });
            Ok(())
        }
        Pat::Is { binder, ty: ast_ty } => {
            let cond = emit_kis_pat_cond(ctx, pid, val, ty, ast_ty, span)?;
            wraps.push(WrapFrame::If {
                cond,
                fail: fail_call,
            });
            if let Some(sym) = binder
                && let Some(dsym) = resolve_ksym(ctx, pid, sym, sym_map)
            {
                wraps.push(WrapFrame::Let {
                    name: dsym,
                    value: val,
                });
            }
            Ok(())
        }
        other => {
            if let Some(lit) = scalar_pat_kvalue(ctx, &other) {
                wraps.push(WrapFrame::MatchLit {
                    scrut: val,
                    lit,
                    fail: fail_call,
                });
                return Ok(());
            }
            step_compound_obligation(
                ctx, pid, other, val, ty, fail_call, sym_map, span, queue, wraps,
            )
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "compound obligation dispatcher sharing lowerer, pattern id, queues, and wrap frame stack"
)]
fn step_compound_obligation(
    ctx: &mut KernelLowerer<'_>,
    pid: PatId,
    pat: Pat,
    val: TermId,
    ty: &PatType,
    fail_call: TermId,
    sym_map: &FastHashMap<SymId, SymId>,
    span: Span,
    queue: &mut Vec<PatObligation>,
    wraps: &mut Vec<WrapFrame>,
) -> Result<(), ElabError> {
    match pat {
        Pat::Tuple(items) => push_ktuple_obligations(ctx, &items, val, ty, span, queue),
        Pat::Record(fields) | Pat::Ctor { fields, .. } => {
            push_kfield_obligations(ctx, pid, &fields, val, ty, sym_map, queue);
        }
        Pat::Atom {
            name,
            positional,
            fields,
        } => step_katom_obligation(
            ctx,
            pid,
            name,
            &positional,
            &fields,
            val,
            ty,
            fail_call,
            sym_map,
            span,
            queue,
            wraps,
        ),
        Pat::Or(alts) if !alts.is_empty() => {
            if let Some(cond) =
                crate::interval_set::try_lower_kor_interval_set(ctx, pid, &alts, val, span)
            {
                wraps.push(WrapFrame::If {
                    cond,
                    fail: fail_call,
                });
            } else {
                lower_nested_kor_obligation(ctx, &alts, val, ty, fail_call, sym_map, span, wraps)?;
            }
        }
        _ => {
            return Err(ElabError::UnsupportedExpr {
                kind: "unsupported match pattern",
                span,
            });
        }
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "atom obligation helper emits MatchAtom, optional payload NotAtom guard, and payload sub-obligations"
)]
fn step_katom_obligation(
    ctx: &mut KernelLowerer<'_>,
    pid: PatId,
    name: SymId,
    positional: &[PatId],
    fields: &[PatField],
    val: TermId,
    ty: &PatType,
    fail_call: TermId,
    sym_map: &FastHashMap<SymId, SymId>,
    span: Span,
    queue: &mut Vec<PatObligation>,
    wraps: &mut Vec<WrapFrame>,
) {
    if positional.is_empty() && fields.is_empty() {
        wraps.push(WrapFrame::MatchAtom {
            scrut: val,
            name,
            pay_sym: None,
            fail: fail_call,
        });
        return;
    }
    let pay_sym = ctx.fresh_sym();
    let pay_var = ctx.arena.alloc_spanned(Term::Var(pay_sym), span);
    wraps.push(WrapFrame::MatchAtom {
        scrut: val,
        name,
        pay_sym: Some(pay_sym),
        fail: fail_call,
    });
    if ctx
        .typed
        .pat_guard_plan(pid)
        .is_some_and(|p| p.guard_not_atom)
    {
        wraps.push(WrapFrame::NotAtom {
            scrut: pay_var,
            fail: fail_call,
        });
    }
    let pay_ty = ty.project_atom_payload(&ctx.typed.arena, name);
    if !fields.is_empty() {
        if let Some(plan) = ctx.typed.atom_pat_slot_plan(pid) {
            crate::elab::corpus_khelpers::push_katom_slot_obligations(
                ctx,
                (fields, plan),
                (pay_var, &pay_ty),
                sym_map,
                queue,
            );
        } else {
            push_kfield_obligations(ctx, pid, fields, pay_var, &pay_ty, sym_map, queue);
        }
    } else if positional.len() == 1 {
        queue.push(PatObligation::Sub(positional[0], pay_var, pay_ty));
    } else {
        push_ktuple_obligations(ctx, positional, pay_var, &pay_ty, span, queue);
    }
}
