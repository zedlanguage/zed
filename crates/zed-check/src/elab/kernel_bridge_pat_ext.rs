//! Extended `zed-kernel` pattern lowering for R2 patterns (`Record`, `Ctor`,
//! `Range`, `Is`, `Rat`, named-field `Atom`, nested `Or`, and binder-carrying
//! `Or`) using existing `Term::If`, `Term::Match`, `Term::Field`, and `Term::Let`.

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_kernel::{Term, TermId, Value};
use zed_num::{CanonF64, Int, Rat};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Pat, PatField, PatId};
use zed_types::TypeId;

use crate::TypedUnit;
use crate::elab::ElabError;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_pat_cond::{
    WrapFrame, apply_wrap_frames, check_kpat_guard_plan, collect_kpat_binders, emit_kis_pat_cond,
    emit_krange_cond, flatten_top_or, push_kfield_obligations, push_ktuple_obligations,
    resolve_ksym,
};
use crate::elab::lower_ty::{parse_rat_lit, unescape_string_lit};
use crate::lit::{parse_float_lexeme, parse_int_lexeme};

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
    let fail_sym = ctx.fresh_sym();
    let fail_thunk = ctx.arena.alloc_spanned(
        Term::Lambda {
            params: Vec::new(),
            body: rest,
        },
        span,
    );
    let fail_var = ctx.arena.alloc_spanned(Term::Var(fail_sym), span);
    let fail_call = ctx.arena.alloc_spanned(
        Term::App {
            callee: fail_var,
            args: Vec::new(),
        },
        span,
    );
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
    let decision = if top_leaves.len() == 1 {
        compile_pat_obligations(
            ctx,
            s_var,
            top_leaves[0],
            scrut_ty,
            success_body,
            fail_call,
            &sym_map,
            span,
        )?
    } else {
        lower_multi_leaf_or(
            ctx,
            s_var,
            &top_leaves,
            scrut_ty,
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
    scrut_ty: TypeId,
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
        let alt_fail_sym = ctx.fresh_sym();
        let alt_thunk = ctx.arena.alloc_spanned(
            Term::Lambda {
                params: Vec::new(),
                body: next_alt,
            },
            span,
        );
        let af_var = ctx.arena.alloc_spanned(Term::Var(alt_fail_sym), span);
        let af_call = ctx.arena.alloc_spanned(
            Term::App {
                callee: af_var,
                args: Vec::new(),
            },
            span,
        );
        let tried =
            compile_pat_obligations(ctx, s_var, leaf, scrut_ty, ok_call, af_call, sym_map, span)?;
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
    Sub(PatId, TermId, TypeId),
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
    root_ty: TypeId,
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
                    ctx, pid, val, ty, fail_call, sym_map, span, &mut queue, &mut wraps,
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
    ty: TypeId,
    fail_call: TermId,
    sym_map: &FastHashMap<SymId, SymId>,
    span: Span,
    queue: &mut Vec<PatObligation>,
    wraps: &mut Vec<WrapFrame>,
) -> Result<(), ElabError> {
    let any_ty = ctx.typed.arena.any;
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
            let cond = emit_kis_pat_cond(ctx, val, ty, ast_ty, span)?;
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
                ctx, pid, other, val, ty, any_ty, fail_call, sym_map, span, queue, wraps,
            )
        }
    }
}

fn scalar_pat_kvalue(ctx: &KernelLowerer<'_>, pat: &Pat) -> Option<Value> {
    match pat {
        Pat::Bool(v) => Some(Value::Bool(*v)),
        Pat::Int { neg, text } => {
            let n = ctx
                .interner
                .resolve(*text)
                .and_then(|s| parse_int_lexeme(s, *neg))
                .unwrap_or_else(Int::zero);
            Some(Value::Int(n))
        }
        Pat::Rat { neg, text } => {
            let raw = ctx.interner.resolve(*text).unwrap_or("0r");
            let base = match parse_rat_lit(raw) {
                Some(r) => r,
                None => Rat::from_int(Int::zero()),
            };
            Some(Value::Rat(if *neg { base.neg() } else { base }))
        }
        Pat::Float { neg, text } => {
            let v = ctx
                .interner
                .resolve(*text)
                .and_then(|s| parse_float_lexeme(s, *neg))
                .map_or(0.0, |(f, _)| f);
            Some(Value::F64(CanonF64::new(v)))
        }
        Pat::String(sym) => {
            let s = ctx
                .interner
                .resolve(*sym)
                .and_then(unescape_string_lit)
                .unwrap_or_default();
            Some(Value::Str(s))
        }
        _ => None,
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
    ty: TypeId,
    any_ty: TypeId,
    fail_call: TermId,
    sym_map: &FastHashMap<SymId, SymId>,
    span: Span,
    queue: &mut Vec<PatObligation>,
    wraps: &mut Vec<WrapFrame>,
) -> Result<(), ElabError> {
    match pat {
        Pat::Tuple(items) => push_ktuple_obligations(ctx, &items, val, any_ty, span, queue),
        Pat::Record(fields) | Pat::Ctor { fields, .. } => {
            push_kfield_obligations(ctx, pid, &fields, val, any_ty, sym_map, queue);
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
            any_ty,
            fail_call,
            sym_map,
            span,
            queue,
            wraps,
        ),
        Pat::Or(alts) if !alts.is_empty() => {
            let t_lit = ctx.arena.alloc_spanned(Term::Lit(Value::Bool(true)), span);
            let mut cur = ctx.arena.alloc_spanned(Term::Lit(Value::Bool(false)), span);
            let empty = FastHashMap::default();
            for &alt in alts.iter().rev() {
                cur = compile_pat_obligations(ctx, val, alt, ty, t_lit, cur, &empty, span)?;
            }
            wraps.push(WrapFrame::If {
                cond: cur,
                fail: fail_call,
            });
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
    any_ty: TypeId,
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
    if !fields.is_empty() {
        push_kfield_obligations(ctx, pid, fields, pay_var, any_ty, sym_map, queue);
    } else if positional.len() == 1 {
        queue.push(PatObligation::Sub(positional[0], pay_var, any_ty));
    } else {
        push_ktuple_obligations(ctx, positional, pay_var, any_ty, span, queue);
    }
}
