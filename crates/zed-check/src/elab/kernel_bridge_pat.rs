//! Flat `else`-handler and exact guarded `match`-pattern translation for [`KernelLowerer`].

use std::collections::BTreeSet;

use zed_intern::SymId;
use zed_kernel::{MatchArm as KMatchArm, Pattern as KPattern, Term, TermId, Value};
use zed_num::{CanonF64, Int};
use zed_resolve::Resolution;
use zed_span::Span;
use zed_syntax::ast::{ElseArm, MatchArm, Pat, PatId};

use crate::elab::ElabError;
use crate::elab::kernel_bridge::{KernelLowerer, def_sym};
use crate::elab::kernel_bridge_step::{drain_terms, pop_term};
use crate::elab::lower_ty::unescape_string_lit;
use crate::failure::{ElsePatKind, classify_else_pat};
use crate::lit::{parse_float_lexeme, parse_int_lexeme};

/// Lowers a multi-arm `else` chain into a SINGLE flat `Term::Match` so earlier
/// handler bodies returning failure atoms are NOT re-caught by later arms.
pub(crate) fn finish_kelse(
    ctx: &mut KernelLowerer<'_>,
    arms: &[ElseArm],
    span: Span,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let arm_bodies = drain_terms(vals, arms.len());
    let base = pop_term(vals);
    let mut match_arms: Vec<KMatchArm> = Vec::with_capacity(arms.len() + 2);
    let mut seen_tags: BTreeSet<SymId> = BTreeSet::new();
    let mut has_default = false;

    for (arm, body_term) in arms.iter().zip(arm_bodies) {
        if has_default {
            break;
        }
        match classify_else_pat(ctx.ast, arm.pat) {
            ElsePatKind::Tags {
                tags,
                payload_binders,
            } => {
                for tag in tags {
                    if !seen_tags.insert(tag) {
                        continue;
                    }
                    let matching: Vec<PatId> = payload_binders
                        .iter()
                        .filter_map(|&(pid, t)| (t == tag).then_some(pid))
                        .collect();
                    push_else_tag_arms(ctx, tag, &matching, body_term, arm.span, &mut match_arms)?;
                }
            }
            ElsePatKind::CatchAll { binder } => {
                let bind_sym = binder.and_then(|(pid, _)| match ctx.resolved.pat_resolution(pid) {
                    Some(Resolution::Single(d)) => Some(def_sym(*d)),
                    _ => None,
                });
                match_arms.push(KMatchArm {
                    pattern: KPattern::AnyAtom(bind_sym),
                    body: body_term,
                });
                has_default = true;
            }
        }
    }

    let ok_sym = ctx.fresh_sym();
    let ok_var = ctx.arena.alloc_spanned(Term::Var(ok_sym), span);
    match_arms.push(KMatchArm {
        pattern: KPattern::Bind(ok_sym),
        body: ok_var,
    });
    vals.push(ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: base,
            arms: match_arms,
        },
        span,
    ));
    Ok(())
}

fn push_else_tag_arms(
    ctx: &KernelLowerer<'_>,
    tag: SymId,
    matching: &[PatId],
    body: TermId,
    span: Span,
    out: &mut Vec<KMatchArm>,
) -> Result<(), ElabError> {
    if matching.is_empty() {
        out.push(KMatchArm {
            pattern: KPattern::Atom {
                name: tag,
                payload: Vec::new(),
            },
            body,
        });
        out.push(KMatchArm {
            pattern: KPattern::Atom {
                name: tag,
                payload: vec![KPattern::Wildcard],
            },
            body,
        });
        return Ok(());
    }
    let pats = if matching.len() == 1 {
        lower_kpatterns(ctx, matching[0], span)?
    } else {
        let mut elem_pats = Vec::with_capacity(matching.len());
        for &pid in matching {
            let mut sub = lower_kpatterns(ctx, pid, span)?;
            elem_pats.push(sub.pop().unwrap_or(KPattern::Wildcard));
        }
        vec![KPattern::Tuple(elem_pats)]
    };
    for p in pats {
        out.push(KMatchArm {
            pattern: KPattern::Atom {
                name: tag,
                payload: vec![p],
            },
            body,
        });
    }
    Ok(())
}

pub(crate) fn finish_kmatch(
    ctx: &mut KernelLowerer<'_>,
    arms: &[MatchArm],
    span: Span,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let total_vals: usize = arms
        .iter()
        .map(|a| 1 + usize::from(a.guard.is_some()))
        .sum();
    let mut flat_vals = drain_terms(vals, total_vals).into_iter();
    let scrutinee = pop_term(vals);

    let mut lowered: Vec<(&MatchArm, Option<TermId>, TermId)> = Vec::with_capacity(arms.len());
    let mut any_guard = false;
    for arm in arms {
        let guard_term = if arm.guard.is_some() {
            any_guard = true;
            flat_vals.next()
        } else {
            None
        };
        let body = flat_vals.next().unwrap_or(TermId(0));
        lowered.push((arm, guard_term, body));
    }

    if !any_guard {
        let mut karms = Vec::with_capacity(arms.len());
        for (arm, _, body) in lowered {
            for pat in lower_kpatterns(ctx, arm.pat, arm.span)? {
                karms.push(KMatchArm { pattern: pat, body });
            }
        }
        vals.push(ctx.arena.alloc_spanned(
            Term::Match {
                scrutinee,
                arms: karms,
            },
            span,
        ));
        return Ok(());
    }

    let s_sym = ctx.fresh_sym();
    let rest = build_guarded_kmatch(ctx, s_sym, lowered, span)?;
    vals.push(ctx.arena.alloc_spanned(
        Term::Let {
            name: s_sym,
            value: scrutinee,
            body: rest,
        },
        span,
    ));
    Ok(())
}

fn build_guarded_kmatch(
    ctx: &mut KernelLowerer<'_>,
    s_sym: SymId,
    lowered: Vec<(&MatchArm, Option<TermId>, TermId)>,
    span: Span,
) -> Result<TermId, ElabError> {
    let mut rest = ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span);
    for (arm, guard_opt, body) in lowered.into_iter().rev() {
        let pats = lower_kpatterns(ctx, arm.pat, arm.span)?;
        let s_var = ctx.arena.alloc_spanned(Term::Var(s_sym), arm.span);
        if let Some(g_term) = guard_opt {
            rest = wrap_guarded_arm(ctx, s_var, pats, g_term, body, rest, arm.span);
        } else {
            let mut karms: Vec<KMatchArm> = pats
                .into_iter()
                .map(|pattern| KMatchArm { pattern, body })
                .collect();
            karms.push(KMatchArm {
                pattern: KPattern::Wildcard,
                body: rest,
            });
            rest = ctx.arena.alloc_spanned(
                Term::Match {
                    scrutinee: s_var,
                    arms: karms,
                },
                arm.span,
            );
        }
    }
    Ok(rest)
}

fn wrap_guarded_arm(
    ctx: &mut KernelLowerer<'_>,
    s_var: TermId,
    pats: Vec<KPattern>,
    g_term: TermId,
    body: TermId,
    rest: TermId,
    span: Span,
) -> TermId {
    let thunk_sym = ctx.fresh_sym();
    let thunk = ctx.arena.alloc_spanned(
        Term::Lambda {
            params: Vec::new(),
            body: rest,
        },
        span,
    );
    let thunk_var = ctx.arena.alloc_spanned(Term::Var(thunk_sym), span);
    let call_else = ctx.arena.alloc_spanned(
        Term::App {
            callee: thunk_var,
            args: Vec::new(),
        },
        span,
    );
    let guarded_body = ctx.arena.alloc_spanned(
        Term::If {
            cond: g_term,
            then_br: body,
            else_br: call_else,
        },
        span,
    );
    let mut karms: Vec<KMatchArm> = pats
        .into_iter()
        .map(|pattern| KMatchArm {
            pattern,
            body: guarded_body,
        })
        .collect();
    karms.push(KMatchArm {
        pattern: KPattern::Wildcard,
        body: call_else,
    });
    let m = ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: s_var,
            arms: karms,
        },
        span,
    );
    ctx.arena.alloc_spanned(
        Term::Let {
            name: thunk_sym,
            value: thunk,
            body: m,
        },
        span,
    )
}

fn lower_kpatterns(
    ctx: &KernelLowerer<'_>,
    pid: PatId,
    span: Span,
) -> Result<Vec<KPattern>, ElabError> {
    let pat = ctx.ast.pat(pid).ok_or(ElabError::UnsupportedExpr {
        kind: "missing match pattern",
        span,
    })?;
    match pat {
        Pat::Wild => Ok(vec![KPattern::Wildcard]),
        Pat::Name(_) => match ctx.resolved.pat_resolution(pid) {
            Some(Resolution::Single(d)) => Ok(vec![KPattern::Bind(def_sym(*d))]),
            _ => Ok(vec![KPattern::Wildcard]),
        },
        Pat::Bool(b) => Ok(vec![KPattern::Lit(Value::Bool(*b))]),
        Pat::Int { neg, text } => {
            let n = ctx
                .interner
                .resolve(*text)
                .and_then(|s| parse_int_lexeme(s, *neg))
                .unwrap_or_else(Int::zero);
            Ok(vec![KPattern::Lit(Value::Int(n))])
        }
        Pat::Float { neg, text } => {
            let v = ctx
                .interner
                .resolve(*text)
                .and_then(|s| parse_float_lexeme(s, *neg))
                .map_or(0.0, |(f, _)| f);
            Ok(vec![KPattern::Lit(Value::F64(CanonF64::new(v)))])
        }
        Pat::String(sym) => {
            let s = ctx
                .interner
                .resolve(*sym)
                .and_then(unescape_string_lit)
                .unwrap_or_default();
            Ok(vec![KPattern::Lit(Value::Str(s))])
        }
        Pat::Or(items) if !items.is_empty() => {
            let mut out = Vec::new();
            for &sub in items {
                out.extend(lower_kpatterns(ctx, sub, span)?);
            }
            Ok(out)
        }
        Pat::Atom {
            name,
            positional,
            fields,
        } if fields.is_empty() => {
            let subs = lower_kpat_list(ctx, positional, span)?;
            let payload = if subs.len() > 1 {
                vec![KPattern::Tuple(subs)]
            } else {
                subs
            };
            Ok(vec![KPattern::Atom {
                name: *name,
                payload,
            }])
        }
        Pat::Tuple(items) => Ok(vec![KPattern::Tuple(lower_kpat_list(ctx, items, span)?)]),
        _ => Err(ElabError::UnsupportedExpr {
            kind: "unsupported match pattern",
            span,
        }),
    }
}

fn lower_kpat_list(
    ctx: &KernelLowerer<'_>,
    items: &[PatId],
    span: Span,
) -> Result<Vec<KPattern>, ElabError> {
    let mut subs = Vec::with_capacity(items.len());
    for &p in items {
        let mut sp = lower_kpatterns(ctx, p, span)?;
        subs.push(sp.pop().unwrap_or(KPattern::Wildcard));
    }
    Ok(subs)
}

pub(crate) fn bind_else_pat_syms(ctx: &mut KernelLowerer<'_>, pat: Option<PatId>) {
    if let Some(pid) = pat {
        bind_kpat_syms(ctx, pid);
    }
}

pub(crate) fn bind_kpat_syms(ctx: &mut KernelLowerer<'_>, root: PatId) {
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        let Some(pat) = ctx.ast.pat(pid).cloned() else {
            continue;
        };
        match pat {
            Pat::Name(sym) => {
                if let Some(Resolution::Single(d)) = ctx.resolved.pat_resolution(pid) {
                    ctx.bind_scope(sym, def_sym(*d));
                }
            }
            Pat::Tuple(items) | Pat::Or(items) => stack.extend(items),
            Pat::Atom { positional, .. } => stack.extend(positional),
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check_module_source;
    use crate::elab::kernel_bridge::lower_unit_to_kernel;
    use zed_intern::Interner;
    use zed_span::FileId;

    #[test]
    fn kernel_pat_handles_duplicate_else_tags_and_multi_arm_guards() {
        let mut interner = Interner::new();
        let (p, r, t) = check_module_source(
            FileId(0),
            "g() -> int | #a = #a;\nf() -> int = g() else #a -> 1 else #a -> 2;\n",
            &mut interner,
        );
        let oracle = lower_unit_to_kernel(&p.arena, &p.top_decls, &r, &t, &interner);
        assert!(oracle.is_ok());
        if let Ok(o) = oracle {
            let fs = interner.intern("f");
            assert_eq!(
                o.eval_call(fs, &[], &mut interner).ok(),
                Some(Value::Int(Int::from(1)))
            );
        }
    }
}
