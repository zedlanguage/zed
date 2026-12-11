//! Kernel pattern condition, wrap-frame, and binder helpers for
//! [`crate::elab::kernel_bridge_pat_ext`].

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_kernel::{MatchArm as KMatchArm, Pattern as KPattern, Prim, Term, TermId, Value};
use zed_num::{CanonF64, Int, Rat};
use zed_span::Span;
use zed_syntax::ast::{Pat, PatField, PatId, RangeKind, Type as AstType};
use zed_types::Carrier;

use crate::elab::ElabError;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_pat_ext::PatObligation;
use crate::elab::lower_is::emit_kdynamic_is_pat_or_err;
use crate::elab::lower_ty::{parse_rat_lit, unescape_string_lit};
use crate::elab::pat_ty::PatType;
use crate::lit::{parse_float_lexeme, parse_int_lexeme};

pub(crate) fn scalar_pat_kvalue(ctx: &KernelLowerer<'_>, pat: &Pat) -> Option<Value> {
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
        Pat::Tuple(items) if items.is_empty() => Some(Value::Unit),
        _ => None,
    }
}

pub(crate) enum WrapFrame {
    Let {
        name: SymId,
        value: TermId,
    },
    If {
        cond: TermId,
        fail: TermId,
    },
    MatchLit {
        scrut: TermId,
        lit: Value,
        fail: TermId,
    },
    MatchAtom {
        scrut: TermId,
        name: SymId,
        pay_sym: Option<SymId>,
        fail: TermId,
    },
    NotAtom {
        scrut: TermId,
        fail: TermId,
    },
}

pub(crate) fn apply_wrap_frames(
    ctx: &mut KernelLowerer<'_>,
    mut wraps: Vec<WrapFrame>,
    on_ok: TermId,
    span: Span,
) -> TermId {
    let mut cur = on_ok;
    while let Some(w) = wraps.pop() {
        cur = match w {
            WrapFrame::Let { name, value } => ctx.arena.alloc_spanned(
                Term::Let {
                    name,
                    value,
                    body: cur,
                },
                span,
            ),
            WrapFrame::If { cond, fail } => ctx.arena.alloc_spanned(
                Term::If {
                    cond,
                    then_br: cur,
                    else_br: fail,
                },
                span,
            ),
            WrapFrame::MatchLit { scrut, lit, fail } => {
                alloc_two_arm_match(ctx, scrut, KPattern::Lit(lit), cur, fail, span)
            }
            WrapFrame::MatchAtom {
                scrut,
                name,
                pay_sym,
                fail,
            } => {
                let payload = pay_sym.map_or_else(Vec::new, |ps| vec![KPattern::Bind(ps)]);
                alloc_two_arm_match(
                    ctx,
                    scrut,
                    KPattern::Atom { name, payload },
                    cur,
                    fail,
                    span,
                )
            }
            WrapFrame::NotAtom { scrut, fail } => {
                alloc_two_arm_match(ctx, scrut, KPattern::AnyAtom(None), fail, cur, span)
            }
        };
    }
    cur
}

fn alloc_two_arm_match(
    ctx: &mut KernelLowerer<'_>,
    scrutinee: TermId,
    first_pat: KPattern,
    first_body: TermId,
    else_body: TermId,
    span: Span,
) -> TermId {
    ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee,
            arms: vec![
                KMatchArm {
                    pattern: first_pat,
                    body: first_body,
                },
                KMatchArm {
                    pattern: KPattern::Wildcard,
                    body: else_body,
                },
            ],
        },
        span,
    )
}

pub(crate) fn check_kpat_guard_plan(
    ctx: &KernelLowerer<'_>,
    pid: PatId,
    pat: &Pat,
    val: TermId,
    fail: TermId,
    span: Span,
    wraps: &mut Vec<WrapFrame>,
) -> Result<(), ElabError> {
    if let Some(plan) = ctx.typed.pat_guard_plan(pid) {
        if plan.undiscriminated {
            return Err(ElabError::UnsupportedExpr {
                kind: "undiscriminated record/struct/tuple match pattern",
                span,
            });
        }
        if plan.guard_not_atom && !matches!(pat, Pat::Atom { .. }) {
            wraps.push(WrapFrame::NotAtom { scrut: val, fail });
        }
    }
    Ok(())
}

pub(crate) fn push_kfield_obligations(
    ctx: &mut KernelLowerer<'_>,
    pid: PatId,
    fields: &[PatField],
    rec_val: TermId,
    rec_ty: &PatType,
    sym_map: &FastHashMap<SymId, SymId>,
    queue: &mut Vec<PatObligation>,
) {
    let indices: Vec<usize> = match ctx
        .typed
        .pat_guard_plan(pid)
        .filter(|p| !p.active_field_order.is_empty())
    {
        Some(plan) => plan.active_field_order.clone(),
        None => (0..fields.len()).collect(),
    };
    let mut cur_ty = rec_ty.clone();
    let mut active_items = Vec::new();
    for idx in indices {
        if let Some(f) = fields.get(idx)
            && let Some(sub) = f.pat
            && !matches!(ctx.ast.pat(sub), Some(Pat::Wild | Pat::Name(_)))
        {
            let fty = cur_ty.project_record_field(&ctx.typed.arena, f.name);
            active_items.push((f, sub, fty));
            cur_ty =
                cur_ty.filter_record_field(&ctx.typed.arena, ctx.ast, ctx.interner, f.name, sub);
        }
    }
    // Queue pure bindings FIRST (LIFO -> run LAST, strictly AFTER all tag/literal
    // field tests have passed so missing variant fields are never projected).
    for f in fields.iter().rev() {
        let is_pure_bind = match f.pat {
            None => true,
            Some(sub) => matches!(ctx.ast.pat(sub), Some(Pat::Wild | Pat::Name(_))),
        };
        if !is_pure_bind {
            continue;
        }
        let fv = ctx.arena.alloc_spanned(
            Term::Field {
                target: rec_val,
                field: f.name,
            },
            f.span,
        );
        if let Some(sub) = f.pat {
            let fty = cur_ty.project_record_field(&ctx.typed.arena, f.name);
            queue.push(PatObligation::Sub(sub, fv, fty));
        } else if let Some(&dsym) = sym_map.get(&f.name) {
            queue.push(PatObligation::Bind(dsym, fv));
        }
    }
    // Queue non-trivial field tests SECOND in reverse dependency order (LIFO -> pop FIRST!).
    for (f, sub, fty) in active_items.into_iter().rev() {
        let fv = ctx.arena.alloc_spanned(
            Term::Field {
                target: rec_val,
                field: f.name,
            },
            f.span,
        );
        queue.push(PatObligation::Sub(sub, fv, fty));
    }
}

pub(crate) fn push_ktuple_obligations(
    ctx: &mut KernelLowerer<'_>,
    items: &[PatId],
    val: TermId,
    tup_ty: &PatType,
    span: Span,
    queue: &mut Vec<PatObligation>,
) {
    let mut cur_ty = tup_ty.clone();
    let mut elem_tys = Vec::with_capacity(items.len());
    for (i, &sub) in items.iter().enumerate() {
        let ety = cur_ty.project_tuple_elem(&ctx.typed.arena, items.len(), i);
        elem_tys.push(ety);
        if !matches!(ctx.ast.pat(sub), Some(Pat::Wild | Pat::Name(_))) {
            cur_ty = cur_ty.filter_tuple_elem(
                &ctx.typed.arena,
                ctx.ast,
                ctx.interner,
                items.len(),
                i,
                sub,
            );
        }
    }
    for (i, (&sub, ety)) in items.iter().zip(elem_tys).enumerate().rev() {
        let idx_t = ctx
            .arena
            .alloc_spanned(Term::Lit(Value::Int(Int::from(i as i64))), span);
        let ev = ctx.arena.alloc_spanned(
            Term::Prim {
                prim: Prim::TupleGet,
                args: vec![val, idx_t],
            },
            span,
        );
        queue.push(PatObligation::Sub(sub, ev, ety));
    }
}

pub(crate) fn emit_krange_cond(
    ctx: &mut KernelLowerer<'_>,
    val: TermId,
    low: PatId,
    kind: RangeKind,
    high: Option<PatId>,
    span: Span,
) -> Result<TermId, ElabError> {
    let lo_int = kpat_int(ctx, low, span)?;
    let lo_t = ctx.arena.alloc_spanned(Term::Lit(Value::Int(lo_int)), span);
    let ge_lo = ctx.arena.alloc_spanned(
        Term::Prim {
            prim: Prim::Ge,
            args: vec![val, lo_t],
        },
        span,
    );
    let Some(hi_pid) = high else {
        return Ok(ge_lo);
    };
    let hi_int = kpat_int(ctx, hi_pid, span)?;
    let hi_t = ctx.arena.alloc_spanned(Term::Lit(Value::Int(hi_int)), span);
    let op = if matches!(kind, RangeKind::Below) {
        Prim::Lt
    } else {
        Prim::Le
    };
    let hi_cmp = ctx.arena.alloc_spanned(
        Term::Prim {
            prim: op,
            args: vec![val, hi_t],
        },
        span,
    );
    let f_lit = ctx.arena.alloc_spanned(Term::Lit(Value::Bool(false)), span);
    Ok(ctx.arena.alloc_spanned(
        Term::If {
            cond: ge_lo,
            then_br: hi_cmp,
            else_br: f_lit,
        },
        span,
    ))
}

fn kpat_int(ctx: &KernelLowerer<'_>, pid: PatId, span: Span) -> Result<Int, ElabError> {
    if let Some(Pat::Int { neg, text }) = ctx.ast.pat(pid)
        && let Some(raw) = ctx.interner.resolve(*text)
        && let Some(n) = parse_int_lexeme(raw, *neg)
    {
        return Ok(n);
    }
    Err(ElabError::UnsupportedExpr {
        kind: "non-integer range pattern bound",
        span,
    })
}

pub(crate) fn emit_kis_pat_cond(
    ctx: &mut KernelLowerer<'_>,
    pid: PatId,
    val: TermId,
    scrut_ty: &PatType,
    ast_ty: zed_syntax::ast::TypeId,
    span: Span,
) -> Result<TermId, ElabError> {
    if let Some(spec) = crate::interval_set::extract_is_pat_spec(ctx.typed, pid) {
        return Ok(crate::interval_set::emit_kernel_test_interval_set(
            ctx, &spec, val, span,
        ));
    }
    match ctx.ast.ty(ast_ty) {
        Some(AstType::Atom(sym)) => {
            let tag_lit = ctx.arena.alloc_spanned(Term::Lit(Value::atom(*sym)), span);
            Ok(ctx.arena.alloc_spanned(
                Term::Prim {
                    prim: Prim::IsAtom,
                    args: vec![val, tag_lit],
                },
                span,
            ))
        }
        Some(AstType::AnyAtom) => {
            let t = ctx.arena.alloc_spanned(Term::Lit(Value::Bool(true)), span);
            let f = ctx.arena.alloc_spanned(Term::Lit(Value::Bool(false)), span);
            Ok(ctx.arena.alloc_spanned(
                Term::Match {
                    scrutinee: val,
                    arms: vec![
                        KMatchArm {
                            pattern: KPattern::AnyAtom(None),
                            body: t,
                        },
                        KMatchArm {
                            pattern: KPattern::Wildcard,
                            body: f,
                        },
                    ],
                },
                span,
            ))
        }
        Some(AstType::LitBool(b)) => {
            let lit = ctx.arena.alloc_spanned(Term::Lit(Value::Bool(*b)), span);
            Ok(ctx.arena.alloc_spanned(
                Term::Prim {
                    prim: Prim::Eq,
                    args: vec![val, lit],
                },
                span,
            ))
        }
        Some(AstType::LitInt { neg, text }) => {
            let n = ctx
                .interner
                .resolve(*text)
                .and_then(|s| parse_int_lexeme(s, *neg))
                .unwrap_or_else(Int::zero);
            let lit = ctx.arena.alloc_spanned(Term::Lit(Value::Int(n)), span);
            Ok(ctx.arena.alloc_spanned(
                Term::Prim {
                    prim: Prim::Eq,
                    args: vec![val, lit],
                },
                span,
            ))
        }
        Some(AstType::Name(path)) if path.len() == 1 => {
            let name = ctx.interner.resolve(path[0]).unwrap_or("");
            emit_knamed_is_cond(ctx, pid, val, scrut_ty, name, span)
        }
        _ => {
            emit_kdynamic_is_pat_or_err(ctx, pid, val, "dynamic non-atom `is` match pattern", span)
        }
    }
}

fn emit_knamed_is_cond(
    ctx: &mut KernelLowerer<'_>,
    pid: PatId,
    val: TermId,
    scrut_ty: &PatType,
    name: &str,
    span: Span,
) -> Result<TermId, ElabError> {
    let target_carrier = match name {
        "int" => Some(Carrier::Int),
        "bool" => Some(Carrier::Bool),
        "f64" => Some(Carrier::F64),
        "f32" => Some(Carrier::F32),
        "rat" => Some(Carrier::Rat),
        "Utf8String" | "String" => Some(Carrier::Utf8String),
        "Bytes" => Some(Carrier::Bytes),
        "Unit" => Some(Carrier::Unit),
        _ => None,
    };
    let Some(carrier) = target_carrier else {
        return emit_kdynamic_is_pat_or_err(
            ctx,
            pid,
            val,
            "dynamic non-atom `is` match pattern",
            span,
        );
    };
    let scrut_carriers = scrut_ty.carriers(&ctx.typed.arena);
    if !scrut_carriers.contains(carrier) {
        return Ok(ctx.arena.alloc_spanned(Term::Lit(Value::Bool(false)), span));
    }
    if scrut_carriers == carrier.mask() {
        return Ok(ctx.arena.alloc_spanned(Term::Lit(Value::Bool(true)), span));
    }
    if scrut_carriers.diff(Carrier::Atom.mask()) == carrier.mask() {
        let f = ctx.arena.alloc_spanned(Term::Lit(Value::Bool(false)), span);
        let t = ctx.arena.alloc_spanned(Term::Lit(Value::Bool(true)), span);
        return Ok(ctx.arena.alloc_spanned(
            Term::Match {
                scrutinee: val,
                arms: vec![
                    KMatchArm {
                        pattern: KPattern::AnyAtom(None),
                        body: f,
                    },
                    KMatchArm {
                        pattern: KPattern::Wildcard,
                        body: t,
                    },
                ],
            },
            span,
        ));
    }
    emit_kdynamic_is_pat_or_err(
        ctx,
        pid,
        val,
        "dynamic multi-carrier `is` match pattern",
        span,
    )
}
