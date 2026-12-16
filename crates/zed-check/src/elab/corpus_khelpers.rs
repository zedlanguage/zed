//! `zed-kernel` lowering helpers for corpus-driven surface constructs:
//! - `Expr::Name` resolution + first-class prelude function eta-wrapping
//! - Named-field atom constructors with canonical slot permutation
//! - `char32(int | Utf8String) -> char32 | #invalid` scalar validation
//! - Destructuring `TupleParam` lambda parameters (`enter_klambda_impl` / `wrap_kparam_pats`)
//! - Named-field `Pat::Atom` slot obligation lowering (`push_katom_slot_obligations`)

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_kernel::{Prim, Term, TermId, Value};
use zed_num::Int;
use zed_resolve::{DefKind, Resolution};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, ExprId, Param, Pat, PatField, PatId};

use crate::atom_fields::AtomFieldSlotPlan;
use crate::elab::ElabError;
use crate::elab::kernel_bridge::{KernelLowerer, def_sym};
use crate::elab::kernel_bridge_pat_ext::PatObligation;
use crate::elab::kernel_bridge_step::KStep;
use crate::elab::pat_ty::PatType;

/// Emits kernel `Match` testing `Pattern::AnyAtom(None)` (optionally inverted)
/// for `x is #_` and non-atom complement tests (`x is T` on `T | #atoms`).
pub(crate) fn emit_kernel_is_any_atom(
    ctx: &mut KernelLowerer<'_>,
    target: TermId,
    invert: bool,
    span: Span,
) -> TermId {
    let on_atom = ctx
        .arena
        .alloc_spanned(Term::Lit(Value::Bool(!invert)), span);
    let on_other = ctx
        .arena
        .alloc_spanned(Term::Lit(Value::Bool(invert)), span);
    ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: target,
            arms: vec![
                zed_kernel::MatchArm {
                    pattern: zed_kernel::Pattern::AnyAtom(None),
                    body: on_atom,
                },
                zed_kernel::MatchArm {
                    pattern: zed_kernel::Pattern::Wildcard,
                    body: on_other,
                },
            ],
        },
        span,
    )
}

/// Lowers `Expr::Name` in [`KernelLowerer`], handling overload-alias bindings,
/// first-class prelude functions (`min`, `max`, `abs`, bitwise ops), and
/// ordinary variable/function references.
pub(crate) fn lower_kname(
    ctx: &mut KernelLowerer<'_>,
    eid: ExprId,
    sym: SymId,
    span: Span,
    work: &[KStep],
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let def_id = match ctx.typed.selected_call(eid) {
        Some(d) => d,
        None => match ctx.resolved.expr_resolution(eid) {
            Some(Resolution::Single(d)) if !ctx.overload_alias_defs.contains(d) => *d,
            Some(Resolution::Single(_) | Resolution::Overload(_)) => {
                let n = work.len();
                if n >= 2
                    && matches!(work[n - 1], KStep::PopNonTail)
                    && let KStep::BindKStmt { targets, span: bs } = &work[n - 2]
                    && let [BindTarget::Name(bsym)] = targets.as_slice()
                    && let Some(&tdef) = ctx.binder_defs.get(&(*bsym, *bs))
                    && ctx.is_overload_alias_type(tdef)
                {
                    ctx.overload_alias_defs.insert(tdef);
                    vals.push(ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span));
                    return Ok(());
                }
                return Err(ElabError::UnsupportedExpr {
                    kind: "multi-arm overload value",
                    span,
                });
            }
            _ => return Err(ElabError::UnresolvedBinding { name: sym, span }),
        },
    };
    if matches!(
        ctx.resolved.def(def_id).map(|d| d.kind),
        Some(DefKind::Prelude { is_func: true })
    ) && let Some(lam) = try_eta_wrap_kprelude(ctx, sym, span)
    {
        vals.push(lam);
        return Ok(());
    }
    crate::elab::lower_overload_val::push_kfunc_ref(ctx, eid, def_id, span, vals)
}

fn try_eta_wrap_kprelude(ctx: &mut KernelLowerer<'_>, sym: SymId, span: Span) -> Option<TermId> {
    let name = ctx.interner.resolve(sym)?;
    if name == "abs" {
        let p0 = ctx.fresh_sym();
        let v0 = kvar(ctx, p0, span);
        let body = kprim(ctx, Prim::Abs, vec![v0], span);
        return Some(ctx.arena.alloc_spanned(
            Term::Lambda {
                params: vec![p0],
                body,
            },
            span,
        ));
    }
    let prim = match name {
        "min" => Prim::Min,
        "max" => Prim::Max,
        "bitXor" => Prim::BitXor,
        "bitAnd" => Prim::BitAnd,
        "bitOr" => Prim::BitOr,
        _ => return None,
    };
    let (p0, p1) = (ctx.fresh_sym(), ctx.fresh_sym());
    let (v0, v1) = (kvar(ctx, p0, span), kvar(ctx, p1, span));
    let body = kprim(ctx, prim, vec![v0, v1], span);
    Some(ctx.arena.alloc_spanned(
        Term::Lambda {
            params: vec![p0, p1],
            body,
        },
        span,
    ))
}

/// Emits `Term::Atom` with canonical schema ordering for reordered named-field
/// atom constructors (`#fileTooLarge(len:, name:)`).
pub(crate) fn emit_kernel_atom_wrap(
    ctx: &mut KernelLowerer<'_>,
    call_id: ExprId,
    name: SymId,
    args: Vec<TermId>,
    span: Span,
) -> TermId {
    let payload = if let Some(perm) = ctx.typed.atom_ctor_order(call_id)
        && perm.len() == args.len()
    {
        perm.iter().map(|&i| args[i]).collect()
    } else {
        args
    };
    ctx.arena.alloc_spanned(Term::Atom { name, payload }, span)
}

/// Emits kernel validation for prelude `char32(x)` over `Utf8String` or `int`.
pub(crate) fn emit_kernel_char32(
    ctx: &mut KernelLowerer<'_>,
    x: TermId,
    arg_is_str: bool,
    span: Span,
) -> TermId {
    let x_sym = ctx.fresh_sym();
    let xv = kvar(ctx, x_sym, span);
    let invalid_sym = ctx.interner.get("invalid").unwrap_or(SymId(0));
    let invalid = ctx.arena.alloc_spanned(
        Term::Atom {
            name: invalid_sym,
            payload: Vec::new(),
        },
        span,
    );
    let body = if arg_is_str {
        let cps_sym = ctx.fresh_sym();
        let cps = kprim(ctx, Prim::StrCodepoints, vec![xv], span);
        let (cv1, cv2) = (kvar(ctx, cps_sym, span), kvar(ctx, cps_sym, span));
        let len = kprim(ctx, Prim::ArrayLen, vec![cv1], span);
        let (one, zero) = (klit_int(ctx, 1, span), klit_int(ctx, 0, span));
        let cond = kprim(ctx, Prim::Eq, vec![len, one], span);
        let ch = kprim(ctx, Prim::TupleGet, vec![cv2, zero], span);
        let br = kif(ctx, cond, ch, invalid, span);
        klet(ctx, cps_sym, cps, br, span)
    } else {
        let (xv2, xv3, xv4, xv5) = (
            kvar(ctx, x_sym, span),
            kvar(ctx, x_sym, span),
            kvar(ctx, x_sym, span),
            kvar(ctx, x_sym, span),
        );
        let (c0, c_lo, c_hi, c_max) = (
            klit_int(ctx, 0, span),
            klit_int(ctx, 0xD7FF, span),
            klit_int(ctx, 0xE000, span),
            klit_int(ctx, 0x10_FFFF, span),
        );
        let ge0 = kprim(ctx, Prim::Ge, vec![xv, c0], span);
        let le_lo = kprim(ctx, Prim::Le, vec![xv2, c_lo], span);
        let low_ok = kprim(ctx, Prim::And, vec![ge0, le_lo], span);
        let ge_hi = kprim(ctx, Prim::Ge, vec![xv3, c_hi], span);
        let le_max = kprim(ctx, Prim::Le, vec![xv4, c_max], span);
        let high_ok = kprim(ctx, Prim::And, vec![ge_hi, le_max], span);
        let ok = kprim(ctx, Prim::Or, vec![low_ok, high_ok], span);
        kif(ctx, ok, xv5, invalid, span)
    };
    klet(ctx, x_sym, x, body, span)
}

/// Enters a lambda (or block-local function with optional self-recursion) in
/// [`KernelLowerer`], allocating synthetic parameter slots for `TupleParam` patterns.
#[expect(
    clippy::too_many_arguments,
    reason = "kernel lambda lowering threads lowerer, optional lambda id, params, body, self-rec, method flag, span, and work stack"
)]
pub(crate) fn enter_klambda_impl(
    ctx: &mut KernelLowerer<'_>,
    lambda_id: Option<ExprId>,
    params: &[Param],
    body: ExprId,
    self_rec_sym: Option<(SymId, SymId)>,
    is_method: bool,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    let mark = ctx.sym_undo.len();
    let prev_non_tail = std::mem::replace(&mut ctx.non_tail_depth, 0);
    if let Some((surface, synth)) = self_rec_sym {
        ctx.bind_scope(surface, synth);
    }
    let mut psyms = Vec::with_capacity(params.len() + usize::from(is_method));
    if is_method {
        psyms.push(crate::elab::kernel_bridge::THIS_SYM);
    }
    let mut pat_slots = Vec::new();
    for (i, p) in params.iter().enumerate() {
        let pidx = u32::try_from(i).unwrap_or(u32::MAX);
        if let Some(pid) = lambda_id.and_then(|eid| ctx.ast.expr_param_pat(eid, pidx)) {
            let slot_sym = ctx.fresh_sym();
            bind_kparam_pat_scope(ctx, pid);
            psyms.push(slot_sym);
            pat_slots.push((pid, slot_sym));
        } else {
            let s = ctx.binder_or_fresh(p.name, p.span);
            ctx.bind_scope(p.name, s);
            psyms.push(s);
        }
    }
    work.push(KStep::FinishLambda {
        params: psyms,
        pat_slots,
        mark,
        prev_non_tail,
        self_rec_sym: self_rec_sym.map(|(_, synth)| synth),
        span,
    });
    work.push(KStep::EnterExpr(body));
    Ok(())
}

fn bind_kparam_pat_scope(ctx: &mut KernelLowerer<'_>, root: PatId) {
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        let Some(pat) = ctx.ast.pat(pid).cloned() else {
            continue;
        };
        let sp = ctx.ast.pat_span(pid).unwrap_or_else(Span::synthetic);
        match pat {
            Pat::Name(sym) => {
                let s = match ctx.resolved.pat_resolution(pid) {
                    Some(Resolution::Single(d)) => def_sym(*d),
                    _ => ctx.binder_or_fresh(sym, sp),
                };
                ctx.bind_scope(sym, s);
            }
            Pat::Tuple(items) => stack.extend(items.into_iter().rev()),
            Pat::Record(fields) => {
                for f in fields.into_iter().rev() {
                    if let Some(sub) = f.pat {
                        stack.push(sub);
                    } else {
                        let s = ctx.binder_or_fresh(f.name, f.span);
                        ctx.bind_scope(f.name, s);
                    }
                }
            }
            _ => {}
        }
    }
}

/// Wraps a kernel lambda body with nested `Term::Let` destructuring bindings
/// for every `TupleParam` parameter slot.
pub(crate) fn wrap_kparam_pats(
    ctx: &mut KernelLowerer<'_>,
    pat_slots: &[(PatId, SymId)],
    body: TermId,
    span: Span,
) -> TermId {
    if pat_slots.is_empty() {
        return body;
    }
    let mut lets: Vec<(SymId, TermId)> = Vec::new();
    let mut stack: Vec<(PatId, SymId)> = pat_slots.iter().rev().copied().collect();
    while let Some((pid, src_sym)) = stack.pop() {
        let Some(pat) = ctx.ast.pat(pid).cloned() else {
            continue;
        };
        let sp = ctx.ast.pat_span(pid).unwrap_or(span);
        match pat {
            Pat::Wild | Pat::Error => {}
            Pat::Name(sym) => {
                let dsym = match ctx.resolved.pat_resolution(pid) {
                    Some(Resolution::Single(d)) => def_sym(*d),
                    _ => ctx.binder_or_fresh(sym, sp),
                };
                let v = ctx.arena.alloc_spanned(Term::Var(src_sym), sp);
                lets.push((dsym, v));
            }
            Pat::Tuple(items) => {
                let next = destruct_ktuple_param(ctx, src_sym, items, sp, &mut lets);
                stack.extend(next.into_iter().rev());
            }
            Pat::Record(fields) => {
                let next = destruct_krecord_param(ctx, src_sym, fields, &mut lets);
                stack.extend(next.into_iter().rev());
            }
            _ => {}
        }
    }
    let mut cur = body;
    for (name, value) in lets.into_iter().rev() {
        cur = klet(ctx, name, value, cur, span);
    }
    cur
}

fn destruct_ktuple_param(
    ctx: &mut KernelLowerer<'_>,
    src_sym: SymId,
    items: Vec<PatId>,
    sp: Span,
    lets: &mut Vec<(SymId, TermId)>,
) -> Vec<(PatId, SymId)> {
    let mut next = Vec::with_capacity(items.len());
    for (i, sub) in items.into_iter().enumerate() {
        if matches!(ctx.ast.pat(sub), Some(Pat::Wild | Pat::Error)) {
            continue;
        }
        let sv = ctx.arena.alloc_spanned(Term::Var(src_sym), sp);
        let idx_t = klit_int(ctx, i64::try_from(i).unwrap_or(i64::MAX), sp);
        let proj = kprim(ctx, Prim::TupleGet, vec![sv, idx_t], sp);
        if let Some(Pat::Name(sym)) = ctx.ast.pat(sub).cloned() {
            let dsym = match ctx.resolved.pat_resolution(sub) {
                Some(Resolution::Single(d)) => def_sym(*d),
                _ => ctx.binder_or_fresh(sym, sp),
            };
            lets.push((dsym, proj));
        } else {
            let tmp = ctx.fresh_sym();
            lets.push((tmp, proj));
            next.push((sub, tmp));
        }
    }
    next
}

fn destruct_krecord_param(
    ctx: &mut KernelLowerer<'_>,
    src_sym: SymId,
    fields: Vec<PatField>,
    lets: &mut Vec<(SymId, TermId)>,
) -> Vec<(PatId, SymId)> {
    let mut next = Vec::new();
    for f in fields {
        let sv = ctx.arena.alloc_spanned(Term::Var(src_sym), f.span);
        let fv = ctx.arena.alloc_spanned(
            Term::Field {
                target: sv,
                field: f.name,
            },
            f.span,
        );
        if let Some(sub) = f.pat {
            let tmp = ctx.fresh_sym();
            lets.push((tmp, fv));
            next.push((sub, tmp));
        } else {
            let dsym = ctx.binder_or_fresh(f.name, f.span);
            lets.push((dsym, fv));
        }
    }
    next
}

/// Pushes kernel pattern obligations for a named-field `Pat::Atom` mapped onto
/// positional payload slots via [`AtomFieldSlotPlan`].
pub(crate) fn push_katom_slot_obligations(
    ctx: &mut KernelLowerer<'_>,
    (fields, plan): (&[PatField], &AtomFieldSlotPlan),
    (pay_var, pay_ty): (TermId, &PatType),
    sym_map: &FastHashMap<SymId, SymId>,
    queue: &mut Vec<PatObligation>,
) {
    if plan.total_arity == 1 {
        if let Some(f) = fields.first() {
            if let Some(sub) = f.pat {
                queue.push(PatObligation::Sub(sub, pay_var, pay_ty.clone()));
            } else if let Some(&dsym) = sym_map.get(&f.name) {
                queue.push(PatObligation::Bind(dsym, pay_var));
            }
        }
        return;
    }
    let mut cur_ty = pay_ty.clone();
    let mut active = Vec::new();
    for (f, &slot) in fields.iter().zip(&plan.field_slots) {
        if let Some(sub) = f.pat
            && !matches!(ctx.ast.pat(sub), Some(Pat::Wild | Pat::Name(_)))
        {
            let fty = cur_ty.project_tuple_elem(&ctx.typed.arena, plan.total_arity, slot);
            active.push((f, slot, sub, fty));
            cur_ty = cur_ty.filter_tuple_elem(
                &ctx.typed.arena,
                ctx.ast,
                ctx.interner,
                plan.total_arity,
                slot,
                sub,
            );
        }
    }
    // Queue pure bindings FIRST (LIFO -> run LAST, strictly after active tests pass).
    for (f, &slot) in fields.iter().zip(&plan.field_slots).rev() {
        let is_pure_bind = match f.pat {
            None => true,
            Some(sub) => matches!(ctx.ast.pat(sub), Some(Pat::Wild | Pat::Name(_))),
        };
        if !is_pure_bind {
            continue;
        }
        let idx_t = klit_int(ctx, i64::try_from(slot).unwrap_or(i64::MAX), f.span);
        let fv = kprim(ctx, Prim::TupleGet, vec![pay_var, idx_t], f.span);
        if let Some(sub) = f.pat {
            let fty = cur_ty.project_tuple_elem(&ctx.typed.arena, plan.total_arity, slot);
            queue.push(PatObligation::Sub(sub, fv, fty));
        } else if let Some(&dsym) = sym_map.get(&f.name) {
            queue.push(PatObligation::Bind(dsym, fv));
        }
    }
    // Queue active tests SECOND in reverse order (LIFO -> pop FIRST).
    for (f, slot, sub, fty) in active.into_iter().rev() {
        let idx_t = klit_int(ctx, i64::try_from(slot).unwrap_or(i64::MAX), f.span);
        let fv = kprim(ctx, Prim::TupleGet, vec![pay_var, idx_t], f.span);
        queue.push(PatObligation::Sub(sub, fv, fty));
    }
}

fn klet(
    ctx: &mut KernelLowerer<'_>,
    name: SymId,
    value: TermId,
    body: TermId,
    span: Span,
) -> TermId {
    ctx.arena
        .alloc_spanned(Term::Let { name, value, body }, span)
}

fn kif(
    ctx: &mut KernelLowerer<'_>,
    cond: TermId,
    then_br: TermId,
    else_br: TermId,
    span: Span,
) -> TermId {
    ctx.arena.alloc_spanned(
        Term::If {
            cond,
            then_br,
            else_br,
        },
        span,
    )
}

fn kvar(ctx: &mut KernelLowerer<'_>, sym: SymId, span: Span) -> TermId {
    ctx.arena.alloc_spanned(Term::Var(sym), span)
}

fn kprim(ctx: &mut KernelLowerer<'_>, prim: Prim, args: Vec<TermId>, span: Span) -> TermId {
    ctx.arena.alloc_spanned(Term::Prim { prim, args }, span)
}

fn klit_int(ctx: &mut KernelLowerer<'_>, n: i64, span: Span) -> TermId {
    ctx.arena
        .alloc_spanned(Term::Lit(Value::Int(Int::from(n))), span)
}
