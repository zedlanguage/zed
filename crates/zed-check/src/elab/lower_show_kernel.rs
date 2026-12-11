//! Canonical `show(x) -> Utf8String` lowering for [`KernelLowerer`]
//! (`R1-07b/lower-expr`), sharing [`ShowPlan`] with [`super::lower_show_zir`]
//! for exact 4-way differential parity (`zed-kernel == JIT == AOT`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_kernel::{GuardPos, MatchArm as KMatchArm, Pattern as KPattern, Prim, Term, TermId, Value};
use zed_num::Int;
use zed_span::Span;
use zed_types::TypeId;
use zed_zir::{TypeTestCarrier, TypeTestSpec};

use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::lower_is::emit_kernel_type_test;
use crate::elab::lower_show_plan::{ShowBranch, ShowPlan, classify_show_plan, dynamic_scalar_spec};

/// Emits `zed-kernel` terms formatting `arg` (of static type `arg_ty`) as a
/// canonical `Utf8String` matching [`super::lower_show_zir::emit_zir_show`].
pub(crate) fn emit_kernel_show(
    ctx: &mut KernelLowerer<'_>,
    arg: TermId,
    arg_ty: Option<TypeId>,
    span: Span,
) -> TermId {
    let tmp = ctx.fresh_sym();
    let var = ctx.arena.alloc_spanned(Term::Var(tmp), span);
    let body = emit_kernel_show_depth(ctx, var, arg_ty, 0, span);
    ctx.arena.alloc_spanned(
        Term::Let {
            name: tmp,
            value: arg,
            body,
        },
        span,
    )
}

fn emit_kernel_show_depth(
    ctx: &mut KernelLowerer<'_>,
    val: TermId,
    arg_ty: Option<TypeId>,
    depth: usize,
    span: Span,
) -> TermId {
    match classify_show_plan(&ctx.typed.arena, ctx.interner, arg_ty, depth) {
        ShowPlan::IdentityStr => val,
        ShowPlan::CastToStr => kprim(ctx, Prim::CastToStr, vec![val], span),
        ShowPlan::CastF32ToStr => kprim(ctx, Prim::CastF32ToStr, vec![val], span),
        ShowPlan::ConstStr(s) => kstr(ctx, s, span),
        ShowPlan::AtomPayload { tag, name, payload } => {
            emit_kernel_show_atom_payload(ctx, val, tag, &name, payload, depth, span)
        }
        ShowPlan::Record(fields) => emit_kernel_show_record(ctx, val, &fields, depth, span),
        ShowPlan::Tuple(elems) => emit_kernel_show_tuple(ctx, val, &elems, depth, span),
        ShowPlan::Array(elem_ty) => emit_kernel_show_array(ctx, val, elem_ty, depth, span),
        ShowPlan::Union { branches, fallback } => {
            emit_kernel_show_union(ctx, val, &branches, &fallback, depth, span)
        }
        ShowPlan::DynamicAny => emit_kernel_show_dynamic_any(ctx, val, span),
    }
}

fn emit_kernel_show_atom_payload(
    ctx: &mut KernelLowerer<'_>,
    val: TermId,
    tag: SymId,
    name: &str,
    payload: TypeId,
    depth: usize,
    span: Span,
) -> TermId {
    let p_sym = ctx.fresh_sym();
    let p_var = ctx.arena.alloc_spanned(Term::Var(p_sym), span);
    let pay_s = emit_kernel_show_depth(ctx, p_var, Some(payload), depth + 1, span);
    let prefix = kstr(ctx, format!("#{name}("), span);
    let close = kstr(ctx, ")".to_owned(), span);
    let left = kconcat(ctx, prefix, pay_s, span);
    let hit_body = kconcat(ctx, left, close, span);
    let miss_body = kstr(ctx, format!("#{name}"), span);
    ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: val,
            arms: vec![
                KMatchArm {
                    pattern: KPattern::Atom {
                        name: tag,
                        payload: vec![KPattern::Bind(p_sym)],
                    },
                    body: hit_body,
                },
                KMatchArm {
                    pattern: KPattern::Wildcard,
                    body: miss_body,
                },
            ],
        },
        span,
    )
}

fn emit_kernel_show_record(
    ctx: &mut KernelLowerer<'_>,
    val: TermId,
    fields: &[(SymId, String, TypeId)],
    depth: usize,
    span: Span,
) -> TermId {
    let mut acc = kstr(ctx, "{ ".to_owned(), span);
    for (idx, (sym, name, fty)) in fields.iter().enumerate() {
        let prefix = if idx == 0 {
            format!("{name}: ")
        } else {
            format!(", {name}: ")
        };
        let p_t = kstr(ctx, prefix, span);
        acc = kconcat(ctx, acc, p_t, span);
        let fv = ctx.arena.alloc_spanned(
            Term::Field {
                target: val,
                field: *sym,
            },
            span,
        );
        let f_sym = ctx.fresh_sym();
        let f_var = ctx.arena.alloc_spanned(Term::Var(f_sym), span);
        let fs = emit_kernel_show_depth(ctx, f_var, Some(*fty), depth + 1, span);
        let bound = ctx.arena.alloc_spanned(
            Term::Let {
                name: f_sym,
                value: fv,
                body: fs,
            },
            span,
        );
        acc = kconcat(ctx, acc, bound, span);
    }
    let close = kstr(ctx, " }".to_owned(), span);
    kconcat(ctx, acc, close, span)
}

fn emit_kernel_show_tuple(
    ctx: &mut KernelLowerer<'_>,
    val: TermId,
    elems: &[TypeId],
    depth: usize,
    span: Span,
) -> TermId {
    let mut acc = kstr(ctx, "(".to_owned(), span);
    for (idx, &ety) in elems.iter().enumerate() {
        if idx > 0 {
            let sep = kstr(ctx, ", ".to_owned(), span);
            acc = kconcat(ctx, acc, sep, span);
        }
        let idx_t = kint(ctx, idx as i64, span);
        let ev = kprim(ctx, Prim::TupleGet, vec![val, idx_t], span);
        let e_sym = ctx.fresh_sym();
        let e_var = ctx.arena.alloc_spanned(Term::Var(e_sym), span);
        let es = emit_kernel_show_depth(ctx, e_var, Some(ety), depth + 1, span);
        let bound = ctx.arena.alloc_spanned(
            Term::Let {
                name: e_sym,
                value: ev,
                body: es,
            },
            span,
        );
        acc = kconcat(ctx, acc, bound, span);
    }
    let close = kstr(ctx, ")".to_owned(), span);
    kconcat(ctx, acc, close, span)
}

fn emit_kernel_show_array(
    ctx: &mut KernelLowerer<'_>,
    arr: TermId,
    elem_ty: TypeId,
    depth: usize,
    span: Span,
) -> TermId {
    let len_sym = ctx.fresh_sym();
    let len_v = ctx.arena.alloc_spanned(Term::Var(len_sym), span);
    let len_val = kprim(ctx, Prim::ArrayLen, vec![arr], span);
    let zero = kint(ctx, 0, span);
    let is_empty = kprim(ctx, Prim::Eq, vec![len_v, zero], span);
    let empty_s = kstr(ctx, "[]".to_owned(), span);

    let first_el = kprim(ctx, Prim::TupleGet, vec![arr, zero], span);
    let f_sym = ctx.fresh_sym();
    let f_var = ctx.arena.alloc_spanned(Term::Var(f_sym), span);
    let first_shown = emit_kernel_show_depth(ctx, f_var, Some(elem_ty), depth + 1, span);
    let open_b = kstr(ctx, "[".to_owned(), span);
    let init_acc_body = kconcat(ctx, open_b, first_shown, span);
    let init_acc = ctx.arena.alloc_spanned(
        Term::Let {
            name: f_sym,
            value: first_el,
            body: init_acc_body,
        },
        span,
    );
    let non_empty =
        build_kernel_show_array_non_empty(ctx, arr, len_v, init_acc, elem_ty, depth, span);
    let if_empty = ctx.arena.alloc_spanned(
        Term::If {
            cond: is_empty,
            then_br: empty_s,
            else_br: non_empty,
        },
        span,
    );
    ctx.arena.alloc_spanned(
        Term::Let {
            name: len_sym,
            value: len_val,
            body: if_empty,
        },
        span,
    )
}

fn build_kernel_show_array_non_empty(
    ctx: &mut KernelLowerer<'_>,
    arr: TermId,
    len_v: TermId,
    init_acc: TermId,
    elem_ty: TypeId,
    depth: usize,
    span: Span,
) -> TermId {
    let init_sym = ctx.fresh_sym();
    let init_var = ctx.arena.alloc_spanned(Term::Var(init_sym), span);
    let one = kint(ctx, 1, span);
    let has_more = kprim(ctx, Prim::Lt, vec![one, len_v], span);

    let st_sym = ctx.fresh_sym();
    let st_var = ctx.arena.alloc_spanned(Term::Var(st_sym), span);
    let step_sym = ctx.fresh_sym();
    let step_var = ctx.arena.alloc_spanned(Term::Var(step_sym), span);
    let elem_idx = kprim(ctx, Prim::Add, vec![step_var, one], span);
    let guard = kprim(ctx, Prim::Lt, vec![elem_idx, len_v], span);

    let cur_el = kprim(ctx, Prim::TupleGet, vec![arr, elem_idx], span);
    let el_sym = ctx.fresh_sym();
    let el_var = ctx.arena.alloc_spanned(Term::Var(el_sym), span);
    let el_s = emit_kernel_show_depth(ctx, el_var, Some(elem_ty), depth + 1, span);
    let sep = kstr(ctx, ", ".to_owned(), span);
    let with_sep = kconcat(ctx, st_var, sep, span);
    let step_body = kconcat(ctx, with_sep, el_s, span);
    let step = ctx.arena.alloc_spanned(
        Term::Let {
            name: el_sym,
            value: cur_el,
            body: step_body,
        },
        span,
    );

    let gen_t = ctx.arena.alloc_spanned(
        Term::Gen {
            state_var: st_sym,
            step_var: Some(step_sym),
            init: init_var,
            step,
            guard,
            guard_pos: GuardPos::Before,
        },
        span,
    );
    let two = kint(ctx, 2, span);
    let last_key = kprim(ctx, Prim::Sub, vec![len_v, two], span);
    let loop_acc = kprim(ctx, Prim::At, vec![gen_t, last_key], span);
    let body_acc = ctx.arena.alloc_spanned(
        Term::If {
            cond: has_more,
            then_br: loop_acc,
            else_br: init_var,
        },
        span,
    );
    let close_b = kstr(ctx, "]".to_owned(), span);
    let non_empty_body = kconcat(ctx, body_acc, close_b, span);
    ctx.arena.alloc_spanned(
        Term::Let {
            name: init_sym,
            value: init_acc,
            body: non_empty_body,
        },
        span,
    )
}

fn emit_kernel_show_branch(
    ctx: &mut KernelLowerer<'_>,
    val: TermId,
    br: &ShowBranch,
    depth: usize,
    span: Span,
) -> TermId {
    match *br {
        ShowBranch::CastToStr => kprim(ctx, Prim::CastToStr, vec![val], span),
        ShowBranch::CastF32ToStr => kprim(ctx, Prim::CastF32ToStr, vec![val], span),
        ShowBranch::Typed(ty) => emit_kernel_show_depth(ctx, val, Some(ty), depth + 1, span),
    }
}

fn emit_kernel_show_union(
    ctx: &mut KernelLowerer<'_>,
    val: TermId,
    branches: &[(TypeTestSpec, ShowBranch)],
    fallback: &ShowBranch,
    depth: usize,
    span: Span,
) -> TermId {
    let mut cur = emit_kernel_show_branch(ctx, val, fallback, depth, span);
    for (spec, br) in branches.iter().rev() {
        let cond = emit_kernel_type_test(ctx, spec, val, span);
        let then_br = emit_kernel_show_branch(ctx, val, br, depth, span);
        cur = ctx.arena.alloc_spanned(
            Term::If {
                cond,
                then_br,
                else_br: cur,
            },
            span,
        );
    }
    cur
}

fn emit_kernel_show_dynamic_any(ctx: &mut KernelLowerer<'_>, val: TermId, span: Span) -> TermId {
    let sc_cond = emit_kernel_type_test(ctx, &dynamic_scalar_spec(), val, span);
    let sc_then = kprim(ctx, Prim::CastToStr, vec![val], span);
    let u_cond = emit_kernel_type_test(
        ctx,
        &TypeTestSpec::carrier(TypeTestCarrier::Unit, false),
        val,
        span,
    );
    let u_then = kstr(ctx, "()".to_owned(), span);
    let a_then = kstr(ctx, "#atom".to_owned(), span);
    let fb = kstr(ctx, "<value>".to_owned(), span);
    let atom_match = ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: val,
            arms: vec![
                KMatchArm {
                    pattern: KPattern::AnyAtom(None),
                    body: a_then,
                },
                KMatchArm {
                    pattern: KPattern::Wildcard,
                    body: fb,
                },
            ],
        },
        span,
    );
    let u_if = ctx.arena.alloc_spanned(
        Term::If {
            cond: u_cond,
            then_br: u_then,
            else_br: atom_match,
        },
        span,
    );
    ctx.arena.alloc_spanned(
        Term::If {
            cond: sc_cond,
            then_br: sc_then,
            else_br: u_if,
        },
        span,
    )
}

fn kprim(ctx: &mut KernelLowerer<'_>, prim: Prim, args: Vec<TermId>, span: Span) -> TermId {
    ctx.arena.alloc_spanned(Term::Prim { prim, args }, span)
}

fn kstr(ctx: &mut KernelLowerer<'_>, s: String, span: Span) -> TermId {
    ctx.arena.alloc_spanned(Term::Lit(Value::Str(s)), span)
}

fn kint(ctx: &mut KernelLowerer<'_>, n: i64, span: Span) -> TermId {
    ctx.arena
        .alloc_spanned(Term::Lit(Value::Int(Int::from(n))), span)
}

fn kconcat(ctx: &mut KernelLowerer<'_>, a: TermId, b: TermId, span: Span) -> TermId {
    kprim(ctx, Prim::Concat, vec![a, b], span)
}
