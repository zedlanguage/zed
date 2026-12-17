//! Iterative `zed-kernel` oracle lowering for structural record literals,
//! struct constructor calls (including defaults & sibling defaults),
//! field/safe-field projection (including zero-arg UFCS), and functional
//! `with` updates (`R2-01`).

use zed_hash::FastHashMap;
use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_kernel::{MatchArm as KMatchArm, Pattern as KPattern, Term, TermId, Value as KValue};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{CallArg, ExprId, FieldUpdate, RecordField as AstRecordField};

use crate::atom_bubble::AtomBubblePolicy;
use crate::elab::kernel_bridge::{KernelLowerer, def_sym};
use crate::elab::kernel_bridge_flow::enter_kselected_call;
use crate::elab::kernel_bridge_step::{KStep, drain_terms, pop_term};
use crate::elab::kernel_bridge_with::{finish_kwith, wrap_atom_passthrough};
use crate::elab::{ArgSource, ElabError};
use crate::infer_step::PunSite;
use crate::record::StructFieldInfo;

/// Record/struct kernel-lowering worklist frames owned by this module.
pub(crate) enum KRecordStep {
    FinishRecord {
        names: Vec<SymId>,
        span: Span,
    },
    FinishField {
        field: SymId,
        span: Span,
    },
    FinishWith {
        base_expr: ExprId,
        updates: Vec<FieldUpdate>,
        span: Span,
    },
    StartStructCtor {
        call_id: ExprId,
        struct_def: DefId,
        arg_names: Vec<SymId>,
        span: Span,
    },
    StepStructCtor(Box<KStructCtorState>),
}

pub(crate) struct KStructCtorState {
    call_id: ExprId,
    fields: Vec<StructFieldInfo>,
    supplied: FastHashMap<SymId, TermId>,
    bindings: Vec<(SymId, SymId, Vec<SymId>, TermId, AtomBubblePolicy)>,
    next_idx: usize,
    awaiting_default: bool,
    mark: usize,
    span: Span,
}

/// Dispatches all [`KRecordStep`] frames inside [`crate::elab::kernel_bridge_ops`].
pub(crate) fn run_krecord_step(
    ctx: &mut KernelLowerer<'_>,
    step: KRecordStep,
    work: &mut Vec<KStep>,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    match step {
        KRecordStep::FinishRecord { names, span } => {
            let terms = drain_terms(vals, names.len());
            let pairs = names.into_iter().zip(terms).collect();
            vals.push(ctx.arena.alloc_spanned(Term::Record(pairs), span));
            Ok(())
        }
        KRecordStep::FinishField { field, span } => {
            let target = pop_term(vals);
            vals.push(ctx.arena.alloc_spanned(Term::Field { target, field }, span));
            Ok(())
        }
        KRecordStep::FinishWith {
            base_expr,
            updates,
            span,
        } => finish_kwith(ctx, base_expr, &updates, span, vals),
        KRecordStep::StartStructCtor {
            call_id,
            struct_def,
            arg_names,
            span,
        } => start_kstruct_ctor(ctx, call_id, struct_def, &arg_names, span, work, vals),
        KRecordStep::StepStructCtor(st) => step_kstruct_ctor(ctx, *st, work, vals),
    }
}

/// Enqueues kernel lowering for a record literal `{ f: e, p: }`.
pub(crate) fn enter_krecord(
    expr_id: ExprId,
    fields: &[AstRecordField],
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    let names: Vec<SymId> = fields.iter().map(|f| f.name).collect();
    work.push(KStep::Record(KRecordStep::FinishRecord { names, span }));
    work.push(KStep::PopNonTail);
    for (idx, f) in fields.iter().enumerate().rev() {
        let src = match f.value {
            Some(eid) => ArgSource::Expr(eid),
            None => ArgSource::Pun {
                sym: f.name,
                span: f.span,
                site: Some(PunSite::RecordField(
                    expr_id,
                    u32::try_from(idx).unwrap_or(u32::MAX),
                )),
            },
        };
        work.push(KStep::EvalArg(src));
    }
    work.push(KStep::PushNonTail);
    Ok(())
}

/// Enqueues kernel lowering for `receiver.field` or `receiver?.field`, routing
/// zero-arg UFCS calls directly through [`enter_kselected_call`].
pub(crate) fn enter_kfield(
    ctx: &mut KernelLowerer<'_>,
    eid: ExprId,
    receiver: ExprId,
    field: SymId,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    if ctx.typed.selected_call(eid).is_some() {
        return enter_kselected_call(ctx, eid, Some(receiver), &[], span, work);
    }
    work.push(KStep::Record(KRecordStep::FinishField { field, span }));
    work.push(KStep::PopNonTail);
    work.push(KStep::EnterExpr(receiver));
    work.push(KStep::PushNonTail);
    Ok(())
}

/// Enqueues kernel lowering for `base with { path = expr, ... }`.
pub(crate) fn enter_kwith(
    base: ExprId,
    updates: Vec<FieldUpdate>,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    let rhs_exprs: Vec<ExprId> = updates.iter().map(|u| u.value).collect();
    work.push(KStep::Record(KRecordStep::FinishWith {
        base_expr: base,
        updates,
        span,
    }));
    work.push(KStep::PopNonTail);
    for rhs in rhs_exprs.into_iter().rev() {
        work.push(KStep::EnterExpr(rhs));
    }
    work.push(KStep::EnterExpr(base));
    work.push(KStep::PushNonTail);
    Ok(())
}

/// Enqueues kernel lowering for a structural `struct` constructor call `Point(x: 1, y:)`.
pub(crate) fn enter_kstruct_ctor(
    call_id: ExprId,
    struct_def: DefId,
    args: &[CallArg],
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    let mut arg_names = Vec::with_capacity(args.len());
    let mut sources = Vec::with_capacity(args.len());
    for (idx, a) in args.iter().enumerate() {
        if let Some(lbl) = a.label {
            arg_names.push(lbl);
            sources.push(match a.value {
                Some(eid) => ArgSource::Expr(eid),
                None => ArgSource::Pun {
                    sym: lbl,
                    span: a.span,
                    site: Some(PunSite::CallArg(
                        call_id,
                        u32::try_from(idx).unwrap_or(u32::MAX),
                    )),
                },
            });
        }
    }
    work.push(KStep::Record(KRecordStep::StartStructCtor {
        call_id,
        struct_def,
        arg_names,
        span,
    }));
    work.push(KStep::PopNonTail);
    for src in sources.into_iter().rev() {
        work.push(KStep::EvalArg(src));
    }
    work.push(KStep::PushNonTail);
    Ok(())
}

fn start_kstruct_ctor(
    ctx: &mut KernelLowerer<'_>,
    call_id: ExprId,
    struct_def: DefId,
    arg_names: &[SymId],
    span: Span,
    work: &mut Vec<KStep>,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let arg_terms = drain_terms(vals, arg_names.len());
    let Some(info) = ctx.typed.struct_info(struct_def) else {
        return Err(ElabError::UnresolvedBinding {
            name: SymId(0),
            span,
        });
    };
    let mut supplied: FastHashMap<SymId, TermId> = FastHashMap::default();
    for (&lbl, term) in arg_names.iter().zip(arg_terms) {
        supplied.insert(lbl, term);
    }
    let mark = ctx.sym_undo.len();
    let st = KStructCtorState {
        call_id,
        fields: info.fields.clone(),
        supplied,
        bindings: Vec::with_capacity(info.fields.len()),
        next_idx: 0,
        awaiting_default: false,
        mark,
        span,
    };
    step_kstruct_ctor(ctx, st, work, vals)
}

fn step_kstruct_ctor(
    ctx: &mut KernelLowerer<'_>,
    mut st: KStructCtorState,
    work: &mut Vec<KStep>,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    if st.awaiting_default {
        st.awaiting_default = false;
        let term = pop_term(vals);
        let field = &st.fields[st.next_idx];
        let (bsym, aliases) = bind_kstruct_field(ctx, field);
        st.bindings
            .push((field.name, bsym, aliases, term, AtomBubblePolicy::None));
        st.next_idx += 1;
    }

    while st.next_idx < st.fields.len() {
        let field = &st.fields[st.next_idx];
        if let Some(&term) = st.supplied.get(&field.name) {
            let (bsym, aliases) = bind_kstruct_field(ctx, field);
            let bubble = ctx.typed.ctor_arg_bubble(st.call_id, field.name);
            st.bindings.push((field.name, bsym, aliases, term, bubble));
            st.next_idx += 1;
        } else if let Some(def_expr) = field.default {
            st.awaiting_default = true;
            work.push(KStep::Record(KRecordStep::StepStructCtor(Box::new(st))));
            work.push(KStep::PopNonTail);
            work.push(KStep::EnterExpr(def_expr));
            work.push(KStep::PushNonTail);
            return Ok(());
        } else {
            return Err(ElabError::UnresolvedBinding {
                name: field.name,
                span: st.span,
            });
        }
    }

    ctx.rollback_scope(st.mark);
    let rec_fields: Vec<(SymId, TermId)> = st
        .bindings
        .iter()
        .map(|(fname, bsym, _, _, _)| (*fname, ctx.arena.alloc_spanned(Term::Var(*bsym), st.span)))
        .collect();
    let mut term = ctx.arena.alloc_spanned(Term::Record(rec_fields), st.span);
    for (_, bsym, aliases, val_term, bubble) in st.bindings.into_iter().rev() {
        for asym in aliases.into_iter().rev() {
            let vref = ctx.arena.alloc_spanned(Term::Var(bsym), st.span);
            term = ctx.arena.alloc_spanned(
                Term::Let {
                    name: asym,
                    value: vref,
                    body: term,
                },
                st.span,
            );
        }
        term = wrap_ctor_atom_bubble(ctx, bsym, &bubble, term, st.span);
        term = ctx.arena.alloc_spanned(
            Term::Let {
                name: bsym,
                value: val_term,
                body: term,
            },
            st.span,
        );
    }
    vals.push(term);
    Ok(())
}

/// Wraps a kernel call term in per-argument failure-atom short-circuit guards
/// matching ZIR lowering when `bubbles` is present.
pub(crate) fn wrap_kcall_atom_bubbles<F>(
    ctx: &mut KernelLowerer<'_>,
    args: Vec<TermId>,
    bubbles: Option<&[AtomBubblePolicy]>,
    span: Span,
    build_inner: F,
) -> Result<TermId, ElabError>
where
    F: FnOnce(&mut KernelLowerer<'_>, Vec<TermId>) -> Result<TermId, ElabError>,
{
    let Some(policies) = bubbles else {
        return build_inner(ctx, args);
    };
    let arg_syms: Vec<SymId> = (0..args.len()).map(|_| ctx.fresh_sym()).collect();
    let var_args: Vec<TermId> = arg_syms
        .iter()
        .map(|&s| ctx.arena.alloc_spanned(Term::Var(s), span))
        .collect();
    let mut term = build_inner(ctx, var_args)?;
    let check_len = arg_syms.len().min(policies.len());
    for idx in (0..check_len).rev() {
        term = wrap_ctor_atom_bubble(ctx, arg_syms[idx], &policies[idx], term, span);
    }
    for (&sym, arg_term) in arg_syms.iter().zip(args).rev() {
        term = ctx.arena.alloc_spanned(
            Term::Let {
                name: sym,
                value: arg_term,
                body: term,
            },
            span,
        );
    }
    Ok(term)
}

fn wrap_ctor_atom_bubble(
    ctx: &mut KernelLowerer<'_>,
    val_sym: SymId,
    bubble: &AtomBubblePolicy,
    body: TermId,
    span: Span,
) -> TermId {
    match bubble {
        AtomBubblePolicy::None => body,
        AtomBubblePolicy::AllExcept(allowed) if allowed.is_empty() => {
            wrap_atom_passthrough(ctx, val_sym, body, span)
        }
        AtomBubblePolicy::OnlyTags(tags) => {
            wrap_filtered_atom_bubble(ctx, val_sym, tags, true, body, span)
        }
        AtomBubblePolicy::AllExcept(allowed) => {
            wrap_filtered_atom_bubble(ctx, val_sym, allowed, false, body, span)
        }
    }
}

fn wrap_filtered_atom_bubble(
    ctx: &mut KernelLowerer<'_>,
    val_sym: SymId,
    tags: &[SymId],
    bubble_on_match: bool,
    body: TermId,
    span: Span,
) -> TermId {
    let atom_sym = ctx.fresh_sym();
    let a_var = ctx.arena.alloc_spanned(Term::Var(atom_sym), span);
    let true_lit = ctx.arena.alloc_spanned(Term::Lit(KValue::Bool(true)), span);
    let test = ctx.arena.alloc_spanned(
        Term::Else {
            expr: a_var,
            atoms: tags.to_vec(),
            bind: None,
            fallback: true_lit,
        },
        span,
    );
    let a_ret = ctx.arena.alloc_spanned(Term::Var(atom_sym), span);
    let (on_true, on_false) = if bubble_on_match {
        (a_ret, body)
    } else {
        (body, a_ret)
    };
    let inner = ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: test,
            arms: vec![
                KMatchArm {
                    pattern: KPattern::Lit(KValue::Bool(true)),
                    body: on_true,
                },
                KMatchArm {
                    pattern: KPattern::Wildcard,
                    body: on_false,
                },
            ],
        },
        span,
    );
    let scrut = ctx.arena.alloc_spanned(Term::Var(val_sym), span);
    ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: scrut,
            arms: vec![
                KMatchArm {
                    pattern: KPattern::AnyAtom(Some(atom_sym)),
                    body: inner,
                },
                KMatchArm {
                    pattern: KPattern::Wildcard,
                    body,
                },
            ],
        },
        span,
    )
}

fn bind_kstruct_field(ctx: &mut KernelLowerer<'_>, field: &StructFieldInfo) -> (SymId, Vec<SymId>) {
    let synth = match ctx.binder_defs.get(&(field.name, field.span)).copied() {
        Some(d) => def_sym(d),
        None => ctx.fresh_sym(),
    };
    let mut aliases = Vec::new();
    let mut aliases_seen = FastHashSet::default();
    for &sp in &field.alias_spans {
        if let Some(&d) = ctx.binder_defs.get(&(field.name, sp)) {
            let asym = def_sym(d);
            if asym != synth && aliases_seen.insert(asym) {
                aliases.push(asym);
            }
        }
    }
    ctx.bind_scope(field.name, synth);
    (synth, aliases)
}

#[cfg(test)]
mod d2_record_cov {
    use crate::elab::block_plan::expr_always_returns;
    use crate::elab::reduce_plan::{ParFoldCombiner, recognize_combiner};
    use zed_intern::Interner;
    use zed_span::FileId;
    use zed_syntax::ast::{Decl, Expr};
    use zed_zir::IntrinsicId;

    #[test]
    fn reduce_plan_and_block_plan_or_cov() {
        let mut interner = Interner::new();
        let src = "idfn(a: int, b: int) -> int = a + b;\nf(c: bool, x: int) -> int { x + 1; if c { return 1; } else { return 2; }; }\ng() -> int = idfn(1, 2);\n";
        let (p_mod, res, _) = crate::check_module_source(FileId(0), src, &mut interner);
        for &did in &p_mod.top_decls {
            if let Some(Decl::Function { body, .. }) = p_mod.arena.decl(did) {
                let _ = expr_always_returns(&p_mod.arena, *body);
                if let Some(Expr::Call { callee, .. }) = p_mod.arena.expr(*body) {
                    assert_eq!(
                        recognize_combiner(&p_mod.arena, &res, &interner, *callee, |_| Some(
                            IntrinsicId::MathMinIeee
                        )),
                        Some(ParFoldCombiner::Min)
                    );
                    assert_eq!(
                        recognize_combiner(&p_mod.arena, &res, &interner, *callee, |_| Some(
                            IntrinsicId::MathMaxIeee
                        )),
                        Some(ParFoldCombiner::Max)
                    );
                }
            }
        }
    }
}
