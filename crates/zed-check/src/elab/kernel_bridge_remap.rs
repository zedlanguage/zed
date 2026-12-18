//! Iterative `zed-kernel` lowering for remap, grouping, filtering, inversion,
//! image, and connected-component operations providing exact `KernelOracle`
//! semantic parity (`R3-02a`).

use zed_domains::{CatalogEntry, WitnessDetail};
use zed_intern::SymId;
use zed_kernel::{ClassesMode, DiscardMode, MatchArm, Pattern, Prim, ReindexWitness, Term, TermId};
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};
use zed_zir::ZirClassesMode;

use crate::elab::ElabError;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_step::{KStep, drain_terms};
use crate::elab::lower_remap::collect_remap_sources;
use crate::remap::{RemapOpKind, RemapPlan};

/// Kernel lowering completion frame for checked remap and keypath expressions.
pub(crate) enum KRemapStep {
    Plan {
        plan: RemapPlan,
        count: usize,
        may_be_array: bool,
        span: Span,
    },
    SwappedMap(Vec<TermId>, Span),
    Keypath(crate::elab::kernel_bridge_keypath::KeypathKernelStep),
    RemapExpr(crate::elab::kernel_bridge_remap_expr::RemapExprKernelStep),
}

/// Enqueues `zed-kernel` lowering for a checked [`RemapPlan`] expression.
pub(crate) fn enter_kremap_op(
    ctx: &KernelLowerer<'_>,
    eid: ExprId,
    plan: RemapPlan,
    expr: Expr,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    if plan.op == RemapOpKind::Inverse
        && let Some(inv_plan) =
            crate::bimap::plan_bimap_inv(ctx.ast, ctx.interner, ctx.typed, eid, |_| None)
    {
        return match inv_plan {
            crate::bimap::BiMapInvPlan::Identity(base) => {
                work.push(KStep::EnterExpr(base));
                Ok(())
            }
            crate::bimap::BiMapInvPlan::SwappedLit(pairs) => {
                work.push(KStep::Coll(
                    crate::elab::kernel_bridge_coll::KCollStep::Map {
                        entries: vec![true; pairs.len()],
                        span,
                    },
                ));
                work.push(KStep::PopNonTail);
                for (k, v) in pairs.into_iter().rev() {
                    work.push(KStep::EvalArg(crate::elab::ArgSource::Expr(k)));
                    work.push(KStep::EvalArg(crate::elab::ArgSource::Expr(v)));
                }
                work.push(KStep::PushNonTail);
                Ok(())
            }
            crate::bimap::BiMapInvPlan::Dynamic(base) => {
                if let Some(args) = crate::bimap::try_swapped_def_map_terms(
                    &ctx.arena,
                    ctx.resolved,
                    &ctx.def_terms,
                    base,
                ) {
                    work.push(KStep::Remap(Box::new(KRemapStep::SwappedMap(args, span))));
                    return Ok(());
                }
                work.push(KStep::Remap(Box::new(KRemapStep::Plan {
                    plan,
                    count: 1,
                    may_be_array: false,
                    span,
                })));
                work.push(KStep::PopNonTail);
                work.push(KStep::EvalArg(crate::elab::ArgSource::Expr(base)));
                work.push(KStep::PushNonTail);
                Ok(())
            }
        };
    }
    let sources = collect_remap_sources(expr, span)?;
    let may_be_array = sources.first().is_some_and(|src| match *src {
        crate::elab::ArgSource::Expr(se) => ctx.typed.expr_type(se).is_some_and(|t| {
            ctx.typed
                .arena
                .carriers(t)
                .contains(zed_types::Carrier::Array)
        }),
        _ => false,
    });
    work.push(KStep::Remap(Box::new(KRemapStep::Plan {
        plan,
        count: sources.len(),
        may_be_array,
        span,
    })));
    work.push(KStep::PopNonTail);
    for src in sources.into_iter().rev() {
        work.push(KStep::EvalArg(src));
    }
    work.push(KStep::PushNonTail);
    Ok(())
}

/// Executes a [`KRemapStep`] completion frame inside [`crate::elab::kernel_bridge_ops`].
pub(crate) fn run_kremap_step(
    ctx: &mut KernelLowerer<'_>,
    step: KRemapStep,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let (plan, count, may_be_array, span) = match step {
        KRemapStep::Plan {
            plan,
            count,
            may_be_array,
            span,
        } => (plan, count, may_be_array, span),
        KRemapStep::SwappedMap(args, span) => {
            let out = ctx.arena.alloc_spanned(
                Term::Prim {
                    prim: Prim::MapMake,
                    args,
                },
                span,
            );
            vals.push(out);
            return Ok(());
        }
        KRemapStep::Keypath(ks) => {
            return crate::elab::kernel_bridge_keypath::run_kkeypath_step(ctx, ks, vals);
        }
        KRemapStep::RemapExpr(rs) => {
            return crate::elab::kernel_bridge_remap_expr::run_kremap_expr_step(ctx, rs, vals);
        }
    };
    let args = drain_terms(vals, count);
    let out = match plan.op {
        RemapOpKind::Rekey {
            key_two_arg,
            val_two_arg,
            value_only,
            is_array_src,
            ..
        } => emit_krekey(
            ctx,
            &args,
            &plan,
            key_two_arg,
            val_two_arg,
            value_only,
            is_array_src || may_be_array,
            span,
        ),
        RemapOpKind::Group { .. } => {
            let src = args.first().copied().unwrap_or(TermId(0));
            let key_fn = args.get(1).copied().unwrap_or(TermId(0));
            ctx.arena.alloc_spanned(
                Term::Prim {
                    prim: Prim::Group,
                    args: vec![src, key_fn],
                },
                span,
            )
        }
        RemapOpKind::Discard {
            top_down,
            two_arg,
            is_array_src,
        } => emit_kdiscard(
            ctx,
            &args,
            top_down,
            two_arg,
            is_array_src || may_be_array,
            span,
        ),
        RemapOpKind::Inverse => emit_kunary(ctx, Prim::MapInverse, &args, span),
        RemapOpKind::Image => emit_kunary(ctx, Prim::MapImage, &args, span),
        RemapOpKind::Classes { mode } => {
            let km = match mode {
                ZirClassesMode::PairSeq => ClassesMode::PairSeq,
                ZirClassesMode::PairSet => ClassesMode::PairSet,
                ZirClassesMode::LinkMap => ClassesMode::LinkMap,
                ZirClassesMode::AdjMap => ClassesMode::AdjMap,
            };
            emit_kunary(ctx, Prim::Classes(km), &args, span)
        }
    };
    vals.push(out);
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "kernel rekey lowering threads ctx, operand terms, plan, arity flags, and span"
)]
fn emit_krekey(
    ctx: &mut KernelLowerer<'_>,
    args: &[TermId],
    plan: &RemapPlan,
    key_two_arg: bool,
    val_two_arg: bool,
    value_only: bool,
    is_array_src: bool,
    span: Span,
) -> TermId {
    let raw_src = args.first().copied().unwrap_or(TermId(0));
    let source = maybe_wrap_array_src(ctx, raw_src, is_array_src, span);
    let key_var = ctx.fresh_sym();
    let val_var = ctx.fresh_sym();

    if value_only {
        return emit_krekey_value_only(
            ctx,
            source,
            args.get(1).copied().unwrap_or(TermId(0)),
            val_two_arg,
            span,
        );
    }

    let kf_term = args.get(1).copied().unwrap_or(TermId(0));
    let kf_sym = ctx.fresh_sym();
    let new_key = make_closure_call(ctx, kf_sym, key_var, val_var, key_two_arg, true, span);
    let witness = match plan.cert.as_ref() {
        Some(c) if matches!(c.witness.detail, WitnessDetail::Identity) => ReindexWitness::Identity,
        Some(c) if c.witness.entry == CatalogEntry::WideningResidue => ReindexWitness::Residue,
        Some(c) => ReindexWitness::Catalog(SymId(u32::from(c.witness.entry.number()))),
        None => ReindexWitness::Residue,
    };
    let (new_val, vf_bind) = if let Some(&vf_term) = args.get(2) {
        let vf_sym = ctx.fresh_sym();
        let nv = make_closure_call(ctx, vf_sym, key_var, val_var, val_two_arg, false, span);
        (Some(nv), Some((vf_sym, vf_term)))
    } else {
        (None, None)
    };
    let (reindex_src, src_sym) = if plan.may_collide {
        let s = ctx.fresh_sym();
        (ctx.arena.alloc_spanned(Term::Var(s), span), Some(s))
    } else {
        (source, None)
    };
    let mut body = ctx.arena.alloc_spanned(
        Term::Reindex {
            source: reindex_src,
            key_var,
            val_var: Some(val_var),
            new_key,
            new_val,
            witness,
        },
        span,
    );
    if let Some(s) = src_sym {
        body = wrap_may_collide_check(ctx, source, s, kf_sym, key_two_arg, body, span);
    }
    if let Some((vf_sym, vf_term)) = vf_bind {
        body = guard_atom_operand(ctx, vf_sym, body, span);
        body = ctx.arena.alloc_spanned(
            Term::Let {
                name: vf_sym,
                value: vf_term,
                body,
            },
            span,
        );
    }
    let body = guard_atom_operand(ctx, kf_sym, body, span);
    ctx.arena.alloc_spanned(
        Term::Let {
            name: kf_sym,
            value: kf_term,
            body,
        },
        span,
    )
}

fn wrap_may_collide_check(
    ctx: &mut KernelLowerer<'_>,
    source: TermId,
    src_sym: SymId,
    kf_sym: SymId,
    key_two_arg: bool,
    reindex_body: TermId,
    span: Span,
) -> TermId {
    let ck = ctx.fresh_sym();
    let cv = ctx.fresh_sym();
    let check_src = ctx.arena.alloc_spanned(Term::Var(src_sym), span);
    let check_nk = ctx.arena.alloc_spanned(Term::Var(ck), span);
    let check_nv = make_closure_call(ctx, kf_sym, ck, cv, key_two_arg, true, span);
    let key_map = ctx.arena.alloc_spanned(
        Term::Reindex {
            source: check_src,
            key_var: ck,
            val_var: Some(cv),
            new_key: check_nk,
            new_val: Some(check_nv),
            witness: ReindexWitness::Identity,
        },
        span,
    );
    let inv = ctx.arena.alloc_spanned(
        Term::Prim {
            prim: Prim::MapInverse,
            args: vec![key_map],
        },
        span,
    );
    let inv_sym = ctx.fresh_sym();
    let guarded = guard_atom_operand(ctx, inv_sym, reindex_body, span);
    let with_inv = ctx.arena.alloc_spanned(
        Term::Let {
            name: inv_sym,
            value: inv,
            body: guarded,
        },
        span,
    );
    ctx.arena.alloc_spanned(
        Term::Let {
            name: src_sym,
            value: source,
            body: with_inv,
        },
        span,
    )
}

fn emit_krekey_value_only(
    ctx: &mut KernelLowerer<'_>,
    source: TermId,
    vf_term: TermId,
    val_two_arg: bool,
    span: Span,
) -> TermId {
    let key_var = ctx.fresh_sym();
    let val_var = ctx.fresh_sym();
    let vf_sym = ctx.fresh_sym();
    let new_key = ctx.arena.alloc_spanned(Term::Var(key_var), span);
    let new_val = make_closure_call(ctx, vf_sym, key_var, val_var, val_two_arg, false, span);
    let reindex = ctx.arena.alloc_spanned(
        Term::Reindex {
            source,
            key_var,
            val_var: Some(val_var),
            new_key,
            new_val: Some(new_val),
            witness: ReindexWitness::Identity,
        },
        span,
    );
    let guarded = guard_atom_operand(ctx, vf_sym, reindex, span);
    ctx.arena.alloc_spanned(
        Term::Let {
            name: vf_sym,
            value: vf_term,
            body: guarded,
        },
        span,
    )
}

fn emit_kdiscard(
    ctx: &mut KernelLowerer<'_>,
    args: &[TermId],
    top_down: bool,
    two_arg: bool,
    is_array_src: bool,
    span: Span,
) -> TermId {
    let raw_src = args.first().copied().unwrap_or(TermId(0));
    let source = maybe_wrap_array_src(ctx, raw_src, is_array_src, span);
    let pred_term = args.get(1).copied().unwrap_or(TermId(0));
    let pred_sym = ctx.fresh_sym();
    let key_var = ctx.fresh_sym();
    let val_var = ctx.fresh_sym();
    let pred = make_closure_call(ctx, pred_sym, key_var, val_var, two_arg, false, span);
    let mode = if top_down {
        DiscardMode::TopDown
    } else {
        DiscardMode::Shallow
    };
    let disc = ctx.arena.alloc_spanned(
        Term::Discard {
            source,
            key_var,
            val_var,
            pred,
            mode,
        },
        span,
    );
    let guarded = guard_atom_operand(ctx, pred_sym, disc, span);
    ctx.arena.alloc_spanned(
        Term::Let {
            name: pred_sym,
            value: pred_term,
            body: guarded,
        },
        span,
    )
}

fn guard_atom_operand(
    ctx: &mut KernelLowerer<'_>,
    op_sym: SymId,
    body: TermId,
    span: Span,
) -> TermId {
    let scrutinee = ctx.arena.alloc_spanned(Term::Var(op_sym), span);
    let atom_sym = ctx.fresh_sym();
    let ret_atom = ctx.arena.alloc_spanned(Term::Var(atom_sym), span);
    ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee,
            arms: vec![
                MatchArm {
                    pattern: Pattern::AnyAtom(Some(atom_sym)),
                    body: ret_atom,
                },
                MatchArm {
                    pattern: Pattern::Wildcard,
                    body,
                },
            ],
        },
        span,
    )
}

fn emit_kunary(ctx: &mut KernelLowerer<'_>, prim: Prim, args: &[TermId], span: Span) -> TermId {
    let input = args.first().copied().unwrap_or(TermId(0));
    ctx.arena.alloc_spanned(
        Term::Prim {
            prim,
            args: vec![input],
        },
        span,
    )
}

fn maybe_wrap_array_src(
    ctx: &mut KernelLowerer<'_>,
    src: TermId,
    is_arr: bool,
    span: Span,
) -> TermId {
    if !is_arr {
        return src;
    }
    ctx.arena.alloc_spanned(
        Term::Prim {
            prim: Prim::ArrayToFamily,
            args: vec![src],
        },
        span,
    )
}

fn make_closure_call(
    ctx: &mut KernelLowerer<'_>,
    fn_sym: SymId,
    key_var: SymId,
    val_var: SymId,
    two_arg: bool,
    unary_takes_key: bool,
    span: Span,
) -> TermId {
    let callee = ctx.arena.alloc_spanned(Term::Var(fn_sym), span);
    let call_args = if two_arg {
        vec![
            ctx.arena.alloc_spanned(Term::Var(key_var), span),
            ctx.arena.alloc_spanned(Term::Var(val_var), span),
        ]
    } else if unary_takes_key {
        vec![ctx.arena.alloc_spanned(Term::Var(key_var), span)]
    } else {
        vec![ctx.arena.alloc_spanned(Term::Var(val_var), span)]
    };
    ctx.arena.alloc_spanned(
        Term::App {
            callee,
            args: call_args,
        },
        span,
    )
}
