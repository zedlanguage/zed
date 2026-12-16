//! `zed-kernel` lowering for surface calculus-register `Expr::Remap` (`as`/`into`),
//! emitting exact `Term::Reindex` (+ optional collision guard via `Prim::MapInverse`
//! and nested `Term::Fold` with exact monoid identities) for 4-way differential
//! parity (`R3-02a`).

#![forbid(unsafe_code)]

use zed_domains::{CatalogEntry, WitnessDetail};
use zed_intern::SymId;
use zed_kernel::{
    FoldOp, FoldPolicy, MatchArm, Pattern, Prim, ReindexWitness, Term, TermId, Value,
};
use zed_num::{CanonF64, Int, Rat};
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId, RemapClause};
use zed_zir::ZirType;

use crate::elab::ElabError;
use crate::elab::kernel_bridge::{KernelLowerer, def_sym};
use crate::elab::kernel_bridge_remap::KRemapStep;
use crate::elab::kernel_bridge_step::{KStep, drain_terms};
use crate::elab::lower_as_into_fold::ReducerOp;
use crate::elab::lower_expr_remap::{expr_binder_dep, prefix_len_for_depth};
use crate::elab::lower_ty::lower_type_to_edge_fact;
use crate::remap_expr::{CheckedRemapExpr, RemapReducerKind};

/// Kernel lowering completion frame for surface `Expr::Remap`.
pub(crate) struct RemapExprKernelStep {
    pub(crate) eid: ExprId,
    pub(crate) plan: CheckedRemapExpr,
    pub(crate) kp_sym: SymId,
    pub(crate) val_sym: SymId,
    pub(crate) key_syms: Vec<SymId>,
    pub(crate) out_key_count: usize,
    pub(crate) has_custom_reducer: bool,
    pub(crate) span: Span,
}

/// Schedules `zed-kernel` lowering for a checked surface `Expr::Remap`.
pub(crate) fn enter_kremap_expr(
    ctx: &mut KernelLowerer<'_>,
    eid: ExprId,
    plan: CheckedRemapExpr,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    let Some(Expr::Remap(r)) = ctx.ast.expr(eid).cloned() else {
        return Err(ElabError::MissingAstNode {
            kind: "remap",
            id: eid.0,
        });
    };
    let kp_sym = ctx.fresh_sym();
    let val_sym = plan.val_def.map_or_else(|| ctx.fresh_sym(), def_sym);
    let key_syms: Vec<SymId> = (0..r.key_binders.len())
        .map(|i| {
            plan.key_defs
                .get(i)
                .copied()
                .flatten()
                .map_or_else(|| ctx.fresh_sym(), def_sym)
        })
        .collect();

    let out_key_count = r.out_keys.len();
    let custom_red = matches!(plan.reducer, Some(RemapReducerKind::CustomFn))
        .then_some(r.reducer)
        .flatten();
    work.push(KStep::Remap(Box::new(KRemapStep::RemapExpr(
        RemapExprKernelStep {
            eid,
            plan,
            kp_sym,
            val_sym,
            key_syms,
            out_key_count,
            has_custom_reducer: custom_red.is_some(),
            span,
        },
    ))));
    work.push(KStep::PopNonTail);
    if let Some(red_eid) = custom_red {
        work.push(KStep::EnterExpr(red_eid));
    }
    work.push(KStep::EnterExpr(r.out_val));
    for lv in r.out_keys.iter().rev() {
        work.push(KStep::EnterExpr(lv.expr));
    }
    work.push(KStep::EnterExpr(r.source));
    work.push(KStep::PushNonTail);
    Ok(())
}

/// Completes a [`RemapExprKernelStep`] frame, emitting exact `Term::Reindex`
/// (+ collision guard and nested `Term::Fold`).
pub(crate) fn run_kremap_expr_step(
    ctx: &mut KernelLowerer<'_>,
    step: RemapExprKernelStep,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let mut terms = drain_terms(
        vals,
        1 + step.out_key_count + 1 + usize::from(step.has_custom_reducer),
    )
    .into_iter();
    let raw_src = terms.next().unwrap_or(TermId(0));
    let out_key_terms: Vec<TermId> = (0..step.out_key_count)
        .map(|_| terms.next().unwrap_or(TermId(0)))
        .collect();
    let out_val_term = terms.next().unwrap_or(TermId(0));
    let custom_red = step
        .has_custom_reducer
        .then(|| terms.next().unwrap_or(TermId(0)));
    let Some(Expr::Remap(r)) = ctx.ast.expr(step.eid).cloned() else {
        return Err(ElabError::MissingAstNode {
            kind: "remap",
            id: step.eid.0,
        });
    };

    let span = step.span;
    let plan = &step.plan;
    let source = if plan.input_is_array {
        ctx.arena.alloc_spanned(
            Term::Prim {
                prim: Prim::ArrayToFamily,
                args: vec![raw_src],
            },
            span,
        )
    } else {
        raw_src
    };
    let (new_key, new_val) =
        build_kremap_lambdas(ctx, &r, &step, &out_key_terms, out_val_term, span);
    let body =
        emit_kremap_reindex_and_folds(ctx, &r, &step, source, new_key, new_val, custom_red, span);
    vals.push(body);
    Ok(())
}

fn build_kremap_lambdas(
    ctx: &mut KernelLowerer<'_>,
    r: &RemapClause,
    step: &RemapExprKernelStep,
    out_key_terms: &[TermId],
    out_val_term: TermId,
    span: Span,
) -> (TermId, TermId) {
    let plan = &step.plan;
    let is_flat_tuple_out = r.output_tupled && r.out_keys.len() >= 2 && plan.reducer.is_none();
    let mut all_key_terms: Vec<TermId> =
        Vec::with_capacity(out_key_terms.len() + plan.residue_in_indices.len());
    all_key_terms.extend_from_slice(out_key_terms);
    for &idx in &plan.residue_in_indices {
        let sym = step.key_syms.get(idx).copied().unwrap_or(SymId(0));
        all_key_terms.push(ctx.arena.alloc_spanned(Term::Var(sym), span));
    }
    let new_key = if r.key_binders.len() >= 2 && !plan.input_is_flat_tuple {
        build_nested_kremap_key(ctx, r, step, &all_key_terms, is_flat_tuple_out, span)
    } else {
        let inner = super::lower_as_into_fold_custom::assemble_kernel_key_slice(
            ctx,
            &all_key_terms,
            is_flat_tuple_out,
            span,
        );
        wrap_key_binder_lets(
            ctx,
            step.kp_sym,
            &step.key_syms,
            plan.input_is_flat_tuple,
            inner,
            span,
        )
    };
    let new_val = wrap_key_binder_lets(
        ctx,
        step.kp_sym,
        &step.key_syms,
        plan.input_is_flat_tuple,
        out_val_term,
        span,
    );
    (new_key, new_val)
}

fn build_nested_kremap_key(
    ctx: &mut KernelLowerer<'_>,
    r: &RemapClause,
    step: &RemapExprKernelStep,
    all_key_terms: &[TermId],
    is_flat_tuple_out: bool,
    span: Span,
) -> TermId {
    let plan = &step.plan;
    let in_depth = r.key_binders.len();
    let out_depth = if is_flat_tuple_out {
        1
    } else {
        all_key_terms.len()
    };
    let mut deps: Vec<(Option<usize>, bool)> = Vec::with_capacity(all_key_terms.len());
    for lv in &r.out_keys {
        deps.push(expr_binder_dep(
            ctx.ast,
            ctx.resolved,
            lv.expr,
            &plan.key_defs,
            plan.val_def,
        ));
    }
    deps.extend(
        plan.residue_in_indices
            .iter()
            .map(|&idx| (Some(idx), false)),
    );
    let full_key = super::lower_as_into_fold_custom::assemble_kernel_key_slice(
        ctx,
        all_key_terms,
        is_flat_tuple_out,
        span,
    );
    let mut branch = wrap_key_binder_lets(ctx, step.kp_sym, &step.key_syms, false, full_key, span);
    for d in (1..in_depth).rev() {
        let keep = prefix_len_for_depth(&deps, d);
        let short_arm = if keep == 0 || keep >= out_depth || is_flat_tuple_out {
            ctx.arena.alloc_spanned(Term::Lit(Value::UnboundKey), span)
        } else {
            let short_key = super::lower_as_into_fold_custom::assemble_kernel_key_slice(
                ctx,
                &all_key_terms[..keep],
                false,
                span,
            );
            wrap_key_binder_lets(
                ctx,
                step.kp_sym,
                &step.key_syms[..d],
                false,
                short_key,
                span,
            )
        };
        let probe = super::lower_as_into_fold_custom::alloc_indexed_get(
            ctx,
            Prim::PathGet,
            step.kp_sym,
            d,
            span,
        );
        branch = ctx.arena.alloc_spanned(
            Term::Match {
                scrutinee: probe,
                arms: vec![
                    MatchArm {
                        pattern: Pattern::Lit(Value::UnboundKey),
                        body: short_arm,
                    },
                    MatchArm {
                        pattern: Pattern::Wildcard,
                        body: branch,
                    },
                ],
            },
            span,
        );
    }
    branch
}

#[expect(
    clippy::too_many_arguments,
    reason = "kernel remap emission threads lowerer, clause, step, source, key/val terms, optional custom reducer, and span"
)]
fn emit_kremap_reindex_and_folds(
    ctx: &mut KernelLowerer<'_>,
    r: &RemapClause,
    step: &RemapExprKernelStep,
    source: TermId,
    new_key: TermId,
    new_val: TermId,
    custom_red: Option<TermId>,
    span: Span,
) -> TermId {
    let plan = &step.plan;
    let witness = kernel_witness(plan);
    let (reindex_src, collide_src_sym) = if plan.may_collide && plan.reducer.is_none() {
        let s = ctx.fresh_sym();
        (ctx.arena.alloc_spanned(Term::Var(s), span), Some(s))
    } else {
        (source, None)
    };
    let mut body = ctx.arena.alloc_spanned(
        Term::Reindex {
            source: reindex_src,
            key_var: step.kp_sym,
            val_var: Some(step.val_sym),
            new_key,
            new_val: Some(new_val),
            witness,
        },
        span,
    );
    if let Some(src_sym) = collide_src_sym {
        body = wrap_collision_precheck(
            ctx,
            source,
            src_sym,
            step.kp_sym,
            step.val_sym,
            new_key,
            body,
            span,
        );
    }
    let out_n = r.out_keys.len();
    let total = out_n + plan.residue_in_indices.len();
    match plan.reducer {
        Some(RemapReducerKind::Monoid(op)) => {
            let leaf_zir = lower_type_to_edge_fact(&ctx.typed.arena, plan.out_val_ty).ty;
            body = wrap_monoid_folds(ctx, body, op, &leaf_zir, out_n, total, span);
        }
        Some(RemapReducerKind::CustomFn) => {
            if let Some(func) = custom_red {
                body = super::lower_as_into_fold_custom::wrap_custom_kernel_folds(
                    ctx, body, func, out_n, total, span,
                );
            }
        }
        None => {}
    }
    body
}

fn wrap_key_binder_lets(
    ctx: &mut KernelLowerer<'_>,
    kp_sym: SymId,
    key_syms: &[SymId],
    flat_tuple: bool,
    mut body: TermId,
    span: Span,
) -> TermId {
    if let ([k0], false) = (key_syms, flat_tuple) {
        let val = ctx.arena.alloc_spanned(Term::Var(kp_sym), span);
        return ctx.arena.alloc_spanned(
            Term::Let {
                name: *k0,
                value: val,
                body,
            },
            span,
        );
    }
    let prim = if flat_tuple {
        Prim::TupleGet
    } else {
        Prim::PathGet
    };
    for (idx, &ks) in key_syms.iter().enumerate().rev() {
        let extracted =
            super::lower_as_into_fold_custom::alloc_indexed_get(ctx, prim, kp_sym, idx, span);
        body = ctx.arena.alloc_spanned(
            Term::Let {
                name: ks,
                value: extracted,
                body,
            },
            span,
        );
    }
    body
}

#[expect(
    clippy::too_many_arguments,
    reason = "collision pre-check uses Prim::MapInverse to surface Value::atom(#collision) matching ZIR/JIT/AOT"
)]
fn wrap_collision_precheck(
    ctx: &mut KernelLowerer<'_>,
    source: TermId,
    src_sym: SymId,
    kp_sym: SymId,
    val_sym: SymId,
    new_key: TermId,
    reindex_body: TermId,
    span: Span,
) -> TermId {
    let check_src = ctx.arena.alloc_spanned(Term::Var(src_sym), span);
    let id_key = ctx.arena.alloc_spanned(Term::Var(kp_sym), span);
    let key_map = ctx.arena.alloc_spanned(
        Term::Reindex {
            source: check_src,
            key_var: kp_sym,
            val_var: Some(val_sym),
            new_key: id_key,
            new_val: Some(new_key),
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
    let err_sym = ctx.fresh_sym();
    let ret_atom = ctx.arena.alloc_spanned(Term::Var(err_sym), span);
    let guarded = ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: inv,
            arms: vec![
                MatchArm {
                    pattern: Pattern::AnyAtom(Some(err_sym)),
                    body: ret_atom,
                },
                MatchArm {
                    pattern: Pattern::Wildcard,
                    body: reindex_body,
                },
            ],
        },
        span,
    );
    ctx.arena.alloc_spanned(
        Term::Let {
            name: src_sym,
            value: source,
            body: guarded,
        },
        span,
    )
}

fn wrap_monoid_folds(
    ctx: &mut KernelLowerer<'_>,
    mut body: TermId,
    op: ReducerOp,
    leaf_zir: &ZirType,
    out_count: usize,
    total_levels: usize,
    span: Span,
) -> TermId {
    let prim = op.to_kernel_prim();
    for depth in ((out_count + 1)..=total_levels).rev() {
        let id_term = alloc_monoid_identity(ctx, op, leaf_zir, span);
        body = ctx.arena.alloc_spanned(
            Term::Fold {
                source: body,
                op: FoldOp::Prim(prim),
                identity: Some(id_term),
                depth: u32::try_from(depth).unwrap_or(1),
                policy: FoldPolicy::Default,
            },
            span,
        );
    }
    body
}

fn alloc_monoid_identity(
    ctx: &mut KernelLowerer<'_>,
    op: ReducerOp,
    leaf_zir: &ZirType,
    span: Span,
) -> TermId {
    let val = match op {
        ReducerOp::Add => match leaf_zir {
            ZirType::Rat => Value::Rat(Rat::zero()),
            ZirType::F64 | ZirType::F32 => Value::F64(CanonF64::new(-0.0)),
            _ => Value::Int(Int::zero()),
        },
        ReducerOp::Mul => match leaf_zir {
            ZirType::Rat => Value::Rat(Rat::one()),
            ZirType::F64 | ZirType::F32 => Value::F64(CanonF64::new(1.0)),
            _ => Value::Int(Int::one()),
        },
        ReducerOp::And => Value::Bool(true),
        ReducerOp::Or => Value::Bool(false),
        ReducerOp::Concat => match leaf_zir {
            ZirType::Array(_) => Value::Tuple(Vec::new()),
            ZirType::Bytes => Value::Bytes(Vec::new()),
            _ => Value::Str(String::new()),
        },
    };
    ctx.arena.alloc_spanned(Term::Lit(val), span)
}

fn kernel_witness(plan: &CheckedRemapExpr) -> ReindexWitness {
    match plan.cert.as_ref() {
        Some(c) if matches!(c.witness.detail, WitnessDetail::Identity) => ReindexWitness::Identity,
        Some(c) if c.witness.entry == CatalogEntry::WideningResidue => ReindexWitness::Residue,
        Some(c) => ReindexWitness::Catalog(SymId(u32::from(c.witness.entry.number()))),
        None => ReindexWitness::Residue,
    }
}
