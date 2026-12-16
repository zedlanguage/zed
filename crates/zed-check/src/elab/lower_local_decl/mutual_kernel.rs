//! Call-by-value mutual Z-combinator wrapping for block-local mutually
//! recursive functions inside [`KernelLowerer`].

use zed_intern::SymId;
use zed_kernel::{Prim, Term, TermId, Value};
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{DeclId, ExprId, Param};

use super::expr_refs_def;
use crate::elab::ElabError;
use crate::elab::kernel_bridge::{KFuncInfo, KernelLowerer, def_sym};
use crate::elab::kernel_bridge_step::{KBlockItem, KStep};

pub(super) struct KernelLocalFn {
    pub(super) decl_id: DeclId,
    pub(super) name: SymId,
    pub(super) params: Vec<Param>,
    pub(super) body: ExprId,
    pub(super) span: Span,
}

pub(super) fn enter_kernel_local_fn(
    ctx: &mut KernelLowerer<'_>,
    info: KernelLocalFn,
    items: &mut Vec<KBlockItem>,
    stmt_chunks: &mut Vec<Vec<KStep>>,
) -> Result<(), ElabError> {
    let KernelLocalFn {
        decl_id,
        name,
        params,
        body,
        span,
    } = info;
    let def_id = ctx
        .resolved
        .decl_def(decl_id)
        .ok_or(ElabError::UnresolvedBinding { name, span })?;
    ctx.func_infos.insert(
        def_id,
        KFuncInfo {
            name,
            params: params.clone(),
            is_method: false,
            body,
            span,
        },
    );
    let self_rec = expr_refs_def(ctx.ast, ctx.resolved, ctx.typed, body, def_id);
    let fn_sym = def_sym(def_id);
    stmt_chunks.push(vec![
        KStep::BindLocalSym {
            name,
            synth: fn_sym,
        },
        KStep::PopNonTail,
        KStep::EnterKLambda {
            params,
            body,
            self_rec_sym: self_rec.then_some((name, fn_sym)),
            is_method: false,
            span,
        },
        KStep::PushNonTail,
    ]);
    items.push(KBlockItem::BindDef { sym: fn_sym, span });
    Ok(())
}

pub(super) fn bind_prior_kblock_items(ctx: &mut KernelLowerer<'_>, items: &[KBlockItem]) {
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

/// Wraps a packed tuple of `k >= 2` raw mutually-recursive local-function
/// lambdas in a call-by-value mutual Z-combinator inside [`KernelLowerer`].
pub(super) fn try_wrap_kmutual_scc_let(
    ctx: &mut KernelLowerer<'_>,
    first_sym: SymId,
    val_term: TermId,
    body: TermId,
    span: Span,
) -> Option<TermId> {
    let Term::Tuple(raw_lams) = ctx.arena.get(val_term)?.clone() else {
        return None;
    };
    if raw_lams.len() < 2 {
        return None;
    }
    let mut syms = vec![first_sym];
    let mut inner_body = body;
    for _ in 1..raw_lams.len() {
        let Some(Term::Let {
            name,
            value,
            body: next,
        }) = ctx.arena.get(inner_body).cloned()
        else {
            return None;
        };
        debug_assert!(matches!(ctx.arena.get(value), Some(Term::Tuple(v)) if v.is_empty()));
        syms.push(name);
        inner_body = next;
    }

    let rec_fn_sym = ctx.fresh_sym();
    let mut wrapped_lams = Vec::with_capacity(raw_lams.len());
    for raw_lam_id in raw_lams {
        wrapped_lams.push(wrap_kmutual_member(
            ctx, raw_lam_id, &syms, rec_fn_sym, span,
        )?);
    }
    let tup = ctx.arena.alloc_spanned(Term::Tuple(wrapped_lams), span);
    let pack = ctx.arena.alloc_spanned(
        Term::Lambda {
            params: vec![rec_fn_sym],
            body: tup,
        },
        span,
    );
    let fixed_tup = apply_kthunk_z(ctx, pack, span);
    let scc_sym = ctx.fresh_sym();
    let mut out = inner_body;
    for (slot, &peer_sym) in syms.iter().enumerate().rev() {
        let proj = ktuple_get(ctx, scc_sym, slot, span);
        out = ctx.arena.alloc_spanned(
            Term::Let {
                name: peer_sym,
                value: proj,
                body: out,
            },
            span,
        );
    }
    Some(ctx.arena.alloc_spanned(
        Term::Let {
            name: scc_sym,
            value: fixed_tup,
            body: out,
        },
        span,
    ))
}

fn wrap_kmutual_member(
    ctx: &mut KernelLowerer<'_>,
    raw_lam_id: TermId,
    syms: &[SymId],
    rec_fn_sym: SymId,
    span: Span,
) -> Option<TermId> {
    let Term::Lambda {
        params,
        body: mut lam_body,
    } = ctx.arena.get(raw_lam_id)?.clone()
    else {
        return None;
    };
    let tup_sym = ctx.fresh_sym();
    for (slot, &peer_sym) in syms.iter().enumerate().rev() {
        let get = ktuple_get(ctx, tup_sym, slot, span);
        lam_body = ctx.arena.alloc_spanned(
            Term::Let {
                name: peer_sym,
                value: get,
                body: lam_body,
            },
            span,
        );
    }
    let rec_ref = ctx.arena.alloc_spanned(Term::Var(rec_fn_sym), span);
    let rec_call = ctx.arena.alloc_spanned(
        Term::App {
            callee: rec_ref,
            args: Vec::new(),
        },
        span,
    );
    let wrapped_body = ctx.arena.alloc_spanned(
        Term::Let {
            name: tup_sym,
            value: rec_call,
            body: lam_body,
        },
        span,
    );
    Some(ctx.arena.alloc_spanned(
        Term::Lambda {
            params,
            body: wrapped_body,
        },
        span,
    ))
}

fn ktuple_get(ctx: &mut KernelLowerer<'_>, tup_sym: SymId, slot: usize, span: Span) -> TermId {
    let tup_ref = ctx.arena.alloc_spanned(Term::Var(tup_sym), span);
    let idx = ctx
        .arena
        .alloc_spanned(Term::Lit(Value::Int(Int::from(slot as i64))), span);
    ctx.arena.alloc_spanned(
        Term::Prim {
            prim: Prim::TupleGet,
            args: vec![tup_ref, idx],
        },
        span,
    )
}

fn apply_kthunk_z(ctx: &mut KernelLowerer<'_>, pack: TermId, span: Span) -> TermId {
    let f_sym = ctx.fresh_sym();
    let h1 = kz_half_thunk(ctx, f_sym, span);
    let h2 = kz_half_thunk(ctx, f_sym, span);
    let app = ctx.arena.alloc_spanned(
        Term::App {
            callee: h1,
            args: vec![h2],
        },
        span,
    );
    ctx.arena.alloc_spanned(
        Term::Let {
            name: f_sym,
            value: pack,
            body: app,
        },
        span,
    )
}

fn kz_half_thunk(ctx: &mut KernelLowerer<'_>, f_sym: SymId, span: Span) -> TermId {
    let x_sym = ctx.fresh_sym();
    let x1 = ctx.arena.alloc_spanned(Term::Var(x_sym), span);
    let x2 = ctx.arena.alloc_spanned(Term::Var(x_sym), span);
    let xx = ctx.arena.alloc_spanned(
        Term::App {
            callee: x1,
            args: vec![x2],
        },
        span,
    );
    let thunk = ctx.arena.alloc_spanned(
        Term::Lambda {
            params: Vec::new(),
            body: xx,
        },
        span,
    );
    let f_ref = ctx.arena.alloc_spanned(Term::Var(f_sym), span);
    let call_f = ctx.arena.alloc_spanned(
        Term::App {
            callee: f_ref,
            args: vec![thunk],
        },
        span,
    );
    ctx.arena.alloc_spanned(
        Term::Lambda {
            params: vec![x_sym],
            body: call_f,
        },
        span,
    )
}
