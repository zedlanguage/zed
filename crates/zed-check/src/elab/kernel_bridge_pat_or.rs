//! Nested `Pat::Or` lowering (with or without binders) for [`KernelLowerer`].
//!
//! Lowers nested binder-carrying `Pat::Or` sub-patterns (such as
//! `((#a(x) | #b(x)), 1) -> x`) to a linear-size thunked decision chain that
//! packs matched bindings into `(true, bound)` and unpacks them into `wraps`
//! with the enclosing `sym_map`.

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_kernel::{Prim, Term, TermId, Value};
use zed_num::Int;
use zed_resolve::Resolution;
use zed_span::Span;
use zed_syntax::ast::{AstArena, Pat, PatField, PatId};

use crate::elab::ElabError;
use crate::elab::kernel_bridge::{KernelLowerer, def_sym};
use crate::elab::kernel_bridge_pat_cond::WrapFrame;
use crate::elab::kernel_bridge_pat_ext::compile_pat_obligations;
use crate::elab::pat_ty::PatType;

pub(crate) fn flatten_top_or(ast: &AstArena, root: PatId) -> Vec<PatId> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        if let Some(Pat::Or(alts)) = ast.pat(pid) {
            for &a in alts.iter().rev() {
                stack.push(a);
            }
        } else {
            out.push(pid);
        }
    }
    out
}

pub(crate) fn collect_kpat_binders(ctx: &KernelLowerer<'_>, root: PatId) -> Vec<(SymId, SymId)> {
    let mut out = Vec::new();
    let mut seen: FastHashMap<SymId, ()> = FastHashMap::default();
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        let Some(pat) = ctx.ast.pat(pid) else {
            continue;
        };
        match pat {
            Pat::Name(sym)
            | Pat::Is {
                binder: Some(sym), ..
            } => {
                if let Some(Resolution::Single(d)) = ctx.resolved.pat_resolution(pid)
                    && seen.insert(*sym, ()).is_none()
                {
                    out.push((*sym, def_sym(*d)));
                }
            }
            Pat::Tuple(items) => stack.extend(items.iter().rev().copied()),
            Pat::Or(alts) => {
                if let Some(&first) = alts.first() {
                    stack.push(first);
                }
            }
            Pat::Atom {
                fields, positional, ..
            } => {
                collect_kfield_binders(ctx, fields, &mut seen, &mut out, &mut stack);
                stack.extend(positional.iter().rev().copied());
            }
            Pat::Record(fields) | Pat::Ctor { fields, .. } => {
                collect_kfield_binders(ctx, fields, &mut seen, &mut out, &mut stack);
            }
            _ => {}
        }
    }
    out
}

fn collect_kfield_binders(
    ctx: &KernelLowerer<'_>,
    fields: &[PatField],
    seen: &mut FastHashMap<SymId, ()>,
    out: &mut Vec<(SymId, SymId)>,
    stack: &mut Vec<PatId>,
) {
    for f in fields.iter().rev() {
        if let Some(sub) = f.pat {
            stack.push(sub);
        } else if let Some(&d) = ctx.binder_defs.get(&(f.name, f.span))
            && seen.insert(f.name, ()).is_none()
        {
            out.push((f.name, def_sym(d)));
        }
    }
}

pub(crate) fn resolve_ksym(
    _ctx: &KernelLowerer<'_>,
    _pid: PatId,
    sym: SymId,
    sym_map: &FastHashMap<SymId, SymId>,
) -> Option<SymId> {
    sym_map.get(&sym).copied()
}

/// Lowers a nested `Pat::Or(alts)` obligation inside a compound pattern,
/// evaluating `val` once and propagating every bound variable into `wraps`.
#[expect(
    clippy::too_many_arguments,
    reason = "nested or-pattern lowering passes lowerer, alternatives, scrutinee value/type, failure thunk, sym_map, span, and wraps"
)]
pub(crate) fn lower_nested_kor_obligation(
    ctx: &mut KernelLowerer<'_>,
    alts: &[PatId],
    val: TermId,
    ty: &PatType,
    fail_call: TermId,
    sym_map: &FastHashMap<SymId, SymId>,
    span: Span,
    wraps: &mut Vec<WrapFrame>,
) -> Result<(), ElabError> {
    let v_sym = ctx.fresh_sym();
    wraps.push(WrapFrame::Let {
        name: v_sym,
        value: val,
    });
    let v_var = ctx.arena.alloc_spanned(Term::Var(v_sym), span);

    let nested_binders: Vec<(SymId, SymId)> = alts
        .first()
        .copied()
        .map(|first| {
            collect_kpat_binders(ctx, first)
                .into_iter()
                .map(|(surf, def_s)| (surf, sym_map.get(&surf).copied().unwrap_or(def_s)))
                .collect()
        })
        .unwrap_or_default();

    if nested_binders.is_empty() {
        let t_lit = ctx.arena.alloc_spanned(Term::Lit(Value::Bool(true)), span);
        let f_lit = ctx.arena.alloc_spanned(Term::Lit(Value::Bool(false)), span);
        let empty = FastHashMap::default();
        let cond = build_thunked_or_chain(ctx, alts, v_var, ty, t_lit, f_lit, &empty, span)?;
        wraps.push(WrapFrame::If {
            cond,
            fail: fail_call,
        });
        return Ok(());
    }

    let local_sym_map: FastHashMap<SymId, SymId> = nested_binders.iter().copied().collect();
    let t_lit = ctx.arena.alloc_spanned(Term::Lit(Value::Bool(true)), span);
    let ok_payload = if nested_binders.len() == 1 {
        ctx.arena
            .alloc_spanned(Term::Var(nested_binders[0].1), span)
    } else {
        let vars: Vec<TermId> = nested_binders
            .iter()
            .map(|&(_, dsym)| ctx.arena.alloc_spanned(Term::Var(dsym), span))
            .collect();
        ctx.arena.alloc_spanned(Term::Tuple(vars), span)
    };
    let ok_pack = ctx
        .arena
        .alloc_spanned(Term::Tuple(vec![t_lit, ok_payload]), span);

    let f_lit = ctx.arena.alloc_spanned(Term::Lit(Value::Bool(false)), span);
    let unit_lit = ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span);
    let miss_pack = ctx
        .arena
        .alloc_spanned(Term::Tuple(vec![f_lit, unit_lit]), span);

    let decision = build_thunked_or_chain(
        ctx,
        alts,
        v_var,
        ty,
        ok_pack,
        miss_pack,
        &local_sym_map,
        span,
    )?;
    unpack_nested_or_binders(ctx, decision, &nested_binders, fail_call, span, wraps);
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "thunked or-chain builder threads lowerer, alternatives, scrutinee, on_ok/on_miss terms, sym_map, and span"
)]
fn build_thunked_or_chain(
    ctx: &mut KernelLowerer<'_>,
    alts: &[PatId],
    v_var: TermId,
    ty: &PatType,
    on_ok: TermId,
    on_miss: TermId,
    sym_map: &FastHashMap<SymId, SymId>,
    span: Span,
) -> Result<TermId, ElabError> {
    let mut cur = on_miss;
    for (rev_idx, &alt) in alts.iter().rev().enumerate() {
        if rev_idx == 0 {
            cur = compile_pat_obligations(ctx, v_var, alt, ty.clone(), on_ok, cur, sym_map, span)?;
            continue;
        }
        let next_sym = ctx.fresh_sym();
        let next_thunk = ctx.arena.alloc_spanned(
            Term::Lambda {
                params: Vec::new(),
                body: cur,
            },
            span,
        );
        let next_var = ctx.arena.alloc_spanned(Term::Var(next_sym), span);
        let next_call = ctx.arena.alloc_spanned(
            Term::App {
                callee: next_var,
                args: Vec::new(),
            },
            span,
        );
        let tried =
            compile_pat_obligations(ctx, v_var, alt, ty.clone(), on_ok, next_call, sym_map, span)?;
        cur = ctx.arena.alloc_spanned(
            Term::Let {
                name: next_sym,
                value: next_thunk,
                body: tried,
            },
            span,
        );
    }
    Ok(cur)
}

fn unpack_nested_or_binders(
    ctx: &mut KernelLowerer<'_>,
    decision: TermId,
    nested_binders: &[(SymId, SymId)],
    fail_call: TermId,
    span: Span,
    wraps: &mut Vec<WrapFrame>,
) {
    let res_sym = ctx.fresh_sym();
    wraps.push(WrapFrame::Let {
        name: res_sym,
        value: decision,
    });
    let res_var = ctx.arena.alloc_spanned(Term::Var(res_sym), span);
    let idx0 = ctx
        .arena
        .alloc_spanned(Term::Lit(Value::Int(Int::zero())), span);
    let ok_flag = ctx.arena.alloc_spanned(
        Term::Prim {
            prim: Prim::TupleGet,
            args: vec![res_var, idx0],
        },
        span,
    );
    wraps.push(WrapFrame::If {
        cond: ok_flag,
        fail: fail_call,
    });

    let idx1 = ctx
        .arena
        .alloc_spanned(Term::Lit(Value::Int(Int::one())), span);
    let packed = ctx.arena.alloc_spanned(
        Term::Prim {
            prim: Prim::TupleGet,
            args: vec![res_var, idx1],
        },
        span,
    );
    if nested_binders.len() == 1 {
        wraps.push(WrapFrame::Let {
            name: nested_binders[0].1,
            value: packed,
        });
        return;
    }
    let pack_sym = ctx.fresh_sym();
    wraps.push(WrapFrame::Let {
        name: pack_sym,
        value: packed,
    });
    let pack_var = ctx.arena.alloc_spanned(Term::Var(pack_sym), span);
    for (i, &(_, dsym)) in nested_binders.iter().enumerate() {
        let i_lit = ctx
            .arena
            .alloc_spanned(Term::Lit(Value::Int(Int::from(i as i64))), span);
        let elem = ctx.arena.alloc_spanned(
            Term::Prim {
                prim: Prim::TupleGet,
                args: vec![pack_var, i_lit],
            },
            span,
        );
        wraps.push(WrapFrame::Let {
            name: dsym,
            value: elem,
        });
    }
}
