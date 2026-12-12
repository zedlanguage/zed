//! `zed-kernel` lowering entry points for `Expr::Loop`, `Expr::ReadFacet`,
//! `Expr::WithFacet`, active `walk::frames[...]` self-lookbacks, `#outOfBounds`
//! contiguous-interval `MapGet` indexing, and cross-function faceted loop calls.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_kernel::{Prim, Term, TermId, Value};
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{BindTarget, Expr, ExprId};

use crate::elab::kernel_bridge::{KTopBind, KernelLowerer, def_sym};
use crate::elab::kernel_bridge_step::{KBlockItem, KStep, pop_term};
use crate::elab::lower_gen_break::unwrap_tail_loop_expr;
use crate::elab::{ArgSource, ElabError};

pub(crate) use super::gen_loop_facets::order_gen_callees_first;
use super::gen_loop_facets::{
    emit_kbound_frames_map, emit_koob_map_get, find_kcallee_loop, try_enter_klookback_or_oob_index,
};
use super::gen_loop_inline::{
    emit_kself_lookback_field, emit_kself_lookback_frame, lower_inlined_call_loop_tuple,
};
use super::gen_loop_step::lower_kloop_tuple;
use super::rec_kernel::{finish_krec_fold_or_map, try_enter_krec_fold_or_map};

pub(crate) enum KGenFrameKind {
    RecFoldOrMap {
        call_id: ExprId,
        arg_count: usize,
        span: Span,
    },
    WithBound {
        span: Span,
    },
    OobMapIndex {
        span: Span,
    },
    SelfLookbackField {
        loop_name: SymId,
        gv_idx: usize,
        field: SymId,
        span: Span,
    },
    SelfLookbackFrame {
        loop_name: SymId,
        span: Span,
    },
    AdvanceFor(Box<crate::elab::block_elab::kfor::KForState>),
}

pub(crate) struct KGenFrame {
    pub(crate) resume_at: usize,
    pub(crate) kind: KGenFrameKind,
}

#[derive(Clone)]
pub(crate) struct KActiveLoop {
    pub(crate) loop_name: SymId,
    pub(crate) cur_t_sym: SymId,
    pub(crate) frames_sym: SymId,
    pub(crate) neg_map_syms: Vec<Option<SymId>>,
    pub(crate) gen_var_idx: FastHashMap<SymId, usize>,
    pub(crate) oob_atom: SymId,
}

#[derive(Default)]
pub(crate) struct KGenState {
    pub(crate) frames: Vec<KGenFrame>,
    pub(crate) active_loops: Vec<KActiveLoop>,
    pub(crate) faceted_rhs: FastHashMap<ExprId, SymId>,
    pub(crate) def_rebinds: FastHashMap<DefId, SymId>,
    pub(crate) rebind_undo: Vec<(DefId, Option<SymId>)>,
    pub(crate) saved_block_vars: Vec<(ExprId, SymId)>,
}

impl KGenState {
    pub(crate) fn rebind_def(&mut self, def_id: DefId, sym: SymId) {
        let prev = self.def_rebinds.insert(def_id, sym);
        self.rebind_undo.push((def_id, prev));
    }

    pub(crate) fn rollback_rebinds(&mut self, mark: usize) {
        while self.rebind_undo.len() > mark {
            if let Some((def_id, prev)) = self.rebind_undo.pop() {
                match prev {
                    Some(old) => {
                        self.def_rebinds.insert(def_id, old);
                    }
                    None => {
                        self.def_rebinds.remove(&def_id);
                    }
                }
            }
        }
    }
}

#[inline]
pub(super) const fn facet_len_key(sym: SymId) -> SymId {
    SymId(0xA000_0000 | (sym.0 & 0x1FFF_FFFF))
}

#[inline]
pub(super) const fn facet_frames_key(sym: SymId) -> SymId {
    SymId(0xB000_0000 | (sym.0 & 0x1FFF_FFFF))
}

pub(crate) fn bind_kfacet_scope(ctx: &mut KernelLowerer<'_>, sym: SymId, ls: SymId, fs: SymId) {
    ctx.bind_scope(facet_len_key(sym), ls);
    ctx.bind_scope(facet_frames_key(sym), fs);
}

pub(crate) fn try_emit_top_faceted_bind(
    ctx: &mut KernelLowerer<'_>,
    b: &KTopBind,
) -> Result<bool, ElabError> {
    if let Some(zed_syntax::ast::Decl::Bind { ty: Some(tid), .. }) = ctx.ast.decl(b.decl_id)
        && crate::facet_wire::is_facet_type(ctx.ast, *tid, ctx.interner)
    {
        if let Some(d) = ctx.resolved.decl_def(b.decl_id) {
            let unit_t = ctx
                .arena
                .alloc_spanned(zed_kernel::Term::Lit(zed_kernel::Value::Unit), b.span);
            ctx.preamble.push((def_sym(d), unit_t));
            let _ = ctx.def_terms.insert(d, unit_t);
        }
        return Ok(true);
    }
    let [BindTarget::Name(sym)] = b.targets.as_slice() else {
        return Ok(false);
    };
    if !is_faceted_bind_rhs(ctx, b.value) {
        return Ok(false);
    }
    let tup_t = lower_faceted_rhs_tuple(ctx, b.value, b.span)?;
    if let Some(d) = ctx.resolved.decl_def(b.decl_id) {
        let tup_s = ctx.fresh_sym();
        let s = def_sym(d);
        let ls = ctx.fresh_sym();
        let fs = ctx.fresh_sym();
        ctx.preamble.push((tup_s, tup_t));
        let rec_t = ktuple_get(kvar(tup_s, b.span, ctx), 0, b.span, ctx);
        let len_t = ktuple_get(kvar(tup_s, b.span, ctx), 1, b.span, ctx);
        let fr_t = ktuple_get(kvar(tup_s, b.span, ctx), 2, b.span, ctx);
        ctx.preamble.push((s, rec_t));
        ctx.preamble.push((ls, len_t));
        ctx.preamble.push((fs, fr_t));
        let _ = ctx.def_terms.insert(d, rec_t);
        ctx.bind_scope(*sym, s);
        bind_kfacet_scope(ctx, *sym, ls, fs);
    }
    Ok(true)
}

pub(crate) fn try_push_local_faceted_bind(
    ctx: &mut KernelLowerer<'_>,
    targets: &[BindTarget],
    value: ExprId,
    sspan: Span,
    items: &mut Vec<KBlockItem>,
    stmt_chunks: &mut Vec<Vec<KStep>>,
) -> bool {
    let [BindTarget::Name(sym)] = targets else {
        return false;
    };
    if !is_faceted_bind_rhs(ctx, value) {
        return false;
    }
    let tup_sym = ctx.fresh_sym();
    let synth = ctx.binder_or_fresh(*sym, sspan);
    let ls = ctx.fresh_sym();
    let fs = ctx.fresh_sym();
    ctx.gen_state.faceted_rhs.insert(value, tup_sym);
    items.push(KBlockItem::BindDef {
        sym: tup_sym,
        span: sspan,
    });
    items.push(KBlockItem::BindDef {
        sym: synth,
        span: sspan,
    });
    items.push(KBlockItem::BindDef {
        sym: ls,
        span: sspan,
    });
    items.push(KBlockItem::BindDef {
        sym: fs,
        span: sspan,
    });
    stmt_chunks.push(vec![
        KStep::BindLocalSym {
            name: facet_frames_key(*sym),
            synth: fs,
        },
        KStep::BindLocalSym {
            name: facet_len_key(*sym),
            synth: ls,
        },
        KStep::BindLocalSym { name: *sym, synth },
        KStep::PopNonTail,
        KStep::EnterExpr(value),
        KStep::PushNonTail,
    ]);
    true
}

pub(crate) fn is_faceted_bind_rhs(ctx: &KernelLowerer<'_>, value: ExprId) -> bool {
    unwrap_tail_loop_expr(ctx.ast, value).is_some() || find_kcallee_loop(ctx, value).is_some()
}

pub(super) fn lower_faceted_rhs_tuple(
    ctx: &mut KernelLowerer<'_>,
    rhs: ExprId,
    span: Span,
) -> Result<TermId, ElabError> {
    if let Some(loop_eid) = unwrap_tail_loop_expr(ctx.ast, rhs) {
        if rhs == loop_eid {
            return lower_kloop_tuple(ctx, loop_eid, span);
        }
        return lower_block_tail_loop_tuple(ctx, rhs, loop_eid, span);
    }
    if let Some((callee_def, recv, args, loop_eid)) = find_kcallee_loop(ctx, rhs) {
        return lower_inlined_call_loop_tuple(ctx, rhs, callee_def, recv, &args, loop_eid, span);
    }
    Err(ElabError::UnsupportedExpr {
        kind: "expected faceted loop RHS",
        span,
    })
}

pub(super) fn lower_block_tail_loop_tuple(
    ctx: &mut KernelLowerer<'_>,
    outer_eid: ExprId,
    loop_eid: ExprId,
    span: Span,
) -> Result<TermId, ElabError> {
    let Some(Expr::Block { stmts, .. }) = ctx.ast.expr(outer_eid).cloned() else {
        return lower_kloop_tuple(ctx, loop_eid, span);
    };
    let mark = ctx.sym_undo.len();
    let mut binds: Vec<(SymId, TermId)> = Vec::new();
    for sid in stmts {
        if let Some(zed_syntax::ast::Stmt::Bind { targets, value, .. }) = ctx.ast.stmt(sid).cloned()
            && let [BindTarget::Name(sym)] = targets.as_slice()
        {
            let bname = *sym;
            if unwrap_tail_loop_expr(ctx.ast, value) == Some(loop_eid) {
                continue;
            }
            let vt = ctx.lower_expr_iter(value)?;
            let sspan = ctx.ast.stmt_span(sid).unwrap_or(span);
            let synth = ctx.binder_or_fresh(bname, sspan);
            ctx.bind_scope(bname, synth);
            binds.push((synth, vt));
        }
    }
    let mut body = lower_kloop_tuple(ctx, loop_eid, span)?;
    ctx.rollback_scope(mark);
    for (s, vt) in binds.into_iter().rev() {
        body = klet(s, vt, body, span, ctx);
    }
    Ok(body)
}

pub(crate) fn try_enter_kgen_or_rec(
    ctx: &mut KernelLowerer<'_>,
    eid: ExprId,
    expr: &Expr,
    span: Span,
    work: &mut Vec<KStep>,
    vals: &mut Vec<TermId>,
) -> Result<bool, ElabError> {
    if let Some(tup_sym) = ctx.gen_state.faceted_rhs.remove(&eid) {
        let tup_term = lower_faceted_rhs_tuple(ctx, eid, span)?;
        vals.push(tup_term);
        let g0 = ktuple_get(kvar(tup_sym, span, ctx), 0, span, ctx);
        let g1 = ktuple_get(kvar(tup_sym, span, ctx), 1, span, ctx);
        let g2 = ktuple_get(kvar(tup_sym, span, ctx), 2, span, ctx);
        vals.extend([g0, g1, g2]);
        return Ok(true);
    }
    if try_enter_krec_fold_or_map(ctx, eid, expr, span, work) {
        return Ok(true);
    }
    if try_enter_klookback_or_oob_index(ctx, eid, expr, span, work) {
        return Ok(true);
    }
    match expr {
        Expr::Loop { .. } => {
            let tup = lower_kloop_tuple(ctx, eid, span)?;
            let out = ktuple_get(tup, 0, span, ctx);
            vals.push(out);
            Ok(true)
        }
        Expr::For { gens, guard, body } if !ctx.typed.blocks.block_forms.is_empty() => {
            crate::elab::block_elab::kfor::enter_kfor(
                ctx, gens, *guard, *body, None, span, work, vals,
            );
            Ok(true)
        }
        Expr::ReadFacet { receiver, facet }
            if ctx.typed.coll_op(eid).is_none()
                && matches!(ctx.interner.resolve(*facet), Some("len" | "frames")) =>
        {
            lower_kread_facet(ctx, *receiver, *facet, span, vals)?;
            Ok(true)
        }
        Expr::WithFacet { base, facet, args } if ctx.interner.resolve(*facet) == Some("bound") => {
            if let Some(k_expr) = args.first().and_then(|a| a.value) {
                let resume_at = work.len();
                ctx.gen_state.frames.push(KGenFrame {
                    resume_at,
                    kind: KGenFrameKind::WithBound { span },
                });
                work.push(KStep::PopNonTail);
                work.push(KStep::EnterExpr(k_expr));
                work.push(KStep::EnterExpr(*base));
                work.push(KStep::PushNonTail);
            } else {
                work.push(KStep::EnterExpr(*base));
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn lower_kread_facet(
    ctx: &mut KernelLowerer<'_>,
    receiver: ExprId,
    facet: SymId,
    span: Span,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let slot = if ctx.interner.resolve(facet) == Some("len") {
        1
    } else {
        2
    };
    if let Some(Expr::Name(sym)) = ctx.ast.expr(receiver) {
        let key = if slot == 1 {
            facet_len_key(*sym)
        } else {
            facet_frames_key(*sym)
        };
        if let Some(&fsym) = ctx.scope_syms.get(&key) {
            let fv = kvar(fsym, span, ctx);
            vals.push(fv);
            return Ok(());
        }
    }
    if is_faceted_bind_rhs(ctx, receiver) {
        let tup = lower_faceted_rhs_tuple(ctx, receiver, span)?;
        let out = ktuple_get(tup, slot, span, ctx);
        vals.push(out);
        return Ok(());
    }
    let fallback = if slot == 1 {
        kint(0, span, ctx)
    } else {
        kprim(Prim::MapMake, Vec::new(), span, ctx)
    };
    vals.push(fallback);
    Ok(())
}

pub(crate) fn drain_kgen_frames(
    ctx: &mut KernelLowerer<'_>,
    frame_base: usize,
    work: &mut Vec<KStep>,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    while ctx
        .gen_state
        .frames
        .last()
        .is_some_and(|f| ctx.gen_state.frames.len() > frame_base && f.resume_at == work.len())
    {
        let Some(frame) = ctx.gen_state.frames.pop() else {
            break;
        };
        match frame.kind {
            KGenFrameKind::RecFoldOrMap {
                call_id,
                arg_count,
                span,
            } => {
                finish_krec_fold_or_map(ctx, call_id, arg_count, span, vals)?;
            }
            KGenFrameKind::WithBound { span } => {
                let k_val = pop_term(vals);
                let base_map = pop_term(vals);
                let bounded = emit_kbound_frames_map(ctx, base_map, k_val, span);
                vals.push(bounded);
            }
            KGenFrameKind::OobMapIndex { span } => {
                let idx_v = pop_term(vals);
                let map_v = pop_term(vals);
                let out = emit_koob_map_get(ctx, map_v, idx_v, span);
                vals.push(out);
            }
            KGenFrameKind::SelfLookbackField {
                loop_name,
                gv_idx,
                field,
                span,
            } => {
                let idx_v = pop_term(vals);
                let out = emit_kself_lookback_field(ctx, loop_name, gv_idx, field, idx_v, span);
                vals.push(out);
            }
            KGenFrameKind::SelfLookbackFrame { loop_name, span } => {
                let idx_v = pop_term(vals);
                let out = emit_kself_lookback_frame(ctx, loop_name, idx_v, span);
                vals.push(out);
            }
            KGenFrameKind::AdvanceFor(st) => {
                crate::elab::block_elab::kfor::advance_kfor(ctx, *st, work, vals)?;
            }
        }
    }
    Ok(())
}

pub(crate) fn kvar(s: SymId, span: Span, ctx: &mut KernelLowerer<'_>) -> TermId {
    ctx.arena.alloc_spanned(Term::Var(s), span)
}

pub(crate) fn kint(n: i64, span: Span, ctx: &mut KernelLowerer<'_>) -> TermId {
    ctx.arena
        .alloc_spanned(Term::Lit(Value::Int(Int::from(n))), span)
}

pub(crate) fn kprim(
    prim: Prim,
    args: Vec<TermId>,
    span: Span,
    ctx: &mut KernelLowerer<'_>,
) -> TermId {
    ctx.arena.alloc_spanned(Term::Prim { prim, args }, span)
}

pub(crate) fn klet(
    name: SymId,
    value: TermId,
    body: TermId,
    span: Span,
    ctx: &mut KernelLowerer<'_>,
) -> TermId {
    ctx.arena
        .alloc_spanned(Term::Let { name, value, body }, span)
}

pub(crate) fn ktuple_get(
    tup: TermId,
    slot: usize,
    span: Span,
    ctx: &mut KernelLowerer<'_>,
) -> TermId {
    let idx = kint(slot as i64, span, ctx);
    kprim(Prim::TupleGet, vec![tup, idx], span, ctx)
}

pub(crate) fn eval_karg(
    ctx: &mut KernelLowerer<'_>,
    src: ArgSource,
    work: &mut Vec<KStep>,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    match src {
        ArgSource::Expr(e) | ArgSource::Default(e) => {
            work.push(KStep::EnterExpr(e));
            Ok(())
        }
        ArgSource::PreEvalKernel(t, _) => {
            vals.push(t);
            Ok(())
        }
        ArgSource::PreEvalZir(_, _) => Ok(()),
        ArgSource::Pun { sym, span, .. } => {
            let synth = ctx
                .scope_syms
                .get(&sym)
                .copied()
                .ok_or(ElabError::UnresolvedBinding { name: sym, span })?;
            vals.push(ctx.arena.alloc_spanned(Term::Var(synth), span));
            Ok(())
        }
    }
}
