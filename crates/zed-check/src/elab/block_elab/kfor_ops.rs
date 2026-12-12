//! Generator iterator preparation, element binding, and step-body finalizers
//! backing [`super::kfor`].

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_kernel::{Prim, Term, TermId, Value};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, ExprId, ForGen};

use super::kfor_wrap::{
    KForItem, KForSegment, finalize_kfor_outer, fold_kfor_segments, kfor_triple,
    wrap_kfor_cond_terms,
};
use crate::elab::kernel_bridge::{KernelLowerer, def_sym};
use crate::elab::kernel_bridge_flow::gen_loop::{kint, klet, kprim, ktuple_get, kvar};
use crate::elab::kernel_bridge_step::KBlockItem;
use crate::elab::lower_gen_for_ops::{ForBodyItem, ForIterKind};

pub(super) enum KForStage {
    AfterIter,
    AfterNestedGen,
    AfterWhere,
    AfterWhile,
    BodyItems,
    AfterBindStmt {
        targets: Vec<BindTarget>,
        value: ExprId,
        span: Span,
    },
    AfterDiscardStmt {
        check_atom: bool,
        span: Span,
    },
    AfterDeclStmt {
        decl_items: Vec<KBlockItem>,
    },
    AfterBodyTail,
    AfterPostEffect {
        check_atom: bool,
        span: Span,
    },
    AfterUntil,
    FinalizeStep,
}

/// Iterative worklist state frame for lowering one `Expr::For` generator level
/// in [`KernelLowerer`].
pub(crate) struct KForState {
    pub(super) gen_clause: ForGen,
    pub(super) remaining_gens: Vec<ForGen>,
    pub(super) guard: Option<ExprId>,
    pub(super) body: ExprId,
    pub(super) inherited_acc: Option<SymId>,
    pub(super) mut_wave: Option<(SymId, Option<zed_resolve::DefId>, ExprId)>,
    pub(super) is_empty_body: bool,
    pub(super) iter_kind: ForIterKind,
    pub(super) iter_can_atom: bool,
    pub(super) span: Span,
    pub(super) raw_sym: SymId,
    pub(super) raw_term: TermId,
    pub(super) iter_lets: Vec<(SymId, TermId)>,
    pub(super) step_sym: SymId,
    pub(super) i_sym: SymId,
    pub(super) len_sym: SymId,
    pub(super) acc_sym: SymId,
    pub(super) outer_mark: usize,
    pub(super) outer_rmark: usize,
    pub(super) elem_lets: Vec<(SymId, TermId)>,
    pub(super) while_conds: Vec<ExprId>,
    pub(super) while_terms: Vec<(ExprId, TermId)>,
    pub(super) where_term: Option<(ExprId, TermId)>,
    pub(super) body_items: Vec<ForBodyItem>,
    pub(super) post_items: Vec<ForBodyItem>,
    pub(super) until_conds: Vec<ExprId>,
    pub(super) until_terms: Vec<(ExprId, TermId)>,
    pub(super) body_tail: Option<ExprId>,
    pub(super) post_effect: Option<ExprId>,
    pub(super) guard_idx: usize,
    pub(super) item_idx: usize,
    pub(super) in_post_items: bool,
    pub(super) body_mark: usize,
    pub(super) body_rmark: usize,
    pub(super) seg_stack: Vec<KForSegment>,
    pub(super) cur_items: Vec<KForItem>,
    pub(super) bare_val_sym: Option<SymId>,
    pub(super) next_acc: Option<(SymId, TermId)>,
    pub(super) ended_with_bare_break: bool,
    pub(super) stage: KForStage,
}

impl KForState {
    #[expect(
        clippy::too_many_arguments,
        reason = "state constructor captures initial generator clause, remaining clauses, guard, body, flags, and span"
    )]
    pub(super) fn new(
        gen_clause: ForGen,
        remaining_gens: Vec<ForGen>,
        guard: Option<ExprId>,
        body: ExprId,
        inherited_acc: Option<SymId>,
        is_empty_body: bool,
        iter_kind: ForIterKind,
        iter_can_atom: bool,
        span: Span,
    ) -> Self {
        Self {
            gen_clause,
            remaining_gens,
            guard,
            body,
            inherited_acc,
            mut_wave: None,
            is_empty_body,
            iter_kind,
            iter_can_atom,
            span,
            raw_sym: SymId(0),
            raw_term: TermId(0),
            iter_lets: Vec::new(),
            step_sym: SymId(0),
            i_sym: SymId(0),
            len_sym: SymId(0),
            acc_sym: SymId(0),
            outer_mark: 0,
            outer_rmark: 0,
            elem_lets: Vec::new(),
            while_conds: Vec::new(),
            while_terms: Vec::new(),
            where_term: None,
            body_items: Vec::new(),
            post_items: Vec::new(),
            until_conds: Vec::new(),
            until_terms: Vec::new(),
            body_tail: None,
            post_effect: None,
            guard_idx: 0,
            item_idx: 0,
            in_post_items: false,
            body_mark: 0,
            body_rmark: 0,
            seg_stack: Vec::new(),
            cur_items: Vec::new(),
            bare_val_sym: None,
            next_acc: None,
            ended_with_bare_break: false,
            stage: KForStage::AfterIter,
        }
    }
}

pub(super) fn bind_kfor_name(ctx: &mut KernelLowerer<'_>, sym: SymId, span: Span) -> SymId {
    if let Some(&def_id) = ctx.binder_defs.get(&(sym, span)) {
        let synth = def_sym(def_id);
        ctx.bind_scope(sym, synth);
        ctx.gen_state.rebind_def(def_id, synth);
        synth
    } else {
        let synth = ctx.fresh_sym();
        ctx.bind_scope(sym, synth);
        synth
    }
}

pub(super) fn prepare_kfor_iter_src(
    ctx: &mut KernelLowerer<'_>,
    raw_sym: SymId,
    kind: ForIterKind,
    span: Span,
    lets: &mut Vec<(SymId, TermId)>,
) -> (SymId, SymId) {
    let len_sym = ctx.fresh_sym();
    match kind {
        ForIterKind::Range => {
            let rv = kvar(raw_sym, span, ctx);
            let len = kprim(Prim::Count, vec![rv], span, ctx);
            lets.push((len_sym, len));
            (raw_sym, len_sym)
        }
        ForIterKind::Array => {
            let rv = kvar(raw_sym, span, ctx);
            let len = kprim(Prim::ArrayLen, vec![rv], span, ctx);
            lets.push((len_sym, len));
            (raw_sym, len_sym)
        }
        ForIterKind::Set => {
            let src = ctx.fresh_sym();
            let rv = kvar(raw_sym, span, ctx);
            let ordered = kprim(Prim::SeqOrderedValues, vec![rv], span, ctx);
            lets.push((src, ordered));
            let sv = kvar(src, span, ctx);
            let len = kprim(Prim::ArrayLen, vec![sv], span, ctx);
            lets.push((len_sym, len));
            (src, len_sym)
        }
        ForIterKind::Map => {
            let ks = ctx.fresh_sym();
            let vs = ctx.fresh_sym();
            let src = ctx.fresh_sym();
            let rv1 = kvar(raw_sym, span, ctx);
            let mk = kprim(Prim::MapKeys, vec![rv1], span, ctx);
            lets.push((ks, mk));
            let rv2 = kvar(raw_sym, span, ctx);
            let mv = kprim(Prim::MapValues, vec![rv2], span, ctx);
            lets.push((vs, mv));
            let ksv = kvar(ks, span, ctx);
            let vsv = kvar(vs, span, ctx);
            let pair = ctx.arena.alloc_spanned(Term::Tuple(vec![ksv, vsv]), span);
            lets.push((src, pair));
            let ksv2 = kvar(ks, span, ctx);
            let len = kprim(Prim::ArrayLen, vec![ksv2], span, ctx);
            lets.push((len_sym, len));
            (src, len_sym)
        }
    }
}

pub(super) fn bind_kfor_elem(
    ctx: &mut KernelLowerer<'_>,
    gen_clause: &ForGen,
    kind: ForIterKind,
    src_sym: SymId,
    i_sym: SymId,
    span: Span,
    lets: &mut Vec<(SymId, TermId)>,
) {
    let (key_t, val_t) = match kind {
        ForIterKind::Range => {
            let kt = kvar(i_sym, span, ctx);
            let sv = kvar(src_sym, span, ctx);
            let iv = kvar(i_sym, span, ctx);
            let vt = kprim(Prim::RangeGet, vec![sv, iv], span, ctx);
            (kt, vt)
        }
        ForIterKind::Array => {
            let kt = kvar(i_sym, span, ctx);
            let sv = kvar(src_sym, span, ctx);
            let iv = kvar(i_sym, span, ctx);
            let vt = kprim(Prim::TupleGet, vec![sv, iv], span, ctx);
            (kt, vt)
        }
        ForIterKind::Set => {
            let sv = kvar(src_sym, span, ctx);
            let iv = kvar(i_sym, span, ctx);
            let e = kprim(Prim::TupleGet, vec![sv, iv], span, ctx);
            let tmp = ctx.fresh_sym();
            lets.push((tmp, e));
            (kvar(tmp, span, ctx), kvar(tmp, span, ctx))
        }
        ForIterKind::Map => {
            let sv1 = kvar(src_sym, span, ctx);
            let ks = ktuple_get(sv1, 0, span, ctx);
            let sv2 = kvar(src_sym, span, ctx);
            let vs = ktuple_get(sv2, 1, span, ctx);
            let iv1 = kvar(i_sym, span, ctx);
            let kt = kprim(Prim::TupleGet, vec![ks, iv1], span, ctx);
            let iv2 = kvar(i_sym, span, ctx);
            let vt = kprim(Prim::TupleGet, vec![vs, iv2], span, ctx);
            (kt, vt)
        }
    };
    match gen_clause.binders.as_slice() {
        [kb, vb, ..] => {
            if let BindTarget::Name(sym) = *kb {
                let s = bind_kfor_name(ctx, sym, gen_clause.span);
                lets.push((s, key_t));
            }
            if let BindTarget::Name(sym) = *vb {
                let s = bind_kfor_name(ctx, sym, gen_clause.span);
                lets.push((s, val_t));
            }
        }
        [vb] => {
            if let BindTarget::Name(sym) = *vb {
                let s = bind_kfor_name(ctx, sym, gen_clause.span);
                lets.push((s, val_t));
            }
        }
        [] => {}
    }
}

/// Builds the nested-generator step body after the child generator finishes.
pub(super) fn build_kfor_nested_step_body(
    ctx: &mut KernelLowerer<'_>,
    nested: TermId,
    step_sym: SymId,
    i_sym: SymId,
    span: Span,
) -> TermId {
    let iv2 = kvar(i_sym, span, ctx);
    let one = kint(1, span, ctx);
    let next_i = kprim(Prim::Add, vec![iv2, one], span, ctx);
    let res_sym = ctx.fresh_sym();
    let rv0 = kvar(res_sym, span, ctx);
    let next_acc = ktuple_get(rv0, 0, span, ctx);
    let rv1 = kvar(res_sym, span, ctx);
    let stopped = ktuple_get(rv1, 1, span, ctx);
    let callee = kvar(step_sym, span, ctx);
    let cont_call = ctx.arena.alloc_spanned(
        Term::App {
            callee,
            args: vec![next_i, next_acc],
        },
        span,
    );
    let rv_ret = kvar(res_sym, span, ctx);
    let br = ctx.arena.alloc_spanned(
        Term::If {
            cond: stopped,
            then_br: rv_ret,
            else_br: cont_call,
        },
        span,
    );
    klet(res_sym, nested, br, span, ctx)
}

/// Inputs for folding an innermost `for` step body around its `until`/`while`/`where` guards.
pub(super) struct KForInnerFold {
    pub(super) step_sym: SymId,
    pub(super) i_sym: SymId,
    pub(super) acc_sym: SymId,
    pub(super) ended_with_bare_break: bool,
    pub(super) next_acc: Option<(SymId, TermId)>,
    pub(super) until_terms: Vec<(ExprId, TermId)>,
    pub(super) while_terms: Vec<(ExprId, TermId)>,
    pub(super) where_term: Option<(ExprId, TermId)>,
    pub(super) seg_stack: Vec<KForSegment>,
    pub(super) span: Span,
}

/// Folds the innermost step body segments and guard chains into a single step
/// body term and packages the outer Z-combinator wrapper.
pub(super) fn finish_kfor_inner_step(
    ctx: &mut KernelLowerer<'_>,
    fold: KForInnerFold,
    outer_syms: (SymId, TermId, SymId, SymId, SymId, SymId),
    outer_flags: (Option<SymId>, bool, bool),
    iter_lets: Vec<(SymId, TermId)>,
    elem_lets: Vec<(SymId, TermId)>,
) -> TermId {
    let span = fold.span;
    let iv2 = kvar(fold.i_sym, span, ctx);
    let one = kint(1, span, ctx);
    let next_i = kprim(Prim::Add, vec![iv2, one], span, ctx);
    let av = kvar(fold.acc_sym, span, ctx);
    let unit_v = ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span);
    let stop_tup = kfor_triple(av, true, unit_v, span, ctx);

    let tail_term = build_kfor_inner_tail(
        ctx,
        fold.step_sym,
        next_i,
        stop_tup,
        fold.ended_with_bare_break,
        fold.next_acc,
        &fold.until_terms,
        span,
    );
    let after_body =
        fold_kfor_segments(ctx, fold.seg_stack, fold.acc_sym, stop_tup, tail_term, span);
    let with_whiles = wrap_kfor_cond_terms(
        ctx,
        &fold.while_terms,
        false,
        fold.acc_sym,
        after_body,
        stop_tup,
        span,
    );
    let body_term = if let Some(wt) = fold.where_term {
        let callee = kvar(fold.step_sym, span, ctx);
        let av_skip = kvar(fold.acc_sym, span, ctx);
        let skip_call = ctx.arena.alloc_spanned(
            Term::App {
                callee,
                args: vec![next_i, av_skip],
            },
            span,
        );
        wrap_kfor_cond_terms(
            ctx,
            &[wt],
            false,
            fold.acc_sym,
            with_whiles,
            skip_call,
            span,
        )
    } else {
        with_whiles
    };
    finalize_kfor_outer(
        ctx,
        outer_syms,
        outer_flags,
        iter_lets,
        elem_lets,
        body_term,
        span,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "inner-tail builder threads ctx, step sym, next_i, stop tuple, break flag, next_acc, until terms, and span"
)]
fn build_kfor_inner_tail(
    ctx: &mut KernelLowerer<'_>,
    step_sym: SymId,
    next_i: TermId,
    stop_tup: TermId,
    ended_with_bare_break: bool,
    next_acc: Option<(SymId, TermId)>,
    until_terms: &[(ExprId, TermId)],
    span: Span,
) -> TermId {
    if ended_with_bare_break {
        return stop_tup;
    }
    let Some((next_acc_sym, next_acc_term)) = next_acc else {
        return stop_tup;
    };
    let callee = kvar(step_sym, span, ctx);
    let nav1 = kvar(next_acc_sym, span, ctx);
    let cont_call = ctx.arena.alloc_spanned(
        Term::App {
            callee,
            args: vec![next_i, nav1],
        },
        span,
    );
    let nav2 = kvar(next_acc_sym, span, ctx);
    let unit2 = ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span);
    let done_until = kfor_triple(nav2, true, unit2, span, ctx);
    let after_until = wrap_kfor_cond_terms(
        ctx,
        until_terms,
        true,
        next_acc_sym,
        cont_call,
        done_until,
        span,
    );
    klet(next_acc_sym, next_acc_term, after_until, span, ctx)
}

#[expect(
    clippy::too_many_arguments,
    reason = "for-entry scheduler takes ctx, generator clauses, guard, body, inherited acc, mut wave, span, worklist, and values"
)]
pub(crate) fn enter_kfor_with_wave(
    ctx: &mut KernelLowerer<'_>,
    gens: &[ForGen],
    guard: Option<ExprId>,
    body: ExprId,
    inherited_acc: Option<SymId>,
    mut_wave: Option<(SymId, Option<zed_resolve::DefId>, ExprId)>,
    span: Span,
    work: &mut Vec<crate::elab::kernel_bridge_step::KStep>,
    vals: &mut Vec<TermId>,
) {
    let Some((first, rest)) = gens.split_first() else {
        vals.push(ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span));
        return;
    };
    let raw_iter_ty = ctx
        .typed
        .expr_type(first.iter)
        .unwrap_or(ctx.typed.arena.any);
    let raw_iter_fact =
        crate::elab::lower_ty::lower_type_to_edge_fact(&ctx.typed.arena, raw_iter_ty);
    let (iter_kind, _, _, _, iter_can_atom) =
        crate::elab::lower_gen_for_ops::classify_for_iter_fact(&raw_iter_fact);
    let mut st = KForState::new(
        first.clone(),
        rest.to_vec(),
        guard,
        body,
        inherited_acc,
        ctx.typed.blocks.is_empty_form(body),
        iter_kind,
        iter_can_atom,
        span,
    );
    st.mut_wave = mut_wave;
    super::stdio_push::push_kfor_eval_with_port(ctx, st, first.iter, None, span, work);
}
