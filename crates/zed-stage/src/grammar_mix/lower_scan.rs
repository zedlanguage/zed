//! Strictly iterative (`O(1)` call stack) byte-scanning RVSDG ZIR combinator
//! lowering (`Seq`, `Choice`, `Repeat`, `RuleRef`, and binary relational
//! `length(f)` / `tagged(f, ...)` / `at(off)+terminated(s)`) for [`super::lower`].
//!
//! Every scanner threads `(pos, farthest_fail_byte)` governed solely by
//! `StageLimits(W, M)` and input length with zero arbitrary nesting cutoffs.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use zed_span::Span;
use zed_syntax::user_grammar::{
    GExpr, GExprId, GrammarFacet, GrammarMode, RepeatKind, UserGrammarSpec,
};
use zed_zir::{FuncId, PrimOp, RegionId, ValueId};

use crate::grammar_mix::digest::finish_leaf_far;
use crate::grammar_mix::lower::emit_rule_ref;
use crate::grammar_mix::lower_emit::ZirEmitter;
use crate::grammar_mix::lower_scan_bin::{
    CountedClose, GuardClose, close_counted_repeat, close_guard, collect_referenced_fields,
    maybe_skip_ws, open_counted_repeat, open_guard,
};
use crate::grammar_mix::lower_scan_leaf::{
    ScanEnv, bool_fact, emit_check_at_offset, emit_i, emit_match_bytes, emit_match_char_class,
    emit_match_scalar, emit_scan_terminated, emit_select_int,
};
use crate::grammar_mix::lower_scan_loop::{
    ChoiceState, RepeatClose, SepStepClose, SeqState, TaggedState, close_repeat_loop,
    close_sep_step, open_repeat_loop, open_sep_step, step_choice_advance, step_seq_advance,
    step_tagged_advance,
};

/// Context shared while lowering one rule's byte scanner body.
pub(super) struct ScanCtx<'a> {
    pub(super) spec: &'a UserGrammarSpec,
    pub(super) scan_fids: &'a BTreeMap<&'a str, FuncId>,
    pub(super) scc_slots: Option<&'a BTreeMap<&'a str, (Option<usize>, FuncId)>>,
    pub(super) mode: GrammarMode,
    pub(super) is_phrase: bool,
}

enum ScanFrame<'a> {
    CloseGuard(GuardClose),
    SeqNext(SeqState<'a>),
    ChoiceNext(ChoiceState<'a>),
    TaggedNext(TaggedState<'a>),
    OptClose {
        br: RegionId,
        bp: ValueId,
    },
    OneOrMoreFirst {
        br: RegionId,
        env: ScanEnv,
        primary: GExprId,
        sep: Option<GExprId>,
    },
    RepeatSepDone {
        sep_close: SepStepClose,
        rep_close: RepeatClose,
        primary: GExprId,
    },
    RepeatBodyDone(RepeatClose),
    CountedBodyDone(CountedClose),
}

struct PendingExpr {
    rid: RegionId,
    env: ScanEnv,
    pos: ValueId,
    far: ValueId,
    eid: GExprId,
    bound_val: Option<ValueId>,
}

impl PendingExpr {
    fn plain(rid: RegionId, env: ScanEnv, pos: ValueId, far: ValueId, eid: GExprId) -> Self {
        Self {
            rid,
            env,
            pos,
            far,
            eid,
            bound_val: None,
        }
    }
}

pub(super) fn emit_expr(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'_>,
    rid: RegionId,
    env: &ScanEnv,
    pos: ValueId,
    far: ValueId,
    eid: GExprId,
) -> (ValueId, ValueId) {
    run_trampoline(
        em,
        ctx,
        Vec::new(),
        Some(PendingExpr::plain(rid, env.clone(), pos, far, eid)),
        None,
    )
}

fn run_trampoline<'a>(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'a>,
    mut stack: Vec<ScanFrame<'a>>,
    mut pending: Option<PendingExpr>,
    mut result: Option<(ValueId, ValueId)>,
) -> (ValueId, ValueId) {
    loop {
        if let Some(p) = pending.take() {
            step_expand_expr(em, ctx, p, &mut stack, &mut pending, &mut result);
        } else if let Some(val) = result.take() {
            let Some(frame) = stack.pop() else {
                return val;
            };
            step_continue_frame(em, ctx, frame, val, &mut stack, &mut pending, &mut result);
        }
    }
}

fn step_expand_expr<'a>(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'a>,
    p: PendingExpr,
    stack: &mut Vec<ScanFrame<'a>>,
    pending: &mut Option<PendingExpr>,
    result: &mut Option<(ValueId, ValueId)>,
) {
    match &ctx.spec.exprs[p.eid.0 as usize] {
        GExpr::Literal(s) => {
            let next = emit_match_bytes(em, p.rid, &p.env, p.pos, s.as_bytes());
            *result = Some(finish_leaf_far(em, p.rid, p.pos, p.far, next));
        }
        GExpr::BytesLit(bs) => {
            let next = emit_match_bytes(em, p.rid, &p.env, p.pos, bs);
            *result = Some(finish_leaf_far(em, p.rid, p.pos, p.far, next));
        }
        GExpr::CharClass(cc) => {
            let next = emit_match_char_class(em, p.rid, &p.env, p.pos, *cc);
            *result = Some(finish_leaf_far(em, p.rid, p.pos, p.far, next));
        }
        GExpr::Scalar(sc) => {
            let next = emit_match_scalar(em, ctx.mode, p.rid, &p.env, p.pos, *sc);
            *result = Some(finish_leaf_far(em, p.rid, p.pos, p.far, next));
        }
        GExpr::RuleRef(sym) => {
            *result = Some(emit_rule_ref(em, ctx, p.rid, &p.env, p.pos, p.far, *sym));
        }
        GExpr::Seq { start, len } => {
            let kids = ctx.spec.child_slice(*start, *len);
            let ref_fields = if ctx.mode == GrammarMode::Binary {
                collect_referenced_fields(ctx.spec, kids)
            } else {
                BTreeSet::new()
            };
            stack.push(ScanFrame::SeqNext(SeqState {
                rid: p.rid,
                env: p.env,
                kids,
                next_idx: 0,
                pending_bits: 0,
                ref_fields,
                captured: BTreeMap::new(),
            }));
            *result = Some((p.pos, p.far));
        }
        GExpr::Choice { start, len } => {
            let alts = ctx.spec.child_slice(*start, *len);
            let Some((&first, rest)) = alts.split_first() else {
                let neg1 = emit_i(em, p.rid, -1);
                *result = Some(finish_leaf_far(em, p.rid, p.pos, p.far, neg1));
                return;
            };
            if !rest.is_empty() {
                stack.push(ScanFrame::ChoiceNext(ChoiceState {
                    rid: p.rid,
                    env: p.env.clone(),
                    orig_pos: p.pos,
                    alts,
                    next_idx: 1,
                }));
            }
            *pending = Some(PendingExpr::plain(p.rid, p.env, p.pos, p.far, first));
        }
        GExpr::Item {
            primary,
            repeat,
            sep,
            facets_start,
            facets_len,
            ..
        } => {
            let meta = (*primary, *repeat, *sep, *facets_start, *facets_len);
            step_expand_item(em, ctx, p, meta, stack, pending, result);
        }
    }
}

fn step_expand_item<'a>(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'a>,
    p: PendingExpr,
    meta: (GExprId, RepeatKind, Option<GExprId>, u32, u32),
    stack: &mut Vec<ScanFrame<'a>>,
    pending: &mut Option<PendingExpr>,
    result: &mut Option<(ValueId, ValueId)>,
) {
    let (primary, repeat, sep, f_start, f_len) = meta;
    let facets = ctx.spec.item_facets(f_start, f_len);
    let (start_pos, start_far) = facets
        .iter()
        .find_map(|f| match f {
            GrammarFacet::At(off) => Some(*off as i64),
            _ => None,
        })
        .map_or((p.pos, p.far), |off| {
            let checked = emit_check_at_offset(em, p.rid, p.pos, off);
            finish_leaf_far(em, p.rid, p.pos, p.far, checked)
        });
    if let Some(sentinel) = facets.iter().find_map(|f| match f {
        GrammarFacet::Terminated(s) => Some(*s),
        _ => None,
    }) {
        let (br, b_env, bp, bf, _, g) = open_guard(em, p.rid, &p.env, start_pos, start_far, None);
        let end_p = emit_scan_terminated(em, br, &b_env, bp, sentinel);
        let res = finish_leaf_far(em, br, bp, bf, end_p);
        *result = Some(close_guard(em, g, res));
        return;
    }
    if let Some(tags) = facets.iter().find_map(|f| match f {
        GrammarFacet::Tagged { tags, .. } => Some(tags.as_slice()),
        _ => None,
    }) && let Some(tag_val) = p.bound_val
        && let GExpr::Choice { start, len } = ctx.spec.exprs[primary.0 as usize]
    {
        let (br, b_env, bp, bf, b_tag, g) =
            open_guard(em, p.rid, &p.env, start_pos, start_far, Some(tag_val));
        stack.push(ScanFrame::CloseGuard(g));
        stack.push(ScanFrame::TaggedNext(TaggedState {
            rid: br,
            env: b_env,
            orig_pos: bp,
            tag_val: b_tag.unwrap_or(tag_val),
            alts: ctx.spec.child_slice(start, len),
            tags,
            next_idx: 0,
        }));
        *result = Some((emit_i(em, br, -1), bf));
        return;
    }
    if facets.iter().any(|f| matches!(f, GrammarFacet::Length(_)))
        && let Some(cnt_val) = p.bound_val
    {
        let (br, b_env, bp, bf, b_cnt, g) =
            open_guard(em, p.rid, &p.env, start_pos, start_far, Some(cnt_val));
        stack.push(ScanFrame::CloseGuard(g));
        let (tbody, t_env, t_pos, t_far, cc) =
            open_counted_repeat(em, br, &b_env, bp, bf, b_cnt.unwrap_or(cnt_val));
        stack.push(ScanFrame::CountedBodyDone(cc));
        *pending = Some(PendingExpr::plain(tbody, t_env, t_pos, t_far, primary));
        return;
    }
    step_expand_repeat_item(
        em,
        ctx,
        p,
        (start_pos, start_far),
        (primary, repeat, sep),
        stack,
        pending,
    );
}

fn step_expand_repeat_item<'a>(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'a>,
    p: PendingExpr,
    (start_pos, start_far): (ValueId, ValueId),
    meta: (GExprId, RepeatKind, Option<GExprId>),
    stack: &mut Vec<ScanFrame<'a>>,
    pending: &mut Option<PendingExpr>,
) {
    let (primary, repeat, sep) = meta;
    let (br, b_env, bp, bf, _, g) = open_guard(em, p.rid, &p.env, start_pos, start_far, None);
    stack.push(ScanFrame::CloseGuard(g));
    match repeat {
        RepeatKind::One => *pending = Some(PendingExpr::plain(br, b_env, bp, bf, primary)),
        RepeatKind::Optional => {
            stack.push(ScanFrame::OptClose { br, bp });
            *pending = Some(PendingExpr::plain(br, b_env, bp, bf, primary));
        }
        RepeatKind::ZeroOrMore => {
            begin_repeat_body(
                em,
                ctx,
                br,
                &b_env,
                (bp, bf),
                0,
                primary,
                sep,
                stack,
                pending,
            );
        }
        RepeatKind::OneOrMore => {
            stack.push(ScanFrame::OneOrMoreFirst {
                br,
                env: b_env.clone(),
                primary,
                sep,
            });
            *pending = Some(PendingExpr::plain(br, b_env, bp, bf, primary));
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "repeat-loop entry threads emitter, context, region, env, init (pos, far)/count, item/sep, and stack"
)]
fn begin_repeat_body<'a>(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'a>,
    rid: RegionId,
    env: &ScanEnv,
    (init_pos, init_far): (ValueId, ValueId),
    init_count: i64,
    primary: GExprId,
    sep: Option<GExprId>,
    stack: &mut Vec<ScanFrame<'a>>,
    pending: &mut Option<PendingExpr>,
) {
    let rc = open_repeat_loop(em, rid, env, init_pos, init_far, init_count);
    if let Some(sep_id) = sep {
        let (br_sep, s_env, p0, f0, sep_close) = open_sep_step(em, ctx.is_phrase, &rc);
        stack.push(ScanFrame::RepeatSepDone {
            sep_close,
            rep_close: rc,
            primary,
        });
        *pending = Some(PendingExpr::plain(br_sep, s_env, p0, f0, sep_id));
    } else {
        let item_start = maybe_skip_ws(em, ctx.is_phrase, rc.tbody, &rc.t_env, rc.cur_pos);
        let (br, b_env, bp, bf, _, g) =
            open_guard(em, rc.tbody, &rc.t_env, item_start, rc.cur_far, None);
        push_guarded_pending(
            stack,
            pending,
            ScanFrame::RepeatBodyDone(rc),
            g,
            (br, b_env, bp, bf, primary, None),
        );
    }
}

type ScanOut<'a, 'b> = (
    &'b mut Vec<ScanFrame<'a>>,
    &'b mut Option<PendingExpr>,
    &'b mut Option<(ValueId, ValueId)>,
);

fn apply_advance<'a, S>(
    res: Result<crate::grammar_mix::lower_scan_loop::AdvanceStep<S>, (ValueId, ValueId)>,
    wrap: fn(S) -> ScanFrame<'a>,
    (stack, pending, result): ScanOut<'a, '_>,
) {
    match res {
        Ok(a) => push_guarded_pending(
            stack,
            pending,
            wrap(a.next),
            a.guard,
            (a.rid, a.env, a.pos, a.far, a.eid, a.bound_val),
        ),
        Err(done) => *result = Some(done),
    }
}

fn step_continue_frame<'a>(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'a>,
    frame: ScanFrame<'a>,
    val: (ValueId, ValueId),
    stack: &mut Vec<ScanFrame<'a>>,
    pending: &mut Option<PendingExpr>,
    result: &mut Option<(ValueId, ValueId)>,
) {
    let out = (stack, pending, result);
    match frame {
        ScanFrame::CloseGuard(g) => *out.2 = Some(close_guard(em, g, val)),
        ScanFrame::SeqNext(st) => {
            apply_advance(step_seq_advance(em, ctx, st, val), ScanFrame::SeqNext, out);
        }
        ScanFrame::ChoiceNext(st) => {
            apply_advance(step_choice_advance(em, st, val), ScanFrame::ChoiceNext, out);
        }
        ScanFrame::TaggedNext(st) => {
            apply_advance(step_tagged_advance(em, st, val), ScanFrame::TaggedNext, out);
        }
        ScanFrame::OptClose { br, bp } => {
            let z = emit_i(em, br, 0);
            let ok = em.emit_prim(br, PrimOp::Ge, &[val.0, z], bool_fact(), Span::synthetic());
            *out.2 = Some((emit_select_int(em, br, ok, bp, val.0), val.1));
        }
        ScanFrame::OneOrMoreFirst {
            br,
            env,
            primary,
            sep,
        } => {
            let (br2, b2_env, bp2, bf2, _, g) = open_guard(em, br, &env, val.0, val.1, None);
            out.0.push(ScanFrame::CloseGuard(g));
            begin_repeat_body(
                em,
                ctx,
                br2,
                &b2_env,
                (bp2, bf2),
                1,
                primary,
                sep,
                out.0,
                out.1,
            );
        }
        ScanFrame::RepeatSepDone {
            sep_close,
            rep_close,
            primary,
        } => {
            let (item_start, item_far) = close_sep_step(em, sep_close, val);
            let (br, b_env, bp, bf, _, g) = open_guard(
                em,
                rep_close.tbody,
                &rep_close.t_env,
                item_start,
                item_far,
                None,
            );
            push_guarded_pending(
                out.0,
                out.1,
                ScanFrame::RepeatBodyDone(rep_close),
                g,
                (br, b_env, bp, bf, primary, None),
            );
        }
        ScanFrame::RepeatBodyDone(rc) => *out.2 = Some(close_repeat_loop(em, rc, val)),
        ScanFrame::CountedBodyDone(cc) => *out.2 = Some(close_counted_repeat(em, cc, val)),
    }
}

fn push_guarded_pending<'a>(
    stack: &mut Vec<ScanFrame<'a>>,
    pending: &mut Option<PendingExpr>,
    outer: ScanFrame<'a>,
    g: GuardClose,
    next: (
        RegionId,
        ScanEnv,
        ValueId,
        ValueId,
        GExprId,
        Option<ValueId>,
    ),
) {
    stack.push(outer);
    stack.push(ScanFrame::CloseGuard(g));
    *pending = Some(PendingExpr {
        rid: next.0,
        env: next.1,
        pos: next.2,
        far: next.3,
        eid: next.4,
        bound_val: next.5,
    });
}
