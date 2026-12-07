//! Strictly iterative (`O(1)` call stack) byte-scanning RVSDG ZIR combinator
//! lowering (`Seq`, `Choice`, `Repeat`, `RuleRef`, and binary relational
//! `length(f)` / `tagged(f, ...)` / `at(off)+terminated(s)`) for [`super::lower`].
//!
//! Every scanner function has signature `(input: Bytes, pos: Int, depth: Int) -> Int`
//! returning `next_pos >= 0` on match and `-1` on mismatch, governed solely by
//! `StageLimits(W, M)` with zero arbitrary nesting cutoffs.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use zed_span::Span;
use zed_syntax::user_grammar::{
    GExpr, GExprId, GrammarFacet, GrammarMode, RepeatKind, UserGrammarSpec,
};
use zed_zir::{FuncId, PrimOp, RegionId, ValueId};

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
    close_sep_step, emit_rule_ref, open_repeat_loop, open_sep_step, step_choice_advance,
    step_seq_advance, step_tagged_advance,
};

/// Maximum rule-call nesting depth guarding left-recursive / mutual-recursive scanners.
pub(super) const SCAN_MAX_DEPTH: i64 = 128;

/// Context shared while lowering one rule's byte scanner body.
pub(super) struct ScanCtx<'a> {
    pub(super) spec: &'a UserGrammarSpec,
    pub(super) scan_fids: &'a BTreeMap<&'a str, FuncId>,
    pub(super) mode: GrammarMode,
    pub(super) is_phrase: bool,
    pub(super) rule_name: &'a str,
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
    eid: GExprId,
    bound_val: Option<ValueId>,
}

impl PendingExpr {
    const fn plain(rid: RegionId, env: ScanEnv, pos: ValueId, eid: GExprId) -> Self {
        Self {
            rid,
            env,
            pos,
            eid,
            bound_val: None,
        }
    }
}

pub(super) fn emit_expr(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'_>,
    rid: RegionId,
    env: ScanEnv,
    pos: ValueId,
    eid: GExprId,
) -> ValueId {
    run_trampoline(
        em,
        ctx,
        Vec::new(),
        Some(PendingExpr::plain(rid, env, pos, eid)),
        None,
    )
}

pub(super) fn emit_seq_slice(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'_>,
    rid: RegionId,
    env: ScanEnv,
    pos: ValueId,
    kids: &[GExprId],
) -> ValueId {
    let ref_fields = if ctx.mode == GrammarMode::Binary {
        collect_referenced_fields(ctx.spec, kids)
    } else {
        BTreeSet::new()
    };
    let st = SeqState {
        rid,
        env,
        kids,
        next_idx: 0,
        pending_bits: 0,
        ref_fields,
        captured: BTreeMap::new(),
    };
    run_trampoline(em, ctx, vec![ScanFrame::SeqNext(st)], None, Some(pos))
}

pub(super) fn emit_choice_slice(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'_>,
    rid: RegionId,
    env: ScanEnv,
    pos: ValueId,
    alts: &[GExprId],
) -> ValueId {
    let Some((&first, rest)) = alts.split_first() else {
        return emit_i(em, rid, -1);
    };
    let stack = if rest.is_empty() {
        Vec::new()
    } else {
        vec![ScanFrame::ChoiceNext(ChoiceState {
            rid,
            env,
            orig_pos: pos,
            alts,
            next_idx: 1,
        })]
    };
    run_trampoline(
        em,
        ctx,
        stack,
        Some(PendingExpr::plain(rid, env, pos, first)),
        None,
    )
}

fn run_trampoline<'a>(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'a>,
    mut stack: Vec<ScanFrame<'a>>,
    mut pending: Option<PendingExpr>,
    mut result: Option<ValueId>,
) -> ValueId {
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
    result: &mut Option<ValueId>,
) {
    match &ctx.spec.exprs[p.eid.0 as usize] {
        GExpr::Literal(s) => {
            *result = Some(emit_match_bytes(em, p.rid, p.env, p.pos, s.as_bytes()))
        }
        GExpr::BytesLit(bs) => *result = Some(emit_match_bytes(em, p.rid, p.env, p.pos, bs)),
        GExpr::CharClass(cc) => *result = Some(emit_match_char_class(em, p.rid, p.env, p.pos, *cc)),
        GExpr::Scalar(sc) => {
            *result = Some(emit_match_scalar(em, ctx.mode, p.rid, p.env, p.pos, *sc));
        }
        GExpr::RuleRef(sym) => *result = Some(emit_rule_ref(em, ctx, p.rid, p.env, p.pos, *sym)),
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
            *result = Some(p.pos);
        }
        GExpr::Choice { start, len } => {
            let alts = ctx.spec.child_slice(*start, *len);
            let Some((&first, rest)) = alts.split_first() else {
                *result = Some(emit_i(em, p.rid, -1));
                return;
            };
            if !rest.is_empty() {
                stack.push(ScanFrame::ChoiceNext(ChoiceState {
                    rid: p.rid,
                    env: p.env,
                    orig_pos: p.pos,
                    alts,
                    next_idx: 1,
                }));
            }
            *pending = Some(PendingExpr::plain(p.rid, p.env, p.pos, first));
        }
        GExpr::Item {
            primary,
            repeat,
            sep,
            facets_start,
            facets_len,
            ..
        } => step_expand_item(
            em,
            ctx,
            p,
            (*primary, *repeat, *sep, *facets_start, *facets_len),
            stack,
            pending,
            result,
        ),
    }
}

fn step_expand_item<'a>(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'a>,
    p: PendingExpr,
    meta: (GExprId, RepeatKind, Option<GExprId>, u32, u32),
    stack: &mut Vec<ScanFrame<'a>>,
    pending: &mut Option<PendingExpr>,
    result: &mut Option<ValueId>,
) {
    let (primary, repeat, sep, f_start, f_len) = meta;
    let facets = ctx.spec.item_facets(f_start, f_len);
    let start_pos = facets
        .iter()
        .find_map(|f| match f {
            GrammarFacet::At(off) => Some(*off as i64),
            _ => None,
        })
        .map_or(p.pos, |off| emit_check_at_offset(em, p.rid, p.pos, off));
    if let Some(sentinel) = facets.iter().find_map(|f| match f {
        GrammarFacet::Terminated(s) => Some(*s),
        _ => None,
    }) {
        let (br, b_env, bp, _, g) = open_guard(em, p.rid, p.env, start_pos, None);
        let end_p = emit_scan_terminated(em, br, b_env, bp, sentinel);
        *result = Some(close_guard(em, g, end_p));
        return;
    }
    if let Some(tags) = facets.iter().find_map(|f| match f {
        GrammarFacet::Tagged { tags, .. } => Some(tags.as_slice()),
        _ => None,
    }) && let Some(tag_val) = p.bound_val
        && let GExpr::Choice { start, len } = ctx.spec.exprs[primary.0 as usize]
    {
        let (br, b_env, bp, b_tag, g) = open_guard(em, p.rid, p.env, start_pos, Some(tag_val));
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
        *result = Some(emit_i(em, br, -1));
        return;
    }
    if facets.iter().any(|f| matches!(f, GrammarFacet::Length(_)))
        && let Some(cnt_val) = p.bound_val
    {
        let (br, b_env, bp, b_cnt, g) = open_guard(em, p.rid, p.env, start_pos, Some(cnt_val));
        stack.push(ScanFrame::CloseGuard(g));
        let (tbody, t_env, t_pos, cc) =
            open_counted_repeat(em, br, b_env, bp, b_cnt.unwrap_or(cnt_val));
        stack.push(ScanFrame::CountedBodyDone(cc));
        *pending = Some(PendingExpr::plain(tbody, t_env, t_pos, primary));
        return;
    }
    step_expand_repeat_item(
        em,
        ctx,
        p,
        start_pos,
        (primary, repeat, sep),
        stack,
        pending,
    );
}

fn step_expand_repeat_item<'a>(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'a>,
    p: PendingExpr,
    start_pos: ValueId,
    meta: (GExprId, RepeatKind, Option<GExprId>),
    stack: &mut Vec<ScanFrame<'a>>,
    pending: &mut Option<PendingExpr>,
) {
    let (primary, repeat, sep) = meta;
    let (br, b_env, bp, _, g) = open_guard(em, p.rid, p.env, start_pos, None);
    stack.push(ScanFrame::CloseGuard(g));
    match repeat {
        RepeatKind::One => *pending = Some(PendingExpr::plain(br, b_env, bp, primary)),
        RepeatKind::Optional => {
            stack.push(ScanFrame::OptClose { br, bp });
            *pending = Some(PendingExpr::plain(br, b_env, bp, primary));
        }
        RepeatKind::ZeroOrMore => {
            begin_repeat_body(em, ctx, br, b_env, bp, 0, primary, sep, stack, pending);
        }
        RepeatKind::OneOrMore => {
            stack.push(ScanFrame::OneOrMoreFirst {
                br,
                env: b_env,
                primary,
                sep,
            });
            *pending = Some(PendingExpr::plain(br, b_env, bp, primary));
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "repeat-loop entry threads emitter, context, region, env, init pos/count, item/sep, and trampoline stack"
)]
fn begin_repeat_body<'a>(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'a>,
    rid: RegionId,
    env: ScanEnv,
    init_pos: ValueId,
    init_count: i64,
    primary: GExprId,
    sep: Option<GExprId>,
    stack: &mut Vec<ScanFrame<'a>>,
    pending: &mut Option<PendingExpr>,
) {
    let rc = open_repeat_loop(em, rid, env, init_pos, init_count);
    if let Some(sep_id) = sep {
        let (br_sep, s_env, p0, sep_close) = open_sep_step(em, ctx.is_phrase, &rc);
        stack.push(ScanFrame::RepeatSepDone {
            sep_close,
            rep_close: rc,
            primary,
        });
        *pending = Some(PendingExpr::plain(br_sep, s_env, p0, sep_id));
    } else {
        let item_start = maybe_skip_ws(em, ctx.is_phrase, rc.tbody, rc.t_env, rc.cur_pos);
        let (br, b_env, bp, _, g) = open_guard(em, rc.tbody, rc.t_env, item_start, None);
        push_guarded_pending(
            stack,
            pending,
            ScanFrame::RepeatBodyDone(rc),
            g,
            (br, b_env, bp, primary, None),
        );
    }
}

fn step_continue_frame<'a>(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'a>,
    frame: ScanFrame<'a>,
    val: ValueId,
    stack: &mut Vec<ScanFrame<'a>>,
    pending: &mut Option<PendingExpr>,
    result: &mut Option<ValueId>,
) {
    match frame {
        ScanFrame::CloseGuard(g) => *result = Some(close_guard(em, g, val)),
        ScanFrame::SeqNext(st) => match step_seq_advance(em, ctx, st, val) {
            Ok(a) => push_guarded_pending(
                stack,
                pending,
                ScanFrame::SeqNext(a.next),
                a.guard,
                (a.rid, a.env, a.pos, a.eid, a.bound_val),
            ),
            Err(done) => *result = Some(done),
        },
        ScanFrame::ChoiceNext(st) => match step_choice_advance(em, st, val) {
            Ok(a) => push_guarded_pending(
                stack,
                pending,
                ScanFrame::ChoiceNext(a.next),
                a.guard,
                (a.rid, a.env, a.pos, a.eid, a.bound_val),
            ),
            Err(done) => *result = Some(done),
        },
        ScanFrame::TaggedNext(st) => match step_tagged_advance(em, st, val) {
            Ok(a) => push_guarded_pending(
                stack,
                pending,
                ScanFrame::TaggedNext(a.next),
                a.guard,
                (a.rid, a.env, a.pos, a.eid, a.bound_val),
            ),
            Err(done) => *result = Some(done),
        },
        ScanFrame::OptClose { br, bp } => {
            let z = emit_i(em, br, 0);
            let ok = em.emit_prim(br, PrimOp::Ge, &[val, z], bool_fact(), Span::synthetic());
            *result = Some(emit_select_int(em, br, ok, bp, val));
        }
        ScanFrame::OneOrMoreFirst {
            br,
            env,
            primary,
            sep,
        } => {
            let (br2, b2_env, bp2, _, g) = open_guard(em, br, env, val, None);
            stack.push(ScanFrame::CloseGuard(g));
            begin_repeat_body(em, ctx, br2, b2_env, bp2, 1, primary, sep, stack, pending);
        }
        ScanFrame::RepeatSepDone {
            sep_close,
            rep_close,
            primary,
        } => {
            let item_start = close_sep_step(em, sep_close, val);
            let (br, b_env, bp, _, g) =
                open_guard(em, rep_close.tbody, rep_close.t_env, item_start, None);
            push_guarded_pending(
                stack,
                pending,
                ScanFrame::RepeatBodyDone(rep_close),
                g,
                (br, b_env, bp, primary, None),
            );
        }
        ScanFrame::RepeatBodyDone(rc) => *result = Some(close_repeat_loop(em, rc, val)),
        ScanFrame::CountedBodyDone(cc) => *result = Some(close_counted_repeat(em, cc, val)),
    }
}

fn push_guarded_pending<'a>(
    stack: &mut Vec<ScanFrame<'a>>,
    pending: &mut Option<PendingExpr>,
    outer: ScanFrame<'a>,
    g: GuardClose,
    next: (RegionId, ScanEnv, ValueId, GExprId, Option<ValueId>),
) {
    stack.push(outer);
    stack.push(ScanFrame::CloseGuard(g));
    *pending = Some(PendingExpr {
        rid: next.0,
        env: next.1,
        pos: next.2,
        eid: next.3,
        bound_val: next.4,
    });
}
