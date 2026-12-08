//! Unbounded repeat-loop (`*`/`+`/`sep`), left-recursive tail-loop, rule-call,
//! and bitfield-flush ZIR helpers for [`super::lower_scan`].

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_syntax::user_grammar::GExprId;
use zed_zir::{ApplyTarget, ParamSpec, PrimOp, RegionId, RegionKind, ValueId};

use crate::grammar_mix::lower::{BYTES_PER_ZIR_NODE, LrTailSegs, decompose_lr_rule};
use crate::grammar_mix::lower_emit::ZirEmitter;
use crate::grammar_mix::lower_scan::{ScanCtx, emit_expr, emit_seq_slice};
use crate::grammar_mix::lower_scan_bin::{GuardClose, close_guard, maybe_skip_ws, open_guard};
use crate::grammar_mix::lower_scan_leaf::{
    ScanEnv, bool_fact, bytes_fact, emit_advance_fixed_bytes, emit_choice_step, emit_guarded_pos,
    emit_i, emit_select_int, int_fact, nth_or,
};

/// Deferred `Theta` completion frame for unbounded repetition (`*` / `+`).
pub(super) struct RepeatClose {
    pub(super) parent_rid: RegionId,
    pub(super) tbody: RegionId,
    pub(super) t_env: ScanEnv,
    pub(super) cur_pos: ValueId,
    pub(super) cur_cnt: ValueId,
    pub(super) init_ins: [ValueId; 5],
}

/// Deferred `Gamma` completion frame for separator-step lowering inside a repeat loop.
pub(super) struct SepStepClose {
    pub(super) is_phrase: bool,
    pub(super) br_sep: RegionId,
    pub(super) s_env: ScanEnv,
    pub(super) guard: GuardClose,
}

pub(super) fn emit_lr_body(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'_>,
    rid: RegionId,
    env: ScanEnv,
    pos: ValueId,
    root: GExprId,
) -> ValueId {
    let (base_alts, lr_tails) =
        decompose_lr_rule(ctx.spec, ctx.lr_rules, ctx.rule_name, ctx.is_phrase, root);
    if base_alts.is_empty() || lr_tails.is_empty() {
        return emit_expr(em, ctx, rid, env, pos, root);
    }
    let mut base_pos = emit_i(em, rid, -1);
    for (is_ph, base_expr, segs) in &base_alts {
        let arm_ctx = ScanCtx {
            is_phrase: *is_ph,
            ..*ctx
        };
        let try_fn = |em: &mut ZirEmitter<'_>, br: RegionId, b_env: ScanEnv, saved: ValueId| {
            let p0 = emit_expr(em, &arm_ctx, br, b_env, saved, *base_expr);
            if segs.is_empty() {
                p0
            } else {
                emit_guarded_pos(em, br, b_env, p0, |em, gbr, g_env, g_pos| {
                    emit_lr_tail_segs(em, ctx, gbr, g_env, g_pos, segs)
                })
            }
        };
        base_pos = emit_choice_step(em, rid, env, base_pos, pos, try_fn);
    }
    emit_guarded_pos(em, rid, env, base_pos, |em, br, b_env, b_pos| {
        emit_lr_tail_loop(em, ctx, br, b_env, b_pos, &lr_tails)
    })
}

fn emit_lr_tail_segs(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'_>,
    rid: RegionId,
    env: ScanEnv,
    start_pos: ValueId,
    segs: &LrTailSegs,
) -> ValueId {
    let mut cur = start_pos;
    for (idx, (is_phrase, kids)) in segs.iter().enumerate() {
        let is_phrase = *is_phrase;
        let seg_ctx = ScanCtx { is_phrase, ..*ctx };
        if idx == 0 {
            let p_ws = maybe_skip_ws(em, is_phrase, rid, env, cur);
            cur = emit_seq_slice(em, &seg_ctx, rid, env, p_ws, kids);
        } else {
            cur = emit_guarded_pos(em, rid, env, cur, |em, br, b_env, b_pos| {
                let p_ws = maybe_skip_ws(em, is_phrase, br, b_env, b_pos);
                emit_seq_slice(em, &seg_ctx, br, b_env, p_ws, kids)
            });
        }
    }
    cur
}

fn emit_lr_tail_loop(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'_>,
    rid: RegionId,
    env: ScanEnv,
    init_pos: ValueId,
    lr_tails: &[LrTailSegs],
) -> ValueId {
    let sp = Span::synthetic();
    let t_ps = [
        ParamSpec::new(bytes_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
    ];
    let (tbody, tp) = em.create_region(RegionKind::ThetaBody, &t_ps);
    let t_env = ScanEnv {
        input: nth_or(&tp, 0, env.input),
        len: nth_or(&tp, 1, env.len),
        depth: nth_or(&tp, 2, env.depth),
    };
    let tpos = nth_or(&tp, 3, init_pos);
    let mut best = emit_i(em, tbody, -1);
    for segs in lr_tails {
        let try_fn = |em: &mut ZirEmitter<'_>, br: RegionId, b_env: ScanEnv, saved: ValueId| {
            emit_lr_tail_segs(em, ctx, br, b_env, saved, segs)
        };
        best = emit_choice_step(em, tbody, t_env, best, tpos, try_fn);
    }
    let progressed = em.emit_prim(tbody, PrimOp::Gt, &[best, tpos], bool_fact(), sp);
    let next_pos = emit_select_int(em, tbody, progressed, tpos, best);
    em.set_results(
        tbody,
        &[progressed, t_env.input, t_env.len, t_env.depth, next_pos],
    );
    let outs = em.emit_theta(
        rid,
        tbody,
        &[env.input, env.len, env.depth, init_pos],
        &[bytes_fact(), int_fact(), int_fact(), int_fact()],
        sp,
    );
    nth_or(&outs, 3, init_pos)
}

pub(super) fn open_repeat_loop(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    env: ScanEnv,
    init_pos: ValueId,
    init_count: i64,
) -> RepeatClose {
    let count0 = emit_i(em, rid, init_count);
    let t_ps = [
        ParamSpec::new(bytes_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
    ];
    let (tbody, tp) = em.create_region(RegionKind::ThetaBody, &t_ps);
    let t_env = ScanEnv {
        input: nth_or(&tp, 0, env.input),
        len: nth_or(&tp, 1, env.len),
        depth: nth_or(&tp, 2, env.depth),
    };
    RepeatClose {
        parent_rid: rid,
        tbody,
        t_env,
        cur_pos: nth_or(&tp, 3, init_pos),
        cur_cnt: nth_or(&tp, 4, count0),
        init_ins: [env.input, env.len, env.depth, init_pos, count0],
    }
}

pub(super) fn close_repeat_loop(
    em: &mut ZirEmitter<'_>,
    rc: RepeatClose,
    tried: ValueId,
) -> ValueId {
    let sp = Span::synthetic();
    let one = emit_i(em, rc.tbody, 1);
    let progressed = em.emit_prim(rc.tbody, PrimOp::Gt, &[tried, rc.cur_pos], bool_fact(), sp);
    let next_pos = emit_select_int(em, rc.tbody, progressed, rc.cur_pos, tried);
    let next_cnt = em.emit_prim(rc.tbody, PrimOp::Add, &[rc.cur_cnt, one], int_fact(), sp);
    em.set_results(
        rc.tbody,
        &[
            progressed,
            rc.t_env.input,
            rc.t_env.len,
            rc.t_env.depth,
            next_pos,
            next_cnt,
        ],
    );
    em.charge(4, BYTES_PER_ZIR_NODE * 4);
    let outs = em.emit_theta(
        rc.parent_rid,
        rc.tbody,
        &rc.init_ins,
        &[bytes_fact(), int_fact(), int_fact(), int_fact(), int_fact()],
        sp,
    );
    nth_or(&outs, 3, rc.init_ins[3])
}

pub(super) fn open_sep_step(
    em: &mut ZirEmitter<'_>,
    is_phrase: bool,
    rc: &RepeatClose,
) -> (RegionId, ScanEnv, ValueId, SepStepClose) {
    let sp = Span::synthetic();
    let zero = emit_i(em, rc.tbody, 0);
    let has_prev = em.emit_prim(rc.tbody, PrimOp::Gt, &[rc.cur_cnt, zero], bool_fact(), sp);
    let ps = [
        ParamSpec::new(bytes_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
    ];
    let (br_first, bp_f) = em.create_region(RegionKind::GammaBranch, &ps);
    em.set_results(br_first, &[nth_or(&bp_f, 3, rc.cur_pos)]);
    let (br_sep, bp_s) = em.create_region(RegionKind::GammaBranch, &ps);
    let s_env = ScanEnv {
        input: nth_or(&bp_s, 0, rc.t_env.input),
        len: nth_or(&bp_s, 1, rc.t_env.len),
        depth: nth_or(&bp_s, 2, rc.t_env.depth),
    };
    let p0 = maybe_skip_ws(em, is_phrase, br_sep, s_env, nth_or(&bp_s, 3, rc.cur_pos));
    let guard = GuardClose {
        parent_rid: rc.tbody,
        pred: has_prev,
        ins: vec![rc.t_env.input, rc.t_env.len, rc.t_env.depth, rc.cur_pos],
        br_fail: br_first,
        br_ok: br_sep,
        fallback: rc.cur_pos,
    };
    (
        br_sep,
        s_env,
        p0,
        SepStepClose {
            is_phrase,
            br_sep,
            s_env,
            guard,
        },
    )
}

pub(super) fn close_sep_step(em: &mut ZirEmitter<'_>, sc: SepStepClose, p1: ValueId) -> ValueId {
    let (b3, e3, p3, _, g_ws) = open_guard(em, sc.br_sep, sc.s_env, p1, None);
    let p_ws = maybe_skip_ws(em, sc.is_phrase, b3, e3, p3);
    let p2 = close_guard(em, g_ws, p_ws);
    close_guard(em, sc.guard, p2)
}

pub(super) fn emit_rule_ref(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'_>,
    rid: RegionId,
    env: ScanEnv,
    pos: ValueId,
    sym: zed_intern::SymId,
) -> ValueId {
    let sp = Span::synthetic();
    let target_name = ctx.spec.sym_str(sym);
    let Some(&target_fid) = ctx.scan_fids.get(target_name) else {
        return emit_i(em, rid, -1);
    };
    let one = emit_i(em, rid, 1);
    let next_depth = em.emit_prim(rid, PrimOp::Sub, &[env.depth, one], int_fact(), sp);
    em.charge(2, BYTES_PER_ZIR_NODE * 2);
    let outs = em.emit_apply(
        rid,
        ApplyTarget::Direct(target_fid),
        &[env.input, pos, next_depth],
        &[int_fact()],
        sp,
    );
    nth_or(&outs, 0, pos)
}

pub(super) fn flush_pending_bits(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    env: ScanEnv,
    cur: ValueId,
    pending_bits: &mut u64,
) -> ValueId {
    if *pending_bits < 8 {
        return cur;
    }
    let bytes = (*pending_bits / 8) as i64;
    *pending_bits %= 8;
    emit_guarded_pos(em, rid, env, cur, |em, br, b_env, b_pos| {
        emit_advance_fixed_bytes(em, br, b_env, b_pos, bytes)
    })
}

pub(super) struct ChoiceState<'a> {
    pub(super) rid: RegionId,
    pub(super) env: ScanEnv,
    pub(super) orig_pos: ValueId,
    pub(super) alts: &'a [GExprId],
    pub(super) next_idx: usize,
}

pub(super) struct TaggedState<'a> {
    pub(super) rid: RegionId,
    pub(super) env: ScanEnv,
    pub(super) orig_pos: ValueId,
    pub(super) tag_val: ValueId,
    pub(super) alts: &'a [GExprId],
    pub(super) tags: &'a [i64],
    pub(super) next_idx: usize,
}

pub(super) struct SeqState<'a> {
    pub(super) rid: RegionId,
    pub(super) env: ScanEnv,
    pub(super) kids: &'a [GExprId],
    pub(super) next_idx: usize,
    pub(super) pending_bits: u64,
    pub(super) ref_fields: std::collections::BTreeSet<&'a str>,
    pub(super) captured: std::collections::BTreeMap<&'a str, ValueId>,
}

pub(super) struct AdvanceStep<S> {
    pub(super) next: S,
    pub(super) guard: GuardClose,
    pub(super) rid: RegionId,
    pub(super) env: ScanEnv,
    pub(super) pos: ValueId,
    pub(super) eid: GExprId,
    pub(super) bound_val: Option<ValueId>,
}

pub(super) fn step_seq_advance<'a>(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'a>,
    mut st: SeqState<'a>,
    mut cur: ValueId,
) -> Result<AdvanceStep<SeqState<'a>>, ValueId> {
    use crate::grammar_mix::lower::item_bit_width;
    use crate::grammar_mix::lower_scan_bin::{
        captured_bin_int_spec, emit_read_bin_int, referenced_field_of_item,
    };
    use crate::grammar_mix::lower_scan_leaf::emit_check_at_offset;
    while st.next_idx < st.kids.len() {
        let child = st.kids[st.next_idx];
        if let Some(bits) = item_bit_width(ctx.spec, child) {
            st.pending_bits = st.pending_bits.saturating_add(bits);
            cur = flush_pending_bits(em, st.rid, st.env, cur, &mut st.pending_bits);
            st.next_idx += 1;
            continue;
        }
        cur = flush_pending_bits(em, st.rid, st.env, cur, &mut st.pending_bits);
        if let Some(cap) = captured_bin_int_spec(ctx.spec, child, &st.ref_fields) {
            let read_p = cap
                .at_offset
                .map_or(cur, |off| emit_check_at_offset(em, st.rid, cur, off));
            let v = emit_read_bin_int(em, st.rid, st.env, read_p, &cap);
            st.captured.insert(cap.name, v);
        }
        let extra = referenced_field_of_item(ctx.spec, child)
            .and_then(|name| st.captured.get(name).copied());
        let need_ws = ctx.is_phrase && st.next_idx > 0;
        let (br, b_env, b_pos, b_extra, g) = open_guard(em, st.rid, st.env, cur, extra);
        st.next_idx += 1;
        let start_p = maybe_skip_ws(em, need_ws, br, b_env, b_pos);
        return Ok(AdvanceStep {
            next: st,
            guard: g,
            rid: br,
            env: b_env,
            pos: start_p,
            eid: child,
            bound_val: b_extra,
        });
    }
    Err(flush_pending_bits(
        em,
        st.rid,
        st.env,
        cur,
        &mut st.pending_bits,
    ))
}

pub(super) fn step_choice_advance<'a>(
    em: &mut ZirEmitter<'_>,
    mut st: ChoiceState<'a>,
    val: ValueId,
) -> Result<AdvanceStep<ChoiceState<'a>>, ValueId> {
    use crate::grammar_mix::lower_scan_bin::open_choice_step;
    if st.next_idx < st.alts.len() {
        let (br, b_env, saved, g) = open_choice_step(em, st.rid, st.env, val, st.orig_pos);
        let eid = st.alts[st.next_idx];
        st.next_idx += 1;
        Ok(AdvanceStep {
            next: st,
            guard: g,
            rid: br,
            env: b_env,
            pos: saved,
            eid,
            bound_val: None,
        })
    } else {
        Err(val)
    }
}

pub(super) fn step_tagged_advance<'a>(
    em: &mut ZirEmitter<'_>,
    mut st: TaggedState<'a>,
    val: ValueId,
) -> Result<AdvanceStep<TaggedState<'a>>, ValueId> {
    use crate::grammar_mix::lower_scan_bin::open_tag_step;
    if st.next_idx < st.alts.len().min(st.tags.len()) {
        let (br, b_env, bp, g) = open_tag_step(
            em,
            st.rid,
            st.env,
            st.orig_pos,
            st.tag_val,
            st.tags[st.next_idx],
            val,
        );
        let eid = st.alts[st.next_idx];
        st.next_idx += 1;
        Ok(AdvanceStep {
            next: st,
            guard: g,
            rid: br,
            env: b_env,
            pos: bp,
            eid,
            bound_val: None,
        })
    } else {
        Err(val)
    }
}
