//! Unbounded repeat-loop (`*`/`+`/`sep`), joint SCC left-recursion fixpoint
//! loop, rule-call, and bitfield-flush ZIR helpers for [`super::lower_scan`].

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_span::Span;
use zed_syntax::user_grammar::GExprId;
use zed_zir::{FuncId, ParamSpec, PrimOp, RegionId, RegionKind, ValueId};

use crate::grammar_mix::digest::{
    emit_direct_rule_call, emit_lr_apply, emit_pack_pos_far, env_facts, env_from_params,
    env_params_and_ins, push_env_ins,
};
use crate::grammar_mix::lower::BYTES_PER_ZIR_NODE;
use crate::grammar_mix::lower_emit::ZirEmitter;
use crate::grammar_mix::lower_scan::{ScanCtx, emit_expr};
use crate::grammar_mix::lower_scan_bin::{
    GuardClose, close_guard, flush_pending_bits, item_bit_width, maybe_skip_ws, open_guard,
};
use crate::grammar_mix::lower_scan_leaf::{
    ScanEnv, bool_fact, bytes_fact, emit_i, emit_select_int, int_fact, nth_or,
};

/// Deferred `Theta` completion frame for unbounded repetition (`*` / `+`).
pub(super) struct RepeatClose {
    pub(super) parent_rid: RegionId,
    pub(super) tbody: RegionId,
    pub(super) t_env: ScanEnv,
    pub(super) cur_pos: ValueId,
    pub(super) cur_far: ValueId,
    pub(super) cur_cnt: ValueId,
    pub(super) init_ins: Vec<ValueId>,
    pub(super) env_arity: usize,
}

/// Deferred `Gamma` completion frame for separator-step lowering inside a repeat loop.
pub(super) struct SepStepClose {
    pub(super) is_phrase: bool,
    pub(super) br_sep: RegionId,
    pub(super) s_env: ScanEnv,
    pub(super) guard: GuardClose,
}

/// Emits one LR SCC member body: cycle-breaking heads (`slot = Some(s)`) run an
/// iterative Squirrel-LR fixpoint `Theta` loop; pass-through helpers (`None`)
/// run single-pass while forwarding the active SCC head seeds.
pub(super) fn emit_lr_member_body(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'_>,
    rid: RegionId,
    params: &[ValueId],
    slot: Option<usize>,
    body: GExprId,
) {
    let sp = Span::synthetic();
    let (depth, start_pos, far) = (params[2], params[3], params[4]);
    let zero = emit_i(em, rid, 0);
    let d_ok = em.emit_prim(rid, PrimOp::Gt, &[depth, zero], bool_fact(), sp);
    let p_ok = em.emit_prim(rid, PrimOp::Ge, &[start_pos, zero], bool_fact(), sp);
    let ok = em.emit_prim(rid, PrimOp::And, &[d_ok, p_ok], bool_fact(), sp);
    em.charge(4, BYTES_PER_ZIR_NODE * 4);
    let mut facts = vec![bytes_fact()];
    facts.resize(params.len(), int_fact());
    let ps: Vec<ParamSpec> = facts.iter().cloned().map(ParamSpec::new).collect();
    let (br_fail, bp_f) = em.create_region(RegionKind::GammaBranch, &ps);
    em.set_results(br_fail, &[nth_or(&bp_f, 4, far)]);
    let (br_ok, bp_ok) = em.create_region(RegionKind::GammaBranch, &ps);
    let packed = match slot {
        Some(s) => emit_lr_member_theta(em, ctx, br_ok, &bp_ok, &facts, &ps, s, body),
        None => {
            let env = ScanEnv {
                input: nth_or(&bp_ok, 0, params[0]),
                len: nth_or(&bp_ok, 1, params[1]),
                depth: nth_or(&bp_ok, 2, depth),
                scc_start: Some(nth_or(&bp_ok, 3, start_pos)),
                scc_bests: bp_ok.iter().skip(5).copied().collect(),
            };
            let (np, nf) = emit_expr(
                em,
                ctx,
                br_ok,
                &env,
                nth_or(&bp_ok, 3, start_pos),
                nth_or(&bp_ok, 4, far),
                body,
            );
            emit_pack_pos_far(em, br_ok, np, nf)
        }
    };
    em.set_results(br_ok, &[packed]);
    let outs = em.emit_gamma(rid, ok, params, &[br_fail, br_ok], &[int_fact()], sp);
    em.set_results(rid, &outs);
}

#[expect(
    clippy::too_many_arguments,
    reason = "Squirrel-LR Theta emitter threads emitter, scan context, region, params, facts, param specs, slot, and body"
)]
fn emit_lr_member_theta(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'_>,
    rid: RegionId,
    bp: &[ValueId],
    facts: &[zed_zir::EdgeFact],
    ps: &[ParamSpec],
    slot: usize,
    body: GExprId,
) -> ValueId {
    let sp = Span::synthetic();
    let neg1 = emit_i(em, rid, -1);
    let mut t_ins = bp.to_vec();
    if let Some(cell) = t_ins.get_mut(5 + slot) {
        *cell = neg1;
    }
    let (tbody, tp) = em.create_region(RegionKind::ThetaBody, ps);
    let (ti, tl, td, ts, t_far) = (
        nth_or(&tp, 0, bp[0]),
        nth_or(&tp, 1, bp[1]),
        nth_or(&tp, 2, bp[2]),
        nth_or(&tp, 3, bp[3]),
        nth_or(&tp, 4, bp[4]),
    );
    let mut t_bests: Vec<ValueId> = tp.iter().skip(5).copied().collect();
    let cur_self = nth_or(&t_bests, slot, neg1);
    let iter_env = ScanEnv {
        input: ti,
        len: tl,
        depth: td,
        scc_start: Some(ts),
        scc_bests: t_bests.clone(),
    };
    let (tried, next_far) = emit_expr(em, ctx, tbody, &iter_env, ts, t_far, body);
    let grew = em.emit_prim(tbody, PrimOp::Gt, &[tried, cur_self], bool_fact(), sp);
    let next_self = emit_select_int(em, tbody, grew, cur_self, tried);
    if let Some(cell) = t_bests.get_mut(slot) {
        *cell = next_self;
    }
    let mut t_res = vec![grew, ti, tl, td, ts, next_far];
    t_res.extend_from_slice(&t_bests);
    em.set_results(tbody, &t_res);
    let outs = em.emit_theta(rid, tbody, &t_ins, facts, sp);
    emit_pack_pos_far(
        em,
        rid,
        nth_or(&outs, 5 + slot, neg1),
        nth_or(&outs, 4, bp[4]),
    )
}

pub(super) fn open_repeat_loop(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    env: &ScanEnv,
    init_pos: ValueId,
    init_far: ValueId,
    init_count: i64,
) -> RepeatClose {
    let count0 = emit_i(em, rid, init_count);
    let (t_ps, init_ins) = env_params_and_ins(env, &[init_pos, init_far, count0]);
    let (tbody, tp) = em.create_region(RegionKind::ThetaBody, &t_ps);
    let (t_env, off) = env_from_params(env, &tp);
    RepeatClose {
        parent_rid: rid,
        tbody,
        t_env,
        cur_pos: nth_or(&tp, off, init_pos),
        cur_far: nth_or(&tp, off + 1, init_far),
        cur_cnt: nth_or(&tp, off + 2, count0),
        init_ins,
        env_arity: off,
    }
}

pub(super) fn close_repeat_loop(
    em: &mut ZirEmitter<'_>,
    rc: RepeatClose,
    (tried_pos, tried_far): (ValueId, ValueId),
) -> (ValueId, ValueId) {
    let sp = Span::synthetic();
    let one = emit_i(em, rc.tbody, 1);
    let progressed = em.emit_prim(
        rc.tbody,
        PrimOp::Gt,
        &[tried_pos, rc.cur_pos],
        bool_fact(),
        sp,
    );
    let next_pos = emit_select_int(em, rc.tbody, progressed, rc.cur_pos, tried_pos);
    let next_cnt = em.emit_prim(rc.tbody, PrimOp::Add, &[rc.cur_cnt, one], int_fact(), sp);
    let mut res = vec![progressed];
    push_env_ins(&rc.t_env, &mut res);
    res.extend([next_pos, tried_far, next_cnt]);
    em.set_results(rc.tbody, &res);
    em.charge(4, BYTES_PER_ZIR_NODE * 4);
    let facts = env_facts(&rc.t_env, 3);
    let outs = em.emit_theta(rc.parent_rid, rc.tbody, &rc.init_ins, &facts, sp);
    (
        nth_or(&outs, rc.env_arity, rc.init_ins[rc.env_arity]),
        nth_or(&outs, rc.env_arity + 1, rc.init_ins[rc.env_arity + 1]),
    )
}

pub(super) fn open_sep_step(
    em: &mut ZirEmitter<'_>,
    is_phrase: bool,
    rc: &RepeatClose,
) -> (RegionId, ScanEnv, ValueId, ValueId, SepStepClose) {
    let sp = Span::synthetic();
    let zero = emit_i(em, rc.tbody, 0);
    let has_prev = em.emit_prim(rc.tbody, PrimOp::Gt, &[rc.cur_cnt, zero], bool_fact(), sp);
    let (ps, ins) = env_params_and_ins(&rc.t_env, &[rc.cur_pos, rc.cur_far]);
    let (br_first, bp_f) = em.create_region(RegionKind::GammaBranch, &ps);
    let (_, off_f) = env_from_params(&rc.t_env, &bp_f);
    em.set_results(
        br_first,
        &[
            nth_or(&bp_f, off_f, rc.cur_pos),
            nth_or(&bp_f, off_f + 1, rc.cur_far),
        ],
    );
    let (br_sep, bp_s) = em.create_region(RegionKind::GammaBranch, &ps);
    let (s_env, off) = env_from_params(&rc.t_env, &bp_s);
    let p0 = maybe_skip_ws(
        em,
        is_phrase,
        br_sep,
        &s_env,
        nth_or(&bp_s, off, rc.cur_pos),
    );
    let f0 = nth_or(&bp_s, off + 1, rc.cur_far);
    let guard = GuardClose {
        parent_rid: rc.tbody,
        pred: has_prev,
        ins,
        br_fail: br_first,
        br_ok: br_sep,
        fallback: (rc.cur_pos, rc.cur_far),
    };
    (
        br_sep,
        s_env.clone(),
        p0,
        f0,
        SepStepClose {
            is_phrase,
            br_sep,
            s_env,
            guard,
        },
    )
}

pub(super) fn close_sep_step(
    em: &mut ZirEmitter<'_>,
    sc: SepStepClose,
    (p1, f1): (ValueId, ValueId),
) -> (ValueId, ValueId) {
    let (b3, e3, p3, f3, _, g_ws) = open_guard(em, sc.br_sep, &sc.s_env, p1, f1, None);
    let p_ws = maybe_skip_ws(em, sc.is_phrase, b3, &e3, p3);
    let p2 = close_guard(em, g_ws, (p_ws, f3));
    close_guard(em, sc.guard, p2)
}

pub(super) fn emit_scc_rule_ref(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    env: &ScanEnv,
    (pos, far, spos): (ValueId, ValueId, ValueId),
    slot_opt: Option<usize>,
    target_fid: FuncId,
    lr_fid: FuncId,
) -> (ValueId, ValueId) {
    let sp = Span::synthetic();
    let at_start = em.emit_prim(rid, PrimOp::Eq, &[pos, spos], bool_fact(), sp);
    let (ps, ins) = env_params_and_ins(env, &[pos, far]);
    let (br_rec, bp_r) = em.create_region(RegionKind::GammaBranch, &ps);
    let (r_env, roff) = env_from_params(env, &bp_r);
    let (rp, rf) = emit_direct_rule_call(
        em,
        br_rec,
        r_env.input,
        r_env.depth,
        nth_or(&bp_r, roff, pos),
        nth_or(&bp_r, roff + 1, far),
        target_fid,
    );
    em.set_results(br_rec, &[rp, rf]);
    let (br_same, bp_s) = em.create_region(RegionKind::GammaBranch, &ps);
    let (s_env, soff) = env_from_params(env, &bp_s);
    let s_far = nth_or(&bp_s, soff + 1, far);
    if let Some(slot) = slot_opt {
        let s_best = nth_or(&s_env.scc_bests, slot, spos);
        let neg2 = emit_i(em, br_same, -2);
        let is_active = em.emit_prim(br_same, PrimOp::Gt, &[s_best, neg2], bool_fact(), sp);
        let (ips, iins) = env_params_and_ins(&s_env, &[s_far]);
        let (br_lr, bp_l) = em.create_region(RegionKind::GammaBranch, &ips);
        let (l_env, loff) = env_from_params(&s_env, &bp_l);
        let (lp, lf) = emit_lr_apply(em, br_lr, &l_env, spos, nth_or(&bp_l, loff, s_far), lr_fid);
        em.set_results(br_lr, &[lp, lf]);
        let (br_hit, bp_h) = em.create_region(RegionKind::GammaBranch, &ips);
        let (h_env, hoff) = env_from_params(&s_env, &bp_h);
        em.set_results(
            br_hit,
            &[
                nth_or(&h_env.scc_bests, slot, s_best),
                nth_or(&bp_h, hoff, s_far),
            ],
        );
        let inner = em.emit_gamma(
            br_same,
            is_active,
            &iins,
            &[br_lr, br_hit],
            &[int_fact(), int_fact()],
            sp,
        );
        em.set_results(br_same, &inner);
    } else {
        let (lp, lf) = emit_lr_apply(em, br_same, &s_env, spos, s_far, lr_fid);
        em.set_results(br_same, &[lp, lf]);
    }
    let outs = em.emit_gamma(
        rid,
        at_start,
        &ins,
        &[br_rec, br_same],
        &[int_fact(), int_fact()],
        sp,
    );
    (nth_or(&outs, 0, pos), nth_or(&outs, 1, far))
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
    pub(super) captured: BTreeMap<&'a str, ValueId>,
}

pub(super) struct AdvanceStep<S> {
    pub(super) next: S,
    pub(super) guard: GuardClose,
    pub(super) rid: RegionId,
    pub(super) env: ScanEnv,
    pub(super) pos: ValueId,
    pub(super) far: ValueId,
    pub(super) eid: GExprId,
    pub(super) bound_val: Option<ValueId>,
}

pub(super) fn step_seq_advance<'a>(
    em: &mut ZirEmitter<'_>,
    ctx: &ScanCtx<'a>,
    mut st: SeqState<'a>,
    mut cur: (ValueId, ValueId),
) -> Result<AdvanceStep<SeqState<'a>>, (ValueId, ValueId)> {
    use crate::grammar_mix::lower_scan_bin::{
        captured_bin_int_spec, emit_read_bin_int, referenced_field_of_item,
    };
    use crate::grammar_mix::lower_scan_leaf::emit_check_at_offset;
    while st.next_idx < st.kids.len() {
        let child = st.kids[st.next_idx];
        if let Some(bits) = item_bit_width(ctx.spec, child) {
            st.pending_bits = st.pending_bits.saturating_add(bits);
            cur = flush_pending_bits(em, st.rid, &st.env, cur, &mut st.pending_bits);
            st.next_idx += 1;
            continue;
        }
        cur = flush_pending_bits(em, st.rid, &st.env, cur, &mut st.pending_bits);
        if let Some(cap) = captured_bin_int_spec(ctx.spec, child, &st.ref_fields) {
            let read_p = cap
                .at_offset
                .map_or(cur.0, |off| emit_check_at_offset(em, st.rid, cur.0, off));
            let v = emit_read_bin_int(em, st.rid, &st.env, read_p, &cap);
            st.captured.insert(cap.name, v);
        }
        let extra = referenced_field_of_item(ctx.spec, child)
            .and_then(|name| st.captured.get(name).copied());
        let need_ws = ctx.is_phrase && st.next_idx > 0;
        let (br, b_env, b_pos, b_far, b_extra, g) =
            open_guard(em, st.rid, &st.env, cur.0, cur.1, extra);
        st.next_idx += 1;
        let start_p = maybe_skip_ws(em, need_ws, br, &b_env, b_pos);
        return Ok(AdvanceStep {
            next: st,
            guard: g,
            rid: br,
            env: b_env,
            pos: start_p,
            far: b_far,
            eid: child,
            bound_val: b_extra,
        });
    }
    Err(flush_pending_bits(
        em,
        st.rid,
        &st.env,
        cur,
        &mut st.pending_bits,
    ))
}

pub(super) fn step_choice_advance<'a>(
    em: &mut ZirEmitter<'_>,
    mut st: ChoiceState<'a>,
    val: (ValueId, ValueId),
) -> Result<AdvanceStep<ChoiceState<'a>>, (ValueId, ValueId)> {
    use crate::grammar_mix::lower_scan_bin::open_choice_step;
    if st.next_idx < st.alts.len() {
        let (br, b_env, saved, far, g) = open_choice_step(em, st.rid, &st.env, val, st.orig_pos);
        let eid = st.alts[st.next_idx];
        st.next_idx += 1;
        Ok(AdvanceStep {
            next: st,
            guard: g,
            rid: br,
            env: b_env,
            pos: saved,
            far,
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
    val: (ValueId, ValueId),
) -> Result<AdvanceStep<TaggedState<'a>>, (ValueId, ValueId)> {
    use crate::grammar_mix::lower_scan_bin::open_tag_step;
    if st.next_idx < st.alts.len().min(st.tags.len()) {
        let (br, b_env, bp, bf, g) = open_tag_step(
            em,
            st.rid,
            &st.env,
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
            far: bf,
            eid,
            bound_val: None,
        })
    } else {
        Err(val)
    }
}
