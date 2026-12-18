//! Iterative guard/loop region open-close helpers and binary relational
//! (`length(f)`, `tagged(f, ...)`, captured integer decoding) lowering primitives
//! for [`super::lower_scan`].

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_span::Span;
use zed_syntax::user_grammar::{
    Endianness, GExpr, GExprId, GrammarFacet, RepeatKind, ScalarType, UserGrammarSpec,
};
use zed_zir::{ParamSpec, PrimOp, RegionId, RegionKind, ValueId};

use crate::grammar_mix::digest::{
    emit_max_int, env_facts, env_from_params, env_params_and_ins, finish_leaf_far, push_env_ins,
};
use crate::grammar_mix::lower::BYTES_PER_ZIR_NODE;
use crate::grammar_mix::lower_emit::ZirEmitter;
use crate::grammar_mix::lower_scan_leaf::{
    ScanEnv, bool_fact, bytes_fact, emit_advance_fixed_bytes, emit_i, emit_select_int,
    emit_skip_ws, int_fact, nth_or,
};

/// Deferred `Gamma` completion frame shared by guarded-position, ordered-choice,
/// and tagged-dispatch transitions inside the iterative scanner trampoline.
pub(super) struct GuardClose {
    pub(super) parent_rid: RegionId,
    pub(super) pred: ValueId,
    pub(super) ins: Vec<ValueId>,
    pub(super) br_fail: RegionId,
    pub(super) br_ok: RegionId,
    pub(super) fallback: (ValueId, ValueId),
}

/// Deferred counted-repeat (`with length(f)`) completion frame.
pub(super) struct CountedClose {
    pub(super) tbody: RegionId,
    pub(super) t_env: ScanEnv,
    pub(super) cur_rem: ValueId,
    pub(super) br_pos: RegionId,
    pub(super) theta_ins: Vec<ValueId>,
    pub(super) env_arity: usize,
    pub(super) g_pos: GuardClose,
    pub(super) g_nonneg: GuardClose,
}

pub(super) fn maybe_skip_ws(
    em: &mut ZirEmitter<'_>,
    is_phrase: bool,
    rid: RegionId,
    env: &ScanEnv,
    pos: ValueId,
) -> ValueId {
    if is_phrase {
        emit_skip_ws(em, rid, env, pos)
    } else {
        pos
    }
}

pub(super) fn open_guard(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    env: &ScanEnv,
    pos: ValueId,
    far: ValueId,
    extra: Option<ValueId>,
) -> (
    RegionId,
    ScanEnv,
    ValueId,
    ValueId,
    Option<ValueId>,
    GuardClose,
) {
    let sp = Span::synthetic();
    let zero = emit_i(em, rid, 0);
    let ok = em.emit_prim(rid, PrimOp::Ge, &[pos, zero], bool_fact(), sp);
    let (mut ps, mut ins) = env_params_and_ins(env, &[pos, far]);
    if let Some(ev) = extra {
        ps.push(ParamSpec::new(int_fact()));
        ins.push(ev);
    }
    let (br_fail, bp_f) = em.create_region(RegionKind::GammaBranch, &ps);
    let (_, off_f) = env_from_params(env, &bp_f);
    let neg1 = emit_i(em, br_fail, -1);
    em.set_results(br_fail, &[neg1, nth_or(&bp_f, off_f + 1, far)]);
    let (br_ok, bp) = em.create_region(RegionKind::GammaBranch, &ps);
    let (b_env, off) = env_from_params(env, &bp);
    let (b_pos, b_far) = (nth_or(&bp, off, pos), nth_or(&bp, off + 1, far));
    let b_extra = extra.map(|ev| nth_or(&bp, off + 2, ev));
    em.charge(2, BYTES_PER_ZIR_NODE * 2);
    let g = GuardClose {
        parent_rid: rid,
        pred: ok,
        ins,
        br_fail,
        br_ok,
        fallback: (pos, far),
    };
    (br_ok, b_env, b_pos, b_far, b_extra, g)
}

pub(super) fn close_guard(
    em: &mut ZirEmitter<'_>,
    g: GuardClose,
    (br_pos, br_far): (ValueId, ValueId),
) -> (ValueId, ValueId) {
    em.set_results(g.br_ok, &[br_pos, br_far]);
    let outs = em.emit_gamma(
        g.parent_rid,
        g.pred,
        &g.ins,
        &[g.br_fail, g.br_ok],
        &[int_fact(), int_fact()],
        Span::synthetic(),
    );
    (
        nth_or(&outs, 0, g.fallback.0),
        nth_or(&outs, 1, g.fallback.1),
    )
}

pub(super) fn open_choice_step(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    env: &ScanEnv,
    (cur_best, cur_far): (ValueId, ValueId),
    saved_pos: ValueId,
) -> (RegionId, ScanEnv, ValueId, ValueId, GuardClose) {
    let sp = Span::synthetic();
    let zero = emit_i(em, rid, 0);
    let failed = em.emit_prim(rid, PrimOp::Lt, &[cur_best, zero], bool_fact(), sp);
    let (ps, ins) = env_params_and_ins(env, &[cur_best, cur_far, saved_pos]);
    let (br_keep, bp_k) = em.create_region(RegionKind::GammaBranch, &ps);
    let (_, off_k) = env_from_params(env, &bp_k);
    em.set_results(
        br_keep,
        &[
            nth_or(&bp_k, off_k, cur_best),
            nth_or(&bp_k, off_k + 1, cur_far),
        ],
    );
    let (br_try, bp_t) = em.create_region(RegionKind::GammaBranch, &ps);
    let (b_env, off) = env_from_params(env, &bp_t);
    em.charge(2, BYTES_PER_ZIR_NODE * 2);
    let g = GuardClose {
        parent_rid: rid,
        pred: failed,
        ins,
        br_fail: br_keep,
        br_ok: br_try,
        fallback: (cur_best, cur_far),
    };
    (
        br_try,
        b_env,
        nth_or(&bp_t, off + 2, saved_pos),
        nth_or(&bp_t, off + 1, cur_far),
        g,
    )
}

pub(super) fn open_tag_step(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    env: &ScanEnv,
    orig_pos: ValueId,
    tag_val: ValueId,
    tag_const: i64,
    (cur_res, cur_far): (ValueId, ValueId),
) -> (RegionId, ScanEnv, ValueId, ValueId, GuardClose) {
    let sp = Span::synthetic();
    let tv = emit_i(em, rid, tag_const);
    let is_match = em.emit_prim(rid, PrimOp::Eq, &[tag_val, tv], bool_fact(), sp);
    let (ps, ins) = env_params_and_ins(env, &[orig_pos, cur_res, cur_far]);
    let (br_skip, bp_s) = em.create_region(RegionKind::GammaBranch, &ps);
    let (_, off_s) = env_from_params(env, &bp_s);
    em.set_results(
        br_skip,
        &[
            nth_or(&bp_s, off_s + 1, cur_res),
            nth_or(&bp_s, off_s + 2, cur_far),
        ],
    );
    let (br_hit, bp_h) = em.create_region(RegionKind::GammaBranch, &ps);
    let (b_env, off) = env_from_params(env, &bp_h);
    em.charge(2, BYTES_PER_ZIR_NODE * 2);
    let g = GuardClose {
        parent_rid: rid,
        pred: is_match,
        ins,
        br_fail: br_skip,
        br_ok: br_hit,
        fallback: (cur_res, cur_far),
    };
    (
        br_hit,
        b_env,
        nth_or(&bp_h, off, orig_pos),
        nth_or(&bp_h, off + 2, cur_far),
        g,
    )
}

pub(super) fn open_counted_repeat(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    env: &ScanEnv,
    init_pos: ValueId,
    init_far: ValueId,
    count_val: ValueId,
) -> (RegionId, ScanEnv, ValueId, ValueId, CountedClose) {
    let sp = Span::synthetic();
    let zero0 = emit_i(em, rid, 0);
    let nonneg = em.emit_prim(rid, PrimOp::Ge, &[count_val, zero0], bool_fact(), sp);
    let (ps, ins) = env_params_and_ins(env, &[init_pos, init_far, count_val]);
    let (br_neg, bp_n) = em.create_region(RegionKind::GammaBranch, &ps);
    let (_, off_n) = env_from_params(env, &bp_n);
    let neg1 = emit_i(em, br_neg, -1);
    let neg_far = emit_max_int(
        em,
        br_neg,
        nth_or(&bp_n, off_n + 1, init_far),
        nth_or(&bp_n, off_n, init_pos),
    );
    em.set_results(br_neg, &[neg1, neg_far]);
    let (br_nonneg, bp_nn) = em.create_region(RegionKind::GammaBranch, &ps);
    let (nn_env, off) = env_from_params(env, &bp_nn);
    let (nn_pos, nn_far, nn_cnt) = (
        nth_or(&bp_nn, off, init_pos),
        nth_or(&bp_nn, off + 1, init_far),
        nth_or(&bp_nn, off + 2, count_val),
    );
    let zero1 = emit_i(em, br_nonneg, 0);
    let is_pos = em.emit_prim(br_nonneg, PrimOp::Gt, &[nn_cnt, zero1], bool_fact(), sp);
    let (br_zero, bp_z) = em.create_region(RegionKind::GammaBranch, &ps);
    em.set_results(
        br_zero,
        &[nth_or(&bp_z, off, nn_pos), nth_or(&bp_z, off + 1, nn_far)],
    );
    let (br_pos, bp_p) = em.create_region(RegionKind::GammaBranch, &ps);
    let (p_env, _) = env_from_params(env, &bp_p);
    let (p_pos, p_far, p_cnt) = (
        nth_or(&bp_p, off, nn_pos),
        nth_or(&bp_p, off + 1, nn_far),
        nth_or(&bp_p, off + 2, nn_cnt),
    );
    let (tbody, tp) = em.create_region(RegionKind::ThetaBody, &ps);
    let (t_env, _) = env_from_params(env, &tp);
    let (cur_pos, cur_far, cur_rem) = (
        nth_or(&tp, off, p_pos),
        nth_or(&tp, off + 1, p_far),
        nth_or(&tp, off + 2, p_cnt),
    );
    let (_, theta_ins) = env_params_and_ins(&p_env, &[p_pos, p_far, p_cnt]);
    let (_, nn_ins) = env_params_and_ins(&nn_env, &[nn_pos, nn_far, nn_cnt]);
    em.charge(4, BYTES_PER_ZIR_NODE * 4);
    let cc = CountedClose {
        tbody,
        t_env: t_env.clone(),
        cur_rem,
        br_pos,
        theta_ins,
        env_arity: off,
        g_pos: GuardClose {
            parent_rid: br_nonneg,
            pred: is_pos,
            ins: nn_ins,
            br_fail: br_zero,
            br_ok: br_pos,
            fallback: (nn_pos, nn_far),
        },
        g_nonneg: GuardClose {
            parent_rid: rid,
            pred: nonneg,
            ins,
            br_fail: br_neg,
            br_ok: br_nonneg,
            fallback: (init_pos, init_far),
        },
    };
    (tbody, t_env, cur_pos, cur_far, cc)
}

pub(super) fn close_counted_repeat(
    em: &mut ZirEmitter<'_>,
    cc: CountedClose,
    (tried_pos, tried_far): (ValueId, ValueId),
) -> (ValueId, ValueId) {
    let sp = Span::synthetic();
    let (zero, one) = (emit_i(em, cc.tbody, 0), emit_i(em, cc.tbody, 1));
    let step_ok = em.emit_prim(cc.tbody, PrimOp::Ge, &[tried_pos, zero], bool_fact(), sp);
    let rem_next = em.emit_prim(cc.tbody, PrimOp::Sub, &[cc.cur_rem, one], int_fact(), sp);
    let more = em.emit_prim(cc.tbody, PrimOp::Gt, &[rem_next, zero], bool_fact(), sp);
    let keep = em.emit_prim(cc.tbody, PrimOp::And, &[step_ok, more], bool_fact(), sp);
    let mut res = vec![keep];
    push_env_ins(&cc.t_env, &mut res);
    res.extend([tried_pos, tried_far, rem_next]);
    em.set_results(cc.tbody, &res);
    em.charge(4, BYTES_PER_ZIR_NODE * 4);
    let facts = env_facts(&cc.t_env, 3);
    let outs = em.emit_theta(cc.br_pos, cc.tbody, &cc.theta_ins, &facts, sp);
    let pos_res = nth_or(&outs, cc.env_arity, cc.theta_ins[cc.env_arity]);
    let far_res = nth_or(&outs, cc.env_arity + 1, cc.theta_ins[cc.env_arity + 1]);
    let nn_res = close_guard(em, cc.g_pos, (pos_res, far_res));
    close_guard(em, cc.g_nonneg, nn_res)
}

pub(super) fn collect_referenced_fields<'a>(
    spec: &'a UserGrammarSpec,
    kids: &[GExprId],
) -> BTreeSet<&'a str> {
    let mut out = BTreeSet::new();
    for &kid in kids {
        if let Some(name) = referenced_field_of_item(spec, kid) {
            out.insert(name);
        }
    }
    out
}

pub(super) fn referenced_field_of_item(spec: &UserGrammarSpec, eid: GExprId) -> Option<&str> {
    let GExpr::Item {
        facets_start,
        facets_len,
        ..
    } = spec.exprs[eid.0 as usize]
    else {
        return None;
    };
    for f in spec.item_facets(facets_start, facets_len) {
        match f {
            GrammarFacet::Length(sym) | GrammarFacet::Tagged { tag_field: sym, .. } => {
                return Some(spec.sym_str(*sym));
            }
            _ => {}
        }
    }
    None
}

pub(super) struct BinIntCapture<'a> {
    pub(super) name: &'a str,
    pub(super) width: usize,
    pub(super) is_little: bool,
    pub(super) is_signed: bool,
    pub(super) at_offset: Option<i64>,
}

pub(super) fn captured_bin_int_spec<'a>(
    spec: &'a UserGrammarSpec,
    eid: GExprId,
    ref_fields: &BTreeSet<&str>,
) -> Option<BinIntCapture<'a>> {
    let GExpr::Item {
        capture: Some(cap_sym),
        primary,
        repeat: RepeatKind::One,
        sep: None,
        facets_start,
        facets_len,
    } = spec.exprs[eid.0 as usize]
    else {
        return None;
    };
    let name = spec.sym_str(cap_sym);
    if !ref_fields.contains(name) {
        return None;
    }
    let GExpr::Scalar(sc) = spec.exprs[primary.0 as usize] else {
        return None;
    };
    let (width, is_signed) = match sc {
        ScalarType::U8 => (1, false),
        ScalarType::I8 => (1, true),
        ScalarType::U16 => (2, false),
        ScalarType::I16 => (2, true),
        ScalarType::U32 => (4, false),
        ScalarType::I32 => (4, true),
        _ => return None,
    };
    let (mut is_little, mut at_offset) = (false, None);
    for f in spec.item_facets(facets_start, facets_len) {
        match f {
            GrammarFacet::Endian(Endianness::Little) => is_little = true,
            GrammarFacet::At(off) => at_offset = Some(*off as i64),
            GrammarFacet::Bits(_) | GrammarFacet::Terminated(_) => return None,
            _ => {}
        }
    }
    Some(BinIntCapture {
        name,
        width,
        is_little,
        is_signed,
        at_offset,
    })
}

pub(super) fn emit_read_bin_int(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    env: &ScanEnv,
    cur: ValueId,
    cap: &BinIntCapture<'_>,
) -> ValueId {
    let sp = Span::synthetic();
    let zero = emit_i(em, rid, 0);
    let wv = emit_i(em, rid, cap.width as i64);
    let pos_ok = em.emit_prim(rid, PrimOp::Ge, &[cur, zero], bool_fact(), sp);
    let end_p = em.emit_prim(rid, PrimOp::Add, &[cur, wv], int_fact(), sp);
    let room_ok = em.emit_prim(rid, PrimOp::Le, &[end_p, env.len], bool_fact(), sp);
    let ok = em.emit_prim(rid, PrimOp::And, &[pos_ok, room_ok], bool_fact(), sp);
    let ps = [ParamSpec::new(bytes_fact()), ParamSpec::new(int_fact())];
    let (br_no, _) = em.create_region(RegionKind::GammaBranch, &ps);
    let neg1 = emit_i(em, br_no, -1);
    em.set_results(br_no, &[neg1]);
    let (br_yes, bp) = em.create_region(RegionKind::GammaBranch, &ps);
    let (b_in, b_pos) = (nth_or(&bp, 0, env.input), nth_or(&bp, 1, cur));
    let c256 = (cap.width > 1).then(|| emit_i(em, br_yes, 256));
    let mut acc = b_pos;
    for k in 0..cap.width {
        let byte_idx = if cap.is_little { cap.width - 1 - k } else { k };
        let at = if byte_idx == 0 {
            b_pos
        } else {
            let off = emit_i(em, br_yes, byte_idx as i64);
            em.emit_prim(br_yes, PrimOp::Add, &[b_pos, off], int_fact(), sp)
        };
        let b = em.emit_prim(br_yes, PrimOp::BytesGet, &[b_in, at], int_fact(), sp);
        acc = match (k, c256) {
            (0, _) => b,
            (_, Some(mul)) => {
                let hi = em.emit_prim(br_yes, PrimOp::Mul, &[acc, mul], int_fact(), sp);
                em.emit_prim(br_yes, PrimOp::Add, &[hi, b], int_fact(), sp)
            }
            (_, None) => b,
        };
    }
    if cap.is_signed {
        let bits = (cap.width * 8) as u32;
        let half = emit_i(em, br_yes, 1i64 << (bits - 1));
        let full = emit_i(em, br_yes, 1i64 << bits);
        let is_neg = em.emit_prim(br_yes, PrimOp::Ge, &[acc, half], bool_fact(), sp);
        let adj = em.emit_prim(br_yes, PrimOp::Sub, &[acc, full], int_fact(), sp);
        acc = emit_select_int(em, br_yes, is_neg, acc, adj);
    }
    em.set_results(br_yes, &[acc]);
    em.charge(cap.width as u64 * 2 + 2, BYTES_PER_ZIR_NODE * 4);
    let outs = em.emit_gamma(
        rid,
        ok,
        &[env.input, cur],
        &[br_no, br_yes],
        &[int_fact()],
        sp,
    );
    nth_or(&outs, 0, cur)
}

pub(super) fn flush_pending_bits(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    env: &ScanEnv,
    (cur, far): (ValueId, ValueId),
    pending_bits: &mut u64,
) -> (ValueId, ValueId) {
    if *pending_bits < 8 {
        return (cur, far);
    }
    let bytes = (*pending_bits / 8) as i64;
    *pending_bits %= 8;
    let (br, b_env, b_pos, b_far, _, g) = open_guard(em, rid, env, cur, far, None);
    let next = emit_advance_fixed_bytes(em, br, &b_env, b_pos, bytes);
    let res = finish_leaf_far(em, br, b_pos, b_far, next);
    close_guard(em, g, res)
}

pub(super) fn item_bit_width(spec: &UserGrammarSpec, eid: GExprId) -> Option<u64> {
    if let GExpr::Item {
        facets_start,
        facets_len,
        ..
    } = spec.exprs[eid.0 as usize]
    {
        for f in spec.item_facets(facets_start, facets_len) {
            if let GrammarFacet::Bits(b) = f {
                return Some(u64::from(*b));
            }
        }
    }
    None
}
