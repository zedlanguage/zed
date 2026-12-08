//! Leaf byte-matching, ASCII character-class, scalar, whitespace, sentinel, and
//! guarded-position ZIR primitives for [`super::lower_scan`].

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_span::Span;
use zed_syntax::user_grammar::{CharClass, GrammarMode, ScalarType};
use zed_zir::{ConstVal, EdgeFact, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::grammar_mix::lower::BYTES_PER_ZIR_NODE;
use crate::grammar_mix::lower_emit::ZirEmitter;

#[derive(Clone)]
pub(super) struct ScanEnv {
    pub(super) input: ValueId,
    pub(super) len: ValueId,
    pub(super) depth: ValueId,
    pub(super) scc_start: Option<ValueId>,
    pub(super) scc_bests: Vec<ValueId>,
}

impl ScanEnv {
    pub(super) fn plain(input: ValueId, len: ValueId, depth: ValueId) -> Self {
        Self {
            input,
            len,
            depth,
            scc_start: None,
            scc_bests: Vec::new(),
        }
    }
}

pub(super) fn int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

pub(super) fn bool_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

pub(super) fn bytes_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Bytes)
}

pub(super) fn emit_i(em: &mut ZirEmitter<'_>, rid: RegionId, n: i64) -> ValueId {
    em.emit_const(
        rid,
        ConstVal::Int(Int::from(n)),
        int_fact(),
        Span::synthetic(),
    )
}

pub(super) fn nth_or(vs: &[ValueId], idx: usize, def: ValueId) -> ValueId {
    vs.get(idx).copied().unwrap_or(def)
}

pub(super) fn emit_match_bytes(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    env: &ScanEnv,
    pos: ValueId,
    bytes: &[u8],
) -> ValueId {
    if bytes.is_empty() {
        return pos;
    }
    let sp = Span::synthetic();
    let n_v = emit_i(em, rid, bytes.len() as i64);
    let end_p = em.emit_prim(rid, PrimOp::Add, &[pos, n_v], int_fact(), sp);
    let has_room = em.emit_prim(rid, PrimOp::Le, &[end_p, env.len], bool_fact(), sp);
    let ps = [
        ParamSpec::new(bytes_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
    ];
    let (br_no, _) = em.create_region(RegionKind::GammaBranch, &ps);
    let neg1 = emit_i(em, br_no, -1);
    em.set_results(br_no, &[neg1]);

    let (br_yes, bp) = em.create_region(RegionKind::GammaBranch, &ps);
    let (b_in, b_pos, b_end) = (
        nth_or(&bp, 0, env.input),
        nth_or(&bp, 1, pos),
        nth_or(&bp, 2, end_p),
    );
    let mut all_ok: Option<ValueId> = None;
    for (idx, &byte) in bytes.iter().enumerate() {
        let off = emit_i(em, br_yes, idx as i64);
        let at = em.emit_prim(br_yes, PrimOp::Add, &[b_pos, off], int_fact(), sp);
        let got = em.emit_prim(br_yes, PrimOp::BytesGet, &[b_in, at], int_fact(), sp);
        let exp = emit_i(em, br_yes, i64::from(byte));
        let eq = em.emit_prim(br_yes, PrimOp::Eq, &[got, exp], bool_fact(), sp);
        all_ok = Some(match all_ok {
            None => eq,
            Some(prev) => em.emit_prim(br_yes, PrimOp::And, &[prev, eq], bool_fact(), sp),
        });
        em.charge(2, BYTES_PER_ZIR_NODE * 2);
    }
    let neg1_y = emit_i(em, br_yes, -1);
    let res = emit_select_int(em, br_yes, all_ok.unwrap_or(has_room), neg1_y, b_end);
    em.set_results(br_yes, &[res]);
    let g = em.emit_gamma(
        rid,
        has_room,
        &[env.input, pos, end_p],
        &[br_no, br_yes],
        &[int_fact()],
        sp,
    );
    nth_or(&g, 0, pos)
}

pub(super) fn emit_match_char_class(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    env: &ScanEnv,
    pos: ValueId,
    cc: CharClass,
) -> ValueId {
    let sp = Span::synthetic();
    let in_bounds = em.emit_prim(rid, PrimOp::Lt, &[pos, env.len], bool_fact(), sp);
    let ps = [ParamSpec::new(bytes_fact()), ParamSpec::new(int_fact())];
    let (br_no, _) = em.create_region(RegionKind::GammaBranch, &ps);
    let neg1 = emit_i(em, br_no, -1);
    em.set_results(br_no, &[neg1]);

    let (br_yes, bp) = em.create_region(RegionKind::GammaBranch, &ps);
    let (b_in, b_pos) = (nth_or(&bp, 0, env.input), nth_or(&bp, 1, pos));
    let b = em.emit_prim(br_yes, PrimOp::BytesGet, &[b_in, b_pos], int_fact(), sp);
    let one = emit_i(em, br_yes, 1);
    let next_p = em.emit_prim(br_yes, PrimOp::Add, &[b_pos, one], int_fact(), sp);
    let matched = match cc {
        CharClass::Alpha => emit_is_alpha(em, br_yes, b),
        CharClass::Digit => emit_in_range(em, br_yes, b, 48, 57),
        CharClass::Alnum => {
            let a = emit_is_alpha(em, br_yes, b);
            let d = emit_in_range(em, br_yes, b, 48, 57);
            em.emit_prim(br_yes, PrimOp::Or, &[a, d], bool_fact(), sp)
        }
        CharClass::Space => emit_is_space(em, br_yes, b),
        CharClass::Any => {
            let z = emit_i(em, br_yes, 0);
            em.emit_prim(br_yes, PrimOp::Ge, &[b, z], bool_fact(), sp)
        }
    };
    let neg1_y = emit_i(em, br_yes, -1);
    let out = emit_select_int(em, br_yes, matched, neg1_y, next_p);
    em.set_results(br_yes, &[out]);
    em.charge(3, BYTES_PER_ZIR_NODE * 3);
    let g = em.emit_gamma(
        rid,
        in_bounds,
        &[env.input, pos],
        &[br_no, br_yes],
        &[int_fact()],
        sp,
    );
    nth_or(&g, 0, pos)
}

pub(super) fn emit_match_scalar(
    em: &mut ZirEmitter<'_>,
    mode: GrammarMode,
    rid: RegionId,
    env: &ScanEnv,
    pos: ValueId,
    sc: ScalarType,
) -> ValueId {
    if mode == GrammarMode::Binary {
        let width = i64::from(sc.binary_bit_width().unwrap_or(8) / 8);
        return emit_advance_fixed_bytes(em, rid, env, pos, width);
    }
    match sc {
        ScalarType::Bool => {
            let t = emit_match_bytes(em, rid, env, pos, b"true");
            emit_choice_step(em, rid, env, t, pos, |em, br, b_env, saved| {
                emit_match_bytes(em, br, &b_env, saved, b"false")
            })
        }
        ScalarType::F64 | ScalarType::F32 => {
            let after_int = emit_scan_text_int(em, rid, env, pos);
            emit_guarded_pos(em, rid, env, after_int, |em, br, b_env, bp| {
                let dot = emit_match_bytes(em, br, &b_env, bp, b".");
                let frac = emit_guarded_pos(em, br, &b_env, dot, |em, r, e, p| {
                    emit_scan_digits_one_plus(em, r, &e, p)
                });
                let z = emit_i(em, br, 0);
                let ok = em.emit_prim(br, PrimOp::Ge, &[frac, z], bool_fact(), Span::synthetic());
                emit_select_int(em, br, ok, bp, frac)
            })
        }
        _ => emit_scan_text_int(em, rid, env, pos),
    }
}

fn emit_scan_text_int(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    env: &ScanEnv,
    pos: ValueId,
) -> ValueId {
    let minus = emit_match_bytes(em, rid, env, pos, b"-");
    let z = emit_i(em, rid, 0);
    let has_m = em.emit_prim(rid, PrimOp::Ge, &[minus, z], bool_fact(), Span::synthetic());
    let start = emit_select_int(em, rid, has_m, pos, minus);
    emit_scan_digits_one_plus(em, rid, env, start)
}

fn emit_scan_digits_one_plus(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    env: &ScanEnv,
    pos: ValueId,
) -> ValueId {
    let first = emit_match_char_class(em, rid, env, pos, CharClass::Digit);
    emit_guarded_pos(em, rid, env, first, |em, br, b_env, bp| {
        emit_char_class_loop(em, br, &b_env, bp, CharClass::Digit)
    })
}

pub(super) fn emit_skip_ws(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    env: &ScanEnv,
    pos: ValueId,
) -> ValueId {
    emit_char_class_loop(em, rid, env, pos, CharClass::Space)
}

fn emit_char_class_loop(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    env: &ScanEnv,
    pos: ValueId,
    cc: CharClass,
) -> ValueId {
    let sp = Span::synthetic();
    let t_ps = [
        ParamSpec::new(bytes_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
    ];
    let (tbody, tp) = em.create_region(RegionKind::ThetaBody, &t_ps);
    let (ti, tl, tpos) = (
        nth_or(&tp, 0, env.input),
        nth_or(&tp, 1, env.len),
        nth_or(&tp, 2, pos),
    );
    let t_env = ScanEnv::plain(ti, tl, env.depth);
    let next = emit_match_char_class(em, tbody, &t_env, tpos, cc);
    let cont = em.emit_prim(tbody, PrimOp::Gt, &[next, tpos], bool_fact(), sp);
    let upd = emit_select_int(em, tbody, cont, tpos, next);
    em.set_results(tbody, &[cont, ti, tl, upd]);
    let outs = em.emit_theta(
        rid,
        tbody,
        &[env.input, env.len, pos],
        &[bytes_fact(), int_fact(), int_fact()],
        sp,
    );
    nth_or(&outs, 2, pos)
}

pub(super) fn emit_scan_terminated(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    env: &ScanEnv,
    pos: ValueId,
    sentinel: u8,
) -> ValueId {
    let sp = Span::synthetic();
    let t_ps = [
        ParamSpec::new(bytes_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
    ];
    let (tbody, tp) = em.create_region(RegionKind::ThetaBody, &t_ps);
    let (ti, tl, tpos) = (
        nth_or(&tp, 0, env.input),
        nth_or(&tp, 1, env.len),
        nth_or(&tp, 2, pos),
    );
    let in_b = em.emit_prim(tbody, PrimOp::Lt, &[tpos, tl], bool_fact(), sp);
    let g_ps = [ParamSpec::new(bytes_fact()), ParamSpec::new(int_fact())];
    let (br_eof, _) = em.create_region(RegionKind::GammaBranch, &g_ps);
    let f_bool = em.emit_const(br_eof, ConstVal::Bool(false), bool_fact(), sp);
    let neg1 = emit_i(em, br_eof, -1);
    em.set_results(br_eof, &[f_bool, neg1, neg1]);

    let (br_step, bp) = em.create_region(RegionKind::GammaBranch, &g_ps);
    let (bi, bpos) = (nth_or(&bp, 0, ti), nth_or(&bp, 1, tpos));
    let b = em.emit_prim(br_step, PrimOp::BytesGet, &[bi, bpos], int_fact(), sp);
    let one = emit_i(em, br_step, 1);
    let next_p = em.emit_prim(br_step, PrimOp::Add, &[bpos, one], int_fact(), sp);
    let sv = emit_i(em, br_step, i64::from(sentinel));
    let hit = em.emit_prim(br_step, PrimOp::Eq, &[b, sv], bool_fact(), sp);
    let cont = em.emit_prim(br_step, PrimOp::Not, &[hit], bool_fact(), sp);
    let neg1_s = emit_i(em, br_step, -1);
    let res_p = emit_select_int(em, br_step, hit, neg1_s, next_p);
    em.set_results(br_step, &[cont, next_p, res_p]);

    let g = em.emit_gamma(
        tbody,
        in_b,
        &[ti, tpos],
        &[br_eof, br_step],
        &[bool_fact(), int_fact(), int_fact()],
        sp,
    );
    em.set_results(
        tbody,
        &[
            nth_or(&g, 0, in_b),
            ti,
            tl,
            nth_or(&g, 1, tpos),
            nth_or(&g, 2, tpos),
        ],
    );
    let neg1_init = emit_i(em, rid, -1);
    em.charge(4, BYTES_PER_ZIR_NODE * 4);
    let outs = em.emit_theta(
        rid,
        tbody,
        &[env.input, env.len, pos, neg1_init],
        &[bytes_fact(), int_fact(), int_fact(), int_fact()],
        sp,
    );
    nth_or(&outs, 3, neg1_init)
}

pub(super) fn emit_advance_fixed_bytes(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    env: &ScanEnv,
    pos: ValueId,
    width: i64,
) -> ValueId {
    let sp = Span::synthetic();
    let w = emit_i(em, rid, width);
    let next = em.emit_prim(rid, PrimOp::Add, &[pos, w], int_fact(), sp);
    let ok = em.emit_prim(rid, PrimOp::Le, &[next, env.len], bool_fact(), sp);
    let neg1 = emit_i(em, rid, -1);
    em.charge(2, BYTES_PER_ZIR_NODE * 2);
    emit_select_int(em, rid, ok, neg1, next)
}

pub(super) fn emit_check_at_offset(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    pos: ValueId,
    off: i64,
) -> ValueId {
    let sp = Span::synthetic();
    let ov = emit_i(em, rid, off);
    let ok = em.emit_prim(rid, PrimOp::Eq, &[pos, ov], bool_fact(), sp);
    let neg1 = emit_i(em, rid, -1);
    emit_select_int(em, rid, ok, neg1, pos)
}

pub(super) fn emit_guarded_pos<F>(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    env: &ScanEnv,
    pos: ValueId,
    body_fn: F,
) -> ValueId
where
    F: FnOnce(&mut ZirEmitter<'_>, RegionId, ScanEnv, ValueId) -> ValueId,
{
    let sp = Span::synthetic();
    let zero = emit_i(em, rid, 0);
    let ok = em.emit_prim(rid, PrimOp::Ge, &[pos, zero], bool_fact(), sp);
    let ps = [
        ParamSpec::new(bytes_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
    ];
    let (br_fail, _) = em.create_region(RegionKind::GammaBranch, &ps);
    let neg1 = emit_i(em, br_fail, -1);
    em.set_results(br_fail, &[neg1]);

    let (br_ok, bp) = em.create_region(RegionKind::GammaBranch, &ps);
    let b_env = ScanEnv::plain(
        nth_or(&bp, 0, env.input),
        nth_or(&bp, 1, env.len),
        nth_or(&bp, 2, env.depth),
    );
    let next = body_fn(em, br_ok, b_env, nth_or(&bp, 3, pos));
    em.set_results(br_ok, &[next]);
    let g = em.emit_gamma(
        rid,
        ok,
        &[env.input, env.len, env.depth, pos],
        &[br_fail, br_ok],
        &[int_fact()],
        sp,
    );
    nth_or(&g, 0, pos)
}

pub(super) fn emit_select_int(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    cond: ValueId,
    when_false: ValueId,
    when_true: ValueId,
) -> ValueId {
    let ps = [ParamSpec::new(int_fact()), ParamSpec::new(int_fact())];
    let (br_f, bp_f) = em.create_region(RegionKind::GammaBranch, &ps);
    em.set_results(br_f, &[nth_or(&bp_f, 0, when_false)]);
    let (br_t, bp_t) = em.create_region(RegionKind::GammaBranch, &ps);
    em.set_results(br_t, &[nth_or(&bp_t, 1, when_true)]);
    let g = em.emit_gamma(
        rid,
        cond,
        &[when_false, when_true],
        &[br_f, br_t],
        &[int_fact()],
        Span::synthetic(),
    );
    nth_or(&g, 0, when_false)
}

fn emit_in_range(em: &mut ZirEmitter<'_>, rid: RegionId, b: ValueId, lo: i64, hi: i64) -> ValueId {
    let sp = Span::synthetic();
    let lv = emit_i(em, rid, lo);
    let hv = emit_i(em, rid, hi);
    let ge = em.emit_prim(rid, PrimOp::Ge, &[b, lv], bool_fact(), sp);
    let le = em.emit_prim(rid, PrimOp::Le, &[b, hv], bool_fact(), sp);
    em.emit_prim(rid, PrimOp::And, &[ge, le], bool_fact(), sp)
}

fn emit_is_alpha(em: &mut ZirEmitter<'_>, rid: RegionId, b: ValueId) -> ValueId {
    let up = emit_in_range(em, rid, b, 65, 90);
    let lo = emit_in_range(em, rid, b, 97, 122);
    em.emit_prim(rid, PrimOp::Or, &[up, lo], bool_fact(), Span::synthetic())
}

fn emit_is_space(em: &mut ZirEmitter<'_>, rid: RegionId, b: ValueId) -> ValueId {
    let sp = Span::synthetic();
    let eq = |em: &mut ZirEmitter<'_>, c: i64| {
        let cv = emit_i(em, rid, c);
        em.emit_prim(rid, PrimOp::Eq, &[b, cv], bool_fact(), sp)
    };
    let (e0, e1, e2, e3) = (eq(em, 32), eq(em, 9), eq(em, 13), eq(em, 10));
    let o0 = em.emit_prim(rid, PrimOp::Or, &[e0, e1], bool_fact(), sp);
    let o1 = em.emit_prim(rid, PrimOp::Or, &[e2, e3], bool_fact(), sp);
    em.emit_prim(rid, PrimOp::Or, &[o0, o1], bool_fact(), sp)
}

/// Ordered-choice step: keeps `cur_best` if `>= 0`, else evaluates `try_next` from `saved_pos`.
pub(super) fn emit_choice_step<F>(
    em: &mut ZirEmitter<'_>,
    rid: RegionId,
    env: &ScanEnv,
    cur_best: ValueId,
    saved_pos: ValueId,
    try_next: F,
) -> ValueId
where
    F: FnOnce(&mut ZirEmitter<'_>, RegionId, ScanEnv, ValueId) -> ValueId,
{
    let sp = Span::synthetic();
    let zero = emit_i(em, rid, 0);
    let failed = em.emit_prim(rid, PrimOp::Lt, &[cur_best, zero], bool_fact(), sp);
    let ps = [
        ParamSpec::new(bytes_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
    ];
    let (br_keep, bp_keep) = em.create_region(RegionKind::GammaBranch, &ps);
    em.set_results(br_keep, &[nth_or(&bp_keep, 3, cur_best)]);
    let (br_try, bp_try) = em.create_region(RegionKind::GammaBranch, &ps);
    let b_env = ScanEnv::plain(
        nth_or(&bp_try, 0, env.input),
        nth_or(&bp_try, 1, env.len),
        nth_or(&bp_try, 2, env.depth),
    );
    let next_best = try_next(em, br_try, b_env, nth_or(&bp_try, 4, saved_pos));
    em.set_results(br_try, &[next_best]);
    em.charge(2, BYTES_PER_ZIR_NODE * 2);
    let outs = em.emit_gamma(
        rid,
        failed,
        &[env.input, env.len, env.depth, cur_best, saved_pos],
        &[br_keep, br_try],
        &[int_fact()],
        sp,
    );
    nth_or(&outs, 0, cur_best)
}
