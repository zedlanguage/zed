//! Contraction, algebra, container-collection, and mid-tour abort phases
//! backing [`super::rec_kernel`].

use zed_intern::SymId;
use zed_kernel::{MatchArm as KMatchArm, Pattern as KPattern, Prim, Term, TermId, Value};
use zed_num::Int;
use zed_span::Span;

use crate::elab::kernel_bridge::KernelLowerer;
use crate::rec_fold::elab_shape::{AbortAtomCheck, RecShapeGraph, ShapeNode};

use super::gen_loop::{kint, klet, kprim, ktuple_get, kvar};
use super::rec_kernel::{OP_ARR_COLLECT, OP_ENTER, OP_MAP_COLLECT, StepSyms};

pub(super) fn build_krebuild_dispatch(
    ctx: &mut KernelLowerer<'_>,
    shape: &RecShapeGraph,
    ssyms: StepSyms,
    span: Span,
) -> TermId {
    let (step_sym, wr_sym, r_sym, id_sym, _, _) = ssyms;
    let mut arms = Vec::with_capacity(shape.nodes.len() + 1);
    for (nid, snode) in shape.nodes.iter().enumerate() {
        let body = emit_krebuild_node(ctx, snode, ssyms, span);
        arms.push(int_arm(nid as i64, body));
    }
    let wr_v = kvar(wr_sym, span, ctx);
    let r_v = kvar(r_sym, span, ctx);
    arms.push(KMatchArm {
        pattern: KPattern::Wildcard,
        body: tail_step(step_sym, wr_v, r_v, span, ctx),
    });
    let scrut = kvar(id_sym, span, ctx);
    ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: scrut,
            arms,
        },
        span,
    )
}

fn emit_krebuild_node(
    ctx: &mut KernelLowerer<'_>,
    snode: &ShapeNode,
    ssyms: StepSyms,
    span: Span,
) -> TermId {
    let (step_sym, wr_sym, r_sym, _, _, _) = ssyms;
    match snode {
        ShapeNode::Atom { tag, slots } => {
            pop_k_res_and(ctx, r_sym, slots.len(), span, |c, cur_r, items| {
                let payload = if items.len() > 1 {
                    vec![c.arena.alloc_spanned(Term::Tuple(items), span)]
                } else {
                    items
                };
                let built = c.arena.alloc_spanned(
                    Term::Atom {
                        name: *tag,
                        payload,
                    },
                    span,
                );
                let r1 = kprim(Prim::ArrayPush, vec![cur_r, built], span, c);
                let wr_v = kvar(wr_sym, span, c);
                tail_step(step_sym, wr_v, r1, span, c)
            })
        }
        ShapeNode::Tuple { elems } => {
            pop_k_res_and(ctx, r_sym, elems.len(), span, |c, cur_r, items| {
                let built = c.arena.alloc_spanned(Term::Tuple(items), span);
                let r1 = kprim(Prim::ArrayPush, vec![cur_r, built], span, c);
                let wr_v = kvar(wr_sym, span, c);
                tail_step(step_sym, wr_v, r1, span, c)
            })
        }
        ShapeNode::Record { fields } => {
            pop_k_res_and(ctx, r_sym, fields.len(), span, |c, cur_r, items| {
                let pairs = fields.iter().map(|&(n, _)| n).zip(items).collect();
                let built = c.arena.alloc_spanned(Term::Record(pairs), span);
                let r1 = kprim(Prim::ArrayPush, vec![cur_r, built], span, c);
                let wr_v = kvar(wr_sym, span, c);
                tail_step(step_sym, wr_v, r1, span, c)
            })
        }
        _ => {
            let wr_v = kvar(wr_sym, span, ctx);
            let r_v = kvar(r_sym, span, ctx);
            tail_step(step_sym, wr_v, r_v, span, ctx)
        }
    }
}

pub(super) fn build_kalg_dispatch(
    ctx: &mut KernelLowerer<'_>,
    shape: &RecShapeGraph,
    ssyms: StepSyms,
    cb_syms: &[SymId],
    span: Span,
) -> TermId {
    let (step_sym, wr_sym, r_sym, id_sym, _, _) = ssyms;
    let mut arms = Vec::with_capacity(shape.members.len() + 1);
    for (m_idx, member) in shape.members.iter().enumerate() {
        let alg_s = cb_syms.get(m_idx).copied().unwrap_or(r_sym);
        let body = pop_k_res_and(ctx, r_sym, 1, span, |c, cur_r, items| {
            let lv = items.first().copied().unwrap_or(cur_r);
            let out_s = c.fresh_sym();
            let callee = kvar(alg_s, span, c);
            let app = c.arena.alloc_spanned(
                Term::App {
                    callee,
                    args: vec![lv],
                },
                span,
            );
            let r1 = kprim(Prim::ArrayPush, vec![cur_r, kvar(out_s, span, c)], span, c);
            let wr_v = kvar(wr_sym, span, c);
            let mut cont = tail_step(step_sym, wr_v, r1, span, c);
            if let Some(chk) = &member.abort_atoms {
                cont = wrap_kabort_check(c, out_s, chk, cont, span);
            }
            klet(out_s, app, cont, span, c)
        });
        arms.push(int_arm(m_idx as i64, body));
    }
    let wr_v = kvar(wr_sym, span, ctx);
    let r_v = kvar(r_sym, span, ctx);
    arms.push(KMatchArm {
        pattern: KPattern::Wildcard,
        body: tail_step(step_sym, wr_v, r_v, span, ctx),
    });
    let scrut = kvar(id_sym, span, ctx);
    ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: scrut,
            arms,
        },
        span,
    )
}

pub(super) fn build_karr_collect_arm(
    ctx: &mut KernelLowerer<'_>,
    ssyms: StepSyms,
    span: Span,
) -> TermId {
    let (step_sym, wr_sym, r_sym, id_sym, val_sym, aux_sym) = ssyms;
    pop_k_res_and(ctx, r_sym, 1, span, |c, cur_r, items| {
        let item_r = items.first().copied().unwrap_or(cur_r);
        let acc_s = c.fresh_sym();
        let arr_v = ktuple_get(kvar(val_sym, span, c), 0, span, c);
        let idx = ktuple_get(kvar(val_sym, span, c), 1, span, c);
        let len = kprim(Prim::ArrayLen, vec![arr_v], span, c);
        let more = kprim(Prim::Lt, vec![idx, len], span, c);
        let unit = c.arena.alloc_spanned(Term::Lit(Value::Unit), span);

        let idx1 = kprim(Prim::Add, vec![idx, kint(1, span, c)], span, c);
        let st1 = c.arena.alloc_spanned(Term::Tuple(vec![arr_v, idx1]), span);
        let c_op = kint(OP_ARR_COLLECT, span, c);
        let id_v = kvar(id_sym, span, c);
        let acc_v = kvar(acc_s, span, c);
        let fr_c = c
            .arena
            .alloc_spanned(Term::Tuple(vec![c_op, id_v, st1, acc_v]), span);
        let wr_v = kvar(wr_sym, span, c);
        let w1 = kprim(Prim::ArrayPush, vec![wr_v, fr_c], span, c);
        let next_it = kprim(Prim::TupleGet, vec![arr_v, idx], span, c);
        let e_op = kint(OP_ENTER, span, c);
        let fr_e = c
            .arena
            .alloc_spanned(Term::Tuple(vec![e_op, id_v, next_it, unit]), span);
        let w2 = kprim(Prim::ArrayPush, vec![w1, fr_e], span, c);
        let then_br = tail_step(step_sym, w2, cur_r, span, c);
        let pushed_acc = kprim(Prim::ArrayPush, vec![cur_r, acc_v], span, c);
        let else_br = tail_step(step_sym, wr_v, pushed_acc, span, c);
        let br = c.arena.alloc_spanned(
            Term::If {
                cond: more,
                then_br,
                else_br,
            },
            span,
        );
        let acc_next = kprim(
            Prim::ArrayPush,
            vec![kvar(aux_sym, span, c), item_r],
            span,
            c,
        );
        klet(acc_s, acc_next, br, span, c)
    })
}

pub(super) fn build_kmap_collect_arm(
    ctx: &mut KernelLowerer<'_>,
    ssyms: StepSyms,
    span: Span,
) -> TermId {
    let (step_sym, wr_sym, r_sym, id_sym, val_sym, aux_sym) = ssyms;
    pop_k_res_and(ctx, r_sym, 1, span, |c, cur_r, items| {
        let val_r = items.first().copied().unwrap_or(cur_r);
        let map_s = c.fresh_sym();
        let keys = ktuple_get(kvar(val_sym, span, c), 0, span, c);
        let mvals = ktuple_get(kvar(val_sym, span, c), 1, span, c);
        let idx = ktuple_get(kvar(val_sym, span, c), 2, span, c);
        let prev_i = kprim(Prim::Sub, vec![idx, kint(1, span, c)], span, c);
        let key_v = kprim(Prim::TupleGet, vec![keys, prev_i], span, c);
        let len = kprim(Prim::ArrayLen, vec![keys], span, c);
        let more = kprim(Prim::Lt, vec![idx, len], span, c);
        let unit = c.arena.alloc_spanned(Term::Lit(Value::Unit), span);

        let idx1 = kprim(Prim::Add, vec![idx, kint(1, span, c)], span, c);
        let st1 = c
            .arena
            .alloc_spanned(Term::Tuple(vec![keys, mvals, idx1]), span);
        let c_op = kint(OP_MAP_COLLECT, span, c);
        let id_v = kvar(id_sym, span, c);
        let map_v = kvar(map_s, span, c);
        let fr_c = c
            .arena
            .alloc_spanned(Term::Tuple(vec![c_op, id_v, st1, map_v]), span);
        let wr_v = kvar(wr_sym, span, c);
        let w1 = kprim(Prim::ArrayPush, vec![wr_v, fr_c], span, c);
        let next_v = kprim(Prim::TupleGet, vec![mvals, idx], span, c);
        let e_op = kint(OP_ENTER, span, c);
        let fr_e = c
            .arena
            .alloc_spanned(Term::Tuple(vec![e_op, id_v, next_v, unit]), span);
        let w2 = kprim(Prim::ArrayPush, vec![w1, fr_e], span, c);
        let then_br = tail_step(step_sym, w2, cur_r, span, c);
        let pushed_m = kprim(Prim::ArrayPush, vec![cur_r, map_v], span, c);
        let else_br = tail_step(step_sym, wr_v, pushed_m, span, c);
        let br = c.arena.alloc_spanned(
            Term::If {
                cond: more,
                then_br,
                else_br,
            },
            span,
        );
        let map_next = kprim(
            Prim::MapSet,
            vec![kvar(aux_sym, span, c), key_v, val_r],
            span,
            c,
        );
        klet(map_s, map_next, br, span, c)
    })
}

pub(super) fn wrap_kabort_check(
    ctx: &mut KernelLowerer<'_>,
    out_sym: SymId,
    chk: &AbortAtomCheck,
    ok_cont: TermId,
    span: Span,
) -> TermId {
    let abort_ret = kvar(out_sym, span, ctx);
    let mut arms = Vec::new();
    match chk {
        AbortAtomCheck::AnyAtom => {
            arms.push(KMatchArm {
                pattern: KPattern::AnyAtom(None),
                body: abort_ret,
            });
        }
        AbortAtomCheck::SpecificAtoms(tags) => {
            for &t in tags {
                arms.push(KMatchArm {
                    pattern: KPattern::Atom {
                        name: t,
                        payload: Vec::new(),
                    },
                    body: abort_ret,
                });
                arms.push(KMatchArm {
                    pattern: KPattern::Atom {
                        name: t,
                        payload: vec![KPattern::Wildcard],
                    },
                    body: abort_ret,
                });
            }
        }
    }
    arms.push(KMatchArm {
        pattern: KPattern::Wildcard,
        body: ok_cont,
    });
    let scrut = kvar(out_sym, span, ctx);
    ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: scrut,
            arms,
        },
        span,
    )
}

fn pop_k_res_and<F>(
    ctx: &mut KernelLowerer<'_>,
    r_sym: SymId,
    k: usize,
    span: Span,
    build: F,
) -> TermId
where
    F: FnOnce(&mut KernelLowerer<'_>, TermId, Vec<TermId>) -> TermId,
{
    let mut cur_r_sym = r_sym;
    let mut pop_binds: Vec<(SymId, TermId, SymId, SymId)> = Vec::with_capacity(k);
    let mut rev_syms = Vec::with_capacity(k);
    for _ in 0..k {
        let p_sym = ctx.fresh_sym();
        let next_r = ctx.fresh_sym();
        let it_sym = ctx.fresh_sym();
        let p_term = kprim(Prim::ArrayPop, vec![kvar(cur_r_sym, span, ctx)], span, ctx);
        pop_binds.push((p_sym, p_term, next_r, it_sym));
        rev_syms.push(it_sym);
        cur_r_sym = next_r;
    }
    rev_syms.reverse();
    let item_terms: Vec<TermId> = rev_syms.into_iter().map(|s| kvar(s, span, ctx)).collect();
    let cur_r_term = kvar(cur_r_sym, span, ctx);
    let mut body = build(ctx, cur_r_term, item_terms);
    for (p_sym, p_term, next_r, it_sym) in pop_binds.into_iter().rev() {
        let g1 = ktuple_get(kvar(p_sym, span, ctx), 1, span, ctx);
        let b2 = klet(it_sym, g1, body, span, ctx);
        let g0 = ktuple_get(kvar(p_sym, span, ctx), 0, span, ctx);
        let b1 = klet(next_r, g0, b2, span, ctx);
        body = klet(p_sym, p_term, b1, span, ctx);
    }
    body
}

pub(super) fn kframe(
    op: i64,
    id: i64,
    val: TermId,
    aux: TermId,
    span: Span,
    ctx: &mut KernelLowerer<'_>,
) -> TermId {
    let op_t = kint(op, span, ctx);
    let id_t = kint(id, span, ctx);
    ctx.arena
        .alloc_spanned(Term::Tuple(vec![op_t, id_t, val, aux]), span)
}

pub(super) fn kpush_frame(
    work: TermId,
    op: i64,
    id: i64,
    val: TermId,
    aux: TermId,
    span: Span,
    ctx: &mut KernelLowerer<'_>,
) -> TermId {
    let fr = kframe(op, id, val, aux, span, ctx);
    kprim(Prim::ArrayPush, vec![work, fr], span, ctx)
}

pub(super) fn tail_step(
    step_sym: SymId,
    w: TermId,
    r: TermId,
    span: Span,
    ctx: &mut KernelLowerer<'_>,
) -> TermId {
    let callee = kvar(step_sym, span, ctx);
    ctx.arena.alloc_spanned(
        Term::App {
            callee,
            args: vec![w, r],
        },
        span,
    )
}

pub(super) fn int_arm(n: i64, body: TermId) -> KMatchArm {
    KMatchArm {
        pattern: KPattern::Lit(Value::Int(Int::from(n))),
        body,
    }
}
