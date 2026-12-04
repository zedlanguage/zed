//! Tail-recursive constant-stack Z-combinator [`zed_kernel`] elaboration for
//! recursive `.fold` and regular parameterized `.map` method calls.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_kernel::{MatchArm as KMatchArm, Pattern as KPattern, Prim, Term, TermId, Value};
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};

use crate::elab::ElabError;
use crate::elab::kernel_bridge::{KGenFrame, KGenFrameKind, KernelLowerer};
use crate::elab::kernel_bridge_rec::wrap_z_combinator;
use crate::elab::kernel_bridge_step::{KStep, drain_terms};
use crate::rec_fold::elab_shape::{
    RecShapeGraph, ShapeNode, build_rec_shape_graph, ordered_rec_call_sources,
};

use super::gen_loop::{kint, klet, kprim, ktuple_get, kvar};
use super::rec_kernel_enter::{emit_kenter_array, emit_kenter_map, emit_kenter_union};
use super::rec_kernel_ops::{
    build_kalg_dispatch, build_karr_collect_arm, build_kmap_collect_arm, build_krebuild_dispatch,
    int_arm, kframe, kpush_frame, tail_step, wrap_kabort_check,
};

pub(super) const OP_ENTER: i64 = 0;
pub(super) const OP_REBUILD: i64 = 1;
pub(super) const OP_APPLY_ALG: i64 = 2;
pub(super) const OP_ARR_COLLECT: i64 = 3;
pub(super) const OP_MAP_COLLECT: i64 = 4;

pub(super) type StepSyms = (SymId, SymId, SymId, SymId, SymId, SymId);

pub(super) fn try_enter_krec_fold_or_map(
    ctx: &mut KernelLowerer<'_>,
    eid: ExprId,
    expr: &Expr,
    span: Span,
    work: &mut Vec<KStep>,
) -> bool {
    let Expr::MethodCall { receiver, args, .. } = expr else {
        return false;
    };
    if ctx.typed.rec_fold_plan(eid).is_none() && ctx.typed.rec_map_plan(eid).is_none() {
        return false;
    }
    let sources = ordered_rec_call_sources(ctx.ast, ctx.typed, eid, *receiver, args);
    let resume_at = work.len();
    ctx.gen_state.frames.push(KGenFrame {
        resume_at,
        kind: KGenFrameKind::RecFoldOrMap {
            call_id: eid,
            arg_count: sources.len(),
            span,
        },
    });
    work.push(KStep::PopNonTail);
    for s in sources.into_iter().rev() {
        work.push(KStep::EvalArg(s));
    }
    work.push(KStep::PushNonTail);
    true
}

pub(super) fn finish_krec_fold_or_map(
    ctx: &mut KernelLowerer<'_>,
    call_id: ExprId,
    arg_count: usize,
    span: Span,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let all_args = drain_terms(vals, arg_count);
    let (&recv_term, cb_terms) = all_args.split_first().ok_or(ElabError::UnsupportedExpr {
        kind: "missing recursive .fold/.map receiver",
        span,
    })?;
    let receiver = match ctx.ast.expr(call_id) {
        Some(Expr::MethodCall { receiver, .. }) => *receiver,
        _ => {
            return Err(ElabError::UnsupportedExpr {
                kind: "expected MethodCall for recursive .fold/.map",
                span,
            });
        }
    };
    let shape = build_rec_shape_graph(
        ctx.ast,
        ctx.resolved,
        ctx.typed,
        ctx.interner,
        call_id,
        receiver,
    )
    .ok_or(ElabError::UnsupportedExpr {
        kind: "unsupported recursive .fold/.map shape",
        span,
    })?;

    let recv_sym = ctx.fresh_sym();
    let cb_syms: Vec<SymId> = cb_terms.iter().map(|_| ctx.fresh_sym()).collect();
    let mut body = emit_kdriver_body(ctx, &shape, recv_sym, &cb_syms, span);

    for &cs in cb_syms.iter().rev() {
        let cv = kvar(cs, span, ctx);
        let cs_v = kvar(cs, span, ctx);
        body = ctx.arena.alloc_spanned(
            Term::Match {
                scrutinee: cv,
                arms: vec![
                    KMatchArm {
                        pattern: KPattern::AnyAtom(None),
                        body: cs_v,
                    },
                    KMatchArm {
                        pattern: KPattern::Wildcard,
                        body,
                    },
                ],
            },
            span,
        );
    }
    if shape.recv_has_loose_atoms {
        body = wrap_krecv_loose_atom_guard(ctx, recv_sym, &shape.recv_valid_atom_tags, body, span);
    }
    for (&cs, &ct) in cb_syms.iter().zip(cb_terms.iter()).rev() {
        body = klet(cs, ct, body, span, ctx);
    }
    body = klet(recv_sym, recv_term, body, span, ctx);
    vals.push(body);
    Ok(())
}

fn wrap_krecv_loose_atom_guard(
    ctx: &mut KernelLowerer<'_>,
    recv_sym: SymId,
    valid_tags: &[SymId],
    ok_body: TermId,
    span: Span,
) -> TermId {
    let mut arms = Vec::with_capacity(valid_tags.len() * 2 + 2);
    for &t in valid_tags {
        arms.push(KMatchArm {
            pattern: KPattern::Atom {
                name: t,
                payload: Vec::new(),
            },
            body: ok_body,
        });
        arms.push(KMatchArm {
            pattern: KPattern::Atom {
                name: t,
                payload: vec![KPattern::Wildcard],
            },
            body: ok_body,
        });
    }
    let rv_err = kvar(recv_sym, span, ctx);
    arms.push(KMatchArm {
        pattern: KPattern::AnyAtom(None),
        body: rv_err,
    });
    arms.push(KMatchArm {
        pattern: KPattern::Wildcard,
        body: ok_body,
    });
    let rv_scrut = kvar(recv_sym, span, ctx);
    ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: rv_scrut,
            arms,
        },
        span,
    )
}

fn emit_kdriver_body(
    ctx: &mut KernelLowerer<'_>,
    shape: &RecShapeGraph,
    recv_sym: SymId,
    cb_syms: &[SymId],
    span: Span,
) -> TermId {
    let step_sym = ctx.fresh_sym();
    let w_sym = ctx.fresh_sym();
    let r_sym = ctx.fresh_sym();

    let w_len = kprim(Prim::ArrayLen, vec![kvar(w_sym, span, ctx)], span, ctx);
    let is_done = kprim(Prim::Eq, vec![w_len, kint(0, span, ctx)], span, ctx);
    let popped_res = kprim(Prim::ArrayPop, vec![kvar(r_sym, span, ctx)], span, ctx);
    let done_val = ktuple_get(popped_res, 1, span, ctx);

    let step_non_empty = build_kstep_non_empty(ctx, shape, step_sym, w_sym, r_sym, cb_syms, span);
    let step_body = ctx.arena.alloc_spanned(
        Term::If {
            cond: is_done,
            then_br: done_val,
            else_br: step_non_empty,
        },
        span,
    );
    let step_lam = ctx.arena.alloc_spanned(
        Term::Lambda {
            params: vec![w_sym, r_sym],
            body: step_body,
        },
        span,
    );
    let fixed_step = wrap_z_combinator(ctx, step_sym, step_lam, 2, span);

    let root_node = shape
        .members
        .get(shape.root_member as usize)
        .map_or(0, |m| m.root_node);
    let unit = ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span);
    let rv = kvar(recv_sym, span, ctx);
    let enter_fr = kframe(OP_ENTER, i64::from(root_node), rv, unit, span, ctx);
    let work0 = if shape.is_fold {
        let alg_fr = kframe(
            OP_APPLY_ALG,
            i64::from(shape.root_member),
            unit,
            unit,
            span,
            ctx,
        );
        kprim(Prim::SeqMake, vec![alg_fr, enter_fr], span, ctx)
    } else {
        kprim(Prim::SeqMake, vec![enter_fr], span, ctx)
    };
    let res0 = kprim(Prim::SeqMake, Vec::new(), span, ctx);
    let callee = kvar(step_sym, span, ctx);
    let call = ctx.arena.alloc_spanned(
        Term::App {
            callee,
            args: vec![work0, res0],
        },
        span,
    );
    klet(step_sym, fixed_step, call, span, ctx)
}

fn build_kstep_non_empty(
    ctx: &mut KernelLowerer<'_>,
    shape: &RecShapeGraph,
    step_sym: SymId,
    w_sym: SymId,
    r_sym: SymId,
    cb_syms: &[SymId],
    span: Span,
) -> TermId {
    let pop_sym = ctx.fresh_sym();
    let wr_sym = ctx.fresh_sym();
    let fr_sym = ctx.fresh_sym();
    let op_sym = ctx.fresh_sym();
    let id_sym = ctx.fresh_sym();
    let val_sym = ctx.fresh_sym();
    let aux_sym = ctx.fresh_sym();

    let ssyms = (step_sym, wr_sym, r_sym, id_sym, val_sym, aux_sym);
    let enter_arm = build_kenter_dispatch(ctx, shape, ssyms, cb_syms, span);
    let rebuild_arm = build_krebuild_dispatch(ctx, shape, ssyms, span);
    let alg_arm = build_kalg_dispatch(ctx, shape, ssyms, cb_syms, span);
    let arr_arm = build_karr_collect_arm(ctx, ssyms, span);
    let map_arm = build_kmap_collect_arm(ctx, ssyms, span);

    let op_v = kvar(op_sym, span, ctx);
    let dispatch = ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: op_v,
            arms: vec![
                int_arm(OP_ENTER, enter_arm),
                int_arm(OP_REBUILD, rebuild_arm),
                int_arm(OP_APPLY_ALG, alg_arm),
                int_arm(OP_ARR_COLLECT, arr_arm),
                KMatchArm {
                    pattern: KPattern::Wildcard,
                    body: map_arm,
                },
            ],
        },
        span,
    );

    let g3 = ktuple_get(kvar(fr_sym, span, ctx), 3, span, ctx);
    let b6 = klet(aux_sym, g3, dispatch, span, ctx);
    let g2 = ktuple_get(kvar(fr_sym, span, ctx), 2, span, ctx);
    let b5 = klet(val_sym, g2, b6, span, ctx);
    let g1 = ktuple_get(kvar(fr_sym, span, ctx), 1, span, ctx);
    let b4 = klet(id_sym, g1, b5, span, ctx);
    let g0 = ktuple_get(kvar(fr_sym, span, ctx), 0, span, ctx);
    let b3 = klet(op_sym, g0, b4, span, ctx);
    let p1 = ktuple_get(kvar(pop_sym, span, ctx), 1, span, ctx);
    let b2 = klet(fr_sym, p1, b3, span, ctx);
    let p0 = ktuple_get(kvar(pop_sym, span, ctx), 0, span, ctx);
    let b1 = klet(wr_sym, p0, b2, span, ctx);
    let popped = kprim(Prim::ArrayPop, vec![kvar(w_sym, span, ctx)], span, ctx);
    klet(pop_sym, popped, b1, span, ctx)
}

fn build_kenter_dispatch(
    ctx: &mut KernelLowerer<'_>,
    shape: &RecShapeGraph,
    ssyms: StepSyms,
    cb_syms: &[SymId],
    span: Span,
) -> TermId {
    let (step_sym, wr_sym, r_sym, id_sym, _, _) = ssyms;
    let mut arms = Vec::with_capacity(shape.nodes.len() + 1);
    for (nid, snode) in shape.nodes.iter().enumerate() {
        let arm_body = emit_kenter_node(ctx, shape, nid, snode, ssyms, cb_syms, span);
        arms.push(int_arm(nid as i64, arm_body));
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

fn emit_kenter_node(
    ctx: &mut KernelLowerer<'_>,
    shape: &RecShapeGraph,
    nid: usize,
    snode: &ShapeNode,
    ssyms: StepSyms,
    cb_syms: &[SymId],
    span: Span,
) -> TermId {
    let (step_sym, wr_sym, r_sym, _, val_sym, _) = ssyms;
    let unit = ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span);
    let wr = kvar(wr_sym, span, ctx);
    let res = kvar(r_sym, span, ctx);
    let val = kvar(val_sym, span, ctx);
    match snode {
        ShapeNode::PassThrough => {
            let r1 = kprim(Prim::ArrayPush, vec![res, val], span, ctx);
            tail_step(step_sym, wr, r1, span, ctx)
        }
        ShapeNode::MemberRef(m) => {
            let root_m = shape.members.get(*m as usize).map_or(0, |ms| ms.root_node);
            let mut w = wr;
            if shape.is_fold {
                w = kpush_frame(w, OP_APPLY_ALG, i64::from(*m), unit, unit, span, ctx);
            }
            w = kpush_frame(w, OP_ENTER, i64::from(root_m), val, unit, span, ctx);
            tail_step(step_sym, w, res, span, ctx)
        }
        ShapeNode::MappedParam(idx) => {
            let cb_s = cb_syms.get(*idx).copied().unwrap_or(val_sym);
            let out_s = ctx.fresh_sym();
            let callee = kvar(cb_s, span, ctx);
            let app = ctx.arena.alloc_spanned(
                Term::App {
                    callee,
                    args: vec![val],
                },
                span,
            );
            let r1 = kprim(
                Prim::ArrayPush,
                vec![res, kvar(out_s, span, ctx)],
                span,
                ctx,
            );
            let mut cont = tail_step(step_sym, wr, r1, span, ctx);
            if let Some(Some(chk)) = shape.mapper_aborts.get(*idx) {
                cont = wrap_kabort_check(ctx, out_s, chk, cont, span);
            }
            klet(out_s, app, cont, span, ctx)
        }
        ShapeNode::Atom { tag, slots } => emit_kenter_atom(ctx, nid, *tag, slots, ssyms, span),
        ShapeNode::Tuple { elems } => {
            let mut w = kpush_frame(wr, OP_REBUILD, nid as i64, unit, unit, span, ctx);
            for (j, &eid) in elems.iter().enumerate().rev() {
                let ej = ktuple_get(val, j, span, ctx);
                w = kpush_frame(w, OP_ENTER, i64::from(eid), ej, unit, span, ctx);
            }
            tail_step(step_sym, w, res, span, ctx)
        }
        ShapeNode::Record { fields } => {
            let mut w = kpush_frame(wr, OP_REBUILD, nid as i64, unit, unit, span, ctx);
            for &(fname, fid) in fields.iter().rev() {
                let fv = ctx.arena.alloc_spanned(
                    Term::Field {
                        target: val,
                        field: fname,
                    },
                    span,
                );
                w = kpush_frame(w, OP_ENTER, i64::from(fid), fv, unit, span, ctx);
            }
            tail_step(step_sym, w, res, span, ctx)
        }
        ShapeNode::Array { elem } => emit_kenter_array(ctx, *elem, ssyms, span),
        ShapeNode::MapVal { val: vnode } => emit_kenter_map(ctx, *vnode, ssyms, span),
        ShapeNode::Union { arms } => emit_kenter_union(ctx, arms, ssyms, span),
    }
}

fn emit_kenter_atom(
    ctx: &mut KernelLowerer<'_>,
    nid: usize,
    tag: SymId,
    slots: &[u32],
    ssyms: StepSyms,
    span: Span,
) -> TermId {
    let (step_sym, wr_sym, r_sym, _, val_sym, _) = ssyms;
    let wr = kvar(wr_sym, span, ctx);
    let res = kvar(r_sym, span, ctx);
    let val = kvar(val_sym, span, ctx);
    if slots.is_empty() {
        let r1 = kprim(Prim::ArrayPush, vec![res, val], span, ctx);
        return tail_step(step_sym, wr, r1, span, ctx);
    }
    let unit = ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span);
    let psyms: Vec<SymId> = slots.iter().map(|_| ctx.fresh_sym()).collect();
    let mut w = kpush_frame(wr, OP_REBUILD, nid as i64, unit, unit, span, ctx);
    for (&sid, &ps) in slots.iter().zip(psyms.iter()).rev() {
        let pv = kvar(ps, span, ctx);
        w = kpush_frame(w, OP_ENTER, i64::from(sid), pv, unit, span, ctx);
    }
    let body = tail_step(step_sym, w, res, span, ctx);
    let payload_pat = if psyms.len() == 1 {
        vec![KPattern::Bind(psyms[0])]
    } else {
        vec![KPattern::Tuple(
            psyms.into_iter().map(KPattern::Bind).collect(),
        )]
    };
    ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: val,
            arms: vec![KMatchArm {
                pattern: KPattern::Atom {
                    name: tag,
                    payload: payload_pat,
                },
                body,
            }],
        },
        span,
    )
}
