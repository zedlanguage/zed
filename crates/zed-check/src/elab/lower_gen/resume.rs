//! Frame continuation dispatcher and `::len` / `::frames` facet read emitter
//! backing [`super`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, PrimOp, ValueId, ZirType};

use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, pop_val};
use crate::elab::lower_gen_body::advance_loop_theta;
use crate::elab::lower_gen_break::emit_bound_frames_map;
use crate::elab::lower_gen_for::advance_for_theta;
use crate::elab::lower_gen_loop_ops::{after_loop_pre_while, step_loop_init_eval};

use super::lookback::{emit_oob_map_index, emit_self_lookback_field};
use super::lookback_inline::{
    emit_self_lookback_frame, finish_inline_loop_call, finish_inline_loop_call_args,
};
use super::{GenFrameKind, GenLowerFrame, GenLowerState};

pub(super) fn resume_gen_frame(
    ctx: &mut ZirLowerer<'_>,
    frame: GenLowerFrame,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
    gen_state: &mut GenLowerState,
) {
    match frame.kind {
        GenFrameKind::StepLoopInit(st) => {
            step_loop_init_eval(ctx, *st, work, vals, gen_state);
        }
        GenFrameKind::AfterLoopPreWhile(st) => {
            after_loop_pre_while(ctx, *st, work, vals, gen_state);
        }
        GenFrameKind::AdvanceLoopTheta(st) => {
            advance_loop_theta(ctx, *st, work, vals, gen_state);
        }
        GenFrameKind::AdvanceFor(st) => {
            advance_for_theta(ctx, *st, work, vals, &mut gen_state.frames);
        }
        GenFrameKind::FinishReadFacet { facet, fact, span } => {
            let recv = pop_val(vals);
            let out = emit_read_facet(ctx, recv, facet, *fact, span, &gen_state.facet_slots);
            vals.push(out);
        }
        GenFrameKind::FinishWithBound { span } => {
            let k_val = pop_val(vals);
            let base_val = pop_val(vals);
            let map_f = EdgeFact::typed(ZirType::Map(
                Box::new(ZirType::Int),
                Box::new(ZirType::Unknown),
            ));
            let out = emit_bound_frames_map(ctx, ctx.cur_region, base_val, k_val, &map_f, span);
            vals.push(out);
        }
        other => resume_gen_aux_frame(ctx, other, work, vals, gen_state),
    }
}

fn resume_gen_aux_frame(
    ctx: &mut ZirLowerer<'_>,
    kind: GenFrameKind,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
    gen_state: &mut GenLowerState,
) {
    match kind {
        GenFrameKind::FinishSelfLookbackField {
            loop_name,
            gv_idx,
            field,
            fact,
            span,
        } => {
            let idx_val = pop_val(vals);
            let out = emit_self_lookback_field(
                ctx,
                loop_name,
                gv_idx,
                field,
                idx_val,
                *fact,
                span,
                &gen_state.active_loops,
            );
            vals.push(out);
        }
        GenFrameKind::FinishSelfLookbackFrame {
            loop_name,
            fact,
            span,
        } => {
            let idx_val = pop_val(vals);
            let out = emit_self_lookback_frame(
                ctx,
                loop_name,
                idx_val,
                *fact,
                span,
                &gen_state.active_loops,
            );
            vals.push(out);
        }
        GenFrameKind::FinishOobMapIndex { fact, span } => {
            let idx_val = pop_val(vals);
            let recv_val = pop_val(vals);
            let out = emit_oob_map_index(ctx, recv_val, idx_val, *fact, span);
            vals.push(out);
        }
        other => resume_gen_call_frame(ctx, other, work, vals, gen_state),
    }
}

fn resume_gen_call_frame(
    ctx: &mut ZirLowerer<'_>,
    kind: GenFrameKind,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
    gen_state: &mut GenLowerState,
) {
    match kind {
        GenFrameKind::AfterInlineLoopCallArgs {
            call_id,
            callee_def,
            loop_eid,
            arg_count,
            ret_fact,
            span,
        } => {
            finish_inline_loop_call_args(
                ctx, call_id, callee_def, loop_eid, arg_count, *ret_fact, span, work, vals,
                gen_state,
            );
        }
        GenFrameKind::FinishInlineLoopCall {
            parent_reg,
            ok_br,
            guard_frames,
            mark,
            saved_this,
            ret_fact,
            span,
        } => {
            finish_inline_loop_call(
                ctx,
                parent_reg,
                ok_br,
                guard_frames,
                mark,
                saved_this,
                *ret_fact,
                span,
                vals,
                &mut gen_state.facet_slots,
            );
        }
        GenFrameKind::FinishRecFoldOrMap {
            call_id,
            method,
            arg_count,
            ret_fact,
            span,
        } => {
            if let Err(e) = super::rec_zir::finish_zir_rec_fold_or_map(
                ctx, call_id, method, arg_count, *ret_fact, span, vals,
            ) {
                let _ = ctx.first_err.get_or_insert(e);
            }
        }
        _ => {}
    }
}

fn emit_read_facet(
    ctx: &mut ZirLowerer<'_>,
    recv: ValueId,
    facet: SymId,
    fact: EdgeFact,
    span: Span,
    facet_slots: &FastHashMap<ValueId, (ValueId, Option<ValueId>)>,
) -> ValueId {
    let facet_name = ctx.interner.resolve(facet).unwrap_or("");
    match facet_name {
        "len" => {
            if let Some(&(steps_v, _)) = facet_slots.get(&recv) {
                steps_v
            } else {
                ctx.emit_const(
                    ctx.cur_region,
                    ConstVal::Int(Int::from(0)),
                    EdgeFact::typed(ZirType::Int),
                    span,
                )
            }
        }
        "frames" => {
            if let Some(&(_, Some(frames_v))) = facet_slots.get(&recv) {
                frames_v
            } else {
                let map_f = EdgeFact::typed(ZirType::Map(
                    Box::new(ZirType::Int),
                    Box::new(ZirType::Unknown),
                ));
                ctx.emit_prim(ctx.cur_region, PrimOp::MapMake, &[], map_f, span)
            }
        }
        _ => ctx.emit_prim(
            ctx.cur_region,
            PrimOp::RecordGet(facet),
            &[recv],
            fact,
            span,
        ),
    }
}
