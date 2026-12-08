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
        GenFrameKind::FinishPostThetaBareExpr(fr) => {
            super::finish_ops::finish_post_theta_bare_expr(
                ctx,
                *fr,
                vals,
                &mut gen_state.facet_slots,
            );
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

#[cfg(test)]
mod tests {
    use zed_hash::FastHashMap;
    use zed_intern::{Interner, SymId};
    use zed_span::{FileId, Span};
    use zed_syntax::ast::{
        AstArena, BinOp, BindTarget, CallArg, Decl, Expr, ExprId, ForGen, Param, PushTarget,
        RecordField, Stmt, StmtId,
    };

    use crate::elab::lower_gen::finish_ops::{BareEvalSite, classify_bare_eval_site};
    use crate::elab::lower_gen_parse::parse_loop_body_ast;
    use crate::gen_check::checkpoint::BreakCheckpointPlan;
    use crate::gen_check::presburger::{StepCountKind, StepCountPlan};
    use crate::gen_check::{GenLoopPlan, StepLocalPlan};
    use crate::{CheckConfig, check_module_source_with_config};

    fn blk(a: &mut AstArena, stmts: Vec<StmtId>, tail: Option<ExprId>, sp: Span) -> ExprId {
        a.alloc_expr(Expr::Block { stmts, tail }, sp)
    }

    fn make_plan(t: &crate::env::TypedUnit, e: ExprId, syms: [SymId; 3]) -> GenLoopPlan {
        let [sym_w, sym_i, sym_x] = syms;
        GenLoopPlan {
            expr: e,
            is_loop: true,
            loop_name: Some(sym_w),
            step_var: Some(sym_i),
            gen_vars: Vec::new(),
            step_locals: vec![StepLocalPlan {
                name: sym_x,
                base_ty: t.arena.unit,
                frame_ty: t.arena.unit,
                result_ty: t.arena.unit,
                local: true,
                in_u1: false,
                key_only: true,
                parallel_fam_eligible: false,
            }],
            guards: Vec::new(),
            guard_atoms: t.arena.never,
            checkpoints: BreakCheckpointPlan::default(),
            step_count: StepCountPlan {
                kind: StepCountKind::RuntimeTested,
                has_upper_bound: false,
                may_be_zero: true,
                exact_const: None,
            },
            demanded_bound: None,
            frame_ty: t.arena.unit,
            result_ty: t.arena.unit,
        }
    }

    fn build_taint_stmts(a: &mut AstArena, lit0: ExprId, s: [SymId; 5], sp: Span) -> Vec<ExprId> {
        let [_, sym_x, sym_xp, _, sym_m] = s;
        let tgt = PushTarget {
            path: vec![sym_x],
            port: None,
            keys: Vec::new(),
        };
        let d_push = a.alloc_decl(
            Decl::Push {
                target: tgt.clone(),
                value: lit0,
            },
            sp,
        );
        let d_pbind = a.alloc_decl(
            Decl::Bind {
                local: false,
                targets: vec![BindTarget::Name(sym_xp)],
                ty: None,
                value: lit0,
            },
            sp,
        );
        let mk_bind = |name, value| Stmt::Bind {
            local: false,
            targets: vec![BindTarget::Name(name)],
            ty: None,
            value,
        };
        let s_brk = a.alloc_stmt(Stmt::Break, sp);
        let brk_blk = blk(a, vec![s_brk], Some(lit0), sp);
        let add_brk = a.alloc_expr(
            Expr::Binary {
                op: BinOp::Add,
                lhs: lit0,
                rhs: brk_blk,
            },
            sp,
        );
        let mut out = vec![brk_blk, add_brk];
        for st in [
            Stmt::Push {
                target: tgt,
                value: lit0,
            },
            Stmt::Decl(d_push),
            Stmt::Return(vec![lit0]),
            mk_bind(sym_xp, lit0),
            Stmt::Decl(d_pbind),
            mk_bind(sym_m, brk_blk),
        ] {
            let sid = a.alloc_stmt(st, sp);
            out.push(blk(a, vec![sid], Some(lit0), sp));
        }
        out
    }

    fn build_taint_cases(a: &mut AstArena, lit0: ExprId, s: [SymId; 5], sp: Span) -> Vec<ExprId> {
        let [sym_i, _, sym_xp, sym_w, sym_m] = s;
        let pun_arg = CallArg {
            label: Some(sym_i),
            value: None,
            span: sp,
        };
        let mut cases = build_taint_stmts(a, lit0, s, sp);
        cases.extend([
            a.alloc_expr(Expr::Name(sym_xp), sp),
            a.alloc_expr(Expr::Name(sym_w), sp),
            a.alloc_expr(Expr::Name(sym_i), sp),
            a.alloc_expr(
                Expr::MutMethodCall {
                    receiver: lit0,
                    method: sym_m,
                    args: Vec::new(),
                },
                sp,
            ),
            a.alloc_expr(
                Expr::Call {
                    callee: lit0,
                    args: vec![pun_arg],
                },
                sp,
            ),
            a.alloc_expr(
                Expr::WithFacet {
                    base: lit0,
                    facet: sym_m,
                    args: vec![pun_arg],
                },
                sp,
            ),
            a.alloc_expr(
                Expr::Record(vec![RecordField {
                    name: sym_i,
                    value: None,
                    span: sp,
                }]),
                sp,
            ),
        ]);
        cases
    }

    fn build_depth_cases(a: &mut AstArena, lit0: ExprId, s: [SymId; 5], sp: Span) -> [ExprId; 5] {
        let [_, _, sym_xp, _, sym_f] = s;
        let s_brk = a.alloc_stmt(Stmt::Break, sp);
        let s_ret = a.alloc_stmt(Stmt::Return(vec![lit0]), sp);
        let mc = a.alloc_expr(
            Expr::MutMethodCall {
                receiver: lit0,
                method: sym_f,
                args: Vec::new(),
            },
            sp,
        );
        let s_mc = a.alloc_stmt(Stmt::Expr(mc), sp);
        let e_xp = a.alloc_expr(Expr::Name(sym_xp), sp);
        let inner_body = blk(a, vec![s_brk, s_mc], Some(e_xp), sp);
        let inner_loop = a.alloc_expr(
            Expr::Loop {
                step_var: None,
                body: inner_body,
            },
            sp,
        );
        let mk_gen = |iter| ForGen {
            binders: vec![BindTarget::Name(sym_f)],
            iter,
            span: sp,
        };
        let for_ok = a.alloc_expr(
            Expr::For {
                gens: vec![mk_gen(lit0)],
                guard: Some(lit0),
                body: inner_body,
            },
            sp,
        );
        let brk_iter = blk(a, vec![s_brk], Some(lit0), sp);
        let for_brk = a.alloc_expr(
            Expr::For {
                gens: vec![mk_gen(brk_iter)],
                guard: None,
                body: lit0,
            },
            sp,
        );
        let ret_blk = blk(a, vec![s_ret], None, sp);
        let param = Param {
            positional: false,
            name: sym_f,
            ty: None,
            default: Some(lit0),
            span: sp,
        };
        let lam_ret = a.alloc_expr(
            Expr::Lambda {
                params: vec![param],
                body: ret_blk,
            },
            sp,
        );
        let d_fn = a.alloc_decl(
            Decl::Function {
                local: true,
                name: sym_f,
                params: vec![param],
                ret_ty: None,
                body: ret_blk,
                tests: Vec::new(),
            },
            sp,
        );
        let s_fn = a.alloc_stmt(Stmt::Decl(d_fn), sp);
        let fn_ret = blk(a, vec![s_fn], Some(lit0), sp);
        [inner_loop, for_ok, lam_ret, fn_ret, for_brk]
    }

    #[test]
    fn classify_bare_eval_site_covers_all_step_only_and_depth_branches() {
        let mut interner = Interner::new();
        let (mut p, r, mut t) = check_module_source_with_config(
            FileId(0),
            "main() -> int = 0;\n",
            &mut interner,
            CheckConfig::DOT_ASSIGN,
        );
        let sp = Span::synthetic();
        let syms = ["i", "x", "x'", "w", "push"].map(|s| interner.intern(s));
        let lit0 = p.arena.alloc_expr(Expr::Int(interner.intern("0")), sp);
        let empty = blk(&mut p.arena, Vec::new(), None, sp);
        let plan = make_plan(&t, empty, [syms[3], syms[0], syms[1]]);
        let parsed = parse_loop_body_ast(&p.arena, &interner, &plan, empty);
        let defs = FastHashMap::default();
        let mut taints = build_taint_cases(&mut p.arena, lit0, syms, sp);
        let e_eff = p.arena.alloc_expr(Expr::Int(interner.intern("7")), sp);
        t.effects.expr_effects.insert(
            e_eff.0,
            crate::effects::ExternalEffects {
                reads_external: true,
                writes_external: false,
            },
        );
        taints.push(e_eff);
        let [inner_loop, for_ok, lam_ret, fn_ret, for_brk] =
            build_depth_cases(&mut p.arena, lit0, syms, sp);
        taints.push(for_brk);
        let site =
            |e| classify_bare_eval_site(&p.arena, &r, &t, &interner, &defs, &plan, &parsed, sp, e);
        for ok_e in [lit0, inner_loop, for_ok, lam_ret, fn_ret] {
            assert_eq!(site(ok_e), BareEvalSite::PostTheta);
        }
        for bad_e in taints {
            assert_eq!(site(bad_e), BareEvalSite::PerStepPostCommit);
        }
    }
}
