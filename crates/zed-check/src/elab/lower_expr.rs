//! Iterative typed-AST to canonical RVSDG [`ZirModule`] lowering driver (`R1-07b`).

use zed_ds::DenseMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, DeclId, ExprId, UnaryOp};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm as ZirElseArm, FuncId, NodeId, ParamSpec, PrimOp,
    RegionId, RegionKind, ValueId, ZirError, ZirModule, ZirType,
};

use crate::elab::ElabError;
use crate::elab::block_plan::{BlockEnding, plan_block};
use crate::elab::lower_expr_call::{bind_targets, eval_arg_source, finish_call};
use crate::elab::lower_expr_ctrl::step_control_flow;
use crate::elab::lower_expr_decl::{lower_registered_decls, register_top_decls};
use crate::elab::lower_expr_enter::{enter_expr, exec_stmt, finish_is};
use crate::elab::lower_expr_record::run_record_step;
use crate::elab::lower_expr_step::{LowerStep, ScopeMark, ZirLowerer, drain_vals, pop_val};
use crate::elab::lower_gen::{GenLowerState, drain_gen_frames, try_enter_gen_expr};
use crate::elab::lower_gen_break::expr_frames_demand_mode;
use crate::env::TypedUnit;

/// Lowers a typechecked compilation unit into a canonical RVSDG [`ZirModule`],
/// returning `(module, def_id_to_func_id)`.
pub fn lower_unit_to_zir(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
) -> Result<(ZirModule, DenseMap<DefId, FuncId>), ElabError> {
    let mut ctx = ZirLowerer::new(ast, resolved, typed, interner);
    register_top_decls(&mut ctx, top_decls)?;
    lower_registered_decls(&mut ctx, top_decls)?;
    ctx.take_err()?;
    Ok(ctx.finish())
}

pub(crate) fn lower_expr_iter(
    ctx: &mut ZirLowerer<'_>,
    root: ExprId,
) -> Result<ValueId, ElabError> {
    let mut work = vec![LowerStep::EnterExpr(root)];
    let mut vals: Vec<ValueId> = Vec::new();
    let mut gen_state = GenLowerState::new(expr_frames_demand_mode(ctx.ast, ctx.interner, root));
    while let Some(step) = work.pop() {
        if let LowerStep::EnterExpr(eid) = step
            && try_enter_gen_expr(ctx, eid, &mut work, &mut gen_state)
        {
            drain_gen_frames(ctx, &mut work, &mut vals, &mut gen_state);
            continue;
        }
        run_step(ctx, step, &mut work, &mut vals)?;
        drain_gen_frames(ctx, &mut work, &mut vals, &mut gen_state);
    }
    ctx.take_err()?;
    Ok(pop_val(&mut vals))
}

fn run_step(
    ctx: &mut ZirLowerer<'_>,
    step: LowerStep,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    match step {
        LowerStep::EnterExpr(eid) => enter_expr(ctx, eid, work, vals),
        LowerStep::EvalArg(src) => eval_arg_source(ctx, src, work, vals),
        LowerStep::PopNonTail => {
            ctx.non_tail_depth = ctx.non_tail_depth.saturating_sub(1);
            Ok(())
        }
        LowerStep::FinishUnary { op, fact, span } => finish_unary(ctx, op, fact, span, vals),
        LowerStep::FinishBinary { op, fact, span } => finish_binary(ctx, op, fact, span, vals),
        LowerStep::FinishTuple { .. }
        | LowerStep::FinishArray { .. }
        | LowerStep::EnterBlock { .. }
        | LowerStep::PopDiscard => run_value_or_block_step(ctx, step, work, vals),
        LowerStep::FinishIs {
            negated,
            atom_tag,
            const_bool,
            fact,
            span,
        } => finish_is(ctx, negated, atom_tag, const_bool, fact, span, vals),
        LowerStep::FinishTopBind {
            def_id,
            tuple_slot,
            fact,
            span,
        } => finish_top_bind(ctx, def_id, tuple_slot, fact, span, vals),
        LowerStep::FinishCall {
            call_id,
            kind,
            arg_count,
            ret_fact,
            span,
        } => finish_call(ctx, call_id, kind, arg_count, ret_fact, span, vals),
        LowerStep::ExecStmt(sid) => exec_stmt(ctx, sid, work),
        LowerStep::FinishBindStmt { targets, span } => {
            let val = pop_val(vals);
            bind_targets(ctx, &targets, val, span);
            Ok(())
        }
        LowerStep::BindLocalDef { def_id, name } => {
            let val = pop_val(vals);
            ctx.bind_local(def_id, Some(name), val);
            Ok(())
        }
        LowerStep::FinishLocalFunc(st) => {
            crate::elab::lower_local_decl::finish_zir_local_func(ctx, *st, vals)
        }
        LowerStep::FinishReturnStmt { count, fact, span } => {
            finish_return_stmt(ctx, count, fact, span, vals);
            Ok(())
        }
        LowerStep::FinishBlock {
            has_result,
            mark,
            span,
        } => {
            finish_block(ctx, has_result, mark, span, vals);
            Ok(())
        }
        LowerStep::Record(rs) => run_record_step(ctx, rs, work, vals),
        LowerStep::Coll(cs) => crate::elab::lower_expr_coll::run_coll_step(ctx, cs, vals),
        LowerStep::Remap(rs) => crate::elab::lower_remap::run_remap_step(ctx, *rs, vals),
        LowerStep::R3(r3) => crate::elab::lower_r3_ops::run_r3_step(ctx, *r3, vals),
        LowerStep::FinishStringInterp(st) => {
            crate::elab::lower_interp::finish_zir_string_interp(ctx, st, vals)
        }
        other => step_control_flow(ctx, other, work, vals),
    }
}

fn run_value_or_block_step(
    ctx: &mut ZirLowerer<'_>,
    step: LowerStep,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    match step {
        LowerStep::FinishTuple { count, fact, span } => {
            let items = drain_vals(vals, count);
            let v = ctx.emit_prim(ctx.cur_region, PrimOp::TupleMake, &items, fact, span);
            vals.push(v);
        }
        LowerStep::FinishArray { count, fact, span } => {
            let items = drain_vals(vals, count);
            let v = ctx.emit_prim(ctx.cur_region, PrimOp::ArrayMake, &items, fact, span);
            vals.push(v);
        }
        LowerStep::EnterBlock {
            stmts,
            tail,
            prefix_discard,
            fact,
            span,
        } => {
            let plan = plan_block(ctx.ast, &stmts, tail, span);
            let mark = ctx.mark_scope();
            ctx.block_returns.push(None);
            let has_result = matches!(
                plan.ending,
                BlockEnding::Tail(Some(_)) | BlockEnding::GuardIf { .. }
            );
            work.push(LowerStep::FinishBlock {
                has_result,
                mark,
                span,
            });
            match plan.ending {
                BlockEnding::Tail(Some(t)) => work.push(LowerStep::EnterExpr(t)),
                BlockEnding::Tail(None) => {}
                BlockEnding::DirectReturn(sid) => work.push(LowerStep::ExecStmt(sid)),
                BlockEnding::GuardIf {
                    cond,
                    then_spec,
                    else_spec,
                    span: ispan,
                } => {
                    work.push(LowerStep::AfterIfCond {
                        then_br: then_spec,
                        else_br: else_spec,
                        fact,
                        span: ispan,
                    });
                    work.push(LowerStep::PopNonTail);
                    ctx.non_tail_depth += 1;
                    work.push(LowerStep::EnterExpr(cond));
                }
            }
            for &sid in plan.prefix_stmts.iter().rev() {
                work.push(LowerStep::ExecStmt(sid));
            }
            if let Some(pe) = prefix_discard {
                work.push(LowerStep::PopDiscard);
                work.push(LowerStep::PopNonTail);
                ctx.non_tail_depth += 1;
                work.push(LowerStep::EnterExpr(pe));
            }
        }
        LowerStep::PopDiscard => {
            let _ = vals.pop();
        }
        _ => {}
    }
    Ok(())
}

fn finish_unary(
    ctx: &mut ZirLowerer<'_>,
    op: UnaryOp,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let operand = pop_val(vals);
    let prim = match op {
        UnaryOp::Neg => PrimOp::Neg,
        UnaryOp::Not => PrimOp::Not,
    };
    let v = ctx.emit_prim(ctx.cur_region, prim, &[operand], fact, span);
    vals.push(v);
    Ok(())
}

fn finish_binary(
    ctx: &mut ZirLowerer<'_>,
    op: BinOp,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let rhs = pop_val(vals);
    let lhs = pop_val(vals);
    let v = ctx.emit_prim(ctx.cur_region, binop_to_prim(op), &[lhs, rhs], fact, span);
    vals.push(v);
    Ok(())
}

fn finish_top_bind(
    ctx: &mut ZirLowerer<'_>,
    def_id: DefId,
    tuple_slot: Option<u32>,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let raw = pop_val(vals);
    let v = match tuple_slot {
        Some(idx) => ctx.emit_prim(ctx.cur_region, PrimOp::TupleGet(idx), &[raw], fact, span),
        None => raw,
    };
    ctx.bind_local(def_id, None, v);
    vals.push(v);
    Ok(())
}

fn finish_return_stmt(
    ctx: &mut ZirLowerer<'_>,
    count: usize,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) {
    let ret_val = match count {
        0 => ctx.emit_const(
            ctx.cur_region,
            ConstVal::Unit,
            EdgeFact::typed(ZirType::Unit),
            span,
        ),
        1 => pop_val(vals),
        n => {
            let items = drain_vals(vals, n);
            ctx.emit_prim(ctx.cur_region, PrimOp::TupleMake, &items, fact, span)
        }
    };
    ctx.emit_return(ctx.cur_region, &[ret_val], span);
    if let Some(slot) = ctx.block_returns.last_mut()
        && slot.is_none()
    {
        *slot = Some(ret_val);
    }
}

fn finish_block(
    ctx: &mut ZirLowerer<'_>,
    has_tail: bool,
    mark: ScopeMark,
    span: Span,
    vals: &mut Vec<ValueId>,
) {
    let tail_val = if has_tail { vals.pop() } else { None };
    let early = ctx.block_returns.pop().flatten();
    let res = early.or(tail_val).unwrap_or_else(|| {
        ctx.emit_const(
            ctx.cur_region,
            ConstVal::Unit,
            EdgeFact::typed(ZirType::Unit),
            span,
        )
    });
    ctx.rollback_scope(mark);
    vals.push(res);
}

const fn binop_to_prim(op: BinOp) -> PrimOp {
    match op {
        BinOp::Add | BinOp::Concat => PrimOp::Add,
        BinOp::Sub => PrimOp::Sub,
        BinOp::Mul => PrimOp::Mul,
        BinOp::Div | BinOp::IntDiv => PrimOp::Div,
        BinOp::Mod => PrimOp::Mod,
        BinOp::Pow => PrimOp::Pow,
        BinOp::Eq => PrimOp::Eq,
        BinOp::Ne => PrimOp::Ne,
        BinOp::Lt => PrimOp::Lt,
        BinOp::Le => PrimOp::Le,
        BinOp::Gt => PrimOp::Gt,
        BinOp::Ge => PrimOp::Ge,
        _ => PrimOp::Eq,
    }
}

impl ZirLowerer<'_> {
    pub(crate) fn try_zir<T>(&mut self, res: Result<T, ZirError>, fallback: T) -> T {
        match res {
            Ok(v) => v,
            Err(e) => {
                if self.first_err.is_none() {
                    self.first_err = Some(ElabError::from(e));
                }
                fallback
            }
        }
    }

    pub(crate) fn take_err(&mut self) -> Result<(), ElabError> {
        match self.first_err.take() {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }

    pub(crate) fn emit_const(
        &mut self,
        region: RegionId,
        val: ConstVal,
        fact: EdgeFact,
        span: Span,
    ) -> ValueId {
        let res = self.builder.emit_const(region, val, fact, span);
        self.try_zir(res, (NodeId(0), ValueId(0))).1
    }

    pub(crate) fn emit_prim(
        &mut self,
        region: RegionId,
        op: PrimOp,
        args: &[ValueId],
        fact: EdgeFact,
        span: Span,
    ) -> ValueId {
        let res = self.builder.emit_prim(region, op, args, fact, span);
        self.try_zir(res, (NodeId(0), ValueId(0))).1
    }

    pub(crate) fn create_region(
        &mut self,
        kind: RegionKind,
        params: &[ParamSpec],
    ) -> (RegionId, Vec<ValueId>) {
        let res = self.builder.create_region(kind, params);
        self.try_zir(res, (RegionId(0), Vec::new()))
    }

    pub(crate) fn set_region_results(&mut self, region: RegionId, results: &[ValueId]) {
        let res = self.builder.set_region_results(region, results);
        self.try_zir(res, ());
    }

    pub(crate) fn emit_return(&mut self, region: RegionId, values: &[ValueId], span: Span) {
        let res = self.builder.emit_return(region, values, span);
        self.try_zir(res, NodeId(0));
    }

    pub(crate) fn add_function(
        &mut self,
        name: SymId,
        body: RegionId,
        exported: bool,
        span: Span,
    ) -> FuncId {
        let res = self.builder.add_function(name, body, exported, span);
        self.try_zir(res, FuncId(0))
    }

    pub(crate) fn emit_gamma(
        &mut self,
        region: RegionId,
        pred: ValueId,
        inputs: &[ValueId],
        branches: &[RegionId],
        out_fact: &EdgeFact,
        span: Span,
    ) -> ValueId {
        let res = self.builder.emit_gamma(
            region,
            pred,
            inputs,
            branches,
            std::slice::from_ref(out_fact),
            span,
        );
        self.try_zir(res, (NodeId(0), Vec::new()))
            .1
            .first()
            .copied()
            .unwrap_or(ValueId(0))
    }

    pub(crate) fn emit_apply(
        &mut self,
        region: RegionId,
        target: ApplyTarget,
        inputs: &[ValueId],
        out_fact: &EdgeFact,
        span: Span,
    ) -> ValueId {
        let res =
            self.builder
                .emit_apply(region, target, inputs, std::slice::from_ref(out_fact), span);
        self.try_zir(res, (NodeId(0), Vec::new()))
            .1
            .first()
            .copied()
            .unwrap_or(ValueId(0))
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "thin wrapper mirroring ModuleBuilder::emit_lambda"
    )]
    pub(crate) fn emit_lambda(
        &mut self,
        region: RegionId,
        body: RegionId,
        param_count: u32,
        result_count: u32,
        captures: &[ValueId],
        fact: EdgeFact,
        span: Span,
    ) -> ValueId {
        let res = self.builder.emit_lambda(
            region,
            body,
            param_count,
            result_count,
            captures,
            fact,
            span,
        );
        self.try_zir(res, (NodeId(0), ValueId(0))).1
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "thin wrapper mirroring ModuleBuilder::emit_else_handle"
    )]
    pub(crate) fn emit_else_handle(
        &mut self,
        region: RegionId,
        body: RegionId,
        arms: &[ZirElseArm],
        default_arm: Option<RegionId>,
        inputs: &[ValueId],
        out_fact: &EdgeFact,
        span: Span,
    ) -> ValueId {
        let res = self.builder.emit_else_handle(
            region,
            body,
            arms,
            default_arm,
            inputs,
            std::slice::from_ref(out_fact),
            span,
        );
        self.try_zir(res, (NodeId(0), Vec::new()))
            .1
            .first()
            .copied()
            .unwrap_or(ValueId(0))
    }
}
