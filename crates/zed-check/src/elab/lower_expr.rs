//! Iterative typed-AST to canonical RVSDG [`zed_zir::ZirModule`] lowering driver (`R1-07b`).

use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{BinOp, ExprId, UnaryOp};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm as ZirElseArm, FuncId, NodeId, ParamSpec, PrimOp,
    RegionId, RegionKind, ValueId, ZirError, ZirType,
};

use crate::elab::ElabError;
use crate::elab::block_elab::finish_zir_block;
use crate::elab::lower_discard::{enter_zir_block, run_discard_guard_step};
use crate::elab::lower_expr_call::{eval_arg_source, finish_call};
use crate::elab::lower_expr_ctrl::step_control_flow;
use crate::elab::lower_expr_enter::{enter_expr, exec_stmt};
use crate::elab::lower_expr_record::run_record_step;
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, drain_vals, pop_val};
use crate::elab::lower_expr_with::finish_must_consume;
use crate::elab::lower_gen::{GenLowerState, drain_gen_frames, try_enter_gen_expr};
use crate::elab::lower_gen_break::expr_frames_demand_mode;
use crate::elab::lower_interp::finish_zir_string_interp;
use crate::elab::lower_is::finish_is;
use crate::elab::lower_local_decl::finish_zir_local_func;
use crate::elab::lower_par_bool::step_zir_par_bool;
use crate::elab::lower_r3_ops::run_r3_step;
use crate::elab::lower_reduce::run_zir_reduce;
use crate::elab::lower_remap::run_remap_step;
use crate::elab::lower_unit_rw::intercept;

pub use crate::elab::lower_expr_with::lower_unit_to_zir;

pub(crate) fn lower_expr_iter(
    ctx: &mut ZirLowerer<'_>,
    root: ExprId,
) -> Result<ValueId, ElabError> {
    let mut work = vec![LowerStep::EnterExpr(root)];
    let mut vals: Vec<ValueId> = Vec::new();
    let mut gen_state = GenLowerState::new(expr_frames_demand_mode(ctx.ast, ctx.interner, root));
    while let Some(step) = work.pop() {
        let Some(step) = intercept(ctx, step, &mut work, &mut vals)? else {
            continue;
        };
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
        LowerStep::FinishUnary { .. }
        | LowerStep::FinishBinary { .. }
        | LowerStep::FinishIs { .. }
        | LowerStep::FinishTopBind { .. }
        | LowerStep::FinishTuple { .. }
        | LowerStep::FinishArray { .. }
        | LowerStep::EnterBlock { .. }
        | LowerStep::FinishBlock { .. }
        | LowerStep::FinishDenseFamilyRead { .. }
        | LowerStep::PopDiscard => run_value_or_block_step(ctx, step, work, vals),
        LowerStep::FinishCall {
            call_id,
            kind,
            arg_count,
            ret_fact,
            span,
        } => finish_call(ctx, call_id, kind, arg_count, ret_fact, span, vals),
        LowerStep::CallArgs(st) => {
            crate::elab::lower_call_args::step_zir_call_args(ctx, *st, work, vals)
        }
        LowerStep::ExecStmt(sid) => exec_stmt(ctx, sid, work, vals),
        LowerStep::FinishBindStmt { targets, span } => {
            let val = pop_val(vals);
            crate::elab::block_elab::destruct::bind_block_targets(ctx, &targets, val, span);
            Ok(())
        }
        LowerStep::BindLocalDef { def_id, name } => {
            let val = pop_val(vals);
            ctx.bind_local(def_id, Some(name), val);
            Ok(())
        }
        LowerStep::FinishLocalFunc(st) => finish_zir_local_func(ctx, *st, vals),
        LowerStep::FinishReturnStmt { count, fact, span } => {
            finish_return_stmt(ctx, count, fact, span, vals);
            Ok(())
        }
        LowerStep::FinishPortPush(port, span) => {
            crate::elab::block_elab::stdio_push::finish_zir_port_push(ctx, port, span, vals);
            Ok(())
        }
        LowerStep::Record(rs) => run_record_step(ctx, rs, work, vals),
        LowerStep::Coll(cs) => crate::elab::lower_expr_coll::run_coll_step(ctx, cs, vals),
        LowerStep::Remap(rs) => run_remap_step(ctx, *rs, vals),
        LowerStep::R3(r3) => run_r3_step(ctx, *r3, vals),
        LowerStep::Stream(st) => crate::elab::lower_stream::run_stream_step(ctx, *st, vals),
        LowerStep::R7(r7) => crate::elab::lower_r7_wire::run_r7_zir_step(ctx, *r7, vals),
        LowerStep::Reduce(st) => run_zir_reduce(ctx, *st, vals),
        LowerStep::FinishStringInterp(st) => finish_zir_string_interp(ctx, st, vals),
        LowerStep::DiscardGuard(dg) => run_discard_guard_step(ctx, *dg, work, vals),
        LowerStep::FinishMustConsume(tag, span) => finish_must_consume(ctx, tag, span, vals),
        LowerStep::ParBool(st) => step_zir_par_bool(ctx, *st, work, vals),
        LowerStep::MutMethod(st) => {
            crate::elab::lower_mut_method::step_zir_mut_method(ctx, *st, work, vals)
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
        LowerStep::FinishUnary { op, fact, span } => {
            return finish_unary(ctx, op, fact, span, vals);
        }
        LowerStep::FinishBinary { op, fact, span } => {
            return finish_binary(ctx, op, fact, span, vals);
        }
        LowerStep::FinishIs {
            negated,
            kind,
            fact,
            span,
        } => return finish_is(ctx, negated, kind, fact, span, vals),
        LowerStep::FinishTopBind {
            def_id,
            tuple_slot,
            fact,
            span,
        } => return finish_top_bind(ctx, def_id, tuple_slot, fact, span, vals),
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
        } => enter_zir_block(ctx, stmts, tail, prefix_discard, fact, span, work)?,
        LowerStep::FinishBlock {
            block_expr,
            has_result,
            fact,
            mark,
            span,
        } => finish_zir_block(ctx, block_expr, has_result, fact, mark, span, vals),
        LowerStep::PopDiscard => {
            let _ = vals.pop();
        }
        LowerStep::FinishDenseFamilyRead { mode, fact, span } => {
            crate::elab::lower_local_decl::finish_dense_family_read(ctx, mode, fact, span, vals);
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
    let prim = binop_to_prim(op, span)?;
    let v = ctx.emit_prim(ctx.cur_region, prim, &[lhs, rhs], fact, span);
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

pub(crate) fn binop_to_prim(op: BinOp, span: Span) -> Result<PrimOp, ElabError> {
    match op {
        BinOp::Add | BinOp::Concat => Ok(PrimOp::Add),
        BinOp::Sub => Ok(PrimOp::Sub),
        BinOp::Mul => Ok(PrimOp::Mul),
        BinOp::Div | BinOp::IntDiv => Ok(PrimOp::Div),
        BinOp::Mod => Ok(PrimOp::Mod),
        BinOp::Pow => Ok(PrimOp::Pow),
        BinOp::Eq => Ok(PrimOp::Eq),
        BinOp::Ne => Ok(PrimOp::Ne),
        BinOp::Lt => Ok(PrimOp::Lt),
        BinOp::Le => Ok(PrimOp::Le),
        BinOp::Gt => Ok(PrimOp::Gt),
        BinOp::Ge => Ok(PrimOp::Ge),
        BinOp::Or | BinOp::And | BinOp::In | BinOp::NotIn | BinOp::Reduce => {
            Err(ElabError::UnsupportedExpr {
                kind: op.as_str(),
                span,
            })
        }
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
        let widened = crate::elab::block_elab::destruct::resolve_gamma_out_fact(
            self.builder.module(),
            branches,
            out_fact,
        );
        let eff = widened.as_ref().unwrap_or(out_fact);
        let res = self.builder.emit_gamma(
            region,
            pred,
            inputs,
            branches,
            std::slice::from_ref(eff),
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elab::kernel_bridge_step::binop_to_kprim;
    use zed_kernel::Prim;

    #[test]
    fn binop_prim_helpers_reject_non_primitive_ops_exhaustively() {
        let sp = Span::synthetic();
        for op in [
            BinOp::Or,
            BinOp::And,
            BinOp::In,
            BinOp::NotIn,
            BinOp::Reduce,
        ] {
            assert!(matches!(
                binop_to_prim(op, sp),
                Err(ElabError::UnsupportedExpr { kind, .. }) if kind == op.as_str()
            ));
            assert!(matches!(
                binop_to_kprim(op, false, sp),
                Err(ElabError::UnsupportedExpr { kind, .. }) if kind == op.as_str()
            ));
        }
        assert_eq!(binop_to_prim(BinOp::Concat, sp), Ok(PrimOp::Add));
        assert_eq!(binop_to_kprim(BinOp::Div, true, sp), Ok(Prim::FDiv));
        assert_eq!(binop_to_kprim(BinOp::Div, false, sp), Ok(Prim::Div));
        assert_eq!(binop_to_kprim(BinOp::IntDiv, true, sp), Ok(Prim::Div));
        assert_eq!(binop_to_kprim(BinOp::Concat, false, sp), Ok(Prim::Concat));
    }
}
