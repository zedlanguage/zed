//! Strictly iterative `O(|AST|)` expression & statement worklist runner
//! backing [`super::ast_check`] (zero native call-stack recursion).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::shapes::{ShapeAxis, ShapeUnifier, SizeExpr, TensorShape};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, DeclId, ExprId, UnaryOp};

use crate::tensor::lower::SizeVarScope;
use crate::tensor::ops::{TensorCarrier, check_tensor_neg};
use crate::tensor::units::TensorType;
use crate::unit_check::UnitCheckEnv;

use super::E_LINALG_SHAPE_MISMATCH;
use super::ast_check::{AstLinalgCheckReport, AstLinalgType};
use super::ast_dispatch::{check_struct_ctor, dispatch_entrywise_binary, dispatch_linalg_call};
use super::ast_unify::ConstraintTracker;
use super::structure::{StructuredMatrixKind, closure_neg};

pub(super) enum EvalStep {
    Enter(ExprId),
    EnterDecl(DeclId),
    BindLocal {
        sym: SymId,
        ann: Option<AstLinalgType>,
    },
    DropValue,
    RestoreScope {
        undo_len: usize,
    },
    FinishBlock {
        has_tail: bool,
        undo_len: usize,
    },
    FinishIf {
        eid: ExprId,
        has_else: bool,
    },
    FinishBranchMerge {
        eid: ExprId,
        count: usize,
    },
    FinishUnary {
        eid: ExprId,
        op: UnaryOp,
        span: Span,
    },
    FinishBinary {
        eid: ExprId,
        op: BinOp,
        span: Span,
    },
    FinishDiscard {
        drop_count: usize,
        undo_len: Option<usize>,
    },
    FinishArray {
        eid: ExprId,
        count: usize,
        span: Span,
    },
    FinishCall {
        eid: ExprId,
        callee_name: String,
        arg_exprs: Vec<ExprId>,
        arg_names: Vec<Option<String>>,
        span: Span,
    },
}

pub(super) struct LinalgEvalCtx<'a> {
    pub(super) env: &'a mut UnitCheckEnv,
    pub(super) ast: &'a AstArena,
    pub(super) locals: &'a mut FastHashMap<SymId, AstLinalgType>,
    pub(super) scope_undo: Vec<(SymId, Option<AstLinalgType>)>,
    pub(super) unifier: &'a mut ShapeUnifier,
    pub(super) constraints: ConstraintTracker,
    pub(super) scope: &'a mut SizeVarScope,
    pub(super) interner: &'a mut Interner,
    pub(super) report: &'a mut AstLinalgCheckReport,
    pub(super) work: Vec<EvalStep>,
    pub(super) vals: Vec<Option<AstLinalgType>>,
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative evaluator borrows env, ast, locals, unifier, size scope, interner, and report"
)]
pub(super) fn eval_linalg_body_iter(
    env: &mut UnitCheckEnv,
    ast: &AstArena,
    root: ExprId,
    locals: &mut FastHashMap<SymId, AstLinalgType>,
    unifier: &mut ShapeUnifier,
    scope: &mut SizeVarScope,
    interner: &mut Interner,
    report: &mut AstLinalgCheckReport,
) -> Option<AstLinalgType> {
    let mut ctx = LinalgEvalCtx {
        env,
        ast,
        locals,
        scope_undo: Vec::new(),
        unifier,
        constraints: ConstraintTracker::default(),
        scope,
        interner,
        report,
        work: vec![EvalStep::Enter(root)],
        vals: Vec::new(),
    };
    ctx.run();
    ctx.restore_scope(0);
    ctx.constraints
        .finalize(ctx.unifier, &mut ctx.report.diagnostics);
    ctx.vals.pop().flatten()
}

impl LinalgEvalCtx<'_> {
    pub(super) fn bind_scoped(&mut self, sym: SymId, lty: AstLinalgType) {
        let prev = self.locals.insert(sym, lty);
        self.scope_undo.push((sym, prev));
    }

    pub(super) fn push_scalar(&mut self, carrier: TensorCarrier) {
        self.vals.push(Some(AstLinalgType::dense(TensorType::plain(
            carrier,
            TensorShape::scalar(),
        ))));
    }

    fn restore_scope(&mut self, target_len: usize) {
        while self.scope_undo.len() > target_len {
            if let Some((sym, prev)) = self.scope_undo.pop() {
                if let Some(v) = prev {
                    self.locals.insert(sym, v);
                } else {
                    self.locals.remove(&sym);
                }
            }
        }
    }

    fn run(&mut self) {
        while let Some(step) = self.work.pop() {
            match step {
                EvalStep::Enter(eid) => self.enter_expr(eid),
                EvalStep::EnterDecl(did) => self.enter_decl(did),
                EvalStep::BindLocal { sym, ann } => {
                    let val = self.vals.pop().flatten();
                    if let Some(chosen) = ann.or(val) {
                        self.bind_scoped(sym, chosen);
                    }
                }
                EvalStep::DropValue => {
                    let _ = self.vals.pop();
                }
                EvalStep::RestoreScope { undo_len } => self.restore_scope(undo_len),
                EvalStep::FinishBlock { has_tail, undo_len } => {
                    self.restore_scope(undo_len);
                    if !has_tail {
                        self.vals.push(None);
                    }
                }
                EvalStep::FinishIf { eid, has_else } => self.finish_if(eid, has_else),
                EvalStep::FinishBranchMerge { eid, count } => self.finish_branch_merge(eid, count),
                EvalStep::FinishUnary { eid, op, span } => self.finish_unary(eid, op, span),
                EvalStep::FinishBinary { eid, op, span } => self.finish_binary(eid, op, span),
                EvalStep::FinishDiscard {
                    drop_count,
                    undo_len,
                } => {
                    for _ in 0..drop_count {
                        let _ = self.vals.pop();
                    }
                    if let Some(u) = undo_len {
                        self.restore_scope(u);
                    }
                    self.vals.push(None);
                }
                EvalStep::FinishArray { eid, count, span } => self.finish_array(eid, count, span),
                EvalStep::FinishCall {
                    eid,
                    callee_name,
                    arg_exprs,
                    arg_names,
                    span,
                } => self.finish_call(eid, &callee_name, &arg_exprs, &arg_names, span),
            }
        }
    }

    fn finish_if(&mut self, eid: ExprId, has_else: bool) {
        let else_v = if has_else {
            self.vals.pop().flatten()
        } else {
            None
        };
        let then_v = self.vals.pop().flatten();
        let _cond = self.vals.pop();
        let res = then_v.or(else_v);
        if let Some(ref r) = res {
            self.report.expr_types.insert(eid, r.clone());
        }
        self.vals.push(res);
    }

    fn finish_branch_merge(&mut self, eid: ExprId, count: usize) {
        let mut vals = Vec::with_capacity(count);
        for _ in 0..count {
            vals.push(self.vals.pop().flatten());
        }
        vals.reverse();
        let res = vals.into_iter().flatten().next();
        if let Some(ref r) = res {
            self.report.expr_types.insert(eid, r.clone());
        }
        self.vals.push(res);
    }

    fn finish_unary(&mut self, eid: ExprId, op: UnaryOp, span: Span) {
        let val = self.vals.pop().flatten();
        let Some(v) = val.filter(|_| op == UnaryOp::Neg) else {
            self.vals.push(None);
            return;
        };
        match check_tensor_neg(&v.tensor, span) {
            Ok(tensor) => {
                let out = AstLinalgType::structured(tensor, closure_neg(v.structure));
                self.report.expr_types.insert(eid, out.clone());
                self.vals.push(Some(out));
            }
            Err(diag) => {
                self.report.diagnostics.push(*diag);
                self.vals.push(None);
            }
        }
    }

    fn finish_binary(&mut self, eid: ExprId, op: BinOp, span: Span) {
        let rhs = self.vals.pop().flatten();
        let lhs = self.vals.pop().flatten();
        let (Some(l), Some(r)) = (lhs, rhs) else {
            self.vals.push(None);
            return;
        };
        if matches!(op, BinOp::Add | BinOp::Sub)
            && l.tensor.shape.rank() > 0
            && r.tensor.shape.rank() > 0
        {
            match dispatch_entrywise_binary(self, op, &l, &r, span) {
                Ok(out) => {
                    self.report.expr_types.insert(eid, out.clone());
                    self.vals.push(Some(out));
                }
                Err(diag) => {
                    self.report.diagnostics.push(*diag);
                    self.vals.push(None);
                }
            }
            return;
        }
        if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div)
            && l.tensor.shape.rank() == 0
            && r.tensor.shape.rank() == 0
            && l.tensor.carrier == r.tensor.carrier
        {
            self.vals.push(Some(l));
            return;
        }
        self.vals.push(None);
    }

    fn finish_array(&mut self, eid: ExprId, count: usize, span: Span) {
        let mut elems = Vec::with_capacity(count);
        for _ in 0..count {
            elems.push(self.vals.pop().flatten());
        }
        elems.reverse();
        let Some(first) = elems.first().and_then(|o| o.as_ref()) else {
            self.vals.push(None);
            return;
        };
        for (idx, item) in elems.iter().enumerate().skip(1) {
            if let Some(cur) = item
                && cur.tensor.shape != first.tensor.shape
            {
                self.report.diagnostics.push(DiagDoc::error(
                    E_LINALG_SHAPE_MISMATCH,
                    span,
                    format!(
                        "ragged tensor literal at element {idx}: shape mismatch within array literal"
                    ),
                ));
            }
        }
        let mut axes = Vec::with_capacity(first.tensor.shape.rank() + 1);
        axes.push(ShapeAxis::unnamed(SizeExpr::from_usize(count)));
        axes.extend(first.tensor.shape.axes.iter().cloned());
        let mut level_units = Vec::with_capacity(first.tensor.level_units.len() + 1);
        level_units.push(None);
        level_units.extend(first.tensor.level_units.iter().cloned());
        let ty = AstLinalgType::dense(TensorType {
            carrier: first.tensor.carrier,
            shape: TensorShape { axes },
            leaf_unit: first.tensor.leaf_unit.clone(),
            level_units,
        });
        self.report.expr_types.insert(eid, ty.clone());
        self.vals.push(Some(ty));
    }

    fn finish_call(
        &mut self,
        eid: ExprId,
        callee_name: &str,
        arg_exprs: &[ExprId],
        arg_names: &[Option<String>],
        span: Span,
    ) {
        let mut arg_vals = Vec::with_capacity(arg_exprs.len());
        for _ in 0..arg_exprs.len() {
            arg_vals.push(self.vals.pop().flatten());
        }
        arg_vals.reverse();

        if let Some(structure) = StructuredMatrixKind::from_prelude_name(callee_name) {
            let ty = check_struct_ctor(self, structure, arg_exprs, arg_names, &arg_vals, span);
            if let Some(ref t) = ty {
                self.report.expr_types.insert(eid, t.clone());
            }
            self.vals.push(ty);
            return;
        }

        match dispatch_linalg_call(self, callee_name, arg_exprs, &arg_vals, span) {
            Some(Ok(checked)) => {
                self.report.checked_calls += 1;
                let out_ty =
                    AstLinalgType::structured(checked.tensor, checked.dispatch.result_structure);
                self.report.dispatch_plans.insert(eid, checked.dispatch);
                self.report.expr_types.insert(eid, out_ty.clone());
                self.vals.push(Some(out_ty));
            }
            Some(Err(diag)) => {
                self.report.checked_calls += 1;
                self.report.diagnostics.push(*diag);
                self.vals.push(None);
            }
            None => self.vals.push(None),
        }
    }
}
