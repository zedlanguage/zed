//! Iterative expression worklist backing [`super::ast_check`] (`O(|AST|)`,
//! zero native call-stack recursion).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::Interval;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, CallArg, DeclId, Expr, ExprId, UnaryOp};

use crate::unit_check::UnitCheckEnv;

use super::ast_check::{
    AstAlgebraCheckReport, AstBindingType, check_binding_annotation, extract_str_arg,
    literal_int_val,
};
use super::ast_check_calls::{classify_float_literal, has_reals_atom_arg, negate_interval};
use super::model::{AlgebraBinOp, AlgebraType, AlgebraUnaryOp, ScalarCarrier};
use super::ops::{check_algebra_binary, check_algebra_unary};

pub(super) enum EvalStep {
    Enter(ExprId),
    EnterLocalDecl(DeclId),
    BindLocal {
        sym: SymId,
        ann: Option<AstBindingType>,
        span: Span,
    },
    DropValue,
    DropCount {
        count: usize,
    },
    FinishBlock {
        has_tail: bool,
        undo_len: usize,
    },
    FinishLocalFn {
        undo_len: usize,
    },
    FinishLambda {
        undo_len: usize,
    },
    FinishIf {
        eid: ExprId,
        has_else: bool,
    },
    FinishElse {
        eid: ExprId,
        arm_count: usize,
    },
    FinishUnary {
        eid: ExprId,
        op: UnaryOp,
        span: Span,
    },
    FinishBinary {
        eid: ExprId,
        op: BinOp,
        rhs_id: ExprId,
        span: Span,
    },
    FinishArray {
        eid: ExprId,
        count: usize,
        span: Span,
    },
    FinishCall {
        eid: ExprId,
        callee_sym: Option<SymId>,
        callee_name: String,
        arg_count: usize,
        span: Span,
    },
    FinishWithFacet {
        eid: ExprId,
        facet_name: String,
        unit_text: Option<String>,
        has_reals_law: bool,
        span: Span,
    },
}

pub(super) struct ExprEvalCtx<'a> {
    pub(super) env: &'a mut UnitCheckEnv,
    pub(super) ast: &'a AstArena,
    pub(super) locals: &'a mut FastHashMap<SymId, AstBindingType>,
    pub(super) fn_rets: &'a FastHashMap<(SymId, usize), Option<AstBindingType>>,
    pub(super) scope_undo: Vec<(SymId, Option<AstBindingType>)>,
    pub(super) interner: &'a mut Interner,
    pub(super) report: &'a mut AstAlgebraCheckReport,
    pub(super) work: Vec<EvalStep>,
    pub(super) vals: Vec<Option<AstBindingType>>,
}

pub(super) fn eval_decl_body_iter(
    env: &mut UnitCheckEnv,
    ast: &AstArena,
    root: ExprId,
    locals: &mut FastHashMap<SymId, AstBindingType>,
    fn_rets: &FastHashMap<(SymId, usize), Option<AstBindingType>>,
    interner: &mut Interner,
    report: &mut AstAlgebraCheckReport,
) -> Option<AstBindingType> {
    let mut ctx = ExprEvalCtx {
        env,
        ast,
        locals,
        fn_rets,
        scope_undo: Vec::new(),
        interner,
        report,
        work: vec![EvalStep::Enter(root)],
        vals: Vec::new(),
    };
    ctx.run();
    ctx.restore_scope(0);
    ctx.vals.pop().flatten()
}

impl ExprEvalCtx<'_> {
    pub(super) fn bind_scoped(&mut self, sym: SymId, bty: AstBindingType) {
        let prev = self.locals.insert(sym, bty);
        self.scope_undo.push((sym, prev));
    }

    pub(super) fn restore_scope(&mut self, undo_len: usize) {
        while self.scope_undo.len() > undo_len {
            if let Some((sym, prev)) = self.scope_undo.pop() {
                if let Some(old) = prev {
                    self.locals.insert(sym, old);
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
                EvalStep::EnterLocalDecl(did) => self.enter_local_decl(did),
                EvalStep::BindLocal { sym, ann, span } => {
                    let val = self.vals.pop().flatten();
                    check_binding_annotation(
                        self.env,
                        self.interner,
                        ann.as_ref(),
                        val.as_ref(),
                        span,
                        self.report,
                    );
                    if let Some(chosen) = ann.or(val) {
                        self.bind_scoped(sym, chosen);
                    }
                }
                EvalStep::DropValue => {
                    let _ = self.vals.pop();
                }
                EvalStep::DropCount { count } => {
                    let start = self.vals.len().saturating_sub(count);
                    self.vals.truncate(start);
                    self.vals.push(None);
                }
                EvalStep::FinishBlock { has_tail, undo_len } => {
                    self.restore_scope(undo_len);
                    if !has_tail {
                        self.vals.push(None);
                    }
                }
                EvalStep::FinishLocalFn { undo_len } => {
                    let _ = self.vals.pop();
                    self.restore_scope(undo_len);
                }
                EvalStep::FinishLambda { undo_len } => {
                    let _ = self.vals.pop();
                    self.restore_scope(undo_len);
                    self.vals.push(None);
                }
                EvalStep::FinishIf { eid, has_else } => self.finish_if(eid, has_else),
                EvalStep::FinishElse { eid, arm_count } => self.finish_else(eid, arm_count),
                EvalStep::FinishUnary { eid, op, span } => self.finish_unary(eid, op, span),
                EvalStep::FinishBinary {
                    eid,
                    op,
                    rhs_id,
                    span,
                } => self.finish_binary(eid, op, rhs_id, span),
                EvalStep::FinishArray { eid, count, span } => self.finish_array(eid, count, span),
                EvalStep::FinishCall {
                    eid,
                    callee_sym,
                    callee_name,
                    arg_count,
                    span,
                } => self.finish_call(eid, callee_sym, &callee_name, arg_count, span),
                EvalStep::FinishWithFacet {
                    eid,
                    facet_name,
                    unit_text,
                    has_reals_law,
                    span,
                } => self.finish_with_facet(
                    eid,
                    &facet_name,
                    unit_text.as_deref(),
                    has_reals_law,
                    span,
                ),
            }
        }
    }

    fn enter_expr(&mut self, eid: ExprId) {
        self.report.checked_exprs += 1;
        let span = self.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
        let Some(expr) = self.ast.expr(eid) else {
            self.vals.push(None);
            return;
        };
        match expr {
            Expr::Int(_) | Expr::Rat(_) | Expr::Float(_) | Expr::Name(_) => {
                self.enter_atom_expr(eid, expr);
            }
            Expr::Unary { op, operand } => {
                self.work.push(EvalStep::FinishUnary { eid, op: *op, span });
                self.work.push(EvalStep::Enter(*operand));
            }
            Expr::Binary { op, lhs, rhs } => {
                self.work.push(EvalStep::FinishBinary {
                    eid,
                    op: *op,
                    rhs_id: *rhs,
                    span,
                });
                self.work.push(EvalStep::Enter(*rhs));
                self.work.push(EvalStep::Enter(*lhs));
            }
            Expr::Array(items) => {
                self.work.push(EvalStep::FinishArray {
                    eid,
                    count: items.len(),
                    span,
                });
                for &item in items.iter().rev() {
                    self.work.push(EvalStep::Enter(item));
                }
            }
            Expr::Block { stmts, tail } => self.enter_block(stmts, *tail),
            Expr::Call { callee, args } => self.enter_call(eid, *callee, args, span),
            Expr::WithFacet {
                base: inner,
                facet,
                args,
            } => self.enter_with_facet(eid, *inner, *facet, args, span),
            _ => self.enter_compound_expr(eid, expr, span),
        }
    }

    fn enter_atom_expr(&mut self, eid: ExprId, expr: &Expr) {
        match expr {
            Expr::Int(_) => {
                let iv = literal_int_val(self.ast, self.interner, eid)
                    .map_or_else(Interval::top, Interval::singleton);
                self.push_resolved(
                    eid,
                    AstBindingType::Algebra {
                        ty: AlgebraType::real(ScalarCarrier::Int),
                        interval: Some(iv),
                    },
                );
            }
            Expr::Rat(_) => self.push_resolved(
                eid,
                AstBindingType::Algebra {
                    ty: AlgebraType::real(ScalarCarrier::Rat),
                    interval: None,
                },
            ),
            Expr::Float(sym) => {
                let carrier = classify_float_literal(self.interner.resolve(*sym).unwrap_or(""));
                self.push_resolved(
                    eid,
                    AstBindingType::Algebra {
                        ty: AlgebraType::real(carrier),
                        interval: None,
                    },
                );
            }
            Expr::Name(sym) => self.vals.push(self.locals.get(sym).cloned()),
            _ => self.vals.push(None),
        }
    }

    fn enter_with_facet(
        &mut self,
        eid: ExprId,
        inner: ExprId,
        facet: SymId,
        args: &[CallArg],
        span: Span,
    ) {
        let facet_name = self.interner.resolve(facet).unwrap_or("").to_owned();
        let unit_text = if facet_name == "units" || facet_name == "assumedUnits" {
            extract_str_arg(self.ast, args, self.interner)
        } else {
            None
        };
        let has_reals_law =
            facet_name == "laws" && has_reals_atom_arg(self.ast, args, self.interner);
        self.work.push(EvalStep::FinishWithFacet {
            eid,
            facet_name,
            unit_text,
            has_reals_law,
            span,
        });
        self.work.push(EvalStep::Enter(inner));
    }

    fn enter_call(&mut self, eid: ExprId, callee: ExprId, args: &[CallArg], span: Span) {
        let (callee_sym, callee_name) = match self.ast.expr(callee) {
            Some(Expr::Name(sym)) => (
                Some(*sym),
                self.interner.resolve(*sym).unwrap_or("").to_owned(),
            ),
            _ => (None, String::new()),
        };
        let arg_exprs: Vec<ExprId> = args.iter().filter_map(|a| a.value).collect();
        self.work.push(EvalStep::FinishCall {
            eid,
            callee_sym,
            callee_name,
            arg_count: arg_exprs.len(),
            span,
        });
        for a in arg_exprs.into_iter().rev() {
            self.work.push(EvalStep::Enter(a));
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
        match (then_v, else_v) {
            (Some(a), Some(b)) if a == b => self.push_resolved(eid, a),
            (Some(a), None) if !has_else => self.push_resolved(eid, a),
            _ => self.vals.push(None),
        }
    }

    fn finish_else(&mut self, eid: ExprId, arm_count: usize) {
        let start = self.vals.len().saturating_sub(arm_count);
        self.vals.truncate(start);
        if let Some(base) = self.vals.pop().flatten() {
            self.push_resolved(eid, base);
        } else {
            self.vals.push(None);
        }
    }

    fn finish_unary(&mut self, eid: ExprId, op: UnaryOp, span: Span) {
        let arg = self.vals.pop().flatten();
        if op != UnaryOp::Neg {
            self.vals.push(None);
            return;
        }
        let Some(AstBindingType::Algebra { ty, interval }) = arg else {
            self.vals.push(None);
            return;
        };
        match check_algebra_unary(AlgebraUnaryOp::Neg, &ty, self.env, self.interner, span) {
            Ok(out_ty) => self.push_resolved(
                eid,
                AstBindingType::Algebra {
                    ty: out_ty,
                    interval: interval.map(|iv| negate_interval(&iv)),
                },
            ),
            Err(d) => {
                self.report.diagnostics.push(*d);
                self.vals.push(None);
            }
        }
    }

    fn finish_binary(&mut self, eid: ExprId, op: BinOp, rhs_id: ExprId, span: Span) {
        let rhs = self.vals.pop().flatten();
        let lhs = self.vals.pop().flatten();
        if op == BinOp::Reduce {
            self.finish_reduce(eid, lhs, rhs_id, span);
            return;
        }
        let Some(AstBindingType::Algebra {
            ty: lt,
            interval: l_iv,
        }) = lhs
        else {
            self.vals.push(None);
            return;
        };
        if op == BinOp::Pow {
            self.finish_pow(eid, &lt, l_iv, rhs, rhs_id, span);
            return;
        }
        let Some(AstBindingType::Algebra { ty: rt, .. }) = rhs else {
            self.vals.push(None);
            return;
        };
        let alg_op = match op {
            BinOp::Add => AlgebraBinOp::Add,
            BinOp::Sub => AlgebraBinOp::Sub,
            BinOp::Mul => AlgebraBinOp::Mul,
            BinOp::Div => AlgebraBinOp::Div,
            _ => {
                self.vals.push(None);
                return;
            }
        };
        self.record_alg_result(
            eid,
            check_algebra_binary(alg_op, &lt, &rt, self.env, self.interner, span),
        );
    }

    pub(super) fn record_alg_result(
        &mut self,
        eid: ExprId,
        res: Result<AlgebraType, Box<DiagDoc>>,
    ) {
        match res {
            Ok(ty) => self.push_resolved(eid, AstBindingType::Algebra { ty, interval: None }),
            Err(d) => {
                self.report.diagnostics.push(*d);
                self.vals.push(None);
            }
        }
    }

    pub(super) fn push_resolved(&mut self, eid: ExprId, bty: AstBindingType) {
        self.report.expr_types.insert(eid, bty.clone());
        self.vals.push(Some(bty));
    }
}
