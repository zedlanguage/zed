//! Post-order construction of unit-IR nodes in the body walker
//! (`design/04-04 §4.6`, `§4.7`).

#![forbid(unsafe_code)]

use zed_domains::units_affine::{CmpKind, NumericKind};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BinOp, BindTarget, Decl, Expr, ExprId, Param, Stmt, StmtId, TypeId,
};

use super::walk::{Node, Site, Step, V, Walker};
use crate::unit_check::{BinaryUnitOp, QuantityType, UnaryUnitOp, UnitExpr};

impl Walker<'_, '_> {
    pub(super) fn build(&mut self, e: ExprId, node: Node) {
        match node {
            Node::Neg => {
                let v = self.pop();
                if v.unknown {
                    self.opaque(e, vec![v]);
                } else {
                    let op = UnaryUnitOp::Neg;
                    self.push(e, UnitExpr::Unary { op, operand: v.id }, false);
                }
            }
            Node::Bin(op) => self.build_bin(e, op),
            Node::Cmp(op) => self.build_cmp(e, op),
            Node::WithUnits(unit_text) => {
                let inner = self.pop().id;
                self.push(e, UnitExpr::WithUnits { inner, unit_text }, false);
            }
            Node::WithoutUnits(unit_text) => {
                let v = self.pop();
                if v.unknown {
                    self.opaque(e, vec![v]);
                    if let Some(last) = self.vals.last_mut() {
                        last.unknown = false;
                    }
                } else {
                    let inner = v.id;
                    self.push(e, UnitExpr::WithoutUnits { inner, unit_text }, false);
                }
            }
            Node::To(target_text) => self.build_to(e, target_text),
            Node::ReadUnits => self.build_read_units(e),
            Node::If => self.build_if(e),
            Node::Block(n) => self.build_block(n),
            Node::Return => self.build_return(e),
            Node::Opaque(n) => {
                let parts = self.pop_n(n);
                self.opaque(e, parts);
            }
            Node::Call(plan) => self.build_call(e, plan),
            Node::TupleProj(result) => {
                let base = self.pop();
                self.push(
                    e,
                    UnitExpr::Opaque {
                        result,
                        parts: vec![base.id],
                    },
                    false,
                );
            }
            Node::TupleProjCotangent(base_q) => {
                let k = self.pop_n(2);
                self.build_cotangent_pair(e, k[1], Some(k[0]), base_q);
            }
            Node::CotangentMul(base_q) => {
                let u_v = self.pop();
                self.build_cotangent_pair(e, u_v, None, base_q);
            }
            Node::Lambda {
                param_count,
                default_count,
            } => {
                self.build_lambda(e, param_count, default_count);
            }
        }
    }

    fn operands_numeric(&self, e: ExprId) -> bool {
        match self.sh.ast.expr(e) {
            Some(Expr::Binary { lhs, rhs, .. }) => {
                self.numeric(*lhs).is_some() && self.numeric(*rhs).is_some()
            }
            _ => false,
        }
    }

    fn build_bin(&mut self, e: ExprId, op: BinaryUnitOp) {
        let k = self.pop_n(2);
        let numeric = self.numeric(e);
        let (Some(numeric), false) = (numeric, k.iter().any(|v| v.unknown)) else {
            self.opaque(e, k);
            return;
        };
        if !self.operands_numeric(e) {
            self.opaque(e, k);
            return;
        }
        let (lhs, rhs) = (k[0].id, k[1].id);
        let v = self.push(e, UnitExpr::Binary { op, lhs, rhs }, false);
        self.sites.insert(v.id.0, Site::Bin { eid: e, numeric });
    }

    fn build_cmp(&mut self, e: ExprId, op: CmpKind) {
        let k = self.pop_n(2);
        let Some(Expr::Binary { lhs, rhs, .. }) = self.sh.ast.expr(e) else {
            self.opaque(e, k);
            return;
        };
        let (l, r) = (*lhs, *rhs);
        if k.iter().any(|v| v.unknown) || !self.operands_numeric(e) {
            self.opaque(e, k);
            return;
        }
        let v = self.push(
            e,
            UnitExpr::Cmp {
                op,
                lhs: k[0].id,
                rhs: k[1].id,
            },
            false,
        );
        self.sites.insert(
            v.id.0,
            Site::Cmp {
                eid: e,
                lhs: l,
                rhs: r,
                op,
            },
        );
    }

    fn build_to(&mut self, e: ExprId, target_text: String) {
        let v = self.pop();
        let recv = match self.sh.ast.expr(e) {
            Some(Expr::MethodCall { receiver, .. }) => *receiver,
            _ => e,
        };
        if v.unknown {
            self.unknown_recv.push((self.span(e), "`.to(...)`"));
            let o = self.opaque(e, vec![v]).id;
            let node = UnitExpr::WithUnits {
                inner: o,
                unit_text: target_text,
            };
            self.vals.pop();
            self.push(e, node, false);
            return;
        }
        let node = UnitExpr::To {
            inner: v.id,
            target_text,
        };
        let out = self.push(e, node, false);
        self.sites.insert(out.id.0, Site::To { eid: e, recv });
    }

    /// `x::units` reads the static unit of `x`; an unknown unit is reported.
    fn build_read_units(&mut self, e: ExprId) {
        let v = self.pop();
        if v.unknown {
            self.unknown_recv.push((self.span(e), "`::units`"));
            self.opaque(e, vec![v]);
            return;
        }
        let out = self.push(e, UnitExpr::ReadUnits(v.id), false);
        self.sites.insert(out.id.0, Site::Units { eid: e });
    }

    fn build_if(&mut self, e: ExprId) {
        let k = self.pop_n(3);
        let numeric_branches = self.numeric(e).is_some();
        if k.iter().any(|v| v.unknown) || !numeric_branches {
            self.opaque(e, k);
            return;
        }
        let node = UnitExpr::If {
            cond: k[0].id,
            then_br: k[1].id,
            else_br: k[2].id,
        };
        self.push(e, node, false);
    }

    /// Checks a `return v` against the function's declared result as an
    /// `if`/`else` join with an operand of the expected quantity: both
    /// branches must agree strictly, as a return value must (`§4.7`).
    fn build_return(&mut self, e: ExprId) {
        let v = self.pop();
        let expected = self.ret.clone().filter(|_| self.lambda_depth == 0);
        let Some(expected) = expected.filter(|_| !v.unknown && self.numeric(e).is_some()) else {
            self.vals.push(v);
            return;
        };
        let cond = self.arena.alloc(
            UnitExpr::Lit(QuantityType::unitless(NumericKind::Int)),
            self.span(e),
        );
        let other = self.arena.alloc(
            UnitExpr::Opaque {
                result: expected,
                parts: Vec::new(),
            },
            self.span(e),
        );
        let node = UnitExpr::If {
            cond,
            then_br: v.id,
            else_br: other,
        };
        self.push(e, node, false);
    }

    /// Folds `{ s1; ...; sn; tail }` into nested `Let` nodes, innermost first.
    fn build_block(&mut self, n: usize) {
        let mut body = self.pop();
        let inits = self.pop_n(n);
        let entries = self.lets.split_off(self.lets.len().saturating_sub(n));
        for (entry, init) in entries.into_iter().zip(inits).rev() {
            let node = UnitExpr::Let {
                name: entry.name,
                declared_units: entry.declared,
                declared_assumed: None,
                init: init.id,
                body: body.id,
            };
            body = V {
                id: self.arena.alloc(node, entry.span),
                unknown: body.unknown,
            };
        }
        self.vals.push(body);
    }

    pub(super) fn enter_lambda(&mut self, e: ExprId, params: &[Param], body: ExprId) {
        let graded = self.sh.lambda_params.get(&e).cloned().unwrap_or_default();
        let defaults: Vec<ExprId> = params.iter().filter_map(|p| p.default).collect();
        self.work.push(Step::Lambda(false));
        self.work.push(Step::Build(
            e,
            Node::Lambda {
                param_count: graded.len(),
                default_count: defaults.len(),
            },
        ));
        self.work.push(Step::Enter(body));
        for (def, qty) in graded.into_iter().rev() {
            self.work.push(Step::PushLambdaParam { eid: e, def, qty });
        }
        self.work.push(Step::Lambda(true));
        for d in defaults.into_iter().rev() {
            self.work.push(Step::Enter(d));
        }
    }

    fn build_lambda(&mut self, e: ExprId, param_count: usize, default_count: usize) {
        let mut body = self.pop();
        let start = self.lambda_lets.len().saturating_sub(param_count);
        let params = self.lambda_lets.split_off(start);
        for (name, init, span) in params.into_iter().rev() {
            let node = UnitExpr::Let {
                name,
                declared_units: None,
                declared_assumed: None,
                init,
                body: body.id,
            };
            body = V {
                id: self.arena.alloc(node, span),
                unknown: body.unknown,
            };
        }
        let mut parts = self.pop_n(default_count);
        parts.push(body);
        self.opaque(e, parts);
    }

    fn build_cotangent_pair(&mut self, e: ExprId, u_v: V, extra: Option<V>, base_q: QuantityType) {
        if u_v.unknown {
            let mut parts = vec![u_v.id];
            if let Some(ex) = extra {
                parts.push(ex.id);
            }
            self.push(
                e,
                UnitExpr::Opaque {
                    result: base_q,
                    parts,
                },
                false,
            );
            return;
        }
        let sp = self.span(e);
        let rhs = self.arena.alloc(UnitExpr::Lit(base_q), sp);
        let mul = self.arena.alloc(
            UnitExpr::Binary {
                op: BinaryUnitOp::Mul,
                lhs: u_v.id,
                rhs,
            },
            sp,
        );
        let top = if let Some(ex) = extra {
            self.arena.alloc(
                UnitExpr::Let {
                    name: self.sh.hole_sym,
                    declared_units: None,
                    declared_assumed: None,
                    init: ex.id,
                    body: mul,
                },
                sp,
            )
        } else {
            mul
        };
        self.vals.push(V {
            id: top,
            unknown: false,
        });
    }
}

pub(super) fn bin_kind(op: BinOp) -> Option<Result<BinaryUnitOp, CmpKind>> {
    Some(match op {
        BinOp::Add => Ok(BinaryUnitOp::Add),
        BinOp::Sub => Ok(BinaryUnitOp::Sub),
        BinOp::Mul => Ok(BinaryUnitOp::Mul),
        BinOp::Div => Ok(BinaryUnitOp::Div),
        BinOp::IntDiv => Ok(BinaryUnitOp::IntDiv),
        BinOp::Pow => Ok(BinaryUnitOp::Pow),
        BinOp::Eq => Err(CmpKind::Eq),
        BinOp::Ne => Err(CmpKind::Ne),
        BinOp::Lt => Err(CmpKind::Lt),
        BinOp::Le => Err(CmpKind::Le),
        BinOp::Gt => Err(CmpKind::Gt),
        BinOp::Ge => Err(CmpKind::Ge),
        _ => return None,
    })
}

pub(super) const fn hole(span: Span) -> Step {
    Step::Bind {
        def: None,
        declared: None,
        span,
    }
}

pub(super) fn bind_parts(
    ast: &AstArena,
    s: StmtId,
    stmt_span: Span,
) -> Option<(&[BindTarget], Option<TypeId>, ExprId, Span)> {
    let stmt = ast.stmt(s)?;
    if let Stmt::Bind {
        targets, ty, value, ..
    } = stmt
    {
        return Some((targets, *ty, *value, stmt_span));
    }
    let Stmt::Decl(d) = stmt else { return None };
    let Decl::Bind {
        targets, ty, value, ..
    } = ast.decl(*d)?
    else {
        return None;
    };
    Some((targets, *ty, *value, ast.decl_span(*d).unwrap_or(stmt_span)))
}

impl Walker<'_, '_> {
    pub(super) fn try_bind_tuple_units(
        &mut self,
        steps: &mut Vec<super::walk::Step>,
        targets: &[zed_syntax::ast::BindTarget],
        value: ExprId,
        span: Span,
    ) -> bool {
        use super::sigs::TupleElemUnit;
        use super::walk::{Node, Step};
        let Some(ts) = self.expr_tuple_units(value) else {
            return false;
        };
        if ts.len() != targets.len() {
            return false;
        }
        steps.extend([Step::Enter(value), hole(span)]);
        for (t, elem) in targets.iter().zip(ts) {
            let Some(def) = self.sh.target_def(t, span) else {
                continue;
            };
            match elem {
                Some(TupleElemUnit::Scalar(q))
                | Some(TupleElemUnit::CotangentScaled {
                    base: q,
                    seed: None,
                }) => {
                    steps.extend([
                        Step::PushLit(value, q),
                        Step::Bind {
                            def: Some(def),
                            declared: None,
                            span,
                        },
                    ]);
                }
                Some(TupleElemUnit::CotangentScaled {
                    base,
                    seed: Some(u_eid),
                }) => {
                    steps.extend([
                        Step::Enter(u_eid),
                        Step::Build(value, Node::CotangentMul(base)),
                        Step::Bind {
                            def: Some(def),
                            declared: None,
                            span,
                        },
                    ]);
                }
                Some(TupleElemUnit::Nested(inner)) => {
                    self.tuple_defs.insert(def, inner);
                }
                None => {}
            }
        }
        true
    }
}
