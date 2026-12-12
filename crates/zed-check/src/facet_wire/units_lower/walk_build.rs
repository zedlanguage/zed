//! Post-order construction of unit-IR nodes in the body walker
//! (`design/04-04 §4.6`, `§4.7`).

#![forbid(unsafe_code)]

use zed_domains::units_affine::{CmpKind, NumericKind};
use zed_syntax::ast::{Expr, ExprId};

use super::walk::{Node, Site, V, Walker};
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
}
