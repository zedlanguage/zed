//! Iterative lowering of one body from the parsed AST into the unit-checking
//! IR ([`UnitArena`]) (`design/04-04 §4.6`, `§4.7`).
//!
//! Lowering never gives up on a body. An expression without a unit rule
//! becomes [`UnitExpr::Opaque`]: its sub-expressions are still lowered and
//! checked in the current scope, and its own value is *unknown* when its type
//! is numeric (it may carry any unit) or unitless otherwise. An obligation
//! whose operand is unknown is not checked: an operator over an unknown
//! operand becomes opaque, and an unknown call argument, local binding, or
//! return value is taken at its declared unit. Every obligation over known
//! operands is checked.

#![forbid(unsafe_code)]

use zed_domains::units_affine::{CmpKind, ConstNumericVal, NumericKind};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BinOp, BindTarget, Decl, Expr, ExprId, Stmt, StmtId, TypeId, UnaryOp,
};

use super::sigs::{Shared, numeric_of_ty};
use crate::effects::walk::{push_non_block_children, push_stmt_body_exprs};
use crate::lit::parse_int_lexeme;
use crate::unit_check::{
    BinaryUnitOp, QuantityType, UnitArena, UnitExpr, UnitExprId, extract_single_str_arg,
};

/// Where a checker side-table entry lands in the AST.
pub(super) enum Site {
    /// `recv.to(...)` at `eid`.
    To { eid: ExprId, recv: ExprId },
    /// A comparison `lhs op rhs` at `eid`.
    Cmp {
        eid: ExprId,
        lhs: ExprId,
        rhs: ExprId,
        op: CmpKind,
    },
    /// An arithmetic operator at `eid` with result carrier `numeric`.
    Bin { eid: ExprId, numeric: NumericKind },
    /// A static `x::units` read at `eid`.
    Units { eid: ExprId },
    /// A call; `args[k]` is the AST argument checked against the `k`-th
    /// unit-annotated parameter (`None` = unknown argument, not checked).
    Call(Vec<Option<ExprId>>),
}

/// A lowered value: its IR node and whether its unit is unknown.
#[derive(Clone, Copy)]
pub(super) struct V {
    pub(super) id: UnitExprId,
    pub(super) unknown: bool,
}

pub(super) enum Node {
    Neg,
    Bin(BinaryUnitOp),
    Cmp(CmpKind),
    WithUnits(String),
    WithoutUnits(String),
    To(String),
    ReadUnits,
    If,
    Block(usize),
    Return,
    Opaque(usize),
    Call(super::walk_call::CallPlan),
    TupleProj(QuantityType),
}

pub(super) enum Step {
    Enter(ExprId),
    Build(ExprId, Node),
    PushLit(ExprId, QuantityType),
    /// Binds the value on top of the stack to a block statement.
    Bind {
        def: Option<DefId>,
        declared: Option<String>,
        span: Span,
    },
    /// Adjusts the depth of enclosing lambdas (returns inside a lambda belong
    /// to the lambda, not to the checked function).
    Lambda(bool),
}

/// One lowered block statement, folded into a `Let` when the block is built.
pub(super) struct LetEntry {
    pub(super) name: SymId,
    pub(super) declared: Option<String>,
    pub(super) span: Span,
}

/// Lowering output for one body.
pub(super) struct Lowered {
    pub(super) arena: UnitArena,
    pub(super) root: V,
    pub(super) sites: FastHashMap<u32, Site>,
    /// `.to` calls and `::units` reads whose receiver unit is unknown: the
    /// span and the construct.
    pub(super) unknown_recv: Vec<(Span, &'static str)>,
}

pub(super) struct Walker<'s, 'a> {
    pub(super) sh: &'s mut Shared<'a>,
    /// Definitions bound in the IR scope, with their IR names.
    pub(super) known: FastHashMap<DefId, SymId>,
    /// Local variables bound to tuple-returning AD calls (`g = gradient(f, x, y)`).
    pub(super) tuple_defs: FastHashMap<DefId, Vec<Option<QuantityType>>>,
    /// Expected result of the checked function (`None` = not checked).
    pub(super) ret: Option<QuantityType>,
    pub(super) lambda_depth: u32,
    pub(super) arena: UnitArena,
    pub(super) vals: Vec<V>,
    pub(super) work: Vec<Step>,
    pub(super) lets: Vec<LetEntry>,
    pub(super) sites: FastHashMap<u32, Site>,
    pub(super) unknown_recv: Vec<(Span, &'static str)>,
}

impl<'s, 'a> Walker<'s, 'a> {
    pub(super) fn new(
        sh: &'s mut Shared<'a>,
        known: FastHashMap<DefId, SymId>,
        ret: Option<QuantityType>,
    ) -> Self {
        Self {
            sh,
            known,
            tuple_defs: FastHashMap::default(),
            ret,
            lambda_depth: 0,
            arena: UnitArena::new(),
            vals: Vec::new(),
            work: Vec::new(),
            lets: Vec::new(),
            sites: FastHashMap::default(),
            unknown_recv: Vec::new(),
        }
    }

    pub(super) fn run(mut self, root: ExprId) -> Lowered {
        self.work.push(Step::Enter(root));
        while let Some(step) = self.work.pop() {
            match step {
                Step::Enter(e) => self.enter(e),
                Step::Build(e, node) => self.build(e, node),
                Step::PushLit(e, q) => {
                    self.push(e, UnitExpr::Lit(q), false);
                }
                Step::Bind {
                    def,
                    declared,
                    span,
                } => self.bind(def, declared, span),
                Step::Lambda(enter) => {
                    self.lambda_depth = if enter {
                        self.lambda_depth + 1
                    } else {
                        self.lambda_depth.saturating_sub(1)
                    };
                }
            }
        }
        let root = self.pop();
        Lowered {
            arena: self.arena,
            root,
            sites: self.sites,
            unknown_recv: self.unknown_recv,
        }
    }

    pub(super) fn span(&self, e: ExprId) -> Span {
        self.sh.ast.expr_span(e).unwrap_or_else(Span::synthetic)
    }

    pub(super) fn numeric(&self, e: ExprId) -> Option<NumericKind> {
        let ty = self.sh.typed.expr_type(e)?;
        numeric_of_ty(&self.sh.typed.arena, ty)
    }

    /// Unitless placeholder quantity in `e`'s carrier.
    pub(super) fn placeholder(&self, e: ExprId) -> QuantityType {
        QuantityType::unitless(self.numeric(e).unwrap_or(NumericKind::Int))
    }

    pub(super) fn pop(&mut self) -> V {
        self.vals.pop().unwrap_or(V {
            id: UnitExprId(0),
            unknown: true,
        })
    }

    pub(super) fn pop_n(&mut self, n: usize) -> Vec<V> {
        let start = self.vals.len().saturating_sub(n);
        self.vals.split_off(start)
    }

    pub(super) fn push(&mut self, e: ExprId, node: UnitExpr, unknown: bool) -> V {
        let v = V {
            id: self.arena.alloc(node, self.span(e)),
            unknown,
        };
        self.vals.push(v);
        v
    }

    /// Pushes an opaque node over `parts`, unknown when `e` is numeric.
    pub(super) fn opaque(&mut self, e: ExprId, parts: Vec<V>) -> V {
        let result = self.placeholder(e);
        let parts = parts.into_iter().map(|v| v.id).collect();
        let unknown = self.numeric(e).is_some();
        self.push(e, UnitExpr::Opaque { result, parts }, unknown)
    }

    pub(super) fn build_children(&mut self, e: ExprId, node: Node, kids: &[ExprId]) {
        self.work.push(Step::Build(e, node));
        self.work.extend(kids.iter().rev().map(|&k| Step::Enter(k)));
    }

    fn name(&self, sym: SymId) -> &str {
        self.sh.interner.resolve(sym).unwrap_or("")
    }

    fn enter(&mut self, e: ExprId) {
        let ast = self.sh.ast;
        match ast.expr(e) {
            Some(Expr::Int(sym)) => {
                let lit = self.int_lit(e, *sym);
                self.push(e, UnitExpr::Lit(lit), false);
            }
            Some(Expr::Float(_) | Expr::Rat(_)) => {
                let q = self.placeholder(e);
                self.push(e, UnitExpr::Lit(q), false);
            }
            Some(Expr::Name(_)) => self.enter_name(e),
            Some(Expr::Annotated { expr, .. }) => self.work.push(Step::Enter(*expr)),
            Some(Expr::Unary {
                op: UnaryOp::Neg,
                operand,
            }) => self.build_children(e, Node::Neg, &[*operand]),
            Some(Expr::Binary { op, lhs, rhs }) => match bin_kind(*op) {
                Some(Ok(b)) => self.build_children(e, Node::Bin(b), &[*lhs, *rhs]),
                Some(Err(c)) => self.build_children(e, Node::Cmp(c), &[*lhs, *rhs]),
                None => self.enter_opaque(e),
            },
            // Invalid unit facets (`assumedUnits` on a value, a non-literal
            // unit text) are reported by the annotation pass, which runs
            // first; here they make the value unknown. Other facets do not
            // change the unit.
            Some(Expr::WithFacet { base, facet, args }) => match self.name(*facet) {
                "units" => match extract_single_str_arg(ast, args, self.sh.interner) {
                    Some(t) => self.build_children(e, Node::WithUnits(t), &[*base]),
                    None => self.enter_opaque(e),
                },
                "assumedUnits" => self.enter_opaque(e),
                _ => self.work.push(Step::Enter(*base)),
            },
            Some(Expr::Without { base, facet, args }) => {
                let text = args
                    .as_deref()
                    .and_then(|a| extract_single_str_arg(ast, a, self.sh.interner));
                match (self.name(*facet), text) {
                    ("units", Some(t)) => self.build_children(e, Node::WithoutUnits(t), &[*base]),
                    ("units" | "assumedUnits", _) => self.enter_opaque(e),
                    _ => self.work.push(Step::Enter(*base)),
                }
            }
            Some(Expr::ReadFacet { receiver, facet }) if self.name(*facet) == "units" => {
                self.build_children(e, Node::ReadUnits, &[*receiver]);
            }
            Some(Expr::If {
                cond,
                then_branch,
                else_branch: Some(else_branch),
            }) => self.build_children(e, Node::If, &[*cond, *then_branch, *else_branch]),
            Some(Expr::Block { stmts, tail }) => self.enter_block(e, stmts, *tail),
            Some(Expr::MethodCall { .. } | Expr::Call { .. }) => {
                if !self.enter_call(e) {
                    self.enter_opaque(e);
                }
            }
            Some(Expr::Field { .. } | Expr::Index { .. }) => {
                if !self.enter_tuple_proj(e) {
                    self.enter_opaque(e);
                }
            }
            Some(Expr::Lambda { .. }) => {
                self.work.push(Step::Lambda(false));
                self.enter_opaque(e);
                self.work.push(Step::Lambda(true));
            }
            _ => self.enter_opaque(e),
        }
    }

    fn int_lit(&self, e: ExprId, sym: SymId) -> QuantityType {
        let raw = self.name(sym);
        match (self.numeric(e), parse_int_lexeme(raw, false)) {
            (Some(NumericKind::Int), Some(n)) => {
                QuantityType::unitless_const(ConstNumericVal::Int(n))
            }
            _ => self.placeholder(e),
        }
    }

    fn enter_opaque(&mut self, e: ExprId) {
        let Some(expr) = self.sh.ast.expr(e) else {
            self.opaque(e, Vec::new());
            return;
        };
        let mut kids = Vec::new();
        push_non_block_children(expr, &mut kids);
        self.build_children(e, Node::Opaque(kids.len()), &kids);
    }

    fn enter_name(&mut self, e: ExprId) {
        let def = match self.sh.resolved.expr_resolution(e) {
            Some(Resolution::Single(d)) => Some(*d),
            _ => None,
        };
        if let Some(sym) = def.and_then(|d| self.known.get(&d).copied()) {
            self.push(e, UnitExpr::Var(sym), false);
        } else if let Some(q) = def.and_then(|d| self.sh.values.get(&d).cloned()) {
            self.push(e, UnitExpr::Lit(q), false);
        } else {
            self.opaque(e, Vec::new());
        }
    }

    fn enter_block(&mut self, e: ExprId, stmts: &[StmtId], tail: Option<ExprId>) {
        let ast = self.sh.ast;
        let mut steps: Vec<Step> = Vec::new();
        for &s in stmts {
            let span = ast.stmt_span(s).unwrap_or_else(Span::synthetic);
            if let Some((targets, ty, value, span)) = bind_parts(ast, s, span) {
                self.enter_bind(&mut steps, targets, ty, value, span);
                continue;
            }
            let mut exprs = Vec::new();
            match ast.stmt(s) {
                Some(Stmt::Return(vs)) if vs.len() == 1 => {
                    steps.push(Step::Enter(vs[0]));
                    steps.push(Step::Build(vs[0], Node::Return));
                    steps.push(hole(span));
                }
                Some(_) => push_stmt_body_exprs(ast, s, &mut exprs),
                None => {}
            }
            for v in exprs {
                steps.extend([Step::Enter(v), hole(span)]);
            }
        }
        let n = steps
            .iter()
            .filter(|st| matches!(st, Step::Bind { .. }))
            .count();
        self.work.push(Step::Build(e, Node::Block(n)));
        match tail {
            Some(t) => self.work.push(Step::Enter(t)),
            None => self.work.push(Step::Build(e, Node::Opaque(0))),
        }
        self.work.extend(steps.into_iter().rev());
    }

    /// One block binding. `local (a, b) = (x, y)` without a type binds each
    /// name to its tuple component; any other multi-name binding is a hole.
    fn enter_bind(
        &mut self,
        steps: &mut Vec<Step>,
        targets: &[BindTarget],
        ty: Option<TypeId>,
        value: ExprId,
        span: Span,
    ) {
        if let (None, Some(Expr::Tuple(xs))) = (ty, self.sh.ast.expr(value))
            && targets.len() > 1
            && xs.len() == targets.len()
        {
            for (t, &x) in targets.iter().zip(xs) {
                let def = self.sh.target_def(t, span);
                steps.extend([
                    Step::Enter(x),
                    Step::Bind {
                        def,
                        declared: None,
                        span,
                    },
                ]);
            }
            return;
        }
        if ty.is_none()
            && targets.len() > 1
            && let Some(ts) = self.expr_tuple_units(value)
            && ts.len() == targets.len()
        {
            steps.extend([Step::Enter(value), hole(span)]);
            for (t, elem_q) in targets.iter().zip(ts) {
                if let (Some(def), Some(q)) = (self.sh.target_def(t, span), elem_q) {
                    steps.extend([
                        Step::PushLit(value, q),
                        Step::Bind {
                            def: Some(def),
                            declared: None,
                            span,
                        },
                    ]);
                }
            }
            return;
        }
        let (def, declared) = self.sh.local_binding(targets, ty, span);
        if let (Some(d), Some(ts)) = (def, self.expr_tuple_units(value)) {
            self.tuple_defs.insert(d, ts);
        }
        steps.extend([
            Step::Enter(value),
            Step::Bind {
                def,
                declared,
                span,
            },
        ]);
    }

    fn bind(&mut self, def: Option<DefId>, declared: Option<String>, span: Span) {
        let top = self.vals.last().copied();
        let unknown = top.is_none_or(|v| v.unknown);
        let known_def = def.filter(|_| !unknown || declared.is_some());
        let name = match known_def {
            Some(d) => self.sh.def_sym(d),
            None => self.sh.hole_sym,
        };
        if let Some(d) = known_def {
            self.known.insert(d, name);
        }
        self.lets.push(LetEntry {
            name,
            declared: known_def.and(declared),
            span,
        });
    }
}

fn bin_kind(op: BinOp) -> Option<Result<BinaryUnitOp, CmpKind>> {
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

/// A step that evaluates the value on top of the stack and discards it.
const fn hole(span: Span) -> Step {
    Step::Bind {
        def: None,
        declared: None,
        span,
    }
}

/// `(targets, type, value, binder span)` of a block binding, in either the
/// statement form or the declaration form the resolver keys by its own span.
fn bind_parts(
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
    let Stmt::Decl(d) = stmt else {
        return None;
    };
    let Decl::Bind {
        targets, ty, value, ..
    } = ast.decl(*d)?
    else {
        return None;
    };
    Some((targets, *ty, *value, ast.decl_span(*d).unwrap_or(stmt_span)))
}
