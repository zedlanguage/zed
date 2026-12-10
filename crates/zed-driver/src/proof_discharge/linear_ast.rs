//! Strictly iterative AST-to-linear-inequality lowering for Layer-4 Farkas
//! and Omega/Presburger residual obligation discharge.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_check::contracts::integer_domain;
use zed_check::lit::eval_const_int;
use zed_domains::Interval;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_syntax::ast::{
    Annot, AstArena, BinOp as AstOp, Decl, DeclId, Expr, ExprId, Param, TypeId, UnaryOp,
};
use zed_verify::{BinOp, LinearIneq, LinearTerm, ProofExpr, ProofVal};

/// Peels nested `Decl::Annotated` wrappers iteratively, collecting all annotations in order.
pub(crate) fn peel_decl_annots(ast: &AstArena, mut id: DeclId) -> (Vec<Annot>, DeclId) {
    let mut annots = Vec::new();
    while let Some(Decl::Annotated { annots: a, decl }) = ast.decl(id) {
        annots.extend(a.iter().cloned());
        id = *decl;
    }
    (annots, id)
}

/// Peels transparent `Expr::Annotated` expression wrappers iteratively.
pub(crate) fn peel_expr(ast: &AstArena, mut id: ExprId) -> ExprId {
    while let Some(Expr::Annotated { expr, .. }) = ast.expr(id) {
        id = *expr;
    }
    id
}

/// Peels `lhs.implies(rhs)` chains into `(extra_premises, consequent)`.
pub(crate) fn peel_ast_implies(
    ast: &AstArena,
    interner: &Interner,
    mut expr: ExprId,
) -> (Vec<ExprId>, ExprId) {
    let mut extra = Vec::new();
    loop {
        expr = peel_expr(ast, expr);
        if let Some(Expr::MethodCall {
            receiver,
            method,
            args,
        }) = ast.expr(expr)
            && interner.resolve(*method) == Some("implies")
            && let [arg] = args.as_slice()
            && let Some(rhs) = arg.value
        {
            extra.push(*receiver);
            expr = rhs;
        } else {
            return (extra, expr);
        }
    }
}

/// Collects integer-domain parameters alongside their `ProofExpr` and `LinearIneq` range bounds.
pub(crate) fn int_param_domains(
    ast: &AstArena,
    interner: &Interner,
    params: &[Param],
    member_bound: Option<&(TypeId, Interval)>,
) -> (Vec<SymId>, Vec<ProofExpr>, Vec<LinearIneq>) {
    let mut vars = Vec::new();
    let mut proof_bounds = Vec::new();
    let mut linear_bounds = Vec::new();
    for p in params {
        let Some(mut domain) = p.ty.and_then(|ty| integer_domain(ast, interner, ty)) else {
            continue;
        };
        if let Some((_, restriction)) = member_bound.filter(|(ty, _)| Some(*ty) == p.ty) {
            domain = domain.meet(restriction);
        }
        let idx = vars.len() as u32;
        vars.push(p.name);
        if let Some(lo) = domain.lo().and_then(|b| b.as_finite()) {
            proof_bounds.push(ProofExpr::binary(
                BinOp::Ge,
                ProofExpr::var(p.name),
                ProofExpr::Val(ProofVal::Int(lo.clone())),
            ));
            linear_bounds.push(LinearIneq {
                terms: vec![LinearTerm {
                    var: idx,
                    coeff: Int::from(-1),
                }],
                bound: lo.neg(),
            });
        }
        if let Some(hi) = domain.hi().and_then(|b| b.as_finite()) {
            proof_bounds.push(ProofExpr::binary(
                BinOp::Le,
                ProofExpr::var(p.name),
                ProofExpr::Val(ProofVal::Int(hi.clone())),
            ));
            linear_bounds.push(LinearIneq {
                terms: vec![LinearTerm {
                    var: idx,
                    coeff: Int::one(),
                }],
                bound: hi.clone(),
            });
        }
    }
    (vars, proof_bounds, linear_bounds)
}

/// Canonical sparse affine form `Σ c_i * x_i + constant`.
#[derive(Clone, Debug)]
pub(crate) struct LinForm {
    pub(crate) coeffs: BTreeMap<u32, Int>,
    pub(crate) constant: Int,
}

impl LinForm {
    fn constant(c: Int) -> Self {
        Self {
            coeffs: BTreeMap::new(),
            constant: c,
        }
    }

    fn var(idx: u32) -> Self {
        let mut coeffs = BTreeMap::new();
        coeffs.insert(idx, Int::one());
        Self {
            coeffs,
            constant: Int::zero(),
        }
    }

    fn neg(&self) -> Self {
        let coeffs = self.coeffs.iter().map(|(&v, c)| (v, c.neg())).collect();
        Self {
            coeffs,
            constant: self.constant.neg(),
        }
    }

    fn scale(&self, factor: &Int) -> Self {
        if factor.is_zero() {
            return Self::constant(Int::zero());
        }
        let coeffs = self
            .coeffs
            .iter()
            .map(|(&v, c)| (v, c.mul(factor)))
            .collect();
        Self {
            coeffs,
            constant: self.constant.mul(factor),
        }
    }

    fn add(&self, other: &Self) -> Self {
        let mut coeffs = self.coeffs.clone();
        for (&v, c) in &other.coeffs {
            let next = match coeffs.get(&v) {
                Some(prev) => prev.add(c),
                None => c.clone(),
            };
            if next.is_zero() {
                coeffs.remove(&v);
            } else {
                coeffs.insert(v, next);
            }
        }
        Self {
            coeffs,
            constant: self.constant.add(&other.constant),
        }
    }

    pub(crate) fn into_le_zero(self) -> LinearIneq {
        LinearIneq {
            terms: self
                .coeffs
                .into_iter()
                .map(|(var, coeff)| LinearTerm { var, coeff })
                .collect(),
            bound: self.constant.neg(),
        }
    }

    pub(crate) fn into_lt_zero(self) -> LinearIneq {
        let mut row = self.into_le_zero();
        row.bound = row.bound.sub(&Int::one());
        row
    }
}

/// Optional def-id guard verifying that `Expr::Name` references resolve to exact parameter defs.
pub(crate) struct DefGuard<'a> {
    pub(crate) allowed_defs: &'a FastHashMap<DefId, SymId>,
    pub(crate) resolved: &'a ResolvedUnit,
}

impl DefGuard<'_> {
    pub(crate) fn check_name(&self, expr_id: ExprId, sym: SymId) -> bool {
        matches!(
            self.resolved.expr_resolution(expr_id),
            Some(Resolution::Single(def)) if self.allowed_defs.get(def) == Some(&sym)
        )
    }
}

/// Iteratively translates an AST linear integer expression to `(LinForm, used_any_var)`.
pub(crate) fn ast_to_lin_form(
    ast: &AstArena,
    interner: &Interner,
    root: ExprId,
    var_idx: &FastHashMap<SymId, u32>,
) -> Option<(LinForm, bool)> {
    enum Step {
        Visit(ExprId),
        Neg,
        Bin(AstOp),
    }
    let mut work = vec![Step::Visit(root)];
    let mut vals: Vec<LinForm> = Vec::new();
    let mut used_var = false;
    while let Some(step) = work.pop() {
        match step {
            Step::Visit(raw) => {
                let id = peel_expr(ast, raw);
                match ast.expr(id)? {
                    Expr::Int(_) => {
                        vals.push(LinForm::constant(eval_const_int(ast, interner, id)?))
                    }
                    Expr::Name(sym) => {
                        vals.push(LinForm::var(*var_idx.get(sym)?));
                        used_var = true;
                    }
                    Expr::Unary {
                        op: UnaryOp::Neg,
                        operand,
                    } => {
                        work.extend([Step::Neg, Step::Visit(*operand)]);
                    }
                    Expr::Binary {
                        op: op @ (AstOp::Add | AstOp::Sub | AstOp::Mul),
                        lhs,
                        rhs,
                    } => {
                        work.extend([Step::Bin(*op), Step::Visit(*rhs), Step::Visit(*lhs)]);
                    }
                    _ => return None,
                }
            }
            Step::Neg => {
                let a = vals.pop()?;
                vals.push(a.neg());
            }
            Step::Bin(op) => {
                let (b, a) = (vals.pop()?, vals.pop()?);
                let res = match op {
                    AstOp::Add => a.add(&b),
                    AstOp::Sub => a.add(&b.neg()),
                    AstOp::Mul if a.coeffs.is_empty() => b.scale(&a.constant),
                    AstOp::Mul if b.coeffs.is_empty() => a.scale(&b.constant),
                    _ => return None,
                };
                vals.push(res);
            }
        }
    }
    vals.pop().map(|f| (f, used_var))
}

fn cmp_to_rows(op: AstOp, diff: LinForm) -> Option<Vec<LinearIneq>> {
    match op {
        AstOp::Le => Some(vec![diff.into_le_zero()]),
        AstOp::Lt => Some(vec![diff.into_lt_zero()]),
        AstOp::Ge => Some(vec![diff.neg().into_le_zero()]),
        AstOp::Gt => Some(vec![diff.neg().into_lt_zero()]),
        AstOp::Eq => Some(vec![diff.clone().into_le_zero(), diff.neg().into_le_zero()]),
        _ => None,
    }
}

fn negated_cmp_to_rows(op: AstOp, diff: LinForm) -> Option<Vec<LinearIneq>> {
    match op {
        AstOp::Le => Some(vec![diff.neg().into_lt_zero()]),
        AstOp::Lt => Some(vec![diff.neg().into_le_zero()]),
        AstOp::Ge => Some(vec![diff.into_lt_zero()]),
        AstOp::Gt => Some(vec![diff.into_le_zero()]),
        AstOp::Ne => Some(vec![diff.clone().into_le_zero(), diff.neg().into_le_zero()]),
        _ => None,
    }
}

/// Lowers a conjunction of linear integer comparisons into canonical `LinearIneq` rows.
pub(crate) fn ast_conj_to_linear_rows(
    ast: &AstArena,
    interner: &Interner,
    root: ExprId,
    var_idx: &FastHashMap<SymId, u32>,
) -> Option<(Vec<LinearIneq>, bool)> {
    let mut rows = Vec::new();
    let mut stack = vec![root];
    let mut used_var = false;
    while let Some(raw) = stack.pop() {
        let id = peel_expr(ast, raw);
        match ast.expr(id)? {
            Expr::Binary {
                op: AstOp::And,
                lhs,
                rhs,
            } => {
                stack.push(*rhs);
                stack.push(*lhs);
            }
            Expr::Binary { op, lhs, rhs } => {
                let (l, lu) = ast_to_lin_form(ast, interner, *lhs, var_idx)?;
                let (r, ru) = ast_to_lin_form(ast, interner, *rhs, var_idx)?;
                used_var |= lu || ru;
                rows.extend(cmp_to_rows(*op, l.add(&r.neg()))?);
            }
            _ => return None,
        }
    }
    Some((rows, used_var))
}

/// Extracts linear inequalities whose infeasibility proves `root`:
/// handles both negated conjunctions `!(C_1 && ... && C_k)` and disjunctions `L_1 || ... || L_k`.
pub(crate) fn extract_negated_contradiction_rows(
    ast: &AstArena,
    interner: &Interner,
    root: ExprId,
    var_idx: &FastHashMap<SymId, u32>,
) -> Option<Vec<LinearIneq>> {
    let root = peel_expr(ast, root);
    let mut rows = Vec::new();
    let mut disjuncts = vec![root];
    let mut saw_disj = false;
    while let Some(raw) = disjuncts.pop() {
        let id = peel_expr(ast, raw);
        match ast.expr(id)? {
            Expr::Binary {
                op: AstOp::Or,
                lhs,
                rhs,
            } => {
                saw_disj = true;
                disjuncts.push(*rhs);
                disjuncts.push(*lhs);
            }
            Expr::Unary {
                op: UnaryOp::Not,
                operand,
            } => {
                let (conj_rows, _) = ast_conj_to_linear_rows(ast, interner, *operand, var_idx)?;
                rows.extend(conj_rows);
            }
            Expr::Binary { op, lhs, rhs } if saw_disj => {
                let (l, _) = ast_to_lin_form(ast, interner, *lhs, var_idx)?;
                let (r, _) = ast_to_lin_form(ast, interner, *rhs, var_idx)?;
                rows.extend(negated_cmp_to_rows(*op, l.add(&r.neg()))?);
            }
            _ => return None,
        }
    }
    (!rows.is_empty()).then_some(rows)
}
