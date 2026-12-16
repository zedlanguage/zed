//! Iterative precedence, head-safety, and open-`if` analysis helpers for [`super::Fmt`].

use crate::ast::{Annot, AstArena, BinOp, Decl, DeclId, Expr, ExprId, IfStyle, ParBoolOp, UnaryOp};

use super::{
    Fmt, PREC_ADD, PREC_AND, PREC_ATOM, PREC_ELSE, PREC_EQ, PREC_INFIX, PREC_LAMBDA, PREC_MUL,
    PREC_OR, PREC_POSTFIX, PREC_POW, PREC_PREFIX, PREC_RANGE, PREC_REDUCE, PREC_REL,
};

const fn is_infix_guarded_binop(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Add
            | BinOp::Sub
            | BinOp::Concat
            | BinOp::Mul
            | BinOp::Div
            | BinOp::IntDiv
            | BinOp::Mod
            | BinOp::Pow
    )
}

/// Returns `true` when `id` as an immediate operand of `~infix~` must be
/// parenthesized under Zed's non-transitive infix precedence rule
/// (`design/02-02 §3`: arithmetic/power on either side, unary `-` on the left
/// or on a non-numeric-literal right operand, and unary `!` on either side).
#[must_use]
pub fn infix_operand_needs_parens(arena: &AstArena, id: ExprId, is_lhs: bool) -> bool {
    match arena.expr(id) {
        Some(Expr::Binary { op, .. }) => is_infix_guarded_binop(*op),
        Some(Expr::Unary {
            op: UnaryOp::Neg,
            operand,
        }) => {
            is_lhs
                || !matches!(
                    arena.expr(*operand),
                    Some(Expr::Int(_) | Expr::Float(_) | Expr::Rat(_))
                )
        }
        Some(Expr::Unary {
            op: UnaryOp::Not, ..
        }) => true,
        _ => false,
    }
}

/// True if `id` begins with `{ ... }` at expression-start (iterative `O(depth)`).
pub(super) fn starts_with_block_of(arena: &AstArena, id: ExprId) -> bool {
    starts_with_brace_of(arena, id, true)
}

/// True if `arm` in `if cond then <then> else <else>` needs explicit parens
/// to avoid `E_MIXED_IF_BRANCH_FORM` or `else`-stealing on reparse.
pub(super) fn then_else_arm_needs_parens_of(
    arena: &AstArena,
    arm: ExprId,
    has_following_else: bool,
) -> bool {
    expr_prec_of(arena, arm) >= PREC_OR
        && (starts_with_brace_of(arena, arm, false)
            || (has_following_else && ends_with_open_if_of(arena, arm)))
}

fn starts_with_brace_of(arena: &AstArena, mut id: ExprId, include_literals: bool) -> bool {
    loop {
        match arena.expr(id) {
            Some(Expr::Block { .. }) => return true,
            Some(Expr::Record(_) | Expr::Display(_)) => return include_literals,
            Some(
                Expr::Binary { lhs, .. }
                | Expr::InfixCall { lhs, .. }
                | Expr::Is { expr: lhs, .. }
                | Expr::Range { start: lhs, .. }
                | Expr::Call { callee: lhs, .. }
                | Expr::MethodCall { receiver: lhs, .. }
                | Expr::MutMethodCall { receiver: lhs, .. }
                | Expr::Field { receiver: lhs, .. }
                | Expr::SafeField { receiver: lhs, .. }
                | Expr::ReadFacet { receiver: lhs, .. }
                | Expr::Index { receiver: lhs, .. }
                | Expr::Else { expr: lhs, .. }
                | Expr::With { base: lhs, .. }
                | Expr::WithFacet { base: lhs, .. }
                | Expr::Without { base: lhs, .. }
                | Expr::Remap(crate::ast::RemapClause { source: lhs, .. }),
            ) => id = *lhs,
            Some(Expr::ParBool { operands, .. }) => {
                if let Some(&first) = operands.first() {
                    id = first;
                } else {
                    return false;
                }
            }
            _ => return false,
        }
    }
}

/// True if `id` contains an unparenthesized `{ ... }` that would confuse an
/// `if`/`match`/`for` head (iterative DFS, invoked at most once per head root).
pub(super) fn head_unsafe_of(arena: &AstArena, root: ExprId) -> bool {
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        let Some(e) = arena.expr(id) else {
            continue;
        };
        match e {
            Expr::Block { .. } => return true,
            Expr::Unary { operand, .. } | Expr::Annotated { expr: operand, .. } => {
                stack.push(*operand);
            }
            Expr::ParBool { operands, .. } => stack.extend(operands.iter().copied()),
            Expr::Binary { lhs, rhs, .. } | Expr::InfixCall { lhs, rhs, .. } => {
                stack.push(*lhs);
                stack.push(*rhs);
            }
            Expr::Is { expr, .. }
            | Expr::Call { callee: expr, .. }
            | Expr::MethodCall { receiver: expr, .. }
            | Expr::MutMethodCall { receiver: expr, .. }
            | Expr::Field { receiver: expr, .. }
            | Expr::SafeField { receiver: expr, .. }
            | Expr::ReadFacet { receiver: expr, .. }
            | Expr::Index { receiver: expr, .. }
            | Expr::With { base: expr, .. }
            | Expr::WithFacet { base: expr, .. }
            | Expr::Without { base: expr, .. } => stack.push(*expr),
            Expr::Remap(r) => r.for_each_child_expr(|e| stack.push(e)),
            Expr::Range { start, end, .. } => {
                stack.push(*start);
                if let Some(hi) = end {
                    stack.push(*hi);
                }
            }
            Expr::Else { expr, arms } => {
                if arms.len() >= 2 {
                    return true;
                }
                stack.push(*expr);
                for arm in arms {
                    stack.push(arm.body);
                }
            }
            _ => {}
        }
    }
    false
}

pub(super) fn expr_prec_of(arena: &AstArena, id: ExprId) -> u8 {
    match arena.expr(id) {
        Some(Expr::Lambda { .. }) => PREC_LAMBDA,
        Some(Expr::Else { .. }) => PREC_ELSE,
        Some(Expr::Binary { op, .. }) => bin_prec(*op),
        Some(Expr::ParBool { op, .. }) => par_bool_prec(*op),
        Some(Expr::Annotated { .. }) => PREC_OR,
        Some(Expr::If { .. }) if arena.if_style(id) == IfStyle::ThenElse => PREC_OR,
        Some(Expr::Is { .. }) => PREC_REL,
        Some(
            Expr::With { .. } | Expr::WithFacet { .. } | Expr::Without { .. } | Expr::Remap(_),
        ) => PREC_REDUCE,
        Some(Expr::Range { .. }) => PREC_RANGE,
        Some(Expr::InfixCall { .. }) => PREC_INFIX,
        Some(Expr::Unary { .. }) => PREC_PREFIX,
        Some(
            Expr::Call { .. }
            | Expr::MethodCall { .. }
            | Expr::MutMethodCall { .. }
            | Expr::Field { .. }
            | Expr::SafeField { .. }
            | Expr::ReadFacet { .. }
            | Expr::Index { .. },
        ) => PREC_POSTFIX,
        _ => PREC_ATOM,
    }
}

/// True if formatting `id` without outer parens ends with an open `if ... { ... }`
/// lacking an `else` clause, which would steal a following `else`.
pub(super) fn ends_with_open_if_of(arena: &AstArena, mut id: ExprId) -> bool {
    loop {
        match arena.expr(id) {
            Some(Expr::If {
                else_branch: None, ..
            }) => return true,
            Some(Expr::If {
                else_branch: Some(eb),
                ..
            }) => id = *eb,
            Some(Expr::Binary { op, rhs, .. }) => {
                let (_, rp) = bin_prec_bounds(*op);
                if expr_prec_of(arena, *rhs) < rp {
                    return false;
                }
                id = *rhs;
            }
            Some(Expr::InfixCall { rhs, .. }) => {
                if expr_prec_of(arena, *rhs) < PREC_INFIX + 1 {
                    return false;
                }
                id = *rhs;
            }
            Some(Expr::Unary { operand, .. }) => {
                if expr_prec_of(arena, *operand) < PREC_PREFIX {
                    return false;
                }
                id = *operand;
            }
            Some(Expr::Range { end: Some(hi), .. }) => {
                if expr_prec_of(arena, *hi) < PREC_RANGE + 1 {
                    return false;
                }
                id = *hi;
            }
            Some(Expr::ParBool { op, operands }) => {
                let Some(&last) = operands.last() else {
                    return false;
                };
                if expr_prec_of(arena, last) < par_bool_prec(*op) + 1 {
                    return false;
                }
                id = last;
            }
            Some(Expr::Annotated { expr, .. }) => {
                if expr_prec_of(arena, *expr) < PREC_OR {
                    return false;
                }
                id = *expr;
            }
            _ => return false,
        }
    }
}

pub(super) fn binary_lhs_min_prec_of(arena: &AstArena, op: BinOp, lhs: ExprId, base_lp: u8) -> u8 {
    match (op, arena.expr(lhs)) {
        (
            BinOp::And,
            Some(Expr::ParBool {
                op: ParBoolOp::And, ..
            }),
        )
        | (
            BinOp::Or,
            Some(Expr::ParBool {
                op: ParBoolOp::Or, ..
            }),
        )
        | (BinOp::Or, Some(Expr::Annotated { .. })) => base_lp + 1,
        (BinOp::Or, Some(Expr::If { .. })) if arena.if_style(lhs) == IfStyle::ThenElse => {
            base_lp + 1
        }
        _ => base_lp,
    }
}

pub(super) fn needs_brace_body_parens_of(arena: &AstArena, body: ExprId) -> bool {
    !matches!(arena.expr(body), Some(Expr::Block { .. })) && starts_with_block_of(arena, body)
}

/// True if `id` starts with a parenthesized `(params) -> ...` lambda head that
/// `else_pattern_arrow_end_at` would mistake for an `else` arm after `,`.
pub(super) fn starts_with_paren_lambda_of(arena: &AstArena, id: ExprId) -> bool {
    let Some(Expr::Lambda { params, .. }) = arena.expr(id) else {
        return false;
    };
    let [p] = params.as_slice() else {
        return true;
    };
    p.ty.is_some()
        || p.default.is_some()
        || arena.is_erased_param(p)
        || arena.expr_param_pat(id, 0).is_some()
}

/// True if formatting `id` without outer parens ends with a trailing `else`
/// clause (directly or as the body of one or more lambdas) that would absorb
/// a following `, (params) -> ...` item as an additional `else` arm.
pub(super) fn ends_with_else_of(arena: &AstArena, mut id: ExprId) -> bool {
    loop {
        match arena.expr(id) {
            Some(Expr::Else { .. }) => return true,
            Some(Expr::Lambda { body, .. }) => id = *body,
            _ => return false,
        }
    }
}

/// Minimum precedence for `item` when followed by `, next` in a tuple or call.
pub(super) fn comma_item_min_prec_of(arena: &AstArena, item: ExprId, next: Option<ExprId>) -> u8 {
    if ends_with_else_of(arena, item) && next.is_some_and(|n| starts_with_paren_lambda_of(arena, n))
    {
        PREC_OR
    } else {
        PREC_LAMBDA
    }
}

impl Fmt<'_> {
    pub(super) fn starts_with_block(&self, id: ExprId) -> bool {
        starts_with_block_of(self.arena, id)
    }

    pub(super) fn head_unsafe(&self, root: ExprId) -> bool {
        head_unsafe_of(self.arena, root)
    }

    pub(super) fn expr_prec(&self, id: ExprId) -> u8 {
        expr_prec_of(self.arena, id)
    }

    pub(super) fn ends_with_open_if(&self, id: ExprId) -> bool {
        ends_with_open_if_of(self.arena, id)
    }
    pub(super) fn expand_par_bool(&mut self, op: ParBoolOp, operands: &[ExprId], ind: usize) {
        let child_prec = par_bool_prec(op) + 1;
        for (i, &operand) in operands.iter().enumerate() {
            if i > 0 {
                self.push_char(' ');
                self.push_str(op.as_str());
                self.push_char(' ');
            }
            self.push_expr(operand, child_prec, ind, false);
        }
    }

    pub(super) fn expand_annotated_expr(
        &mut self,
        id: ExprId,
        annots: &[Annot],
        expr: ExprId,
        ind: usize,
    ) {
        for (ai, a) in annots.iter().enumerate() {
            let annot_idx = u32::try_from(ai).unwrap_or(u32::MAX);
            self.push_char('@');
            self.push_sym(a.name);
            if a.has_parens || !a.args.is_empty() {
                self.push_call_args_with(&a.args, ind, |arena, arg_idx| {
                    arena.annot_expr_arg_sort_dir(id, annot_idx, arg_idx)
                });
            }
            self.push_char(' ');
        }
        if annot_operand_needs_parens(self.arena, annots, expr) {
            self.push_char('(');
            self.push_expr(expr, PREC_LAMBDA, ind, false);
            self.push_char(')');
        } else {
            self.push_expr(expr, PREC_OR, ind, false);
        }
    }

    pub(super) fn binary_lhs_min_prec(&self, op: BinOp, lhs: ExprId, base_lp: u8) -> u8 {
        binary_lhs_min_prec_of(self.arena, op, lhs, base_lp)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ExprLead {
    Minus,
    LParen,
    Other,
}

pub(super) fn leading_token_of(arena: &AstArena, mut id: ExprId, mut min_prec: u8) -> ExprLead {
    loop {
        if expr_prec_of(arena, id) < min_prec {
            return ExprLead::LParen;
        }
        match arena.expr(id) {
            Some(Expr::Unary {
                op: UnaryOp::Neg, ..
            }) => return ExprLead::Minus,
            Some(Expr::Tuple(_) | Expr::OpFunc(_)) => return ExprLead::LParen,
            Some(Expr::Binary { op, lhs, .. }) => {
                let (base_lp, _) = bin_prec_bounds(*op);
                min_prec = binary_lhs_min_prec_of(arena, *op, *lhs, base_lp);
                id = *lhs;
            }
            Some(Expr::InfixCall { lhs, .. }) => {
                if infix_operand_needs_parens(arena, *lhs, true) {
                    return ExprLead::LParen;
                }
                min_prec = PREC_INFIX;
                id = *lhs;
            }
            Some(Expr::ParBool { op, operands }) => {
                let Some(&first) = operands.first() else {
                    return ExprLead::Other;
                };
                min_prec = par_bool_prec(*op) + 1;
                id = first;
            }
            Some(
                Expr::Call { callee: lhs, .. }
                | Expr::MethodCall { receiver: lhs, .. }
                | Expr::MutMethodCall { receiver: lhs, .. }
                | Expr::Field { receiver: lhs, .. }
                | Expr::SafeField { receiver: lhs, .. }
                | Expr::ReadFacet { receiver: lhs, .. }
                | Expr::Index { receiver: lhs, .. },
            ) => {
                min_prec = PREC_POSTFIX;
                id = *lhs;
            }
            Some(Expr::Is { expr: lhs, .. }) => {
                min_prec = PREC_REL + 1;
                id = *lhs;
            }
            Some(Expr::Range { start: lhs, .. }) => {
                min_prec = PREC_RANGE + 1;
                id = *lhs;
            }
            Some(
                Expr::With { base: lhs, .. }
                | Expr::WithFacet { base: lhs, .. }
                | Expr::Without { base: lhs, .. }
                | Expr::Remap(crate::ast::RemapClause { source: lhs, .. }),
            ) => {
                min_prec = PREC_REDUCE;
                id = *lhs;
            }
            Some(Expr::Else { expr: lhs, .. }) => {
                min_prec = PREC_ELSE + 1;
                id = *lhs;
            }
            _ => return ExprLead::Other,
        }
    }
}

pub(super) fn annot_operand_needs_parens(arena: &AstArena, annots: &[Annot], expr: ExprId) -> bool {
    let Some(last) = annots.last() else {
        return false;
    };
    let last_has_parens = last.has_parens || !last.args.is_empty();
    let lead = leading_token_of(arena, expr, PREC_OR);
    (last_has_parens && lead == ExprLead::Minus) || (!last_has_parens && lead == ExprLead::LParen)
}

pub(super) fn annot_decl_expr_needs_parens(
    arena: &AstArena,
    annots: &[Annot],
    decl: DeclId,
) -> Option<ExprId> {
    let Some(Decl::Expr(expr)) = arena.decl(decl) else {
        return None;
    };
    let last = annots.last()?;
    let last_has_parens = last.has_parens || !last.args.is_empty();
    if last_has_parens && leading_token_of(arena, *expr, PREC_LAMBDA) == ExprLead::Minus {
        Some(*expr)
    } else {
        None
    }
}

pub(super) const fn par_bool_prec(op: ParBoolOp) -> u8 {
    match op {
        ParBoolOp::Or => PREC_OR,
        ParBoolOp::And => PREC_AND,
    }
}

pub(super) const fn bin_prec(op: BinOp) -> u8 {
    match op {
        BinOp::Or | BinOp::ParOr => PREC_OR,
        BinOp::And | BinOp::ParAnd => PREC_AND,
        BinOp::Eq | BinOp::Ne => PREC_EQ,
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::In | BinOp::NotIn => PREC_REL,
        BinOp::Reduce => PREC_REDUCE,
        BinOp::Add | BinOp::Sub | BinOp::Concat => PREC_ADD,
        BinOp::Mul | BinOp::Div | BinOp::IntDiv | BinOp::Mod => PREC_MUL,
        BinOp::Pow => PREC_POW,
    }
}

pub(super) const fn bin_prec_bounds(op: BinOp) -> (u8, u8) {
    let p = bin_prec(op);
    match op {
        BinOp::Pow => (PREC_POSTFIX, PREC_PREFIX),
        BinOp::Reduce => (PREC_REDUCE, PREC_POSTFIX),
        BinOp::Eq
        | BinOp::Ne
        | BinOp::Lt
        | BinOp::Le
        | BinOp::Gt
        | BinOp::Ge
        | BinOp::In
        | BinOp::NotIn => (p + 1, p + 1),
        _ => (p, p + 1),
    }
}
