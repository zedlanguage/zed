//! Shared fold-policy annotation validation, monoid combiner classification,
//! and `PrimOp::ParFold` lowering helpers for surface `lhs >< rhs` (`R3-04`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_kernel::Prim as KPrim;
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, BinOp, Expr, ExprId};
use zed_types::{is_subtype, without_atoms};
use zed_zir::IntrinsicId;
use zed_zir::par_fold_flags;

use crate::diag::invalid_op_diag;
use crate::elab::reduce_par_lower::extract_coll_elem_ty;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;

/// Surface reduction evaluation policy attached via `@canonicalTree`, `@compensated`, or `@exact`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum SurfaceFoldPolicy {
    /// No explicit policy annotation: canonical balanced tree for associative monoids.
    Default,
    /// Explicit `@canonicalTree` balanced binary-decomposition tree.
    CanonicalTree,
    /// Explicit `@compensated` Neumaier compensated canonical tree (`f64` `+` only).
    Compensated,
    /// Explicit `@exact` 34-limb exact superaccumulator (`f64` `+` only).
    Exact,
}

/// Associative monoid combiner recognized for direct `PrimOp::ParFold` / canonical-tree lowering.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum ParFoldCombiner {
    Add,
    Mul,
    Min,
    Max,
    And,
    Or,
    ParAnd,
    ParOr,
    BitAnd,
    BitOr,
    BitXor,
}

impl ParFoldCombiner {
    pub(crate) const fn flag_op(self) -> u8 {
        match self {
            Self::Add => par_fold_flags::op::ADD,
            Self::Mul => par_fold_flags::op::MUL,
            Self::Min => par_fold_flags::op::MIN,
            Self::Max => par_fold_flags::op::MAX,
            Self::And => par_fold_flags::op::AND,
            Self::Or => par_fold_flags::op::OR,
            Self::ParAnd => par_fold_flags::op::PAR_AND,
            Self::ParOr => par_fold_flags::op::PAR_OR,
            Self::BitAnd => par_fold_flags::op::BIT_AND,
            Self::BitOr => par_fold_flags::op::BIT_OR,
            Self::BitXor => par_fold_flags::op::BIT_XOR,
        }
    }

    pub(crate) const fn kernel_prim(self) -> KPrim {
        match self {
            Self::Add => KPrim::Add,
            Self::Mul => KPrim::Mul,
            Self::Min => KPrim::Min,
            Self::Max => KPrim::Max,
            Self::And | Self::ParAnd => KPrim::And,
            Self::Or | Self::ParOr => KPrim::Or,
            Self::BitAnd => KPrim::BitAnd,
            Self::BitOr => KPrim::BitOr,
            Self::BitXor => KPrim::BitXor,
        }
    }
}

fn parse_policy_annot(interner: &Interner, annot: &Annot) -> Option<SurfaceFoldPolicy> {
    match interner.resolve(annot.name)? {
        "canonicalTree" => Some(SurfaceFoldPolicy::CanonicalTree),
        "compensated" => Some(SurfaceFoldPolicy::Compensated),
        "exact" => Some(SurfaceFoldPolicy::Exact),
        _ => None,
    }
}

/// Inspects an `Expr::Annotated` node during typechecking (`FinishAnnotated`) and
/// fails closed on misplaced, conflicting, or carrier/operator-mismatched fold
/// policy annotations (`@canonicalTree`, `@compensated`, `@exact`).
pub(crate) fn validate_annotated_fold_policy(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
) {
    let Some(Expr::Annotated { annots, expr }) = inputs.ast.expr(id) else {
        return;
    };
    let mut found: Option<(SurfaceFoldPolicy, Span)> = None;
    for annot in annots {
        let Some(pol) = parse_policy_annot(inputs.interner, annot) else {
            continue;
        };
        if annot.has_parens || !annot.args.is_empty() {
            emit_policy_err(
                env,
                inputs,
                annot.span,
                "fold policy annotation does not take arguments",
            );
            return;
        }
        if found.is_some() {
            emit_policy_err(
                env,
                inputs,
                annot.span,
                "conflicting fold policy annotations on the same reduction",
            );
            return;
        }
        found = Some((pol, annot.span));
    }
    let Some((pol, span)) = found else {
        return;
    };
    let mut cur = *expr;
    while let Some(Expr::Annotated {
        annots: inner_annots,
        expr: next,
    }) = inputs.ast.expr(cur)
    {
        if inner_annots
            .iter()
            .any(|a| parse_policy_annot(inputs.interner, a).is_some())
        {
            emit_policy_err(
                env,
                inputs,
                span,
                "conflicting fold policy annotations on the same reduction",
            );
            return;
        }
        cur = *next;
    }
    let Some(Expr::Binary {
        op: BinOp::Reduce,
        lhs,
        rhs,
    }) = inputs.ast.expr(cur)
    else {
        emit_policy_err(
            env,
            inputs,
            span,
            "fold policy annotation (`@canonicalTree`/`@compensated`/`@exact`) may only annotate a `><` reduction",
        );
        return;
    };
    validate_policy_for_reduce(env, inputs, pol, *lhs, *rhs, span);
}

fn validate_policy_for_reduce(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pol: SurfaceFoldPolicy,
    lhs: ExprId,
    rhs: ExprId,
    span: Span,
) {
    let comb = recognize_combiner(inputs.ast, inputs.resolved, inputs.interner, rhs, |_| None);
    let rhs_op = unwrap_expr_op(inputs.ast, rhs);
    match pol {
        SurfaceFoldPolicy::Compensated | SurfaceFoldPolicy::Exact => {
            if comb != Some(ParFoldCombiner::Add) {
                emit_policy_err(
                    env,
                    inputs,
                    span,
                    "`@compensated` and `@exact` require `+` addition as the `><` combiner",
                );
                return;
            }
            if let Some(lhs_ty) = env.expr_types.get(lhs.0).copied() {
                let pure_l = without_atoms(&mut env.arena, lhs_ty);
                if let Some(elem_ty) = extract_coll_elem_ty(&env.arena, pure_l)
                    && elem_ty != env.arena.never
                    && elem_ty != env.arena.any
                    && !is_subtype(&env.arena, elem_ty, env.arena.f64_ty).unwrap_or(false)
                {
                    emit_policy_err(
                        env,
                        inputs,
                        span,
                        "`@compensated` and `@exact` require an `f64` collection",
                    );
                }
            }
        }
        SurfaceFoldPolicy::CanonicalTree => {
            if matches!(
                rhs_op,
                Some(BinOp::Sub | BinOp::Div | BinOp::IntDiv | BinOp::Mod | BinOp::Pow)
            ) {
                emit_policy_err(
                    env,
                    inputs,
                    span,
                    "`@canonicalTree` requires an associative reduction operator",
                );
            }
        }
        SurfaceFoldPolicy::Default => {}
    }
}

fn emit_policy_err(env: &mut TypeEnv, inputs: &CheckInputs<'_>, span: Span, msg: &str) {
    env.diags.push(invalid_op_diag(
        &env.arena,
        inputs.interner,
        span,
        "><",
        &[],
        msg,
    ));
}

fn unwrap_expr_op(ast: &AstArena, mut expr: ExprId) -> Option<BinOp> {
    loop {
        match ast.expr(expr) {
            Some(Expr::OpFunc(op)) => return Some(*op),
            Some(Expr::Annotated { expr: inner, .. }) => expr = *inner,
            Some(Expr::Lambda { params, body }) if params.len() == 2 => {
                if let Some(Expr::Binary { op, .. }) = ast.expr(strip_annots(ast, *body)) {
                    return Some(*op);
                }
                return None;
            }
            _ => return None,
        }
    }
}

fn strip_annots(ast: &AstArena, mut expr: ExprId) -> ExprId {
    while let Some(Expr::Annotated { expr: inner, .. }) = ast.expr(expr) {
        expr = *inner;
    }
    expr
}

/// If `eid` is an `Expr::Annotated` carrying a fold policy annotation around a
/// `lhs >< rhs` reduction, returns `(policy, reduce_eid, lhs, rhs)`.
pub(crate) fn unwrap_annotated_reduce(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
) -> Option<(SurfaceFoldPolicy, ExprId, ExprId, ExprId)> {
    let mut pol: Option<SurfaceFoldPolicy> = None;
    let mut cur = eid;
    while let Some(Expr::Annotated { annots, expr }) = ast.expr(cur) {
        for annot in annots {
            if let Some(p) = parse_policy_annot(interner, annot) {
                pol = Some(p);
            }
        }
        cur = *expr;
    }
    let pol = pol?;
    match ast.expr(cur) {
        Some(Expr::Binary {
            op: BinOp::Reduce,
            lhs,
            rhs,
        }) => Some((pol, cur, *lhs, *rhs)),
        _ => None,
    }
}

/// Recognizes a bare prelude combiner (`min`, `max`, `bitAnd`, `bitOr`, `bitXor`)
/// only when resolved directly to `DefKind::Prelude` (never shadowed user functions).
pub(crate) fn recognize_prelude_name(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    expr: ExprId,
) -> Option<ParFoldCombiner> {
    let inner = strip_annots(ast, expr);
    let Some(Expr::Name(sym)) = ast.expr(inner) else {
        return None;
    };
    let Some(Resolution::Single(def_id)) = resolved.expr_resolution(inner) else {
        return None;
    };
    if !matches!(
        resolved.def(*def_id).map(|d| &d.kind),
        Some(DefKind::Prelude { .. })
    ) {
        return None;
    }
    match interner.resolve(*sym)? {
        "min" => Some(ParFoldCombiner::Min),
        "max" => Some(ParFoldCombiner::Max),
        "bitAnd" => Some(ParFoldCombiner::BitAnd),
        "bitOr" => Some(ParFoldCombiner::BitOr),
        "bitXor" => Some(ParFoldCombiner::BitXor),
        _ => None,
    }
}

fn recognize_named_combiner(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    expr: ExprId,
    intrinsic_of: &impl Fn(DefId) -> Option<IntrinsicId>,
) -> Option<ParFoldCombiner> {
    if let Some(c) = recognize_prelude_name(ast, resolved, interner, expr) {
        return Some(c);
    }
    let inner = strip_annots(ast, expr);
    let Some(Resolution::Single(def_id)) = resolved.expr_resolution(inner) else {
        return None;
    };
    match intrinsic_of(*def_id)? {
        IntrinsicId::MathMinIeee => Some(ParFoldCombiner::Min),
        IntrinsicId::MathMaxIeee => Some(ParFoldCombiner::Max),
        _ => None,
    }
}

/// Recognizes an associative monoid combiner in `rhs` (`OpFunc`, prelude builtin,
/// `@intrinsic("math.min_ieee"|"math.max_ieee")`, or pure 2-arg lambda wrapping one).
pub(crate) fn recognize_combiner(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    rhs: ExprId,
    intrinsic_of: impl Fn(DefId) -> Option<IntrinsicId>,
) -> Option<ParFoldCombiner> {
    let inner = strip_annots(ast, rhs);
    match ast.expr(inner)? {
        Expr::OpFunc(op) => binop_to_combiner(*op),
        Expr::Name(_) => recognize_named_combiner(ast, resolved, interner, inner, &intrinsic_of),
        Expr::Lambda { params, body } if params.len() == 2 && params[0].name != params[1].name => {
            let (p0, p1) = (params[0].name, params[1].name);
            match ast.expr(strip_annots(ast, *body))? {
                Expr::Binary { op, lhs, rhs } if is_param_pair(ast, *lhs, *rhs, p0, p1) => {
                    binop_to_combiner(*op)
                }
                Expr::Call { callee, args } if args.len() == 2 => {
                    let (Some(a), Some(b)) = (args[0].value, args[1].value) else {
                        return None;
                    };
                    if is_param_pair(ast, a, b, p0, p1) {
                        recognize_named_combiner(ast, resolved, interner, *callee, &intrinsic_of)
                    } else {
                        None
                    }
                }
                _ => None,
            }
        }
        _ => None,
    }
}

const fn binop_to_combiner(op: BinOp) -> Option<ParFoldCombiner> {
    match op {
        BinOp::Add => Some(ParFoldCombiner::Add),
        BinOp::Mul => Some(ParFoldCombiner::Mul),
        BinOp::And => Some(ParFoldCombiner::And),
        BinOp::Or => Some(ParFoldCombiner::Or),
        BinOp::ParAnd => Some(ParFoldCombiner::ParAnd),
        BinOp::ParOr => Some(ParFoldCombiner::ParOr),
        _ => None,
    }
}

fn is_param_pair(ast: &AstArena, lhs: ExprId, rhs: ExprId, p0: SymId, p1: SymId) -> bool {
    matches!(
        (
            ast.expr(strip_annots(ast, lhs)),
            ast.expr(strip_annots(ast, rhs)),
        ),
        (Some(Expr::Name(a)), Some(Expr::Name(b)))
            if (*a == p0 && *b == p1) || (*a == p1 && *b == p0)
    )
}

#[cfg(test)]
#[path = "reduce_plan_cov_tests.rs"]
mod cov_tests;
