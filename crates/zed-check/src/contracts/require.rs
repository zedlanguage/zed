//! Lower integer preconditions into callable parameter types so direct calls,
//! higher-order calls and default arguments share the normal subtype checks.

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::{Bound, Interval};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_syntax::ast::{Annot, AstArena, BinOp, Decl, DeclId, Expr, ExprId};
use zed_types::{TypeId, TypeNode};

use crate::{CheckInputs, TypeEnv, lit::eval_const_int, obligations::E_OBLIGATION_UNPROVED};

pub(crate) fn predicate(annot: &Annot) -> Option<ExprId> {
    let [arg] = annot.args.as_slice() else {
        return None;
    };
    arg.label.is_none().then_some(arg.value).flatten()
}

/// Returns the target requested by a placement precondition.
pub fn target_requirement(ast: &AstArena, interner: &Interner, a: &Annot) -> Option<SymId> {
    if interner.resolve(a.name) != Some("require") {
        return None;
    }
    let Expr::Annotated { annots, expr } = ast.expr(predicate(a)?)? else {
        return None;
    };
    let [target] = annots.as_slice() else {
        return None;
    };
    let Expr::Atom(atom) = ast.expr(*expr)? else {
        return None;
    };
    (interner.resolve(target.name) == Some("target") && target.args.is_empty()).then_some(*atom)
}

/// Exact integer domain supplied by a written parameter or member type.
/// Bounds outside the constant evaluator's fragment contribute no restriction.
pub fn integer_domain(
    ast: &AstArena,
    interner: &Interner,
    ty: zed_syntax::ast::TypeId,
) -> Option<Interval> {
    use zed_syntax::ast::{RangeKind, Type};
    let mut domain = Interval::top();
    let mut current = ty;
    while let Type::Range {
        base,
        low,
        high,
        kind,
    } = ast.ty(current)?
    {
        let value = |e| eval_const_int(ast, interner, e);
        let lo = low.and_then(value).map_or(Bound::NegInf, Bound::Finite);
        let hi = high.and_then(value).map_or(Bound::PosInf, |v| {
            Bound::Finite(if *kind == RangeKind::Below {
                v.sub(&Int::one())
            } else {
                v
            })
        });
        domain = domain.meet(&Interval::closed(lo, hi));
        current = *base;
    }
    match ast.ty(current)? {
        Type::Name(path) if path.len() == 1 && interner.resolve(path[0]) == Some("int") => {
            Some(domain)
        }
        _ => None,
    }
}

pub(crate) fn bound(
    ast: &AstArena,
    interner: &Interner,
    expr: ExprId,
) -> Option<(SymId, Interval)> {
    let Expr::Binary { op, lhs, rhs } = ast.expr(expr)? else {
        return None;
    };
    let Expr::Name(name) = ast.expr(*lhs)? else {
        return None;
    };
    let n = eval_const_int(ast, interner, *rhs)?;
    let iv = match op {
        BinOp::Ge => Interval::at_least(n),
        BinOp::Gt => Interval::at_least(n.add(&Int::one())),
        BinOp::Le => Interval::at_most(n),
        BinOp::Lt => Interval::at_most(n.sub(&Int::one())),
        BinOp::Eq => Interval::singleton(n),
        _ => return None,
    };
    Some((*name, iv))
}

/// Refines declared parameter domains before overload selection or body checking.
pub fn refine_signatures(env: &mut TypeEnv, inputs: &CheckInputs<'_>, roots: &[DeclId]) {
    let Some(require) = inputs.interner.get("require") else {
        return;
    };
    for &root in roots {
        let Some(Decl::Annotated { annots, decl }) = inputs.ast.decl(root) else {
            continue;
        };
        for a in annots.iter().filter(|a| a.name == require) {
            if target_requirement(inputs.ast, inputs.interner, a).is_none()
                && !refine_signature(env, inputs, *decl, a)
            {
                env.push_diag(DiagDoc::error(
                    E_OBLIGATION_UNPROVED,
                    a.span,
                    "cannot establish this precondition as a callable parameter refinement",
                ));
            }
        }
    }
}

fn refine_signature(env: &mut TypeEnv, inputs: &CheckInputs<'_>, decl: DeclId, a: &Annot) -> bool {
    let Some(expr) = predicate(a) else {
        return false;
    };
    let Some(id) = inputs.resolved.decl_def(decl) else {
        return false;
    };
    let Some(sig) = env.fn_sigs.get_mut(&id) else {
        return false;
    };
    if matches!(inputs.ast.expr(expr), Some(Expr::Bool(true))) {
        return true;
    }
    let Some((name, interval)) = bound(inputs.ast, inputs.interner, expr) else {
        return false;
    };
    let Some(p) = sig.params.iter_mut().find(|p| p.name == name) else {
        return false;
    };
    if !matches!(env.arena.get(p.ty), Some(TypeNode::Int(_))) {
        return false;
    }
    let restriction = env.arena.int_interval(interval);
    p.ty = env.arena.inter([p.ty, restriction]);
    if p.ty == env.arena.never {
        return false;
    }
    let params: Vec<TypeId> = sig.params.iter().map(|p| p.ty).collect();
    let ty = env.arena.func(params, sig.ret_ty);
    env.set_def_type(id, ty);
    true
}
