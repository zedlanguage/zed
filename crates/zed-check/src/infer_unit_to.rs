//! Type rule for the built-in explicit unit conversion `x.to("unit")`
//! (`design/04-04 §4.9`).
//!
//! The receiver keeps its numeric carrier, widened to the full carrier type
//! because the converted value differs from any literal refinement of the
//! receiver. The unit rule and the runtime rescale are produced later by the
//! unit pass (`facet_wire::units_lower`) and recorded in
//! [`crate::env::TypedUnit::unit_rewrites`]; elaboration refuses a `.to` call
//! that has no recorded rewrite.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_syntax::ast::{CallArg, Expr, ExprId};
use zed_types::{FloatDomain, TypeId, TypeNode};

use crate::env::TypeEnv;
use crate::infer::{CheckInputs, record};

/// Types `id` as a unit conversion when it is `recv.to("text")` on a numeric
/// receiver, consuming the receiver type on `vals`. Returns `false` (and
/// leaves `vals` untouched) for every other method call.
pub(crate) fn try_type_unit_to(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    method: SymId,
    args: &[CallArg],
    vals: &mut Vec<TypeId>,
) -> bool {
    if inputs.interner.resolve(method) != Some("to")
        || !matches!(inputs.ast.expr(id), Some(Expr::MethodCall { .. }))
    {
        return false;
    }
    let Some(arg) = unit_text_arg(inputs, args) else {
        return false;
    };
    let Some(widened) = vals.last().and_then(|&t| widened_carrier(env, t)) else {
        return false;
    };
    vals.pop();
    let str_ty = env.arena.str_ty;
    env.set_expr_type(arg, str_ty);
    record(env, id, widened, vals);
    true
}

/// The single unlabeled string-literal argument of a `.to` call.
fn unit_text_arg(inputs: &CheckInputs<'_>, args: &[CallArg]) -> Option<ExprId> {
    let [arg] = args else {
        return None;
    };
    let value = arg.value.filter(|_| arg.label.is_none())?;
    matches!(inputs.ast.expr(value), Some(Expr::String(_))).then_some(value)
}

/// The unrefined carrier type of a numeric receiver (`int`, `rat`, `f32`,
/// `f64`); `None` for every other type.
fn widened_carrier(env: &TypeEnv, ty: TypeId) -> Option<TypeId> {
    let a = &env.arena;
    match a.get(ty)? {
        TypeNode::Int(_) => Some(a.int_ty),
        TypeNode::Rat => Some(a.rat_ty),
        TypeNode::Float(FloatDomain::F64(_)) => Some(a.f64_ty),
        TypeNode::Float(FloatDomain::F32(_)) => Some(a.f32_ty),
        _ => None,
    }
}
