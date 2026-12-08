//! Builtin void-sink and prelude-callable classification helpers shared by
//! four-form block scanning (`design/03-02 §2.1`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_syntax::ast::{Expr, ExprId};

use crate::effects::{is_builtin_or_unresolved_callee, is_builtin_write_sink_name};
use crate::env::TypeEnv;
use crate::infer::CheckInputs;

pub(super) fn is_builtin_void_sink_method(interner: &Interner, method: SymId) -> bool {
    interner
        .resolve(method)
        .is_some_and(|m| is_builtin_write_sink_name(m) || matches!(m, "send" | "emit"))
}

pub(super) fn is_prelude_def(resolved: &ResolvedUnit, def_id: DefId) -> bool {
    matches!(
        resolved.defs.get(def_id).map(|info| info.kind),
        Some(DefKind::Prelude { .. })
    )
}

pub(super) fn is_builtin_void_sink_call(inputs: &CheckInputs<'_>, callee: ExprId) -> bool {
    let Some(Expr::Name(sym)) = inputs.ast.expr(callee) else {
        return false;
    };
    is_builtin_or_unresolved_callee(inputs.resolved, callee)
        && inputs
            .interner
            .resolve(*sym)
            .is_some_and(|n| is_builtin_write_sink_name(n) || n == "emit")
}

pub(super) fn is_statement_only_expr(env: &TypeEnv, inputs: &CheckInputs<'_>, eid: ExprId) -> bool {
    let eid = super::dot_assign::unwrap_annotated(inputs.ast, eid);
    if env.blocks.is_empty_form(eid) {
        return true;
    }
    let Some(expr) = inputs.ast.expr(eid) else {
        return false;
    };
    match expr {
        Expr::MutMethodCall { .. } => true,
        Expr::Call { callee, .. } => {
            if let Some(&def_id) = env.selected_calls.get(eid.0) {
                return env.blocks.empty_defs.contains(&def_id)
                    || (is_prelude_def(inputs.resolved, def_id)
                        && is_builtin_void_sink_call(inputs, *callee));
            }
            match inputs.resolved.expr_resolution(*callee) {
                Some(Resolution::Single(def_id)) => {
                    env.blocks.empty_defs.contains(def_id)
                        || (is_prelude_def(inputs.resolved, *def_id)
                            && is_builtin_void_sink_call(inputs, *callee))
                }
                Some(Resolution::Overload(set_id)) => {
                    let cands = inputs.resolved.overload_candidates(*set_id);
                    !cands.is_empty() && cands.iter().all(|d| env.blocks.empty_defs.contains(d))
                }
                None | Some(Resolution::Error) => is_builtin_void_sink_call(inputs, *callee),
                _ => false,
            }
        }
        Expr::MethodCall { method, .. } => {
            if let Some(&def_id) = env.selected_calls.get(eid.0) {
                return env.blocks.empty_defs.contains(&def_id)
                    || (is_prelude_def(inputs.resolved, def_id)
                        && is_builtin_void_sink_method(inputs.interner, *method));
            }
            is_builtin_void_sink_method(inputs.interner, *method)
        }
        _ => false,
    }
}
