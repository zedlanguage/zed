//! Built-in callee, UFCS method, and prelude `len` fast-path dispatch helpers
//! extracted from [`crate::calls`] to keep call resolution modular.

use zed_intern::Interner;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_syntax::ast::{Expr, ExprId};
use zed_types::TypeId;

use crate::calls::{CallSite, ResolvedCallArg};
use crate::env::TypeEnv;
use crate::infer::CheckInputs;

/// Attempts built-in UFCS method dispatch (`remap`, `order`, `scan`, and
/// collection methods) when no explicit user-defined overload matched.
pub(crate) fn try_check_builtin_method(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    args: &[ResolvedCallArg],
) -> Option<TypeId> {
    if let Some(ty) = crate::remap::try_check_remap_method(
        env,
        inputs,
        site.call_id,
        site.callee_name,
        args,
        site.span,
    ) {
        return Some(ty);
    }
    if !crate::arrow_names::slots::validate_call_arg_order(env, inputs.interner, args) {
        return Some(env.arena.never);
    }
    let reordered = match crate::arrow_names::builtin::validate_and_reorder_builtin_method_args(
        env,
        inputs.ast,
        inputs.interner,
        site.call_id,
        site.callee_name,
        args,
        site.span,
    ) {
        Ok(r) => r,
        Err(()) => return Some(env.arena.never),
    };
    let args = reordered.as_deref().unwrap_or(args);
    if let Some(ty) = crate::coll_part_win::try_check_coll_part_win_method(
        env,
        inputs,
        site.call_id,
        site.callee_name,
        args,
        site.span,
    ) {
        return Some(ty);
    }
    if let Some(ty) = crate::order::try_check_order_method(
        env,
        inputs,
        site.call_id,
        site.callee_name,
        args,
        site.span,
    ) {
        return Some(ty);
    }
    if let Some(ty) = crate::scan::try_check_scan_method(env, inputs, site, args) {
        return Some(ty);
    }
    if let Some(ty) = crate::join::try_check_join_method(env, inputs, site, args) {
        return Some(ty);
    }
    if let Some(ty) = crate::stream_ops::try_check_stream_method(env, inputs, site, args) {
        return Some(ty);
    }
    if let [recv_arg] = args
        && let Some(ty) = crate::user_grammar_wire::try_check_grammar_instance_serialize(
            env,
            inputs,
            site.call_id,
            site.callee_name,
            match inputs.ast.expr(site.call_id) {
                Some(
                    zed_syntax::ast::Expr::MethodCall { receiver, .. }
                    | zed_syntax::ast::Expr::MutMethodCall { receiver, .. },
                ) => Some(*receiver),
                Some(zed_syntax::ast::Expr::Call { args, .. }) => {
                    args.first().and_then(|a| a.value)
                }
                _ => None,
            },
            recv_arg.ty,
            false,
            site.span,
        )
    {
        return Some(ty);
    }
    if let Some(ty) = crate::coll_corpus::try_check_corpus_coll_method(
        env,
        inputs,
        site.call_id,
        site.callee_name,
        args,
        site.span,
    ) {
        return Some(ty);
    }
    if let Some(ty) = crate::coll_quant::try_check_coll_quant_method(
        env,
        inputs,
        site.call_id,
        site.callee_name,
        args,
        site.span,
    ) {
        return Some(ty);
    }
    crate::coll_methods::try_check_coll_method(
        env,
        inputs,
        site.call_id,
        site.callee_name,
        args,
        site.span,
    )
}

/// Attempts built-in direct callee dispatch for collection constructors,
/// `classes`, and built-in remap helpers when the callee resolves to the
/// prelude (or is unresolved).
pub(crate) fn try_check_builtin_callee(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    args: &[ResolvedCallArg],
) -> Option<TypeId> {
    let ce = site.callee_expr?;
    let Some(Expr::Name(sym)) = inputs.ast.expr(ce) else {
        return None;
    };
    let cname = inputs.interner.resolve(*sym)?;
    if !is_prelude_or_unresolved(inputs.resolved, ce) {
        return None;
    }
    let cspan = inputs.ast.expr_span(ce).unwrap_or(site.span);
    if cname == "IntervalSet"
        && let Some(Expr::MethodCall { method, .. }) = inputs.ast.expr(site.call_id)
    {
        return crate::interval_set::check_interval_set_static_method(
            env,
            inputs.interner,
            site.call_id,
            cspan,
            *method,
            args,
            site.span,
        );
    }
    if let Some(ty) = crate::lemma_refines::try_check_lemma_builtin(env, inputs, site, cname, args)
    {
        return Some(ty);
    }
    if cname == "compile" {
        return crate::rt_compile_wire::try_check_rt_compile_call(env, inputs, site, args);
    }
    if let Some(ty) =
        crate::persist_store_wire::try_check_store_builtin_call(env, inputs, site, cname, args)
    {
        return Some(ty);
    }
    if crate::coll_ops::is_builtin_coll_ctor_name(cname) {
        return Some(crate::coll_ops::check_coll_ctor(
            env,
            inputs.ast,
            inputs.interner,
            site.call_id,
            cspan,
            cname,
            args,
            site.span,
        ));
    }
    if cname == "classes" {
        return Some(crate::group::check_classes_op(
            env,
            inputs.interner,
            site.call_id,
            cspan,
            args,
            site.span,
        ));
    }
    if let Some(ty) =
        crate::ad::wire::try_check_poly_numeric_builtin(env, inputs, site, cname, args)
    {
        return Some(ty);
    }
    if let Some(ty) = crate::ad::wire::try_check_ad_or_sym_callee(env, inputs, site, cname, args) {
        return Some(ty);
    }
    if let Some(ty) = crate::join::try_check_join_callee(env, inputs, site, cname, cspan, args) {
        return Some(ty);
    }
    if let Some(ty) =
        crate::stream_ops::try_check_stream_callee(env, inputs, site, cname, cspan, args)
    {
        return Some(ty);
    }
    if crate::remap::is_builtin_remap_fn_name(cname) {
        return crate::remap::try_check_remap_method(
            env,
            inputs,
            site.call_id,
            *sym,
            args,
            site.span,
        );
    }
    None
}

fn is_prelude_or_unresolved(resolved: &ResolvedUnit, expr_id: ExprId) -> bool {
    match resolved.expr_resolution(expr_id) {
        None | Some(Resolution::Error) => true,
        Some(Resolution::Single(def_id)) => resolved
            .def(*def_id)
            .is_some_and(|d| matches!(d.kind, zed_resolve::DefKind::Prelude { .. })),
        _ => false,
    }
}

fn is_prelude_len_def(env: &TypeEnv, interner: &Interner, def_id: DefId) -> bool {
    env.fn_sigs
        .get(&def_id)
        .is_some_and(|s| s.is_prelude && interner.resolve(s.name) == Some("len"))
}

/// Dispatches unary calls to prelude `len(x)` through the specialized
/// collection length transfer before generic overload resolution.
pub(crate) fn try_prelude_len_shortcut(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    def_id: DefId,
    args: &[ResolvedCallArg],
) -> Option<TypeId> {
    if is_prelude_len_def(env, inputs.interner, def_id) && args.len() == 1 {
        crate::coll_methods::try_check_prelude_len(
            env,
            inputs.interner,
            site.call_id,
            args[0].ty,
            site.span,
        )
    } else {
        None
    }
}

#[cfg(test)]
mod calls_builtin_tests {
    use super::*;
    use zed_span::{FileId, Span};
    use zed_syntax::ast::Expr;

    #[test]
    fn try_check_builtin_method_handles_call_expr_single_arg() {
        let mut interner = Interner::new();
        let (parsed, resolved, _) =
            crate::check_module_source(FileId(0), "main() -> int = foo(1);", &mut interner);
        let call_id = (0u32..32)
            .map(zed_syntax::ast::ExprId)
            .find(|&id| matches!(parsed.arena.expr(id), Some(Expr::Call { .. })))
            .expect("parsed Call expr");
        let mut env = TypeEnv::new(&resolved, &mut interner);
        let cname = interner.intern("nonexistent_builtin_method");
        let inputs = CheckInputs {
            ast: &parsed.arena,
            resolved: &resolved,
            interner: &interner,
            source: None,
        };
        let site = CallSite {
            call_id,
            callee_expr: None,
            callee_ty: None,
            callee_name: cname,
            span: Span::synthetic(),
        };
        let args = [ResolvedCallArg {
            label: None,
            ty: env.arena.int_ty,
            span: Span::synthetic(),
        }];
        assert!(try_check_builtin_method(&mut env, &inputs, site, &args).is_none());
    }
}
