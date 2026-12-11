//! Unit tests covering fallback and guard paths in [`super`] (`ad/wire.rs`).

use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::{FileId, Span};
use zed_syntax::ast::{Expr, ExprId};
use zed_syntax::parse_module;

use crate::calls::{CallSite, ResolvedCallArg};
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::standard_prelude_with_collections;

use super::{
    AdTarget, resolve_ad_target, try_check_ad_or_sym_callee, try_check_poly_numeric_builtin,
};

#[test]
fn resolve_ad_target_fallback_and_builtin_guards() {
    let src = "f(x: f64) -> f64 = x;\nmain() -> f64 = f(1.0);";
    let mut interner = Interner::new();
    let abs_sym = interner.intern("abs");
    let jvp_sym = interner.intern("jvp");
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let f_def = resolved.decl_def(parsed.top_decls[0]).expect("f def");
    let fn_ty = env.arena.func(vec![env.arena.f64_ty], env.arena.f64_ty);
    env.set_def_type(f_def, fn_ty);

    // Find the `f` callee ExprId inside `main` without inserting it into `env.expr_types`.
    let mut call_eid = None;
    let mut callee_eid = None;
    let mut lit_eid = None;
    for idx in 0..parsed.arena.expr_count() {
        let eid = ExprId(idx as u32);
        match parsed.arena.expr(eid) {
            Some(Expr::Call { callee, .. }) => {
                call_eid = Some(eid);
                callee_eid = Some(*callee);
            }
            Some(Expr::Float(_)) => lit_eid = Some(eid),
            _ => {}
        }
    }
    let callee_eid = callee_eid.expect("callee expr");
    let lit_eid = lit_eid.expect("lit expr");
    let call_eid = call_eid.expect("call expr");

    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        source: Some(src),
    };

    // Fallback via `resolved.expr_resolution` + `env.def_types` when `expr_types` has no entry.
    assert_eq!(
        resolve_ad_target(&env, &inputs, callee_eid),
        Some((AdTarget::TopFunc(f_def), fn_ty))
    );
    // Unresolved literal with no `expr_types` entry returns None.
    assert_eq!(resolve_ad_target(&env, &inputs, lit_eid), None);

    // `try_check_poly_numeric_builtin` with `callee_expr: None` and unresolved callee expr.
    let arg = ResolvedCallArg {
        label: None,
        ty: env.arena.f64_ty,
        span: Span::synthetic(),
    };
    let site_no_callee = CallSite {
        call_id: call_eid,
        callee_expr: None,
        callee_ty: None,
        callee_name: abs_sym,
        span: Span::synthetic(),
    };
    assert_eq!(
        try_check_poly_numeric_builtin(&mut env, &inputs, site_no_callee, "abs", &[arg]),
        None
    );
    let site_unresolved_callee = CallSite {
        call_id: call_eid,
        callee_expr: Some(lit_eid),
        callee_ty: None,
        callee_name: abs_sym,
        span: Span::synthetic(),
    };
    assert_eq!(
        try_check_poly_numeric_builtin(&mut env, &inputs, site_unresolved_callee, "abs", &[arg]),
        Some(env.arena.f64_ty)
    );

    // `try_check_ad_or_sym_callee` on a non-Call ExprId returns None.
    let site_non_call = CallSite {
        call_id: lit_eid,
        callee_expr: Some(callee_eid),
        callee_ty: None,
        callee_name: jvp_sym,
        span: Span::synthetic(),
    };
    assert_eq!(
        try_check_ad_or_sym_callee(&mut env, &inputs, site_non_call, "jvp", &[]),
        None
    );
}
