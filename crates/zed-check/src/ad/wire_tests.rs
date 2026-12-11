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

#[test]
fn ad_post_facets_rejects_impure_inline_lambda_and_allows_pure_inline_lambda() {
    use crate::ad::E_AD_IMPURE_CALLEE;
    use crate::{CheckConfig, check_unit_with_config};

    let impure_src =
        "main() -> (f64, f64) = jvp((x: f64) -> { print(\"side\"); x * x }, 2.0, 1.0);\n";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), impure_src, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(impure_src),
        CheckConfig::DOT_ASSIGN,
    );
    assert!(
        typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_AD_IMPURE_CALLEE),
        "expected E_AD_IMPURE_CALLEE on impure inline lambda, got: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| d.code)
            .collect::<Vec<_>>()
    );

    // Negative control: pure inline lambda must NOT emit E_AD_IMPURE_CALLEE.
    let pure_src = "main() -> (f64, f64) = jvp((x: f64) -> x * x, 2.0, 1.0);\n";
    let mut interner2 = Interner::new();
    let parsed2 = parse_module(FileId(0), pure_src, &mut interner2);
    let prelude2 = standard_prelude_with_collections(&mut interner2);
    let resolved2 = resolve_unit(&parsed2.arena, &parsed2.top_decls, &interner2, &prelude2);
    let typed2 = check_unit_with_config(
        &parsed2.arena,
        &parsed2.top_decls,
        &resolved2,
        &mut interner2,
        Some(pure_src),
        CheckConfig::DOT_ASSIGN,
    );
    assert!(
        !typed2
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_AD_IMPURE_CALLEE),
        "unexpected E_AD_IMPURE_CALLEE on pure inline lambda: {:?}",
        typed2.diags
    );
}

#[test]
fn ad_wire_post_and_rt_compile_security_edge_paths() {
    use crate::ad::E_AD_SHAPE_MISMATCH;
    use crate::facet_wire::check_typed_unit_facets;
    use crate::rt_compile_wire::E_RT_COMPILE_REFUSED;
    use crate::{CheckConfig, check_unit_with_config};

    let run = |src: &str| {
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        assert!(parsed.errors.is_empty(), "parse errors in:\n{src}");
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let mut typed = check_unit_with_config(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &mut interner,
            Some(src),
            CheckConfig::DOT_ASSIGN,
        );
        check_typed_unit_facets(
            &mut typed,
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &mut interner,
        );
        typed
    };

    // AD shape mismatch, grad arity != 2*m, layout alias lookup, and symbolic array extent.
    let t_shape = run(
        "f(x: f64[2]) -> f64 = 0.0;\nmain() -> (f64, f64) = jvp(f, [1.0, 2.0], [1.0, 2.0, 3.0]);\n",
    );
    assert!(
        t_shape
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_AD_SHAPE_MISMATCH)
    );
    let _ = run("g(x: f64) -> f64 = x * x;\nmain() -> f64 = grad(g, 2.0);\n");
    let _ = run(
        "type Mat2 = f64[2, 2] with layout(rowMajor);\nmain(a: Mat2, b: Mat2) -> f64[2, 2] = matmul(a, b);\n",
    );
    let _ = run(
        "f(x: f64[n]) -> f64 = 0.0;\nmain(a: f64[n], b: f64[n]) -> (f64, f64) = jvp(f, a, b);\n",
    );

    // `rt_compile_wire`: @cryptosafe caller + target, impure target + memLimit, too many args,
    // non-positive workLimit, and #untrusted static arg.
    let t_crypto = run(
        "@cryptosafe\nhelper(x: int, y: int) -> int = x + y;\n@cryptosafe\nmain() -> int { f = compile(helper, 1); f(2) }\n",
    );
    assert!(
        t_crypto
            .diags
            .as_slice()
            .iter()
            .filter(|d| d.code == E_RT_COMPILE_REFUSED)
            .count()
            >= 2
    );
    let t_impure = run(
        "impure(x: int, y: int) -> int { print(\"x\"); x + y }\nmain() -> int { f = compile(impure, 1, memLimit: 100); f(2) }\n",
    );
    assert!(
        t_impure
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_RT_COMPILE_REFUSED)
    );
    let t_limits = run(
        "pure_fn(x: int) -> int = x;\nmain(raw: int with taint(#untrusted)) -> int { _ = compile(pure_fn, 1, 2); _ = compile(pure_fn, 1, workLimit: 0); _ = compile(pure_fn, raw); 0 }\n",
    );
    assert!(
        t_limits
            .diags
            .as_slice()
            .iter()
            .filter(|d| d.code == E_RT_COMPILE_REFUSED)
            .count()
            >= 3
    );
}
