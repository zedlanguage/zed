//! Pattern binder ordering, constructor pattern preservation, default parameter
//! scoping, and stacked declaration annotation tests.

use zed_intern::StringInterner;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{Annot, AstArena, BindTarget, CallArg, Decl, Expr, Param, Pat, PatId};
use zed_syntax::parse_module;

use zed_resolve::{Namespace, PreludeConfig, Resolution, ResolveError, resolve_unit};

fn parse_and_resolve(
    src: &str,
) -> (
    StringInterner,
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
) {
    let mut interner = StringInterner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected syntax errors in fixture: {:?}",
        parsed.errors
    );
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    (interner, parsed, resolved)
}

#[test]
fn punned_ctor_and_list_rest_patterns_preserve_ctor_res_and_source_order() {
    let src = r#"
struct Point { x: int, y: int }
extract(p: Point, xs: [int]) -> int {
    a = match p {
        Point(x:, y:) -> x + y,
    };
    b = match xs {
        [..all] -> 0,
    };
    return a + b;
}
"#;
    let (interner, parsed, resolved) = parse_and_resolve(src);
    assert!(!resolved.has_errors(), "errors: {:?}", resolved.errors);

    let point_sym = interner.get("Point").unwrap();
    let point_def = resolved.lookup_public_doc(point_sym).unwrap()[0];
    let ctor_pat = (0..parsed.arena.pat_count() as u32)
        .map(PatId)
        .find(|&pid| matches!(parsed.arena.pat(pid), Some(Pat::Ctor { .. })))
        .unwrap();
    assert_eq!(
        resolved.pat_resolution(ctor_pat),
        Some(&Resolution::Single(point_def))
    );

    let dup_src = r#"
struct Point { x: int, y: int }
dups(xs: [int], p: Point) -> int {
    a = match xs { [h, ..h] -> h };
    b = match p { Point(x:, x:) -> x };
    c = match p { { x:, x: } -> x };
    return a + b + c;
}
"#;
    let (_i2, _p2, dup_res) = parse_and_resolve(dup_src);
    let dups: Vec<_> = dup_res
        .errors
        .iter()
        .filter_map(|e| match e {
            ResolveError::DuplicateDef {
                namespace: Namespace::Value,
                first,
                second,
                ..
            } => Some((*first, *second)),
            _ => None,
        })
        .collect();
    assert_eq!(dups.len(), 3, "errors: {:?}", dup_res.errors);
    for (first, second) in dups {
        assert!(
            first.start < second.start,
            "expected left-to-right duplicate spans, got first={first:?}, second={second:?}"
        );
    }
}

#[test]
fn default_param_sees_prior_params_and_outer_scope_never_itself() {
    let src = r#"
x = 10;
f(a: int, b: int = a, x: int = x) -> int = a + b + x;
"#;
    let (interner, parsed, resolved) = parse_and_resolve(src);
    assert!(!resolved.has_errors(), "errors: {:?}", resolved.errors);

    let x_sym = interner.get("x").unwrap();
    let outer_x_def = resolved.lookup_public_doc(x_sym).unwrap()[0];
    let (default_x_expr, body) = match parsed.arena.decl(parsed.top_decls[1]) {
        Some(Decl::Function { params, body, .. }) => (params[2].default.unwrap(), *body),
        other => {
            assert!(other.is_none(), "expected function decl, got {other:?}");
            return;
        }
    };
    assert_eq!(
        resolved.expr_resolution(default_x_expr),
        Some(&Resolution::Single(outer_x_def))
    );
    // Body `a + b + x` references param `x`, distinct from outer `x`.
    let body_x_defs: Vec<_> = resolved
        .expr_resolutions()
        .filter_map(|(eid, res)| match (parsed.arena.expr(eid), res) {
            (Some(Expr::Name(sym)), Resolution::Single(def))
                if *sym == x_sym && eid != default_x_expr =>
            {
                Some(*def)
            }
            _ => None,
        })
        .collect();
    assert_eq!(body_x_defs.len(), 1);
    assert_ne!(body_x_defs[0], outer_x_def);
    assert!(resolved.expr_resolution(body).is_none());

    let self_ref = "g(self_p: int = self_p) -> int = self_p;\n";
    let (i2, _p2, err_res) = parse_and_resolve(self_ref);
    let self_p = i2.get("self_p").unwrap();
    assert!(
        err_res.errors.iter().any(|e| matches!(
            e,
            ResolveError::UnresolvedName {
                name,
                namespace: Namespace::Value,
                ..
            } if *name == self_p
        )),
        "expected UnresolvedName for self_p default, got {:?}",
        err_res.errors
    );
}

#[test]
fn stacked_annotated_callable_resolves_all_annotations_in_param_scope() {
    let mut interner = StringInterner::new();
    let f_sym = interner.intern("f");
    let x_sym = interner.intern("x");
    let outer_tag = interner.intern("outer_ensure");
    let inner_tag = interner.intern("inner_ensure");
    let k_sym = interner.intern("k");
    let sp = Span::new(FileId(0), BytePos(0), BytePos(4));

    let mut arena = AstArena::new();
    let body_x = arena.alloc_expr(Expr::Name(x_sym), sp);
    let inner_arg_x = arena.alloc_expr(Expr::Name(x_sym), sp);
    let outer_arg_x = arena.alloc_expr(Expr::Name(x_sym), sp);
    let fn_decl = arena.alloc_decl(
        Decl::Function {
            local: false,
            name: f_sym,
            params: vec![Param {
                positional: false,
                name: x_sym,
                ty: None,
                default: None,
                span: sp,
            }],
            ret_ty: None,
            body: body_x,
            tests: Vec::new(),
        },
        sp,
    );
    let mk_annot = |name, expr| Annot {
        name,
        args: vec![CallArg {
            label: None,
            value: Some(expr),
            span: sp,
        }],
        has_parens: true,
        span: sp,
    };
    let inner_annot = arena.alloc_decl(
        Decl::Annotated {
            annots: vec![mk_annot(inner_tag, inner_arg_x)],
            decl: fn_decl,
        },
        sp,
    );
    let outer_annot = arena.alloc_decl(
        Decl::Annotated {
            annots: vec![mk_annot(outer_tag, outer_arg_x)],
            decl: inner_annot,
        },
        sp,
    );

    // Also test stacked annotations wrapping a non-callable Decl::Bind.
    let k_val = arena.alloc_expr(Expr::Int(k_sym), sp);
    let bind_decl = arena.alloc_decl(
        Decl::Bind {
            local: false,
            targets: vec![BindTarget::Name(k_sym)],
            ty: None,
            value: k_val,
        },
        sp,
    );
    let k_ref = arena.alloc_expr(Expr::Name(k_sym), sp);
    let inner_bind_a = arena.alloc_decl(
        Decl::Annotated {
            annots: vec![mk_annot(inner_tag, k_ref)],
            decl: bind_decl,
        },
        sp,
    );
    let outer_bind_a = arena.alloc_decl(
        Decl::Annotated {
            annots: vec![mk_annot(outer_tag, k_ref)],
            decl: inner_bind_a,
        },
        sp,
    );

    let prelude = PreludeConfig::standard(&mut interner);
    let res = resolve_unit(&arena, &[outer_annot, outer_bind_a], &interner, &prelude);
    assert!(!res.has_errors(), "errors: {:?}", res.errors);

    let body_res = res.expr_resolution(body_x).cloned();
    assert!(matches!(body_res, Some(Resolution::Single(_))));
    assert_eq!(res.expr_resolution(inner_arg_x).cloned(), body_res);
    assert_eq!(res.expr_resolution(outer_arg_x).cloned(), body_res);
}
