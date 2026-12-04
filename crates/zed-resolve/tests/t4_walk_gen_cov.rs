//! Additional `zed-resolve` coverage tests for `walk_gen.rs` covering typed
//! loop bindings, duplicate loop self-bindings, primed bindings outside loops,
//! non-block loop bodies, and `Stmt::Decl(Decl::Bind)` inside loops.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_resolve::{PreludeConfig, ResolveError, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::ast::{AstArena, BindTarget, Decl, Expr, Stmt};
use zed_syntax::parse_module;

#[test]
fn walk_gen_typed_duplicate_outer_primed_and_synthetic_loop_forms() {
    // 1. Typed loop binding, duplicate loop binding, and primed binding in outer fn/unit scope.
    let src = r#"
top_primed' = 1;

f(n: int) {
  w: { x: int } = loop t {
    while t < n;
    initial x = 0;
    x' = x + 1;
  };
  dup = 1;
  dup = loop t {
    while t < n;
    initial y = 0;
    y' = y + 1;
  };
  outer_p' = 2;
  (w.x, dup.y, outer_p', top_primed')
}
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    assert!(
        resolved
            .errors
            .iter()
            .any(|e| matches!(e, ResolveError::DuplicateDef { .. })),
        "expected DuplicateDef on second `dup = loop ...`, got {:?}",
        resolved.errors
    );

    // 2. Synthetic AST: non-block `Expr::Loop` body and `Stmt::Decl(Decl::Bind { local: false })` inside a loop.
    let mut arena = AstArena::new();
    let sp = Span::synthetic();
    let t_sym = interner.intern("t");
    let a_sym = interner.intern("a");
    let b_sym = interner.intern("b");
    let fn_sym = interner.intern("synth");
    let one_sym = interner.intern("1");

    let one_e = arena.alloc_expr(Expr::Int(one_sym), sp);
    let t_ref = arena.alloc_expr(Expr::Name(t_sym), sp);
    let non_block_loop = arena.alloc_expr(
        Expr::Loop {
            step_var: Some(t_sym),
            body: t_ref,
        },
        sp,
    );
    let inner_decl_bind = arena.alloc_decl(
        Decl::Bind {
            local: false,
            targets: vec![BindTarget::Name(a_sym)],
            ty: None,
            value: one_e,
        },
        sp,
    );
    let stmt_decl_bind = arena.alloc_stmt(Stmt::Decl(inner_decl_bind), sp);
    let stmt_expr = arena.alloc_stmt(Stmt::Expr(non_block_loop), sp);
    let b_ref = arena.alloc_expr(Expr::Name(b_sym), sp);
    let loop_body = arena.alloc_expr(
        Expr::Block {
            stmts: vec![stmt_decl_bind, stmt_expr],
            tail: Some(b_ref),
        },
        sp,
    );
    let outer_loop = arena.alloc_expr(
        Expr::Loop {
            step_var: Some(t_sym),
            body: loop_body,
        },
        sp,
    );
    let fn_decl = arena.alloc_decl(
        Decl::Function {
            local: false,
            name: fn_sym,
            params: Vec::new(),
            ret_ty: None,
            body: outer_loop,
            tests: Vec::new(),
        },
        sp,
    );
    let resolved_synth = resolve_unit(&arena, &[fn_decl], &interner, &PreludeConfig::default());
    assert!(
        resolved_synth
            .errors
            .iter()
            .any(|e| matches!(e, ResolveError::UnresolvedName { name, .. } if *name == b_sym))
    );
}
