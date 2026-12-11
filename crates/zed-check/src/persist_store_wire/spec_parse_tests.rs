//! Unit tests covering schema field types (`i32`, `bytes`), uninterned index
//! column skipping, and lossless/lossy migration `convert:` steps in [`super`].

use zed_intern::Interner;
use zed_span::Span;

use crate::store_schema::{MigrationTransformKind, StoreFieldType};

use super::{parse_migration_plan_static, parse_schema_spec_str, parse_schema_spec_str_mut};

#[test]
fn parse_schema_and_migration_cover_i32_bytes_uninterned_and_convert() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();

    // Parse with `i32`, `bytes`, and unique index via mutable interner.
    let s1 = parse_schema_spec_str_mut(
        "v1:items:kv:idempotent:id=i32!pk,raw=bytes,tag=str|uniq:u_id=id+raw",
        sp,
        &mut interner,
    )
    .expect("mut schema");
    assert_eq!(s1.columns[0].field_type, StoreFieldType::Int32);
    assert_eq!(
        s1.columns[1].field_type,
        StoreFieldType::Bytes { max_len: None }
    );
    assert_eq!(s1.unique_indexes.len(), 1);

    // Read-only parse with an uninterned column inside a unique index skips it cleanly.
    let s2 = parse_schema_spec_str(
        "v1:items:kv:idempotent:id=int32!pk|uniq:u_id=id+never_interned_col",
        sp,
        &interner,
    )
    .expect("ro schema");
    assert_eq!(s2.unique_indexes[0].columns.len(), 1);

    // Non-coalesce `convert:` migration step (lossless `int_to_utf8` and lossy custom).
    let plan = parse_migration_plan_static(
        1,
        2,
        "convert:a->b:int_to_utf8;convert:c->d:custom_lossy",
        sp,
        &mut interner,
    )
    .expect("migration plan");
    assert_eq!(plan.steps.len(), 2);
    assert!(matches!(
        plan.steps[0].kind,
        MigrationTransformKind::ConvertType { lossless: true, .. }
    ));
    assert!(matches!(
        plan.steps[1].kind,
        MigrationTransformKind::ConvertType {
            lossless: false,
            ..
        }
    ));
}

#[test]
fn linear_store_txn_rejects_return_escape_and_survives_deep_nesting() {
    use zed_intern::Interner;
    use zed_resolve::resolve_unit;
    use zed_span::FileId;
    use zed_syntax::parse_module;

    use crate::ports::E_UNCONSUMED_RESOURCE;
    use crate::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};

    // 1. Direct `return store_begin(s)` must NOT silently discard unconsumed `StoreTxn`.
    let ret_escape = "\
main(s: int) -> int {
  return store_begin(s);
}
";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), ret_escape, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(ret_escape),
        CheckConfig::DOT_ASSIGN,
    );
    assert!(
        typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_UNCONSUMED_RESOURCE),
        "expected E_UNCONSUMED_RESOURCE on `return store_begin(s)`, got: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| d.code)
            .collect::<Vec<_>>()
    );

    // 2. Nested parsed blocks (depth 40) + synthetic deep AST (depth 500) prove
    //    strictly iterative traversal without stack overflow.
    let depth = 40usize;
    let mut deep = String::from("main(s: int) -> int ");
    for _ in 0..depth {
        deep.push_str("{ _ = 0; ");
    }
    deep.push_str("tx = store_begin(s); 0");
    for _ in 0..depth {
        deep.push_str(" }");
    }
    deep.push('\n');
    let mut interner2 = Interner::new();
    let parsed2 = parse_module(FileId(0), &deep, &mut interner2);
    assert!(
        parsed2.errors.is_empty(),
        "parse errors: {:?}",
        parsed2.errors
    );
    let prelude2 = standard_prelude_with_collections(&mut interner2);
    let resolved2 = resolve_unit(&parsed2.arena, &parsed2.top_decls, &interner2, &prelude2);
    let typed2 = check_unit_with_config(
        &parsed2.arena,
        &parsed2.top_decls,
        &resolved2,
        &mut interner2,
        Some(&deep),
        CheckConfig::DOT_ASSIGN,
    );
    assert!(
        typed2
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_UNCONSUMED_RESOURCE),
        "expected E_UNCONSUMED_RESOURCE in deep nested block; store_ops={} diags={:?}",
        typed2.r7.store_ops.len(),
        typed2
            .diags
            .as_slice()
            .iter()
            .map(|d| (d.code, &d.headline))
            .collect::<Vec<_>>()
    );

    // 3. Synthetic depth-500 block chain directly exercising iterative `check_unit_store_txn_linearity`.
    use zed_resolve::PreludeConfig;
    use zed_syntax::ast::{AstArena, Decl, Expr};
    let sp = Span::synthetic();
    let mut i3 = Interner::new();
    let mut ast = AstArena::new();
    let leaf = ast.alloc_expr(Expr::Bool(true), sp);
    let mut cur = leaf;
    for _ in 0..500 {
        cur = ast.alloc_expr(
            Expr::Block {
                stmts: Vec::new(),
                tail: Some(cur),
            },
            sp,
        );
    }
    let top_d = ast.alloc_decl(Decl::Expr(cur), sp);
    let res3 = resolve_unit(&ast, &[top_d], &i3, &PreludeConfig::default());
    let mut typed3 = crate::env::TypeEnv::new(&res3, &mut i3).into_typed_unit();
    typed3.r7.store_ops.insert(
        leaf,
        crate::persist_store_wire::StoreOpCall {
            kind: crate::persist_store_wire::StoreOpKind::Begin,
            arg_exprs: Vec::new(),
            span: sp,
        },
    );
    crate::persist_store_wire::linear::check_unit_store_txn_linearity(
        &mut typed3,
        &ast,
        &[top_d],
        &res3,
        &i3,
    );
    assert!(
        typed3
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_UNCONSUMED_RESOURCE),
        "expected E_UNCONSUMED_RESOURCE at depth-500 leaf"
    );
}

#[test]
fn linear_store_txn_covers_iterative_control_flow_edges() {
    use zed_intern::Interner;
    use zed_resolve::{PreludeConfig, resolve_unit};
    use zed_span::FileId;
    use zed_syntax::ast::{AstArena, Decl, DisplayExpr, Expr, ExprId, StmtId};
    use zed_syntax::parse_module;

    use crate::ports::E_UNCONSUMED_RESOURCE;
    use crate::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};

    let cases = [
        // Loop init (single + multi-name) + primed update + inner leaked bind + break/return + stmt expr leak.
        "main(s: int) -> int {\n  loop i {\n    initial tx = store_begin(s);\n    initial a, b = (0, 1);\n    while i < 2;\n    leaked = store_begin(s);\n    (u, v) = store_begin(s);\n    store_begin(s);\n    tx' = store_put(tx, 1, 2);\n    if i == 1 { break; };\n    if i == 2 { return 0; };\n    _ = (leaked, u, v, a, b);\n    0\n  };\n  0\n}\n",
        // If condition leak + one-armed if + match scrutinee leak + else multi-arm + lambda capture (block/match/map) + set/map display.
        "@pure\nmain(s: int) -> int {\n  if store_begin(s) { 0 };\n  match store_begin(s) { _ -> 0 };\n  _ = (store_begin(s) else #a -> 1 else #b -> 2);\n  tx = store_begin(s);\n  f = () -> { _ = tx; tx2 = store_begin(s); 0 };\n  f2 = () -> { z = match 1 { _ -> tx }; _ = { 1 -> z }; z };\n  _ = (f(), f2());\n  _ = { store_begin(s) };\n  _ = { 1 -> store_begin(s) };\n  store_begin(s);\n  (a, b) = store_begin(s);\n  _ = (a, b);\n  0\n}\n",
        // Put/Delete value leak, double commit, TxnGet after commit, Open with txn arg, empty-arg put/commit, top-level bind & expr.
        "main(s: int) -> int {\n  tx = store_begin(s);\n  tx2 = store_put(tx, store_begin(s), 1);\n  store_commit(tx2);\n  store_rollback(tx2);\n  _ = store_txn_get(tx2, 1);\n  _ = store_open(store_begin(s));\n  _ = store_put();\n  _ = store_commit();\n  0\n}\nTOP = store_begin(0);\n",
    ];
    for src in cases {
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let typed = check_unit_with_config(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &mut interner,
            Some(src),
            CheckConfig::DOT_ASSIGN,
        );
        assert!(
            typed
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_UNCONSUMED_RESOURCE),
            "expected E_UNCONSUMED_RESOURCE for case:\n{src}"
        );
    }

    // Synthetic edge ASTs: empty match, empty else, non-block loop body, missing ExprId/StmtId, Display Map/Set.
    let sp = Span::synthetic();
    let mut i = Interner::new();
    let mut ast = AstArena::new();
    let b0 = ast.alloc_expr(Expr::Bool(true), sp);
    let e_empty_match = ast.alloc_expr(
        Expr::Match {
            scrutinee: b0,
            arms: Vec::new(),
        },
        sp,
    );
    let e_empty_else = ast.alloc_expr(
        Expr::Else {
            expr: b0,
            arms: Vec::new(),
        },
        sp,
    );
    let e_non_blk_loop = ast.alloc_expr(
        Expr::Loop {
            step_var: None,
            body: b0,
        },
        sp,
    );
    let e_map = ast.alloc_expr(Expr::Display(DisplayExpr::Map(vec![(b0, b0)])), sp);
    let e_blk_missing = ast.alloc_expr(
        Expr::Block {
            stmts: vec![StmtId(999)],
            tail: Some(ExprId(999)),
        },
        sp,
    );
    let top = ast.alloc_expr(
        Expr::Tuple(vec![
            e_empty_match,
            e_empty_else,
            e_non_blk_loop,
            e_map,
            e_blk_missing,
        ]),
        sp,
    );
    let d_top = ast.alloc_decl(Decl::Expr(top), sp);
    let res = resolve_unit(&ast, &[d_top], &i, &PreludeConfig::default());
    let mut typed = crate::env::TypeEnv::new(&res, &mut i).into_typed_unit();
    crate::persist_store_wire::linear::check_unit_store_txn_linearity(
        &mut typed,
        &ast,
        &[d_top],
        &res,
        &i,
    );
}
