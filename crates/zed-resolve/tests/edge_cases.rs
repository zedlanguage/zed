//! Thorough edge-case and API-surface coverage tests for `zed-resolve`.

use zed_intern::StringInterner;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{AstArena, BindTarget, Decl, Expr, Pat, Stmt, Type};
use zed_syntax::parse_module;

use zed_resolve::{
    BindingId, DefId, DefKind, ImportItem, ImportSpec, ImportTarget, LexicalEnv, Namespace,
    OverloadSetId, PreludeConfig, Resolution, ResolveError, ScopeId, ScopeKind, ScopeStack,
    UnitExports, UnitGraph, UnitId, Visibility, WorkspaceUnitInput, resolve_unit,
    resolve_unit_with_graph, resolve_workspace,
};

#[test]
fn covers_all_resolve_error_spans_sort_keys_ids_and_prelude_helpers() {
    let mut interner = StringInterner::new();
    let a = interner.intern("a");
    let b = interner.intern("b");
    let span = Span::new(FileId(0), BytePos(4), BytePos(8));

    let errors = vec![
        ResolveError::DuplicateBinding(a),
        ResolveError::UnboundName(a),
        ResolveError::ImportCycle(a),
        ResolveError::UnresolvedName {
            name: a,
            namespace: Namespace::Value,
            span,
            suggestions: Vec::new(),
        },
        ResolveError::DuplicateDef {
            name: a,
            namespace: Namespace::Type,
            first: span,
            second: span,
        },
        ResolveError::PrivateItem {
            name: a,
            unit: b,
            span,
        },
        ResolveError::UnknownUnit {
            path: vec![a],
            span,
        },
        ResolveError::UnknownImportItem {
            unit: b,
            item: a,
            span,
            suggestions: Vec::new(),
        },
        ResolveError::AmbiguousName {
            name: a,
            span,
            candidates: vec![DefId(0)],
        },
        ResolveError::UnitImportCycle {
            cycle: vec![UnitId(0), UnitId(0)],
            names: vec![a, a],
        },
        ResolveError::MissingCapability {
            capability: a,
            unit: UnitId(0),
            span,
        },
        ResolveError::InvalidThis { span },
        ResolveError::UnusedBinding { name: a, span },
    ];
    for err in &errors {
        let _ = err.span();
        let _ = err.sort_key();
        assert!(!err.to_string().is_empty());
    }

    assert_eq!(DefId(2).index(), 2);
    assert_eq!(ScopeId(3).index(), 3);
    assert_eq!(UnitId(4).index(), 4);
    assert_eq!(OverloadSetId(5).index(), 5);
    assert_eq!(BindingId(6).index(), 6);
    assert!(DefKind::Prelude { is_func: true }.is_overloadable());
    assert!(!DefKind::Prelude { is_func: false }.is_overloadable());

    let mut prelude = PreludeConfig::empty();
    prelude.add_type(a);
    prelude.add_func(b);
    assert_eq!(prelude.types, vec![a]);
    assert_eq!(prelude.funcs, vec![b]);

    let stack = ScopeStack::new();
    assert_eq!(stack.lookup(a), None);
}

#[test]
fn covers_lexical_env_unit_aliases_cached_overloads_and_pending_spelling() {
    let mut interner = StringInterner::new();
    let foo = interner.intern("foo");
    let bar = interner.intern("bar");
    let typo_bar = interner.intern("baz");
    let ty_alpha = interner.intern("Alpha");
    let ty_beta = interner.intern("Beta");
    let ty_typo = interner.intern("Beto");
    let span = Span::new(FileId(0), BytePos(0), BytePos(3));

    let mut env = LexicalEnv::with_prelude(&PreludeConfig::empty());
    let _ = env.enter_scope(ScopeKind::Unit, UnitId(0), span);

    // Duplicate unit alias to same unit succeeds; different unit fails with DuplicateDef.
    assert!(env.define_unit_alias(foo, UnitId(1), span).is_ok());
    assert!(env.define_unit_alias(foo, UnitId(1), span).is_ok());
    assert!(matches!(
        env.define_unit_alias(foo, UnitId(2), span),
        Err(ResolveError::DuplicateDef {
            namespace: Namespace::Unit,
            ..
        })
    ));

    // Defining a value colliding with same-scope unit alias emits AmbiguousName.
    assert!(matches!(
        env.define_value(foo, DefKind::Value, Visibility::Public, span, true, false),
        Err(ResolveError::AmbiguousName { .. })
    ));

    // Overload caching fast path: two lookups return the same OverloadSetId.
    let d1 = env
        .define_value(bar, DefKind::Func, Visibility::Public, span, true, true)
        .unwrap();
    let d2 = env
        .define_value(bar, DefKind::Func, Visibility::Public, span, true, true)
        .unwrap();
    assert_ne!(d1, d2);
    let r1 = env.lookup_value(bar).unwrap();
    let r2 = env.lookup_value(bar).unwrap();
    assert_eq!(r1, r2);
    assert!(matches!(r1, Resolution::Overload(_)));

    // Trigger lazy spelling index build, then insert new type & value so pending_* paths run.
    let _ = env.suggest_value_typos(&interner, typo_bar, 3);
    assert!(env.suggest_value_typos(&interner, typo_bar, 0).is_empty());
    assert!(
        env.suggest_value_typos(&interner, zed_intern::SymId(999), 3)
            .is_empty()
    );

    let _ = env
        .define_type(ty_alpha, DefKind::Type, Visibility::Public, span, true)
        .unwrap();
    let _ = env.suggest_type_typos(&interner, ty_typo, 3);
    let _ = env
        .define_type(ty_beta, DefKind::Type, Visibility::Public, span, true)
        .unwrap();
    let suggestions = env.suggest_type_typos(&interner, ty_typo, 3);
    assert!(suggestions.iter().any(|s| s.name == ty_beta));
    assert!(
        env.suggest_type_typos(&interner, zed_intern::SymId(999), 3)
            .is_empty()
    );

    // Empty exports suggest_public returns empty.
    assert!(
        UnitExports::new()
            .suggest_public(&interner, "foo", 3)
            .is_empty()
    );
    assert!(
        UnitExports::new()
            .suggest_public(&interner, "foo", 0)
            .is_empty()
    );
}

#[test]
fn covers_unit_exports_selective_methods_qualified_overloads_and_unknown_units() {
    let mut interner = StringInterner::new();
    let m_src = r#"
struct Pair(A, B) {
    first: A,
    second: B,
}
struct Box2 {
    import Pair(int, int),
}
Pair.swap() -> int = 1;
over(x: int) -> int = x;
over(x: f64) -> f64 = x;
port_out = 0;
type DupTy = int;
"#;
    let m2_src = r#"
type DupTy = bool;
"#;
    let c_src = r#"
import m;
import m.{swap, DupTy};
import m2.{DupTy};

use_all(p: m.Pair(int, int), bad: nope.Missing, amb: DupTy) -> int {
    m.port_out <- 1;
    a = m.over(1);
    b = p.swap();
    return a + b;
}
"#;
    let m_parsed = parse_module(FileId(0), m_src, &mut interner);
    let m2_parsed = parse_module(FileId(1), m2_src, &mut interner);
    let c_parsed = parse_module(FileId(2), c_src, &mut interner);
    assert!(m_parsed.errors.is_empty(), "{:?}", m_parsed.errors);
    assert!(m2_parsed.errors.is_empty(), "{:?}", m2_parsed.errors);
    assert!(c_parsed.errors.is_empty(), "{:?}", c_parsed.errors);

    let prelude = PreludeConfig::standard(&mut interner);
    let mut graph = UnitGraph::new();
    let m_id = graph.add_unit(vec![interner.intern("m")]);
    let m2_id = graph.add_unit(vec![interner.intern("m2")]);
    let c_id = graph.add_unit(vec![interner.intern("c")]);
    assert_eq!(graph.iter().count(), 3);

    let ws = resolve_workspace(
        &mut graph,
        &[
            WorkspaceUnitInput {
                unit: m_id,
                arena: &m_parsed.arena,
                top_decls: &m_parsed.top_decls,
            },
            WorkspaceUnitInput {
                unit: m2_id,
                arena: &m2_parsed.arena,
                top_decls: &m2_parsed.top_decls,
            },
            WorkspaceUnitInput {
                unit: c_id,
                arena: &c_parsed.arena,
                top_decls: &c_parsed.top_decls,
            },
        ],
        &interner,
        &prelude,
    );

    // Exercise UnitExports public iterators & methods.
    let m_exports = &ws.units.get(m_id).unwrap().exports;
    assert!(m_exports.public_values().count() >= 3);
    assert!(m_exports.public_types().count() >= 2);
    let swap_sym = interner.get("swap").unwrap();
    assert_eq!(m_exports.public_methods(swap_sym).len(), 1);

    // Exercise UnitResolution getters.
    let c_res = ws.units.get(c_id).unwrap();
    assert!(c_parsed.arena.expr_count() > 0);
    let mut saw_overload = false;
    for raw in 0..c_parsed.arena.expr_count() as u32 {
        if let Some(Resolution::Overload(_)) = c_res.expr_resolution(zed_syntax::ast::ExprId(raw)) {
            saw_overload = true;
        }
    }
    assert!(saw_overload);
    let mut saw_ty_err = false;
    for raw in 0..c_parsed.arena.type_count() as u32 {
        if let Some(Resolution::Error) = c_res.type_resolution(zed_syntax::ast::TypeId(raw)) {
            saw_ty_err = true;
        }
    }
    assert!(saw_ty_err);
    assert!(c_res.pat_resolution(zed_syntax::ast::PatId(0)).is_none());

    // Conflicting selective type imports `DupTy` defer AmbiguousName to use site (A3-16)
    // + unknown qualified type `nope.Missing`.
    assert!(ws.errors.iter().any(|e| matches!(
        e,
        ResolveError::AmbiguousName { candidates, .. } if candidates.len() == 2
    )));
    assert!(
        ws.errors
            .iter()
            .any(|e| matches!(e, ResolveError::UnknownUnit { .. }))
    );

    // `resolve_unit_with_graph` with explicit ImportSpecs (including unknown unit).
    let mut g2 = UnitGraph::new();
    let u0 = g2.add_unit(vec![interner.intern("solo")]);
    let missing_sym = interner.intern("ghost");
    let sel_spec = ImportSpec {
        path: vec![missing_sym],
        target: ImportTarget::Selective(vec![ImportItem {
            original: swap_sym,
            local_name: swap_sym,
            span: Span::synthetic(),
        }]),
        pin: None,
        span: Span::synthetic(),
    };
    assert_eq!(sel_spec.qualifier(), None);
    g2.add_import(u0, sel_spec);
    assert!(g2.topo_order().is_err());

    let solo_parsed = parse_module(FileId(3), "top_val: int = 1;\n1 + 2;\n", &mut interner);
    let solo_res = resolve_unit_with_graph(
        u0,
        &solo_parsed.arena,
        &solo_parsed.top_decls,
        &interner,
        &prelude,
        &g2,
    );
    assert!(
        solo_res
            .errors
            .iter()
            .any(|e| matches!(e, ResolveError::UnknownUnit { .. }))
    );
}

#[test]
fn covers_nested_annotated_decls_default_params_puns_patterns_and_expr_getters() {
    let src = r#"
struct P { x: int }
helper(a: int = 1, b: int = 2) -> int = a + b;
run(p: P, a: int) -> int {
    @checked
    inner_fn(k: int) -> int = k + a;
    @checked
    P.inner_m() -> int = this.x;
    @checked
    type InnerAlias = int;

    val = helper(a:, b: p.x);
    val2 = p?.x;
    inner_fn(val);
    res = match (val, val2) {
        (q, q) -> q,
        #tag(k: v) -> v,
        #tag(1) -> 1,
        (is int) -> 0,
        (0..=5) -> 1,
        _ -> 2,
    };
    return res;
}
"#;
    let mut interner = StringInterner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);

    // Duplicate pattern binder `(q, q)` triggers DuplicateDef.
    assert!(resolved.errors.iter().any(|e| matches!(
        e,
        ResolveError::DuplicateDef {
            namespace: Namespace::Value,
            ..
        }
    )));

    // Exercise ResolvedUnit direct getters (`expr_resolution`, `type_resolution`, `pat_resolution`).
    let mut any_expr = false;
    for raw in 0..parsed.arena.expr_count() as u32 {
        if resolved
            .expr_resolution(zed_syntax::ast::ExprId(raw))
            .is_some()
        {
            any_expr = true;
            break;
        }
    }
    assert!(any_expr);

    let mut any_ty = false;
    for raw in 0..parsed.arena.type_count() as u32 {
        if resolved
            .type_resolution(zed_syntax::ast::TypeId(raw))
            .is_some()
        {
            any_ty = true;
            break;
        }
    }
    assert!(any_ty);

    let mut any_pat = false;
    for raw in 0..parsed.arena.pat_count() as u32 {
        if resolved
            .pat_resolution(zed_syntax::ast::PatId(raw))
            .is_some()
        {
            any_pat = true;
            break;
        }
    }
    assert!(any_pat);

    // Cover nested `Stmt::Decl(Decl::Bind)` + `Stmt::Error` + `Type::Error` + `Pat::Error` safely.
    let mut arena = AstArena::new();
    let sp = Span::synthetic();
    let x_sym = interner.intern("x");
    let lit = arena.alloc_expr(Expr::Int(x_sym), sp);
    let err_ty = arena.alloc_type(Type::Error, sp);
    let _err_pat = arena.alloc_pat(Pat::Error, sp);
    let nested_bind_decl = arena.alloc_decl(
        Decl::Bind {
            local: true,
            targets: vec![BindTarget::Name(x_sym), BindTarget::Wild],
            ty: Some(err_ty),
            value: lit,
        },
        sp,
    );
    let s1 = arena.alloc_stmt(Stmt::Decl(nested_bind_decl), sp);
    let s2 = arena.alloc_stmt(Stmt::Error, sp);
    let tail = arena.alloc_expr(Expr::Name(x_sym), sp);
    let blk = arena.alloc_expr(
        Expr::Block {
            stmts: vec![s1, s2],
            tail: Some(tail),
        },
        sp,
    );
    let top_expr = arena.alloc_decl(Decl::Expr(blk), sp);
    let res = resolve_unit(&arena, &[top_expr], &interner, &prelude);
    assert!(!res.has_errors(), "{:?}", res.errors);
}
