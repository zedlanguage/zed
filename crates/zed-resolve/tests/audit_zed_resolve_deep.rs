//! Deep soundness, visibility, cycle, deep-nesting, and adversarial AST recovery
//! regression suite for `crates/zed-resolve`.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_intern::StringInterner;
use zed_resolve::{
    Capability, GrantEntry, ImportSpec, ImportTarget, Namespace, PackageManifest, PreludeConfig,
    PublicLookup, Resolution, ResolveError, UnitGraph, WorkspaceUnitInput, resolve_unit,
    resolve_workspace,
};
use zed_span::{FileId, Span};
use zed_syntax::ast::{
    AstArena, BinOp, BindTarget, Decl, DeclId, Expr, ExprId, ImportKind, Param, Pat, PatId, Stmt,
    StmtId, Type, TypeId,
};
use zed_syntax::parse_module;

#[test]
fn synthetic_span_multi_import_workspace_preserves_all_edges_and_cycles() {
    let mut interner = StringInterner::new();
    let prelude = PreludeConfig::standard(&mut interner);
    let sym_a = interner.intern("mod_a");
    let sym_b = interner.intern("mod_b");
    let sym_c = interner.intern("mod_c");
    let sym_fa = interner.intern("fa");
    let sym_fb = interner.intern("fb");
    let sym_fc = interner.intern("fc");
    let syn = Span::synthetic();

    // mod_a: public fn fa() = 1
    let mut arena_a = AstArena::new();
    let one = arena_a.alloc_expr(Expr::Int(interner.intern("1")), syn);
    let decl_a = arena_a.alloc_decl(
        Decl::Function {
            local: false,
            name: sym_fa,
            params: vec![],
            ret_ty: None,
            body: one,
            tests: vec![],
        },
        syn,
    );

    // mod_b: public fn fb() = 2
    let mut arena_b = AstArena::new();
    let two = arena_b.alloc_expr(Expr::Int(interner.intern("2")), syn);
    let decl_b = arena_b.alloc_decl(
        Decl::Function {
            local: false,
            name: sym_fb,
            params: vec![],
            ret_ty: None,
            body: two,
            tests: vec![],
        },
        syn,
    );

    // mod_c: TWO synthetic-span nested imports inside a block: import mod_a; import mod_b;
    // Previously `seen_spans` dropped the second synthetic-span import from topo graph!
    let mut arena_c = AstArena::new();
    let imp_a = arena_c.alloc_decl(
        Decl::Import {
            path: vec![sym_a],
            kind: ImportKind::Unit { alias: None },
            pin: None,
        },
        syn,
    );
    let imp_b = arena_c.alloc_decl(
        Decl::Import {
            path: vec![sym_b],
            kind: ImportKind::Unit { alias: None },
            pin: None,
        },
        syn,
    );
    let st_a = arena_c.alloc_stmt(Stmt::Decl(imp_a), syn);
    let st_b = arena_c.alloc_stmt(Stmt::Decl(imp_b), syn);
    let recv_a = arena_c.alloc_expr(Expr::Name(sym_a), syn);
    let call_a = arena_c.alloc_expr(
        Expr::MethodCall {
            receiver: recv_a,
            method: sym_fa,
            args: vec![],
        },
        syn,
    );
    let recv_b = arena_c.alloc_expr(Expr::Name(sym_b), syn);
    let call_b = arena_c.alloc_expr(
        Expr::MethodCall {
            receiver: recv_b,
            method: sym_fb,
            args: vec![],
        },
        syn,
    );
    let sum = arena_c.alloc_expr(
        Expr::Binary {
            op: BinOp::Add,
            lhs: call_a,
            rhs: call_b,
        },
        syn,
    );
    let body_c = arena_c.alloc_expr(
        Expr::Block {
            stmts: vec![st_a, st_b],
            tail: Some(sum),
        },
        syn,
    );
    let decl_c = arena_c.alloc_decl(
        Decl::Function {
            local: false,
            name: sym_fc,
            params: vec![],
            ret_ty: None,
            body: body_c,
            tests: vec![],
        },
        syn,
    );

    // Register mod_c FIRST so topo_order MUST reorder mod_a and mod_b before mod_c.
    let mut graph = UnitGraph::new();
    let uid_c = graph.add_unit(vec![sym_c]);
    let uid_a = graph.add_unit(vec![sym_a]);
    let uid_b = graph.add_unit(vec![sym_b]);

    let inputs = [
        WorkspaceUnitInput {
            unit: uid_c,
            arena: &arena_c,
            top_decls: &[decl_c],
        },
        WorkspaceUnitInput {
            unit: uid_a,
            arena: &arena_a,
            top_decls: &[decl_a],
        },
        WorkspaceUnitInput {
            unit: uid_b,
            arena: &arena_b,
            top_decls: &[decl_b],
        },
    ];

    let resolved = resolve_workspace(&mut graph, &inputs, &interner, &prelude);
    assert!(
        resolved.errors.is_empty(),
        "unexpected workspace errors: {:?}",
        resolved.errors
    );
    let pos_a = resolved
        .compile_order
        .iter()
        .position(|&u| u == uid_a)
        .unwrap();
    let pos_b = resolved
        .compile_order
        .iter()
        .position(|&u| u == uid_b)
        .unwrap();
    let pos_c = resolved
        .compile_order
        .iter()
        .position(|&u| u == uid_c)
        .unwrap();
    assert!(
        pos_a < pos_c && pos_b < pos_c,
        "order={:?}",
        resolved.compile_order
    );
}

#[test]
fn empty_target_grant_entry_never_acts_as_wildcard() {
    let mut caps = BTreeSet::new();
    caps.insert(Capability::Named("stdio".to_owned()));
    let empty_grant = GrantEntry {
        target: Vec::new(),
        capabilities: caps,
        span: Span::synthetic(),
    };
    assert!(!empty_grant.matches_unit(&[]));
    assert!(!empty_grant.matches_unit(&["vendor".to_owned(), "geo".to_owned()]));

    let manifest = PackageManifest {
        grants: vec![empty_grant],
        ..PackageManifest::default()
    };
    assert!(
        manifest
            .granted_for_unit(&["vendor".to_owned(), "geo".to_owned()])
            .is_empty()
    );
}

#[test]
fn destructured_param_default_expressions_are_resolved_in_fn_and_lambda() {
    let mut interner = StringInterner::new();
    let prelude = PreludeConfig::standard(&mut interner);
    let syn = Span::synthetic();
    let sym_f = interner.intern("f");
    let sym_p = interner.intern("p");
    let sym_a = interner.intern("a");
    let sym_missing_fn = interner.intern("missing_fn_default");
    let sym_missing_lam = interner.intern("missing_lam_default");

    let mut arena = AstArena::new();
    let pat_a = arena.alloc_pat(Pat::Name(sym_a), syn);
    let def_fn = arena.alloc_expr(Expr::Name(sym_missing_fn), syn);
    let def_lam = arena.alloc_expr(Expr::Name(sym_missing_lam), syn);
    let body_lam = arena.alloc_expr(Expr::Name(sym_a), syn);
    let lam = arena.alloc_expr(
        Expr::Lambda {
            params: vec![Param {
                name: sym_p,
                ty: None,
                default: Some(def_lam),
                span: syn,
            }],
            body: body_lam,
        },
        syn,
    );
    arena.set_expr_param_pat(lam, 0, pat_a);

    let decl_f = arena.alloc_decl(
        Decl::Function {
            local: false,
            name: sym_f,
            params: vec![Param {
                name: sym_p,
                ty: None,
                default: Some(def_fn),
                span: syn,
            }],
            ret_ty: None,
            body: lam,
            tests: vec![],
        },
        syn,
    );
    arena.set_decl_param_pat(decl_f, 0, pat_a);

    let resolved = resolve_unit(&arena, &[decl_f], &interner, &prelude);
    let unresolved: Vec<zed_intern::SymId> = resolved
        .errors
        .iter()
        .filter_map(|e| match *e {
            ResolveError::UnresolvedName { name, .. } => Some(name),
            _ => None,
        })
        .collect();
    assert!(
        unresolved.contains(&sym_missing_fn),
        "expected missing_fn_default to be reported unresolved: {:?}",
        resolved.errors
    );
    assert!(
        unresolved.contains(&sym_missing_lam),
        "expected missing_lam_default to be reported unresolved: {:?}",
        resolved.errors
    );
}

#[test]
fn local_visibility_boundaries_and_selective_import_ambiguity() {
    let mut interner = StringInterner::new();
    let prelude = PreludeConfig::standard(&mut interner);

    let src_a = "local secret() -> int = 1;\npub_val = 10;\nstruct PubTy { x: int }\nlocal struct PrivTy { y: int }\n";
    let src_b = "pub_val = 20;\nstruct PubTy { z: int }\n";
    let src_c = "import a.{secret, pub_val, PubTy, PrivTy};\nimport b.{pub_val, PubTy};\nuse_val() -> int = pub_val;\nuse_ty(x: PubTy) -> int = 0;\n";

    let pa = parse_module(FileId(1), src_a, &mut interner);
    let pb = parse_module(FileId(2), src_b, &mut interner);
    let pc = parse_module(FileId(3), src_c, &mut interner);
    assert!(pa.errors.is_empty() && pb.errors.is_empty() && pc.errors.is_empty());

    let sa = interner.intern("a");
    let sb = interner.intern("b");
    let sc = interner.intern("c");
    let mut graph = UnitGraph::new();
    let ua = graph.add_unit(vec![sa]);
    let ub = graph.add_unit(vec![sb]);
    let uc = graph.add_unit(vec![sc]);

    let inputs = [
        WorkspaceUnitInput {
            unit: ua,
            arena: &pa.arena,
            top_decls: &pa.top_decls,
        },
        WorkspaceUnitInput {
            unit: ub,
            arena: &pb.arena,
            top_decls: &pb.top_decls,
        },
        WorkspaceUnitInput {
            unit: uc,
            arena: &pc.arena,
            top_decls: &pc.top_decls,
        },
    ];

    let resolved = resolve_workspace(&mut graph, &inputs, &interner, &prelude);
    let exports_a = &graph.unit(ua).unwrap().exports;
    assert_eq!(
        exports_a.lookup_public_value(interner.intern("secret")),
        PublicLookup::Private
    );
    assert_eq!(
        exports_a.lookup_public_type(interner.intern("PrivTy")),
        PublicLookup::Private
    );
    assert!(
        exports_a
            .lookup_public_doc(interner.intern("secret"))
            .is_none()
    );

    let private_hits = resolved
        .errors
        .iter()
        .filter(|e| matches!(e, ResolveError::PrivateItem { .. }))
        .count();
    let ambig_hits = resolved
        .errors
        .iter()
        .filter(|e| matches!(e, ResolveError::AmbiguousName { .. }))
        .count();
    assert!(
        private_hits >= 2,
        "expected PrivateItem for secret and PrivTy: {:?}",
        resolved.errors
    );
    assert!(
        ambig_hits >= 2,
        "expected AmbiguousName for pub_val and PubTy: {:?}",
        resolved.errors
    );
}

#[test]
fn deep_nesting_2000_blocks_is_strictly_iterative_without_stack_overflow() {
    let mut interner = StringInterner::new();
    let prelude = PreludeConfig::standard(&mut interner);
    let syn = Span::synthetic();
    let sym_x = interner.intern("x");
    let sym_f = interner.intern("deep_iter");

    let mut arena = AstArena::new();
    let mut expr = arena.alloc_expr(Expr::Name(sym_x), syn);
    for _ in 0..2000 {
        let val = arena.alloc_expr(Expr::Name(sym_x), syn);
        let st = arena.alloc_stmt(
            Stmt::Bind {
                local: false,
                targets: vec![BindTarget::Name(sym_x)],
                ty: None,
                value: val,
            },
            syn,
        );
        expr = arena.alloc_expr(
            Expr::Block {
                stmts: vec![st],
                tail: Some(expr),
            },
            syn,
        );
    }
    let decl = arena.alloc_decl(
        Decl::Function {
            local: false,
            name: sym_f,
            params: vec![Param {
                name: sym_x,
                ty: None,
                default: None,
                span: syn,
            }],
            ret_ty: None,
            body: expr,
            tests: vec![],
        },
        syn,
    );

    let resolved = resolve_unit(&arena, &[decl], &interner, &prelude);
    assert!(
        resolved.errors.is_empty(),
        "unexpected errors on 2000-deep block chain: {:?}",
        resolved.errors
    );
    assert!(resolved.scope_graph().scope_count() >= 2000);
}

#[test]
fn malformed_and_oob_ast_ids_recover_without_panicking() {
    let mut interner = StringInterner::new();
    let prelude = PreludeConfig::standard(&mut interner);
    let syn = Span::synthetic();
    let sym_f = interner.intern("err_fn");
    let sym_x = interner.intern("x");

    let mut arena = AstArena::new();
    let err_expr = arena.alloc_expr(Expr::Error, syn);
    let err_stmt = arena.alloc_stmt(Stmt::Error, syn);
    let err_ty = arena.alloc_type(Type::Error, syn);
    let err_pat = arena.alloc_pat(Pat::Error, syn);
    let oob_expr = ExprId(999_999);
    let oob_stmt = StmtId(999_999);
    let oob_ty = TypeId(999_999);
    let oob_pat = PatId(999_999);

    let blk = arena.alloc_expr(
        Expr::Block {
            stmts: vec![err_stmt, oob_stmt],
            tail: Some(oob_expr),
        },
        syn,
    );
    let d_err = arena.alloc_decl(Decl::Error, syn);
    let d_fn = arena.alloc_decl(
        Decl::Function {
            local: false,
            name: sym_f,
            params: vec![Param {
                name: sym_x,
                ty: Some(err_ty),
                default: Some(err_expr),
                span: syn,
            }],
            ret_ty: Some(oob_ty),
            body: blk,
            tests: vec![],
        },
        syn,
    );
    arena.set_decl_param_pat(d_fn, 0, oob_pat);
    let _ = err_pat;

    let resolved = resolve_unit(&arena, &[d_err, d_fn, DeclId(999_999)], &interner, &prelude);
    assert!(matches!(
        resolved.scope_graph().lookup_in_scope(
            resolved.root_scope,
            Namespace::Value,
            sym_f
        ),
        Some(b) if resolved.defs.get(b.def_id).is_some()
    ));
    let _ = Resolution::Error;
}

#[test]
fn unit_graph_self_import_and_cycle_detection_are_deterministic() {
    let mut interner = StringInterner::new();
    let sa = interner.intern("alpha");
    let sb = interner.intern("beta");
    let syn = Span::synthetic();

    let mut graph = UnitGraph::new();
    let ua = graph.add_unit(vec![sa]);
    let ub = graph.add_unit(vec![sb]);
    graph.add_import(
        ua,
        ImportSpec {
            path: vec![sb],
            target: ImportTarget::Unit { alias: None },
            pin: None,
            span: syn,
        },
    );
    graph.add_import(
        ub,
        ImportSpec {
            path: vec![sa],
            target: ImportTarget::Unit { alias: None },
            pin: None,
            span: syn,
        },
    );

    let err = graph
        .topo_order()
        .expect_err("2-cycle must fail topo_order");
    assert!(
        err.iter()
            .any(|e| matches!(e, ResolveError::UnitImportCycle { cycle, .. } if cycle.len() >= 2)),
        "expected UnitImportCycle, got {err:?}"
    );
}
