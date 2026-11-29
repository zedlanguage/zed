//! Backwards-compatible `CheckSession` tests, `TrialTx` nested commit/rollback
//! isolation tests, and `TypeEnv` scalar domain extraction tests.

use zed_check::env::{TypeEnv, type_to_scalar_domain};
use zed_check::{CheckError, CheckSession, TrialTx};
use zed_diag::DiagDoc;
use zed_domains::{Interval, ScalarDomain};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::{DefId, PreludeConfig, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::{AstArena, BinOp, Expr, ExprId, ast::ExprId as AstExprId, parse_module};

#[test]
fn compat_session_basic_expressions() {
    let mut session = CheckSession::new();
    let mut interner = Interner::new();
    let mut ast = AstArena::new();
    let sp = Span::synthetic();

    let e_int = ast.alloc_expr(Expr::Int(42), sp);
    let r_int = session.check_expr(&ast, &mut interner, e_int).unwrap();
    assert_eq!(r_int.ty, session.types.int_singleton(Int::from(42)));

    let e_bool = ast.alloc_expr(Expr::Bool(true), sp);
    let r_bool = session.check_expr(&ast, &mut interner, e_bool).unwrap();
    assert_eq!(r_bool.ty, session.types.bool_ty);

    let ok_sym = interner.intern("ok");
    let e_atom = ast.alloc_expr(Expr::Atom(ok_sym), sp);
    let r_atom = session.check_expr(&ast, &mut interner, e_atom).unwrap();
    assert_eq!(r_atom.ty, session.types.atom(ok_sym));

    let x_sym = interner.intern("x");
    let int_ty = session.types.int_ty;
    session.bind(x_sym, int_ty);
    let e_x = ast.alloc_expr(Expr::Name(x_sym), sp);
    let r_x = session.check_expr(&ast, &mut interner, e_x).unwrap();
    assert_eq!(r_x.ty, int_ty);

    let missing_sym = interner.intern("missing");
    let e_miss = ast.alloc_expr(Expr::Name(missing_sym), sp);
    let r_miss = session.check_expr(&ast, &mut interner, e_miss).unwrap();
    assert_eq!(r_miss.ty, session.types.never);
    assert!(!session.diagnostics.is_empty());

    let e_one = ast.alloc_expr(Expr::Int(1), sp);
    let e_two = ast.alloc_expr(Expr::Int(2), sp);
    for op in [BinOp::Add, BinOp::Sub, BinOp::Mul] {
        let e_bin = ast.alloc_expr(
            Expr::Binary {
                op,
                lhs: e_one,
                rhs: e_two,
            },
            sp,
        );
        let r = session.check_expr(&ast, &mut interner, e_bin).unwrap();
        assert_eq!(r.ty, session.types.int_ty);
    }

    let e_div = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Div,
            lhs: e_one,
            rhs: e_two,
        },
        sp,
    );
    let r_div = session.check_expr(&ast, &mut interner, e_div).unwrap();
    let dz = interner.intern("divByZero");
    let dz_ty = session.types.atom(dz);
    let expected_div = session.types.union([session.types.int_ty, dz_ty]);
    assert_eq!(r_div.ty, expected_div);

    let err = session
        .check_expr(&ast, &mut interner, ExprId(999))
        .unwrap_err();
    assert_eq!(err, CheckError::MissingExpr(ExprId(999)));
    assert!(err.to_string().contains("missing AST expression"));
}

#[test]
fn trial_tx_nested_commit_and_rollback_zero_leaks() {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), "a = 1;", &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut env = TypeEnv::new(&resolved, &mut interner);

    let d0 = DefId::from_index(0).unwrap();
    let d1 = DefId::from_index(1).unwrap();
    let int_ty = env.arena.int_ty;
    let bool_ty = env.arena.bool_ty;
    let str_ty = env.arena.str_ty;

    env.set_def_type(d0, int_ty);
    env.set_expr_type(AstExprId(0), int_ty);
    let sym_x = interner.intern("x");
    env.bind_scope_sym(sym_x, d0);
    assert_eq!(env.lookup_scope_sym(sym_x), Some(d0));
    assert!(!env.in_tx());

    // Speculative outer transaction: mutate everything, then roll back completely.
    let m_outer = env.begin_tx();
    assert!(env.in_tx());
    assert_eq!(m_outer.diag_len(), 0);
    assert_eq!(m_outer.depth_before(), 0);
    env.bind_scope_sym(sym_x, d1);
    assert_eq!(env.lookup_scope_sym(sym_x), Some(d1));
    env.set_def_type(d0, bool_ty);
    env.set_def_type(d1, str_ty);
    env.set_narrowed(d0, bool_ty);
    env.set_scalar_domain(d1, ScalarDomain::Top);
    env.set_expr_type(AstExprId(0), bool_ty);
    env.set_expr_type(AstExprId(1), str_ty);
    env.set_selected_call(AstExprId(2), d1);
    env.mark_unreachable();
    env.push_diag(DiagDoc::error("E_SPEC", Span::synthetic(), "speculative"));

    // Inner nested transaction committed into outer, then outer rolled back.
    let m_inner = env.begin_tx();
    assert_eq!(m_inner.depth_before(), 1);
    env.set_narrowed(d0, str_ty);
    env.commit_tx(m_inner);
    assert_eq!(env.effective_type(d0), Some(str_ty));
    assert!(env.unreachable);
    assert_eq!(env.diags.len(), 1);

    env.rollback_tx(m_outer);

    // Every single table must be byte-for-byte back to pre-outer state.
    assert!(!env.in_tx());
    assert_eq!(env.def_types.get(d0).copied(), Some(int_ty));
    assert_eq!(env.def_types.get(d1).copied(), None);
    assert_eq!(env.lookup_scope_sym(sym_x), Some(d0));
    assert_eq!(env.effective_type(d0), Some(int_ty));
    assert_eq!(env.expr_types.get(0).copied(), Some(int_ty));
    assert_eq!(env.expr_types.get(1), None);
    assert_eq!(env.selected_calls.get(2), None);
    assert!(!env.unreachable);
    assert!(env.diags.is_empty());

    // Committed transaction persists all edits and clears undo depth.
    let m_keep = env.begin_tx();
    env.set_def_type(d1, bool_ty);
    env.set_selected_call(AstExprId(5), d0);
    env.commit_tx(m_keep);
    assert_eq!(env.def_types.get(d1).copied(), Some(bool_ty));
    assert_eq!(env.selected_calls.get(5).copied(), Some(d0));

    let tx_default = TrialTx::default();
    assert!(!tx_default.is_active());
    assert_eq!(tx_default.depth(), 0);
    assert_eq!(tx_default.undo_len(), 0);
}

#[test]
fn trial_tx_branch_narrowing_rollback_preserves_expr_types_and_diags() {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), "", &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut env = TypeEnv::new(&resolved, &mut interner);

    let d0 = DefId::from_index(0).unwrap();
    let int_ty = env.arena.int_ty;
    let pos_ty = env.arena.int_interval(Interval::at_least(Int::one()));
    env.set_def_type(d0, int_ty);

    let m = env.begin_tx();
    env.set_narrowed(d0, pos_ty);
    env.mark_unreachable();
    env.set_expr_type(AstExprId(7), pos_ty);
    env.set_selected_call(AstExprId(8), d0);
    env.push_diag(DiagDoc::warning("W_TEST", Span::synthetic(), "branch warn"));
    assert_eq!(env.effective_type(d0), Some(pos_ty));
    assert!(env.unreachable);

    env.rollback_branch_narrowings(m);

    // Narrowings and unreachable flag are reverted.
    assert_eq!(env.effective_type(d0), Some(int_ty));
    assert!(!env.unreachable);
    // Expression types, selected calls, and diagnostics are preserved!
    assert_eq!(env.expr_types.get(7).copied(), Some(pos_ty));
    assert_eq!(env.selected_calls.get(8).copied(), Some(d0));
    assert_eq!(env.diags.len(), 1);

    let unit = env.into_typed_unit();
    assert_eq!(unit.expr_type(AstExprId(7)), Some(pos_ty));
    assert_eq!(unit.selected_call(AstExprId(8)), Some(d0));
    assert_eq!(unit.def_type(d0), Some(int_ty));
    assert!(!unit.has_errors());
}

#[test]
fn scalar_domain_extraction_covers_all_variants() {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), "", &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut env = TypeEnv::new(&resolved, &mut interner);

    let int_ty = env.arena.int_ty;
    let sing = env.arena.int_singleton(Int::from(7));
    let dom = env.arena.int_interval(Interval::from_i64(0, 10));
    let zero_ty = env.arena.int_singleton(Int::zero());
    let diff_ty = env.arena.diff(int_ty, zero_ty);
    let f64_ty = env.arena.f64_ty;
    let f32_ty = env.arena.f32_ty;
    let f16_ty = env.arena.f16_ty;
    let bf16_ty = env.arena.bf16_ty;
    let never_ty = env.arena.never;
    let str_ty = env.arena.str_ty;

    assert!(matches!(
        type_to_scalar_domain(&env.arena, never_ty),
        ScalarDomain::Bottom
    ));
    assert!(matches!(
        type_to_scalar_domain(&env.arena, int_ty),
        ScalarDomain::Int(_)
    ));
    assert!(matches!(
        type_to_scalar_domain(&env.arena, sing),
        ScalarDomain::Int(_)
    ));
    assert!(matches!(
        type_to_scalar_domain(&env.arena, dom),
        ScalarDomain::Int(_)
    ));
    assert!(matches!(
        type_to_scalar_domain(&env.arena, diff_ty),
        ScalarDomain::Int(_)
    ));
    assert!(matches!(
        type_to_scalar_domain(&env.arena, f64_ty),
        ScalarDomain::Float64(_)
    ));
    assert!(matches!(
        type_to_scalar_domain(&env.arena, f32_ty),
        ScalarDomain::Float32(_)
    ));
    assert!(matches!(
        type_to_scalar_domain(&env.arena, f16_ty),
        ScalarDomain::Float16(_)
    ));
    assert!(matches!(
        type_to_scalar_domain(&env.arena, bf16_ty),
        ScalarDomain::Bf16(_)
    ));
    assert!(matches!(
        type_to_scalar_domain(&env.arena, str_ty),
        ScalarDomain::Top
    ));
}
