//! Unit tests for Layer-4 Farkas & Omega solver edge cases and budget refusals.
#![forbid(unsafe_code)]

use super::*;
use zed_intern::Interner;
use zed_verify::LinearIneq;

#[test]
fn budget_refusals_and_subst_edges_fail_closed() {
    let zero = OmegaWorkBudget::strict(0, 0, 0);
    let prob = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 1)], 1),
            LinearIneq::from_pairs(&[(0, -1)], -2),
        ],
        goal: None,
    };
    assert!(prove_farkas_contradiction("zero_farkas", Span::synthetic(), prob, zero).is_err());

    let mut interner = Interner::new();
    let x = interner.intern("x");
    let y = interner.intern("y");
    let goal = ProofExpr::le(ProofExpr::var(x), ProofExpr::int_lit(1));
    assert!(
        prove_entailment_with_farkas("zero_entail", Span::synthetic(), &[x], &[], goal, zero)
            .is_err()
    );

    let expr = ProofExpr::unary(UnOp::Neg, ProofExpr::var(y));
    let subst = FastHashMap::default();
    assert_eq!(subst_proof_expr(&expr, &subst), expr);

    let mut ast = AstArena::new();
    let sp = Span::synthetic();
    let inner = ast.alloc_expr(Expr::Bool(true), sp);
    let wrapped = ast.alloc_expr(
        Expr::Annotated {
            annots: vec![],
            expr: inner,
        },
        sp,
    );
    assert_eq!(peel_expr(&ast, wrapped), inner);

    // Ground false inequality, non-linear goal, and zero-budget refusal with empty binders.
    let gfalse = ProofExpr::le(ProofExpr::int_lit(5), ProofExpr::int_lit(2));
    assert!(
        prove_entailment_with_farkas("gfalse", sp, &[], &[], gfalse, OmegaWorkBudget::DEFAULT)
            .is_err()
    );
    assert!(
        prove_entailment_with_farkas(
            "gbad",
            sp,
            &[],
            &[],
            ProofExpr::bool_lit(true),
            OmegaWorkBudget::DEFAULT
        )
        .is_err()
    );
    let gtrue = ProofExpr::le(ProofExpr::int_lit(1), ProofExpr::int_lit(2));
    assert!(prove_entailment_with_farkas("gzero", sp, &[], &[], gtrue, zero).is_err());

    // Missing AST handle and malformed integer literal fail closed in `ast_to_proof_expr`.
    let allowed = FastHashSet::default();
    assert!(ast_to_proof_expr(&ast, &interner, ExprId(u32::MAX), &allowed, None).is_none());
    let bad_int = ast.alloc_expr(Expr::Int(interner.intern("not_a_number")), sp);
    assert!(ast_to_proof_expr(&ast, &interner, bad_int, &allowed, None).is_none());

    // Unpremised `false` target & non-linear `@require` fail closed directly.
    let int_ty = ast.alloc_type(
        zed_syntax::ast::Type::Name(vec![interner.intern("int")]),
        sp,
    );
    let param = Param {
        name: x,
        ty: Some(int_ty),
        default: None,
        span: sp,
    };
    let false_e = ast.alloc_expr(Expr::Bool(false), sp);
    assert!(extract_contradiction_problem(&ast, &interner, &[param], &[], false_e, None).is_none());
    let bad_req = Annot {
        name: interner.intern("require"),
        args: vec![],
        has_parens: true,
        span: sp,
    };
    assert!(
        extract_contradiction_problem(&ast, &interner, &[param], &[bad_req], false_e, None)
            .is_none()
    );
    let vx = ast.alloc_expr(Expr::Name(x), sp);
    let prod = ast.alloc_expr(
        Expr::Binary {
            op: AstOp::Mul,
            lhs: vx,
            rhs: vx,
        },
        sp,
    );
    let one = ast.alloc_expr(Expr::Int(interner.intern("1")), sp);
    let nonlin = ast.alloc_expr(
        Expr::Binary {
            op: AstOp::Le,
            lhs: prod,
            rhs: one,
        },
        sp,
    );
    let nl_req = Annot {
        name: interner.intern("require"),
        args: vec![zed_syntax::ast::CallArg {
            label: None,
            value: Some(nonlin),
            span: sp,
        }],
        has_parens: true,
        span: sp,
    };
    let owner = ObligationOwner {
        def_id: None,
        params: std::borrow::Cow::Borrowed(std::slice::from_ref(&param)),
        annots: vec![nl_req],
        member_bound: None,
    };
    assert!(
        discharge_surface_obligation(
            &ast,
            &interner,
            "nl",
            sp,
            false_e,
            &owner,
            OmegaWorkBudget::DEFAULT
        )
        .is_err()
    );
}
