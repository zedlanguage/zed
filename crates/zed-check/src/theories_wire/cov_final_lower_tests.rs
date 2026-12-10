//! Targeted branch-coverage unit tests for `theories_wire` submodules
//! (`lower`, `poly`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId};

use crate::theories::{TheoryBinOp, TheoryExpr, TheoryLaw, TheoryLawKind, TheoryVal};

use super::lower::{
    ModelOpBody, ast_expr_to_theory_expr, classify_theory_law_kind, inline_model_ops,
};
use super::poly::{ModelLawDischarge, verify_model_law_concrete};

#[test]
fn lower_ast_edge_cases_law_classification_and_inline_capture_failure() {
    let mut syms = Interner::new();
    let sp = Span::synthetic();
    let a = syms.intern("a");
    let b = syms.intern("b");
    let c = syms.intern("c");
    let d = syms.intern("d");
    let op = syms.intern("op");
    let op2 = syms.intern("op2");
    let zero = syms.intern("zero");
    let implies_sym = syms.intern("implies");
    let big_int_sym = syms.intern("99999999999999999999999999999");

    let mut zero_ops = FastHashSet::default();
    zero_ops.insert(zero);

    let mut ast = AstArena::new();
    // Invalid ExprId
    assert!(ast_expr_to_theory_expr(&ast, ExprId(999), &zero_ops, &syms).is_none());
    // Empty block without tail
    let empty_blk = ast.alloc_expr(
        Expr::Block {
            stmts: Vec::new(),
            tail: None,
        },
        sp,
    );
    assert!(ast_expr_to_theory_expr(&ast, empty_blk, &zero_ops, &syms).is_none());
    // Int with uninterned SymId & overflowing i64
    let bad_int_sym = ast.alloc_expr(Expr::Int(SymId(999_999)), sp);
    assert!(ast_expr_to_theory_expr(&ast, bad_int_sym, &zero_ops, &syms).is_none());
    let ovf_int = ast.alloc_expr(Expr::Int(big_int_sym), sp);
    assert!(ast_expr_to_theory_expr(&ast, ovf_int, &zero_ops, &syms).is_none());
    // Zero-arity op constant name
    let z_expr = ast.alloc_expr(Expr::Name(zero), sp);
    assert_eq!(
        ast_expr_to_theory_expr(&ast, z_expr, &zero_ops, &syms),
        Some(TheoryExpr::call(zero, Vec::new()))
    );
    // Unsupported BinOp (Div)
    let a_expr = ast.alloc_expr(Expr::Name(a), sp);
    let div_expr = ast.alloc_expr(
        Expr::Binary {
            op: zed_syntax::ast::BinOp::Div,
            lhs: a_expr,
            rhs: a_expr,
        },
        sp,
    );
    assert!(ast_expr_to_theory_expr(&ast, div_expr, &zero_ops, &syms).is_none());
    // MethodCall `implies` with punned arg (value == None)
    let bad_imp = ast.alloc_expr(
        Expr::MethodCall {
            receiver: a_expr,
            method: implies_sym,
            args: vec![CallArg {
                label: Some(b),
                value: None,
                span: sp,
            }],
        },
        sp,
    );
    assert!(ast_expr_to_theory_expr(&ast, bad_imp, &zero_ops, &syms).is_none());
    // Call with non-Name callee and call with punned arg
    let int_callee = ast.alloc_expr(Expr::Bool(true), sp);
    let bad_call_callee = ast.alloc_expr(
        Expr::Call {
            callee: int_callee,
            args: Vec::new(),
        },
        sp,
    );
    assert!(ast_expr_to_theory_expr(&ast, bad_call_callee, &zero_ops, &syms).is_none());
    let op_name = ast.alloc_expr(Expr::Name(op), sp);
    let bad_call_pun = ast.alloc_expr(
        Expr::Call {
            callee: op_name,
            args: vec![CallArg {
                label: Some(a),
                value: None,
                span: sp,
            }],
        },
        sp,
    );
    assert!(ast_expr_to_theory_expr(&ast, bad_call_pun, &zero_ops, &syms).is_none());

    // Law classification: commutative, left/right/reversed identity, reversed assoc, mismatch negatives
    let va = TheoryExpr::var(a);
    let vb = TheoryExpr::var(b);
    let vc = TheoryExpr::var(c);
    let vd = TheoryExpr::var(d);
    let vz = TheoryExpr::call(zero, Vec::new());

    let comm = TheoryExpr::binary(
        TheoryBinOp::Eq,
        TheoryExpr::call(op, vec![va.clone(), vb.clone()]),
        TheoryExpr::call(op, vec![vb.clone(), va.clone()]),
    );
    assert_eq!(
        classify_theory_law_kind(&[a, b], &[], &comm),
        TheoryLawKind::Commutative(op)
    );
    let left_id = TheoryExpr::binary(
        TheoryBinOp::Eq,
        TheoryExpr::call(op, vec![vz.clone(), va.clone()]),
        va.clone(),
    );
    assert_eq!(
        classify_theory_law_kind(&[a], &[], &left_id),
        TheoryLawKind::Identity { op, identity: zero }
    );
    let right_id = TheoryExpr::binary(
        TheoryBinOp::Eq,
        TheoryExpr::call(op, vec![va.clone(), vz.clone()]),
        va.clone(),
    );
    assert_eq!(
        classify_theory_law_kind(&[a], &[], &right_id),
        TheoryLawKind::Identity { op, identity: zero }
    );
    let rev_id = TheoryExpr::binary(
        TheoryBinOp::Eq,
        va.clone(),
        TheoryExpr::call(op, vec![vz.clone(), va.clone()]),
    );
    assert_eq!(
        classify_theory_law_kind(&[a], &[], &rev_id),
        TheoryLawKind::Identity { op, identity: zero }
    );
    let rev_assoc = TheoryExpr::binary(
        TheoryBinOp::Eq,
        TheoryExpr::call(
            op,
            vec![
                va.clone(),
                TheoryExpr::call(op, vec![vb.clone(), vc.clone()]),
            ],
        ),
        TheoryExpr::call(
            op,
            vec![
                TheoryExpr::call(op, vec![va.clone(), vb.clone()]),
                vc.clone(),
            ],
        ),
    );
    assert_eq!(
        classify_theory_law_kind(&[a, b, c], &[], &rev_assoc),
        TheoryLawKind::Associative(op)
    );
    // Negative mismatch shapes for assoc/comm/id/idemp
    let mismatched_ops = TheoryExpr::binary(
        TheoryBinOp::Eq,
        TheoryExpr::call(
            op,
            vec![
                TheoryExpr::call(op2, vec![va.clone(), vb.clone()]),
                vc.clone(),
            ],
        ),
        TheoryExpr::call(
            op2,
            vec![
                va.clone(),
                TheoryExpr::call(op, vec![vb.clone(), vc.clone()]),
            ],
        ),
    );
    assert_eq!(
        classify_theory_law_kind(&[a, b, c], &[], &mismatched_ops),
        TheoryLawKind::Custom
    );
    let unbound_assoc = TheoryExpr::binary(
        TheoryBinOp::Eq,
        TheoryExpr::call(
            op,
            vec![
                TheoryExpr::call(op, vec![vd.clone(), vb.clone()]),
                vc.clone(),
            ],
        ),
        TheoryExpr::call(
            op,
            vec![
                vd.clone(),
                TheoryExpr::call(op, vec![vb.clone(), vc.clone()]),
            ],
        ),
    );
    assert_eq!(
        classify_theory_law_kind(&[a, b, c], &[], &unbound_assoc),
        TheoryLawKind::Custom
    );
    let comm_unbound = TheoryExpr::binary(
        TheoryBinOp::Eq,
        TheoryExpr::call(op, vec![va.clone(), vd.clone()]),
        TheoryExpr::call(op, vec![vd.clone(), va.clone()]),
    );
    assert_eq!(
        classify_theory_law_kind(&[a, b], &[], &comm_unbound),
        TheoryLawKind::Custom
    );
    let non_idemp = TheoryExpr::binary(
        TheoryBinOp::Eq,
        TheoryExpr::call(op, vec![va.clone(), vb.clone()]),
        va.clone(),
    );
    assert_eq!(
        classify_theory_law_kind(&[a, b], &[], &non_idemp),
        TheoryLawKind::Custom
    );

    // Capture-avoiding substitution failure in inline_model_ops (both Call and Let paths)
    let mut cap_bodies = FastHashMap::default();
    cap_bodies.insert(
        op,
        ModelOpBody {
            params: vec![a],
            body: TheoryExpr::Let {
                name: b,
                value: Box::new(TheoryExpr::int_lit(1)),
                body: Box::new(TheoryExpr::binary(TheoryBinOp::Add, va.clone(), vb.clone())),
            },
        },
    );
    let call_cap = TheoryExpr::call(op, vec![vb.clone()]);
    assert!(inline_model_ops(&call_cap, &cap_bodies).is_none());

    let let_cap_val = TheoryExpr::Let {
        name: a,
        value: Box::new(call_cap.clone()),
        body: Box::new(va.clone()),
    };
    assert!(inline_model_ops(&let_cap_val, &cap_bodies).is_none());

    let let_cap_subst = TheoryExpr::Let {
        name: a,
        value: Box::new(vb.clone()),
        body: Box::new(TheoryExpr::Let {
            name: b,
            value: Box::new(TheoryExpr::int_lit(1)),
            body: Box::new(TheoryExpr::binary(TheoryBinOp::Add, va.clone(), vb.clone())),
        }),
    };
    assert!(inline_model_ops(&let_cap_subst, &FastHashMap::default()).is_none());

    let let_cap_body = TheoryExpr::Let {
        name: c,
        value: Box::new(TheoryExpr::int_lit(1)),
        body: Box::new(call_cap),
    };
    assert!(inline_model_ops(&let_cap_body, &cap_bodies).is_none());
}

#[test]
fn poly_overflow_term_cap_cancel_vanishing_residual_and_bool_edges() {
    let mut syms = Interner::new();
    let sp = Span::synthetic();
    let x = syms.intern("x");
    let y = syms.intern("y");
    let free_v = syms.intern("free_v");
    let op = syms.intern("op");
    let empty_bodies = FastHashMap::default();
    let mk_law = |binders: Vec<_>, conclusion: TheoryExpr| TheoryLaw {
        name: op,
        binders,
        premises: Vec::new(),
        conclusion,
        kind: TheoryLawKind::Custom,
        span: sp,
    };

    // Inline failure -> Open (poly.rs line 44)
    let mut cap_bodies = FastHashMap::default();
    cap_bodies.insert(
        op,
        ModelOpBody {
            params: vec![x],
            body: TheoryExpr::Let {
                name: y,
                value: Box::new(TheoryExpr::int_lit(1)),
                body: Box::new(TheoryExpr::binary(
                    TheoryBinOp::Add,
                    TheoryExpr::var(x),
                    TheoryExpr::var(y),
                )),
            },
        },
    );
    let inline_fail_law = mk_law(
        vec![y],
        TheoryExpr::binary(
            TheoryBinOp::Eq,
            TheoryExpr::call(op, vec![TheoryExpr::var(y)]),
            TheoryExpr::int_lit(0),
        ),
    );
    assert_eq!(
        verify_model_law_concrete(&inline_fail_law, &cap_bodies, "int", &syms),
        ModelLawDischarge::Open
    );

    // poly_add checked_mul overflow: 0 - i128::MIN -> Open
    let min_rhs = mk_law(
        vec![x],
        TheoryExpr::binary(
            TheoryBinOp::Eq,
            TheoryExpr::binary(
                TheoryBinOp::Sub,
                TheoryExpr::int_lit(0),
                TheoryExpr::Val(TheoryVal::Int(Int::from(i128::MIN))),
            ),
            TheoryExpr::int_lit(0),
        ),
    );
    assert_eq!(
        verify_model_law_concrete(&min_rhs, &empty_bodies, "int", &syms),
        ModelLawDischarge::Open
    );

    // poly_sub fallback closure: lhs = i128::MAX, rhs = i128::MIN -> poly_add(pl, pr, -1) is None -> Refuted
    let sub_fallback = mk_law(
        vec![x],
        TheoryExpr::binary(
            TheoryBinOp::Eq,
            TheoryExpr::Val(TheoryVal::Int(Int::from(i128::MAX))),
            TheoryExpr::Val(TheoryVal::Int(Int::from(i128::MIN))),
        ),
    );
    assert!(matches!(
        verify_model_law_concrete(&sub_fallback, &empty_bodies, "int", &syms),
        ModelLawDischarge::Refuted(_)
    ));

    // poly_mul term cap (> 512 terms): (v0 + ... + v23) * (w0 + ... + w23) -> 24*24=576 > 512 -> Open
    let mut sum_a = TheoryExpr::int_lit(1);
    let mut sum_b = TheoryExpr::int_lit(1);
    for i in 0..24 {
        let sa = syms.intern(&format!("va_{i}"));
        let sb = syms.intern(&format!("vb_{i}"));
        sum_a = TheoryExpr::binary(TheoryBinOp::Add, sum_a, TheoryExpr::var(sa));
        sum_b = TheoryExpr::binary(TheoryBinOp::Add, sum_b, TheoryExpr::var(sb));
    }
    let big_mul = mk_law(
        vec![x],
        TheoryExpr::binary(
            TheoryBinOp::Eq,
            TheoryExpr::binary(TheoryBinOp::Mul, sum_a, sum_b),
            TheoryExpr::int_lit(0),
        ),
    );
    assert_eq!(
        verify_model_law_concrete(&big_mul, &empty_bodies, "int", &syms),
        ModelLawDischarge::Open
    );

    // poly_mul cross-term cancellation: (x - y) * (x + y) == x*x - y*y -> Proved
    let diff_sq = mk_law(
        vec![x, y],
        TheoryExpr::binary(
            TheoryBinOp::Eq,
            TheoryExpr::binary(
                TheoryBinOp::Mul,
                TheoryExpr::binary(TheoryBinOp::Sub, TheoryExpr::var(x), TheoryExpr::var(y)),
                TheoryExpr::binary(TheoryBinOp::Add, TheoryExpr::var(x), TheoryExpr::var(y)),
            ),
            TheoryExpr::binary(
                TheoryBinOp::Sub,
                TheoryExpr::binary(TheoryBinOp::Mul, TheoryExpr::var(x), TheoryExpr::var(x)),
                TheoryExpr::binary(TheoryBinOp::Mul, TheoryExpr::var(y), TheoryExpr::var(y)),
            ),
        ),
    );
    assert!(matches!(
        verify_model_law_concrete(&diff_sq, &empty_bodies, "int", &syms),
        ModelLawDischarge::Proved(_)
    ));

    // poly_mul merged coefficient overflow: (x + y) * (MAX*y + MAX*x) -> x*y coeff overflows i128 -> Open
    let max_lit = TheoryExpr::Val(TheoryVal::Int(Int::from(i128::MAX)));
    let cross_ovf = mk_law(
        vec![x, y],
        TheoryExpr::binary(
            TheoryBinOp::Eq,
            TheoryExpr::binary(
                TheoryBinOp::Mul,
                TheoryExpr::binary(TheoryBinOp::Add, TheoryExpr::var(x), TheoryExpr::var(y)),
                TheoryExpr::binary(
                    TheoryBinOp::Add,
                    TheoryExpr::binary(TheoryBinOp::Mul, max_lit.clone(), TheoryExpr::var(y)),
                    TheoryExpr::binary(TheoryBinOp::Mul, max_lit, TheoryExpr::var(x)),
                ),
            ),
            TheoryExpr::int_lit(0),
        ),
    );
    assert_eq!(
        verify_model_law_concrete(&cross_ovf, &empty_bodies, "int", &syms),
        ModelLawDischarge::Open
    );

    // Non-zero polynomial vanishing on all probe values {0, 1, 2, -1}: x*(x-1)*(x-2)*(x+1) == 0
    let vx = TheoryExpr::var(x);
    let p_vanish = TheoryExpr::binary(
        TheoryBinOp::Mul,
        TheoryExpr::binary(
            TheoryBinOp::Mul,
            vx.clone(),
            TheoryExpr::binary(TheoryBinOp::Sub, vx.clone(), TheoryExpr::int_lit(1)),
        ),
        TheoryExpr::binary(
            TheoryBinOp::Mul,
            TheoryExpr::binary(TheoryBinOp::Sub, vx.clone(), TheoryExpr::int_lit(2)),
            TheoryExpr::binary(TheoryBinOp::Add, vx, TheoryExpr::int_lit(1)),
        ),
    );
    let vanish_law = mk_law(
        vec![x],
        TheoryExpr::binary(TheoryBinOp::Eq, p_vanish, TheoryExpr::int_lit(0)),
    );
    assert_eq!(
        verify_model_law_concrete(&vanish_law, &empty_bodies, "int", &syms),
        ModelLawDischarge::Refuted("non-zero polynomial residual".to_owned())
    );

    // Bool eval edges: unbound var and unsupported node kind -> Open
    let bool_unbound = mk_law(vec![x], TheoryExpr::var(free_v));
    assert_eq!(
        verify_model_law_concrete(&bool_unbound, &empty_bodies, "bool", &syms),
        ModelLawDischarge::Open
    );
    let bool_bad_node = mk_law(vec![x], TheoryExpr::int_lit(1));
    assert_eq!(
        verify_model_law_concrete(&bool_bad_node, &empty_bodies, "bool", &syms),
        ModelLawDischarge::Open
    );
}
