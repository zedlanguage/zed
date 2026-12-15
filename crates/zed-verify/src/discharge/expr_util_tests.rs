//! Unit regression tests for capture-avoiding discharge substitution (`VER-02`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::Int;

use super::*;
use crate::proof_kernel::{BinOp, ProofExpr, ProofVal, UnOp};

#[test]
fn ver_02_subst_expr_avoids_variable_capture_in_let_binders() {
    let x = SymId(1);
    let y = SymId(2);
    let f = SymId(3);

    // `let x = 1 in (x + y)` with `{ y -> x }` MUST alpha-rename bound `x` to fresh `x'`
    // so the substituted `x` remains free and is NOT captured by `let x = 1`.
    let root = ProofExpr::Let {
        name: x,
        value: Box::new(ProofExpr::Val(ProofVal::Int(Int::from(1)))),
        body: Box::new(ProofExpr::binary(
            BinOp::Add,
            ProofExpr::Var(x),
            ProofExpr::Var(y),
        )),
    };
    let mut bindings = FastHashMap::default();
    bindings.insert(y, ProofExpr::Var(x));

    let out = subst_expr(&root, &bindings);
    let ProofExpr::Let { name, value, body } = &out else {
        assert!(
            matches!(&out, ProofExpr::Let { .. }),
            "expected Let, got {out:?}"
        );
        return;
    };
    assert_ne!(
        *name, x,
        "bound variable must be alpha-renamed to avoid capture"
    );
    assert_eq!(value.as_ref(), &ProofExpr::Val(ProofVal::Int(Int::from(1))));
    assert_eq!(
        body.as_ref(),
        &ProofExpr::binary(BinOp::Add, ProofExpr::Var(*name), ProofExpr::Var(x))
    );

    // Nested shadowing: `let x = 1 in let x = x in (x + y)` with `{ y -> x }`.
    let nested = ProofExpr::Let {
        name: x,
        value: Box::new(ProofExpr::Val(ProofVal::Int(Int::from(1)))),
        body: Box::new(ProofExpr::Let {
            name: x,
            value: Box::new(ProofExpr::Var(x)),
            body: Box::new(ProofExpr::binary(
                BinOp::Add,
                ProofExpr::Var(x),
                ProofExpr::Var(y),
            )),
        }),
    };
    let nested_out = subst_expr(&nested, &bindings);
    let ProofExpr::Let {
        name: n1,
        body: outer_body,
        ..
    } = &nested_out
    else {
        assert!(
            matches!(&nested_out, ProofExpr::Let { .. }),
            "expected outer Let"
        );
        return;
    };
    let ProofExpr::Let {
        name: n2,
        value: inner_val,
        body: inner_body,
    } = outer_body.as_ref()
    else {
        assert!(
            matches!(outer_body.as_ref(), ProofExpr::Let { .. }),
            "expected inner Let"
        );
        return;
    };
    assert_ne!(*n1, x);
    assert_ne!(*n2, x);
    assert_ne!(*n1, *n2);
    assert_eq!(inner_val.as_ref(), &ProofExpr::Var(*n1));
    assert_eq!(
        inner_body.as_ref(),
        &ProofExpr::binary(BinOp::Add, ProofExpr::Var(*n2), ProofExpr::Var(x))
    );

    // Exercise all ProofExpr variants in `max_sym_in_expr` and non-capturing `Let`.
    let z = SymId(10);
    let rich = ProofExpr::If {
        cond: Box::new(ProofExpr::unary(
            UnOp::Not,
            ProofExpr::Val(ProofVal::Bool(false)),
        )),
        then_branch: Box::new(ProofExpr::Tuple(vec![ProofExpr::Call {
            func: f,
            args: vec![ProofExpr::Var(y)],
        }])),
        else_branch: Box::new(ProofExpr::Let {
            name: z,
            value: Box::new(ProofExpr::Var(y)),
            body: Box::new(ProofExpr::Var(z)),
        }),
    };
    let rich_out = subst_expr(&rich, &bindings);
    let ProofExpr::If { else_branch, .. } = &rich_out else {
        assert!(matches!(&rich_out, ProofExpr::If { .. }), "expected If");
        return;
    };
    let ProofExpr::Let {
        name: nz,
        value: vz,
        ..
    } = else_branch.as_ref()
    else {
        assert!(
            matches!(else_branch.as_ref(), ProofExpr::Let { .. }),
            "expected Let"
        );
        return;
    };
    assert_eq!(*nz, z, "non-capturing Let keeps original binder name");
    assert_eq!(vz.as_ref(), &ProofExpr::Var(x));
}

#[test]
fn expr_util_domain_edge_cases() {
    let empty_range = BinderDomain::IntRange {
        lo: Int::from(5),
        hi: Int::from(1),
    };
    assert!(default_domain_val(&empty_range).is_none());
    let mut next_idx = 0i64;
    assert!(materialize_finite_domain(&BinderDomain::Int, 8, &mut next_idx).is_none());
    let big = BinderDomain::IntRange {
        lo: Int::from(0),
        hi: Int::from(10),
    };
    assert!(materialize_finite_domain(&big, 4, &mut next_idx).is_none());
    let tup = BinderDomain::Tuple(vec![BinderDomain::Bool, empty_range]);
    assert_eq!(
        materialize_finite_domain(&tup, 8, &mut next_idx),
        Some(Vec::new())
    );
}
