//! Unit coverage for `R3-02b2` elaboration flag encoders, `detect_direct_fast_op`,
//! and synthesized scan-identity emitters across ZIR and `zed-kernel`.

use zed_intern::Interner;
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, CallArg, Expr, ExprId};
use zed_zir::{
    AssociativeCombiner, AtomicCombiner, ScanAlgebraicProof, ScanDirection, ScanExecutionStrategy,
    ScanIdentity, ScanMonoidOp, ScanPlan, ScanScalarCarrier,
};

use super::ArgSource;
use super::r3_plan_flags::{
    detect_direct_fast_op, encode_nway_mode, extract_all_arg_sources, is_pure_array_expr,
    is_pure_fn_expr, is_pure_set_expr, pure_fn_arity,
};
use crate::join::CheckedJoinPlan;
use crate::order::SeqOrderFact;
use crate::scan::CheckedScanPlan;

fn dummy_scan_plan(op: ScanMonoidOp, carrier: ScanScalarCarrier) -> CheckedScanPlan {
    let proof = ScanAlgebraicProof {
        associative: true,
        commutative: true,
        idempotent: false,
        has_identity: true,
        monotone_non_decreasing: false,
        strictly_increasing: false,
    };
    CheckedScanPlan {
        plan: ScanPlan::new(
            ScanDirection::Inclusive,
            AssociativeCombiner::Single(AtomicCombiner::DirectMonoid { op, carrier }),
            ScanExecutionStrategy::BlellochParallel,
            ScanIdentity::IntZero,
            proof,
        ),
        output_order: SeqOrderFact::Unknown,
        refusal: None,
        rationale: String::new(),
        explicit_strategy: false,
    }
}

#[test]
fn r3_plan_flags_detect_all_direct_fast_ops_and_arg_sources() {
    let mut interner = Interner::new();
    let mut ast = AstArena::new();
    let sp = Span::synthetic();
    let op_expr = ast.alloc_expr(Expr::OpFunc(BinOp::Add), sp);
    let lit_expr = ast.alloc_expr(Expr::Bool(true), sp);
    let pun_sym = interner.intern("x");
    let call_expr = ast.alloc_expr(
        Expr::Call {
            callee: lit_expr,
            args: vec![CallArg {
                label: Some(pun_sym),
                value: None,
                span: sp,
            }],
        },
        sp,
    );

    // ArgSource extraction on punned arg & non-call expr.
    assert!(matches!(
        extract_all_arg_sources(&Expr::Bool(false)).as_slice(),
        []
    ));
    let call_node = ast.expr(call_expr).cloned().unwrap_or(Expr::Bool(false));
    assert!(matches!(
        extract_all_arg_sources(&call_node).as_slice(),
        [ArgSource::Pun { .. }]
    ));

    // Exercise all 15 (ScanMonoidOp, ScanScalarCarrier) fast-op codes plus None / impure / fallback.
    let pairs = [
        (ScanMonoidOp::Add, ScanScalarCarrier::Int, 1),
        (ScanMonoidOp::Mul, ScanScalarCarrier::Int, 2),
        (ScanMonoidOp::Min, ScanScalarCarrier::Int, 3),
        (ScanMonoidOp::Max, ScanScalarCarrier::Int, 4),
        (ScanMonoidOp::BitAnd, ScanScalarCarrier::Int, 5),
        (ScanMonoidOp::BitOr, ScanScalarCarrier::Int, 6),
        (ScanMonoidOp::BitXor, ScanScalarCarrier::Int, 7),
        (ScanMonoidOp::And, ScanScalarCarrier::Bool, 8),
        (ScanMonoidOp::Or, ScanScalarCarrier::Bool, 9),
        (ScanMonoidOp::Xor, ScanScalarCarrier::Bool, 10),
        (ScanMonoidOp::Add, ScanScalarCarrier::F64, 11),
        (ScanMonoidOp::Mul, ScanScalarCarrier::F64, 12),
        (ScanMonoidOp::Min, ScanScalarCarrier::F64, 13),
        (ScanMonoidOp::Max, ScanScalarCarrier::F64, 14),
        (ScanMonoidOp::Concat, ScanScalarCarrier::Str, 15),
        (ScanMonoidOp::Add, ScanScalarCarrier::Rat, 0),
    ];
    for (op, carrier, want) in pairs {
        let checked = dummy_scan_plan(op, carrier);
        assert_eq!(
            detect_direct_fast_op(&ast, &interner, &checked, Some(op_expr)),
            want
        );
    }
    let add_plan = dummy_scan_plan(ScanMonoidOp::Add, ScanScalarCarrier::Int);
    assert_eq!(detect_direct_fast_op(&ast, &interner, &add_plan, None), 0);
    assert_eq!(
        detect_direct_fast_op(&ast, &interner, &add_plan, Some(lit_expr)),
        0
    );

    // Non-existent ExprId returns false on pure-type helpers.
    let (_, _, typed) = crate::check_module_source(
        zed_span::FileId(0),
        "main(c: bool) -> int = { \
            a = [1, 2]; \
            s = Set(1, 2); \
            f = (x: int, y: int) -> x + y; \
            ua = if c { a } else { #miss }; \
            um = if c { a } else { s }; \
            at = #onlyAtom; \
            _ = ua else #miss -> a; _ = um; _ = at else #onlyAtom -> 0; \
            f(a.len, s.len) \
        };",
        &mut interner,
    );
    let missing = ExprId(99_999);
    assert!(!is_pure_array_expr(&typed, missing));
    assert!(!is_pure_set_expr(&typed, missing));
    assert!(!is_pure_fn_expr(&typed, missing));
    assert_eq!(pure_fn_arity(&typed, missing), None);
    let (mut saw_arr, mut saw_set, mut saw_fn, mut saw_arity2) = (false, false, false, false);
    for raw in 0..96u32 {
        let eid = ExprId(raw);
        saw_arr |= is_pure_array_expr(&typed, eid);
        saw_set |= is_pure_set_expr(&typed, eid);
        saw_fn |= is_pure_fn_expr(&typed, eid);
        saw_arity2 |= pure_fn_arity(&typed, eid) == Some(2);
    }
    assert!(saw_arr && saw_set && saw_fn && saw_arity2);

    let mc_expr = Expr::MethodCall {
        receiver: lit_expr,
        method: pun_sym,
        args: vec![CallArg {
            label: None,
            value: Some(lit_expr),
            span: sp,
        }],
    };
    assert_eq!(extract_all_arg_sources(&mc_expr).len(), 2);
    let fld_expr = Expr::Field {
        receiver: lit_expr,
        field: pun_sym,
    };
    assert_eq!(extract_all_arg_sources(&fld_expr).len(), 1);
    let min_sym = interner.intern("min");
    let min_name_e = ast.alloc_expr(Expr::Name(min_sym), sp);
    assert_eq!(
        detect_direct_fast_op(
            &ast,
            &interner,
            &dummy_scan_plan(ScanMonoidOp::Min, ScanScalarCarrier::Int),
            Some(min_name_e)
        ),
        3
    );
    let pa = interner.intern("a");
    let pb = interner.intern("b");
    let ea_id = ast.alloc_expr(Expr::Name(pa), sp);
    let eb_id = ast.alloc_expr(Expr::Name(pb), sp);
    let min_call_ok = ast.alloc_expr(
        Expr::Call {
            callee: min_name_e,
            args: vec![
                CallArg {
                    label: None,
                    value: Some(ea_id),
                    span: sp,
                },
                CallArg {
                    label: None,
                    value: Some(eb_id),
                    span: sp,
                },
            ],
        },
        sp,
    );
    let lam_min_ok = ast.alloc_expr(
        Expr::Lambda {
            params: vec![
                zed_syntax::ast::Param {
                    name: pa,
                    positional: true,
                    ty: None,
                    default: None,
                    span: sp,
                },
                zed_syntax::ast::Param {
                    name: pb,
                    positional: true,
                    ty: None,
                    default: None,
                    span: sp,
                },
            ],
            body: min_call_ok,
        },
        sp,
    );
    assert_eq!(
        detect_direct_fast_op(
            &ast,
            &interner,
            &dummy_scan_plan(ScanMonoidOp::Min, ScanScalarCarrier::Int),
            Some(lam_min_ok)
        ),
        3
    );

    // Cover every ScanIdentity variant in both ZIR and kernel identity emitters.
    let ids = [
        ScanIdentity::IntZero,
        ScanIdentity::IntOne,
        ScanIdentity::IntMinusOne,
        ScanIdentity::RatZero,
        ScanIdentity::RatOne,
        ScanIdentity::BoolTrue,
        ScanIdentity::BoolFalse,
        ScanIdentity::FloatNegZero,
        ScanIdentity::FloatOne,
        ScanIdentity::FloatPosInf,
        ScanIdentity::FloatNegInf,
        ScanIdentity::EmptyStr,
        ScanIdentity::NoIdentity,
    ];
    for id in &ids {
        let _ = super::lower_r3_finish::scan_identity_const(id);
        let _ = super::kernel_bridge_r3_ops::k_scan_identity_value(id);
    }

    // Cover call_arg_source Pun and empty-arg error in both ZIR and kernel lowerers.
    let pun_arg = CallArg {
        label: Some(pun_sym),
        value: None,
        span: sp,
    };
    let empty_arg = CallArg {
        label: None,
        value: None,
        span: sp,
    };
    assert!(matches!(
        super::lower_r3_ops::call_arg_source(&pun_arg, sp),
        Ok(ArgSource::Pun { .. })
    ));
    assert!(super::lower_r3_ops::call_arg_source(&empty_arg, sp).is_err());

    // Cover is_pure_direct_step_expr negative lambda body cases (non-Name callee, punned args, non-call body).
    let p0 = zed_syntax::ast::Param {
        name: interner.intern("a"),
        positional: true,
        ty: None,
        default: None,
        span: sp,
    };
    let p1 = zed_syntax::ast::Param {
        name: interner.intern("b"),
        positional: true,
        ty: None,
        default: None,
        span: sp,
    };
    let call_non_name = ast.alloc_expr(
        Expr::Call {
            callee: lit_expr,
            args: vec![pun_arg, pun_arg],
        },
        sp,
    );
    let lam_non_name = ast.alloc_expr(
        Expr::Lambda {
            params: vec![p0, p1],
            body: call_non_name,
        },
        sp,
    );
    let lam_lit_body = ast.alloc_expr(
        Expr::Lambda {
            params: vec![p0, p1],
            body: lit_expr,
        },
        sp,
    );
    let min_plan = dummy_scan_plan(ScanMonoidOp::Min, ScanScalarCarrier::Int);
    assert_eq!(
        detect_direct_fast_op(&ast, &interner, &min_plan, Some(lam_non_name)),
        0
    );
    assert_eq!(
        detect_direct_fast_op(&ast, &interner, &min_plan, Some(lam_lit_body)),
        0
    );

    // Cover append_call_args empty CallArg arm, binary-op lambdas, and encode_nway_mode fallback.
    let call_empty_arg = ast.alloc_expr(
        Expr::Call {
            callee: lit_expr,
            args: vec![empty_arg],
        },
        sp,
    );
    let call_empty_node = ast
        .expr(call_empty_arg)
        .cloned()
        .unwrap_or(Expr::Bool(false));
    assert!(extract_all_arg_sources(&call_empty_node).is_empty());

    let e_a = ast.alloc_expr(Expr::Name(p0.name), sp);
    let e_b = ast.alloc_expr(Expr::Name(p1.name), sp);
    for (bop, sop, carrier, want) in [
        (BinOp::Add, ScanMonoidOp::Add, ScanScalarCarrier::Int, 1),
        (BinOp::Mul, ScanMonoidOp::Mul, ScanScalarCarrier::Int, 2),
        (BinOp::And, ScanMonoidOp::And, ScanScalarCarrier::Bool, 8),
        (BinOp::Or, ScanMonoidOp::Or, ScanScalarCarrier::Bool, 9),
        (
            BinOp::Concat,
            ScanMonoidOp::Concat,
            ScanScalarCarrier::Str,
            15,
        ),
        (BinOp::Sub, ScanMonoidOp::Add, ScanScalarCarrier::Int, 0),
    ] {
        let bin = ast.alloc_expr(
            Expr::Binary {
                op: bop,
                lhs: e_a,
                rhs: e_b,
            },
            sp,
        );
        let lam_bin = ast.alloc_expr(
            Expr::Lambda {
                params: vec![p0, p1],
                body: bin,
            },
            sp,
        );
        let plan = dummy_scan_plan(sop, carrier);
        assert_eq!(
            detect_direct_fast_op(&ast, &interner, &plan, Some(lam_bin)),
            want
        );
    }

    let (_, _, diff_typed) = crate::check_module_source(
        zed_span::FileId(1),
        "main() -> int = { _ = diff(Map((1, 2)), Map((1, 3)), #symmetric); 0 };",
        &mut interner,
    );
    let mut saw_diff = false;
    for raw in 0..64u32 {
        if let Some(p @ CheckedJoinPlan::Diff(_)) = diff_typed.join_plan(ExprId(raw)) {
            assert_eq!(encode_nway_mode(p), 0);
            saw_diff = true;
            break;
        }
    }
    assert!(saw_diff);

    // Cover SeqOrderPlan::MapOrder pass-through in kernel_bridge_r3::enter_kr3_order.
    let _ = crate::elab::elaborate_module_source(
        zed_span::FileId(2),
        "main() -> int = { s = Seq(30, 10, 20).sort().map(x -> x + 1); s[0] else #outOfBounds -> 0 };",
        &mut interner,
    );
}
