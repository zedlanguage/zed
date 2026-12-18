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

#[test]
fn expr_util_subst_capture_all_ast_variants() {
    let (x, y, z, f) = (SymId(1), SymId(2), SymId(3), SymId(4));
    let mut bindings = FastHashMap::default();
    bindings.insert(
        x,
        ProofExpr::Tuple(vec![
            ProofExpr::Var(y),
            ProofExpr::unary(
                UnOp::Neg,
                ProofExpr::Call {
                    func: f,
                    args: vec![ProofExpr::If {
                        cond: Box::new(ProofExpr::Val(ProofVal::Bool(true))),
                        then_branch: Box::new(ProofExpr::Var(y)),
                        else_branch: Box::new(ProofExpr::Var(z)),
                    }],
                },
            ),
        ]),
    );
    let rich = ProofExpr::Tuple(vec![
        ProofExpr::unary(crate::proof_kernel::UnOp::Neg, ProofExpr::Var(x)),
        ProofExpr::If {
            cond: Box::new(ProofExpr::Val(ProofVal::Bool(true))),
            then_branch: Box::new(ProofExpr::Call {
                func: f,
                args: vec![ProofExpr::Var(x), ProofExpr::Var(z)],
            }),
            else_branch: Box::new(ProofExpr::Var(y)),
        },
    ]);
    // Outer Let binds y (captured by x -> y -> alpha-renames y to fresh y'),
    // inner Let binds y' (hits overlay capture check in would_capture!).
    let inner = ProofExpr::Let {
        name: z,
        value: Box::new(ProofExpr::Var(y)),
        body: Box::new(ProofExpr::Let {
            name: y,
            value: Box::new(rich),
            body: Box::new(ProofExpr::binary(
                BinOp::Add,
                ProofExpr::Var(x),
                ProofExpr::Var(y),
            )),
        }),
    };
    let out = subst_expr(&inner, &bindings);
    assert!(matches!(out, ProofExpr::Let { .. }));
    let empty = FastHashMap::default();
    let v7 = ProofExpr::Val(ProofVal::Int(Int::from(7)));
    assert_eq!(subst_expr(&v7, &empty), v7);
    let shadow = ProofExpr::Let {
        name: x,
        value: Box::new(ProofExpr::Val(ProofVal::Int(Int::from(1)))),
        body: Box::new(ProofExpr::Var(x)),
    };
    assert!(matches!(
        subst_expr(&shadow, &bindings),
        ProofExpr::Let { .. }
    ));
}

#[test]
fn expr_util_overlay_capture_and_rung2_poly_limits() {
    use super::super::rung2_poly::{
        CrtMerge, check_bilinear_discharge, cmp_to_nonneg, combine_crt, normalize_poly, poly_add,
        poly_sub,
    };
    let (x, y, f) = (SymId(1), SymId(2), SymId(4));
    // max_sym_in_expr hits Unary, If, Tuple, Call; outer Let renames y -> SymId(5)
    // into overlay, then inner Let binds SymId(5) hitting overlay capture check.
    let mut b = FastHashMap::default();
    b.insert(x, ProofExpr::Var(y));
    let nested = ProofExpr::Let {
        name: y,
        value: Box::new(ProofExpr::Tuple(vec![
            ProofExpr::unary(UnOp::Neg, ProofExpr::Var(x)),
            ProofExpr::If {
                cond: Box::new(ProofExpr::Val(ProofVal::Bool(true))),
                then_branch: Box::new(ProofExpr::Call {
                    func: f,
                    args: vec![ProofExpr::Var(x)],
                }),
                else_branch: Box::new(ProofExpr::Var(y)),
            },
        ])),
        body: Box::new(ProofExpr::Let {
            name: SymId(5),
            value: Box::new(ProofExpr::Val(ProofVal::Int(Int::zero()))),
            body: Box::new(ProofExpr::binary(
                BinOp::Add,
                ProofExpr::Var(y),
                ProofExpr::Var(SymId(5)),
            )),
        }),
    };
    assert!(matches!(subst_expr(&nested, &b), ProofExpr::Let { .. }));

    // rung2_poly limit & fallback branches
    let pa = normalize_poly(&ProofExpr::Var(x), 8);
    let pb = normalize_poly(&ProofExpr::Var(y), 8);
    if let (Some(a), Some(bp)) = (pa, pb) {
        assert!(poly_add(&a, &bp, 1).is_none());
        assert!(poly_sub(&a, &bp, 1).is_none());
        assert!(cmp_to_nonneg(BinOp::Eq, &a, &bp, 8).is_none());
        let prems = vec![a.clone(), bp.clone(), a.clone()];
        assert!(!check_bilinear_discharge(&prems, &bp, 1));
        let mut g_unmatched = a.clone();
        g_unmatched.insert(vec![(98, 1)], Int::one());
        assert!(!check_bilinear_discharge(&prems, &g_unmatched, 8));
        let mut goal_big = a.clone();
        goal_big.insert(vec![(99, 1)], Int::one());
        assert!(!check_bilinear_discharge(&prems, &goal_big, 15));
    }
    // Hit poly_mul None (line 288), ops > limit in loop 3 (303, 309), poly_sub None (315)
    let x_plus_y = normalize_poly(
        &ProofExpr::binary(BinOp::Add, ProofExpr::Var(x), ProofExpr::Var(y)),
        8,
    );
    if let (Some(xy), Some(a), Some(bp)) = (
        x_plus_y,
        normalize_poly(&ProofExpr::Var(x), 8),
        normalize_poly(&ProofExpr::Var(y), 8),
    ) {
        assert!(!check_bilinear_discharge(&[xy], &bp, 1));
        let mut big4 = a.clone();
        big4.insert(vec![(10, 1)], Int::one());
        big4.insert(vec![(11, 1)], Int::one());
        big4.insert(vec![(12, 1)], Int::one());
        assert!(!check_bilinear_discharge(
            std::slice::from_ref(&bp),
            &big4,
            2
        ));
        let p3 = vec![a.clone(), bp.clone(), a.clone()];
        assert!(!check_bilinear_discharge(&p3, &big4, 15));
        assert!(!check_bilinear_discharge(&p3, &big4, 16));
    }
    assert!(matches!(
        combine_crt(
            &Int::from(1_000_000_007),
            &Int::one(),
            &Int::from(1_000_000_009),
            &Int::from(2),
        ),
        CrtMerge::TooLarge
    ));
    assert!(matches!(
        combine_crt(&Int::zero(), &Int::zero(), &Int::zero(), &Int::zero()),
        CrtMerge::TooLarge
    ));
}

#[test]
fn termination_zir_edges_defensive_oob_paths() {
    use crate::linear::{FarkasCert, FarkasStep, LinearIneq, LinearProblem, VarDomain};
    use crate::termination::zir::GuardTree;
    use crate::termination::{
        AffineMeasure, LinearObligationWitness, MeasureCallWitness, NumericEdgeWitness,
        SlotNumericWitness, TermCallEdge, TermEdgeOrigin, TermSizeEdge, TermSizeRel,
        TerminationMemberSpec, TerminationProofWitness, TerminationSccCert,
    };
    use crate::termination_zir_edges::verify_call_edges_against_zir;
    use crate::termination_zir_walk::{ZirCallSite, ZirMemberFacts};
    use std::collections::BTreeMap;

    let mut facts = ZirMemberFacts {
        guard_tree: GuardTree::default(),
        surviving_lo: BTreeMap::new(),
        surviving_hi: BTreeMap::new(),
        intra_calls: vec![ZirCallSite {
            callee: 0,
            is_tail_call: true,
            guard_ctx: 0,
            args: vec![None],
        }],
        ext_callees: Default::default(),
        ext_calls: Vec::new(),
        has_indirect_call: false,
        has_heap_alloc: false,
        has_bigint_arith_alloc: false,
        i64_arith_param_deps: Default::default(),
        has_combinator_op: false,
        has_open_range: false,
        thetas: Vec::new(),
        param_cand_lo: Default::default(),
        param_cand_hi: Default::default(),
        ret_cand_lo: None,
        return_vals: Vec::new(),
    };
    let member = TerminationMemberSpec {
        name: "f".to_owned(),
        param_count: 1,
        own_frame_bytes: 32,
        has_heap_alloc: false,
        has_combinator_alloc: false,
        has_negative_mu_call: false,
        has_indirect_call: false,
        external_callees: Vec::new(),
    };
    let oob_w = LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: Vec::new(),
            goal: Some(LinearIneq::from_pairs(&[(0, -1)], -1)),
        },
        cert: FarkasCert {
            steps: vec![FarkasStep::Premise(99)],
        },
    };
    // 1. MeasureCallWitness call_edge_idx out of range (lines 56-58)
    let scc_idx = TerminationSccCert {
        scc_id: 1,
        members: vec![member.clone()],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: Vec::new(),
            is_tail_call: true,
            numeric_witnesses: Vec::new(),
        }],
        proof: TerminationProofWitness::ExplicitMeasure {
            member_measures: vec![AffineMeasure {
                terms: vec![(0, Int::one())],
                constant: Int::zero(),
            }],
            call_witnesses: vec![MeasureCallWitness {
                call_edge_idx: 99,
                floor: oob_w.clone(),
                decrease: oob_w.clone(),
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    };
    assert!(verify_call_edges_against_zir(&scc_idx, std::slice::from_ref(&facts)).is_err());

    // 2. Out-of-range caller index (lines 71-73)
    let mut scc_caller = scc_idx.clone();
    scc_caller.proof = TerminationProofWitness::NumericDescent {
        member_param: 0,
        lower_bound: Int::zero(),
    };
    scc_caller.call_edges[0].caller = 99;
    assert!(verify_call_edges_against_zir(&scc_caller, std::slice::from_ref(&facts)).is_err());

    // 3. check_slot_premises out-of-range Premise(99) (lines 374-376)
    let mut scc_slot = scc_caller.clone();
    scc_slot.call_edges[0].caller = 0;
    scc_slot.call_edges[0].edges = vec![TermSizeEdge {
        src_param: 0,
        dst_param: 0,
        rel: TermSizeRel::Strict,
        origin: TermEdgeOrigin::NumericDiff,
    }];
    scc_slot.call_edges[0].numeric_witnesses = vec![SlotNumericWitness {
        src_param: 0,
        dst_param: 0,
        witness: NumericEdgeWitness::LinearDecrease {
            lower_bound: Int::zero(),
            floor: oob_w.clone(),
            decrease: oob_w.clone(),
        },
    }];
    assert!(verify_call_edges_against_zir(&scc_slot, std::slice::from_ref(&facts)).is_err());

    // 4. check_measure_premises out-of-range Premise(99) (lines 430-432)
    let mut scc_meas = scc_idx;
    if let TerminationProofWitness::ExplicitMeasure {
        ref mut call_witnesses,
        ..
    } = scc_meas.proof
    {
        call_witnesses[0].call_edge_idx = 0;
    }
    facts.surviving_lo.insert(0, Int::one());
    assert!(verify_call_edges_against_zir(&scc_meas, &[facts]).is_err());
}
